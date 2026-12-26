module

public import PureVeir.Proof.DirApply.Run
public import PureVeir.Proof.InlineDec.Split
import all Lean.Compiler.LCNF.Basic
import all Init.Data.Repr

/-!
# The functions of `dirMod`

* `cloD p s n`: the companion of `s` at arity `n`, on `p n` registers up to `dirMax`, on an array above;
* `dirClo?_lit`: the pass turns `cloLitN s n` into it;
* `dirMod_keep`, `dirMod_clo`, `dirMod_app`: the functions of the module `dirMod d applyRCLit inlineDec C`, for any `C`
  whose functions are the output of `inlineDec`.
-/

@[expose] public section

namespace PureVeir.Proof.Dir

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- The companion of `s` at arity `n`. -/
def cloD (p : Nat → Nat) (s : String) (n : Nat) : MFunc := if n ∈ dirAr then dirCloN s n (p n) else cloLitN s n

theorem mem_dirAr {n : Nat} : n ∈ dirAr ↔ 0 < n ∧ n ≤ dirMax := by
  simp only [dirAr, List.mem_map, List.mem_range]
  exact ⟨fun ⟨a, h1, h2⟩ => by omega, fun h => ⟨n - 1, by omega, by omega⟩⟩

theorem cloD_name (p : Nat → Nat) (s : String) (n : Nat) : (cloD p s n).name = s ++ "._clo" := by
  unfold cloD; split <;> rfl

theorem cloD_ret (p : Nat → Nat) (s : String) (n : Nat) : (cloD p s n).ret = .ptr := by
  unfold cloD; split <;> rfl

/-! ## The text of a companion is read -/

theorem cloSplit_loads (rest : List MOp) : ∀ n,
    cloSplit 0 (cloLoads n ++ rest) = (cloSplit n rest).map fun r => (cloArgs n ++ r.1, r.2)
  | 0 => by simp [cloLoads, cloArgs]
  | n + 1 => by
    rw [cloLoads, List.append_assoc, cloSplit_loads (cloLoad n ++ rest) n]
    have : cloSplit n (cloLoad n ++ rest) = (cloSplit (n + 1) rest).map fun r => ((cloV n, .ptr) :: r.1, r.2) := by
      cases n with
      | zero => simp [cloLoad, cloSplit]
      | succ n => simp [cloLoad, cloSplit]
    rw [this, Option.map_map]
    simp [cloArgs, Function.comp_def]

theorem cloSplit_call (n : Nat) (r : String) (t : MTy) (s : String) (as : List MArg) :
    cloSplit n [.call r t s as] = some ([], [.call r t s as]) := by
  cases n <;> simp [cloSplit]

/-- **The pass on the companion that the emitter writes.** -/
theorem dirClo?_lit (p : Nat → Nat) (s : String) {n : Nat} (hn : 0 < n) :
    dirClo? p (cloLitN s n) = some (cloD p s n) := by
  have h1 : cloSplit 0 (cloLoads n ++ [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)]) =
      some (cloArgs n, [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)]) := by
    rw [cloSplit_loads, cloSplit_call]; simp
  have h2 : ¬ (cloArgs n = [] ∨ [MOp.call (nm "v" (2 * n)) MTy.ptr s (cloArgs n)].any
      (fun o => (opReads o).contains "x0") = true) := by
    rintro (h | h)
    · have := cloArgs_len n; rw [h] at this; simp at this; omega
    · simp only [List.any_cons, List.any_nil, Bool.or_false, opReads, List.contains_iff_mem, List.mem_map] at h
      obtain ⟨a, ha, he⟩ := h
      obtain ⟨k, -, rfl⟩ := cloArgs_mem ha
      exact cloV_ne_x0 k he
  simp only [dirClo?, cloLitN, cloBlockN, h1, h2, ite_false, cloArgs_len]
  unfold cloD
  by_cases h : n ≤ dirMax
  · rw [ite_eq_left h, ite_eq_left (mem_dirAr.2 ⟨hn, h⟩)]; exact ite_eq_right h2
  · rw [ite_eq_right h, ite_eq_right fun h' => h (mem_dirAr.1 h').2]; exact ite_eq_right h2

/-! ## `inlineDec` leaves the companions -/

theorem inlineDec_one {f : MFunc} {b : MBlock} (hb : f.blocks = [b])
    (h : ∀ o ∈ b.ops.toList, isDecCall o = false) : inlineDec f = f := by
  unfold inlineDec
  split
  · rfl
  · have := splitDec_nodec b.term 0 b.label b.args b.ops.toList [] h
    obtain ⟨n, ps, r, bs⟩ := f
    simp only at hb
    subst hb
    simp only [List.foldl_cons, List.foldl_nil, this, List.nil_append, List.reverse_nil]
    rfl

theorem isDecCall_call {s : String} (hs : s ≠ "pg_dec") (r : String) (t : MTy) (as : List MArg) :
    isDecCall (.call r t s as) = false := by
  unfold isDecCall
  split
  · rename_i h; cases h; exact absurd rfl hs
  · rfl

theorem isDecCall_loads : ∀ n, ∀ o ∈ cloLoads n, isDecCall o = false
  | 0, _, h => by simp [cloLoads] at h
  | n + 1, o, h => by
    rcases List.mem_append.1 h with h | h
    · exact isDecCall_loads n o h
    · cases n with
      | zero => simp only [cloLoad, List.mem_singleton] at h; subst h; rfl
      | succ n =>
        simp only [cloLoad, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> rfl

theorem inlineDec_cloLitN {s : String} (hs : s ≠ "pg_dec") (n : Nat) : inlineDec (cloLitN s n) = cloLitN s n := by
  refine inlineDec_one (b := cloBlockN s n) rfl fun o ho => ?_
  rcases List.mem_append.1 (show o ∈ cloLoads n ++ [_] from ho) with h | h
  · exact isDecCall_loads n o h
  · rw [List.mem_singleton.1 h]; exact isDecCall_call hs _ _ _

theorem inlineDec_cloD {s : String} (hs : s ≠ "pg_dec") (p : Nat → Nat) (n : Nat) :
    inlineDec (cloD p s n) = cloD p s n := by
  unfold cloD
  split
  · refine inlineDec_one (f := dirCloN s n (p n)) (b := _) rfl fun o ho => ?_
    rw [List.mem_singleton.1 (show o ∈ [_] from ho)]; exact isDecCall_call hs _ _ _
  · exact inlineDec_cloLitN hs n

/-! ## The functions of the module -/

variable {C : Compiled} {d : Bool} {ap : MFunc} {g : MFunc → MFunc}

/-- The padding that the pass takes for a module. -/
abbrev padC (C : Compiled) : Nat → Nat := dirPad (dirBad C)

theorem padC_le (C : Compiled) (k : Nat) : k ≤ padC C k :=
  Nat.le_trans (Nat.le_max_right 3 k) (dirPad_le (dirBad C) k)

theorem dirMod_on (h : (d && dirOK C) = true) : (dirMod d ap g C).module.funcs = C.module.funcs.map fun f =>
    if f.name == "pg_apply_1" then g (applyDir (padC C) ap) else (dirFn (padC C) C f).getD f := by
  simp only [dirMod, h, ite_true]

theorem dirMod_off (h : (d && dirOK C) = false) : dirMod d ap g C = C := by
  simp only [dirMod, h, Bool.false_eq_true, ite_false]

/-- A function that is no companion and not `pg_apply_1` stays. -/
theorem dirMod_keep {f : MFunc} (hf : f ∈ C.module.funcs) (h1 : f.name ≠ "pg_apply_1") (h2 : isClo C f.name = false) :
    f ∈ (dirMod d ap g C).module.funcs := by
  cases h : d && dirOK C with
  | false => rw [dirMod_off h]; exact hf
  | true =>
    rw [dirMod_on h]
    exact List.mem_map.2 ⟨f, hf, by rw [ite_eq_right (by simpa using h1)]; simp [dirFn, h2]⟩

/-- A companion changes its convention. -/
theorem dirMod_clo (h : (d && dirOK C) = true) {s : String} {n : Nat} (hn : 0 < n) (hf : cloLitN s n ∈ C.module.funcs)
    (h1 : s ++ "._clo" ≠ "pg_apply_1") (h2 : isClo C (s ++ "._clo") = true) :
    cloD (padC C) s n ∈ (dirMod d ap g C).module.funcs := by
  rw [dirMod_on h]
  refine List.mem_map.2 ⟨_, hf, ?_⟩
  rw [ite_eq_right (by simpa [cloLitN] using h1)]
  simp only [dirFn, show (cloLitN s n).name = s ++ "._clo" from rfl, h2, ite_true, dirClo?_lit _ s hn, Option.getD_some]

/-- `pg_apply_1` is the one with calls on registers. -/
theorem dirMod_app (h : (d && dirOK C) = true) {f : MFunc} (hf : f ∈ C.module.funcs) (h1 : f.name = "pg_apply_1") :
    g (applyDir (padC C) ap) ∈ (dirMod d ap g C).module.funcs := by
  rw [dirMod_on h]
  exact List.mem_map.2 ⟨f, hf, by rw [ite_eq_left (by simpa using h1)]⟩

end PureVeir.Proof.Dir
