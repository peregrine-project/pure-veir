module

public import PureVeir.Proof.RCKnotJ
public import PureVeir.Proof.RcFree.Dec
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The knot with the `pg_dec` that frees numbers, and a runtime

`rcLim`, `knotRC` of `RCOracle.lean`, `RCKnot.lean` with `decM` for `pg_dec`. A level answers
`pg_free_big` by the handler `NumRt.free` when the table has no function of that name, and at levels
above `0` every other symbol that the table lacks by the runtime `NumRt.rt`. The handler is the model
`pgFreeBigModel` (`NumRt.ofModel`) or a run of the code; it carries the proof of `FreeBigOK`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The runtime of the knot**: the entry points on numbers, and `pg_free_big` with its specification on counted
    numbers, which only the `pg_dec` of `compileProgRCN` needs. -/
class NumRt [NumM] where
  rt : CallOracle
  free : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)
  free_ok : NumM.old = false → FreeBigOK free

/-- The runtime `E` with the model of `pg_free_big`. -/
@[reducible] def NumRt.ofModel [NumM] (E : CallOracle) : NumRt := ⟨E, pgFreeBigModel, fun _ => freeBigOK_model⟩

variable {T : MTy → TypeAttr} [NumM]



/-- The functional that answers the four runtime symbols, the emitted `pg_inc` and `pg_dec` run
    with the oracle `c`, and the symbols of the compiled functions `fns` (symbol, fuel, function),
    run with `c`; every other symbol by the oracle `E`. -/
noncomputable def rcF (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) (c : CallOracle) : CallOracle := fun s a m =>
  if s = sym "pg_inc" then runFuncCFG T c (fi + 4) incFnLit a m
  else if s = sym "pg_dec" then runFuncCFG T c (fi + 6) decM a m
  else if s = sym "pg_free" then pgFreeModel a m
  else if s = sym "pg_alloc" then pgAlloc a m
  else match fns.find? (fun q => q.1 == s) with
    | some q => runFuncCFG T c q.2.1 q.2.2 a m
    | none => E s a m

theorem rcF_mono {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {c₁ c₂ : CallOracle}
    (h : OFLe c₁ c₂) : OFLe (rcF T fi fns E c₁) (rcF T fi fns E c₂) := by
  intro s a m
  simp only [rcF]
  by_cases h1 : s = sym "pg_inc"
  · simp only [if_pos h1]; exact runFuncCFG_fle h _ _ _ _
  simp only [if_neg h1]
  by_cases h2 : s = sym "pg_dec"
  · simp only [if_pos h2]; exact runFuncCFG_fle h _ _ _ _
  simp only [if_neg h2]
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact .inr rfl

theorem rcF_cont {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {c : Nat → CallOracle}
    {L : CallOracle} (hst : Stable c L) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState)
    (hne : rcF T fi fns E L s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → rcF T fi fns E (c n) s a m = rcF T fi fns E L s a m := by
  simp only [rcF] at hne ⊢
  by_cases h1 : s = sym "pg_inc"
  · simp only [if_pos h1] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h1] at hne ⊢
  by_cases h2 : s = sym "pg_dec"
  · simp only [if_pos h2] at hne ⊢; exact runFuncCFG_cont hst _ _ _ _ hne
  simp only [if_neg h2] at hne ⊢
  by_cases h3 : s = sym "pg_free"
  · simp only [if_pos h3] at hne ⊢; exact ⟨0, fun _ _ => trivial⟩
  simp only [if_neg h3] at hne ⊢
  by_cases h4 : s = sym "pg_alloc"
  · simp only [if_pos h4] at hne ⊢; exact ⟨0, fun _ _ => trivial⟩
  simp only [if_neg h4] at hne ⊢
  split at hne
  · rename_i q hq
    try simp only [hq]
    exact runFuncCFG_cont hst _ _ _ _ hne
  · exact ⟨0, fun _ _ => rfl⟩

/-- The iterates of `rcF` from the oracle that fails everywhere. -/
noncomputable def rcChain (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => rcF T fi fns E (rcChain T fi fns E n)

theorem rcChain_step {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} : ∀ n, OFLe (rcChain T fi fns E n) (rcChain T fi fns E (n + 1))
  | 0 => fun _ _ _ => .inl rfl
  | n + 1 => rcF_mono (rcChain_step n)

theorem rcChain_le {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {i : Nat} : ∀ j, i ≤ j → OFLe (rcChain T fi fns E i) (rcChain T fi fns E j)
  | 0, h => by
    obtain rfl : i = 0 := by omega
    exact fun _ _ _ => .inr rfl
  | j + 1, h => by
    rcases Nat.lt_or_ge i (j + 1) with h' | h'
    · exact (rcChain_le j (by omega)).trans (rcChain_step j)
    · obtain rfl : i = j + 1 := by omega
      exact fun _ _ _ => .inr rfl

/-- Defined answers of the iterates agree. -/
theorem rcChain_agree {fi i j : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hi : rcChain T fi fns E i s a m ≠ .fail none) (hj : rcChain T fi fns E j s a m ≠ .fail none) :
    rcChain T fi fns E i s a m = rcChain T fi fns E j s a m := by
  rcases Nat.le_total i j with h | h
  · rcases rcChain_le j h s a m with h1 | h1
    · exact absurd h1 hi
    · exact h1
  · rcases rcChain_le i h s a m with h1 | h1
    · exact absurd h1 hj
    · exact h1.symm

open Classical in
/-- The limit of the iterates: a defined answer of some iterate, else `fail none`. -/
noncomputable def rcLim (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (E : CallOracle) : CallOracle := fun s a m =>
  if h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none then rcChain T fi fns E (Classical.choose h) s a m
  else .fail none

theorem rcLim_eq {fi n : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (hn : rcChain T fi fns E n s a m ≠ .fail none) : rcLim T fi fns E s a m = rcChain T fi fns E n s a m := by
  have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := ⟨n, hn⟩
  unfold rcLim
  rw [dif_pos h]
  exact rcChain_agree (Classical.choose_spec h) hn

theorem rcChain_le_lim {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} (n : Nat) : OFLe (rcChain T fi fns E n) (rcLim T fi fns E) := by
  intro s a m
  by_cases hn : rcChain T fi fns E n s a m = .fail none
  · exact .inl hn
  · exact .inr (rcLim_eq hn).symm

theorem rcLim_stable {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} : Stable (rcChain T fi fns E) (rcLim T fi fns E) := by
  intro s a m hne
  have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := Classical.byContradiction fun hc =>
    hne (by unfold rcLim; rw [dif_neg hc])
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun n hn => ?_⟩
  rcases rcChain_le n hn s a m with h1 | h1
  · exact absurd h1 hk
  · rw [← h1]; exact (rcLim_eq hk).symm

/-- **The limit is a fixed point of `rcF`.** -/
theorem rcLim_fix {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {E : CallOracle} (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    rcF T fi fns E (rcLim T fi fns E) s a m = rcLim T fi fns E s a m := by
  by_cases hd : rcLim T fi fns E s a m = .fail none
  · rw [hd]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨N, hN⟩ := rcF_cont rcLim_stable s a m hne
    have h1 : rcChain T fi fns E (N + 1) s a m = rcF T fi fns E (rcLim T fi fns E) s a m := hN N (Nat.le_refl _)
    have h2 : rcChain T fi fns E (N + 1) s a m ≠ .fail none := by rw [h1]; exact hne
    exact h2 (by rw [← rcLim_eq h2]; exact hd)
  · have h : ∃ n, rcChain T fi fns E n s a m ≠ .fail none := Classical.byContradiction fun hc =>
      hd (by unfold rcLim; rw [dif_neg hc])
    obtain ⟨k, hk⟩ := h
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      rw [rcLim_eq hk]
      rcases rcF_mono (rcChain_le_lim k) s a m with h1 | h1
      · exact absurd h1 hk
      · exact h1.symm
theorem rcLim_rt (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) :
    (∀ args m, rcLim T fi [] E (sym "pg_inc") args m = runFuncCFG T (rcLim T fi [] E) (fi + 4) incFnLit args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_dec") args m = runFuncCFG T (rcLim T fi [] E) (fi + 6) decM args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_free") args m = pgFreeModel args m) ∧
    (∀ args m, rcLim T fi [] E (sym "pg_alloc") args m = pgAlloc args m) := by
  have h1 : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
  have h2 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
  have h4 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
  have h5 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  refine ⟨fun a m => ?_, fun a m => ?_, fun a m => ?_, fun a m => ?_⟩
  all_goals rw [← rcLim_fix]
  · simp [rcF]
  · simp [rcF, h1]
  · simp [rcF, h2, h3]
  · simp [rcF, h4, h5, h6]


theorem rcLim_other {fi : Nat} {E : CallOracle} {s : ByteArray} (hs1 : s ≠ sym "pg_inc")
    (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc")
    (a : Array RuntimeValue) (m : MemoryState) : rcLim T fi [] E s a m = E s a m := by
  rw [← rcLim_fix]
  simp only [rcF, if_neg hs1, if_neg hs2, if_neg hs3, if_neg hs4]
  rfl

/-- The answer of a level to a symbol that the table lacks: `pg_free_big` by the handler of the runtime, when
    the mode's `pg_dec` calls it. -/
def restRt [NumRt] (E : CallOracle) : CallOracle := fun s a m =>
  if NumM.old = false ∧ s = sym "pg_free_big" then NumRt.free a m else E s a m

/-- The table has no function `pg_free_big`, when the mode's `pg_dec` calls it. -/
def NoBig (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  NumM.old = false → fns.find? (fun q => q.1 == sym "pg_free_big") = none

theorem NoBig.ne {fns : List (ByteArray × Nat × MFunc)} (h : NoBig fns) {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (hq : fns.find? (fun q => q.1 == s) = some q) :
    NumM.old = false → s ≠ sym "pg_free_big" := by
  rintro ho rfl
  rw [h ho] at hq; cases hq

variable [NumRt]

/-- The levels of the knot over the compiled functions `fns`, with the runtime `NumRt.rt`. -/
noncomputable def knotRC (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    Nat → CallOracle
  | 0 => rcLim T fi [] (restRt fun _ _ _ => .fail none)
  | n + 1 => rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m
      | none => restRt NumRt.rt s a m)

theorem knotRC_rt (T : MTy → TypeAttr) (fi : Nat) {fns : List (ByteArray × Nat × MFunc)} (hb : NoBig fns)
    (n : Nat) :
    (∀ args m, knotRC T fi fns n (sym "pg_inc") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 4) incFnLit args m) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_dec") args m =
      runFuncCFG T (knotRC T fi fns n) (fi + 6) decM args m) ∧
    FreeOK (knotRC T fi fns n) ∧
    (∀ args m, knotRC T fi fns n (sym "pg_alloc") args m = pgAlloc args m) := by
  have h1 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
  have h2 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
  have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
  cases n with
  | zero =>
    obtain ⟨a1, a2, a3, a4⟩ := rcLim_rt T fi (restRt fun _ _ _ => .fail none)
    refine ⟨a1, a2, ⟨fun a m _ => a3 a m, fun ho => ?_⟩, a4⟩
    rw [show knotRC T fi fns 0 (sym "pg_free_big") = NumRt.free from funext fun a => funext fun m => by
      show rcLim T fi [] _ _ a m = _
      rw [rcLim_other h1 h2 h3 h4]; simp [restRt, ho]]
    exact NumRt.free_ok ho
  | succ n =>
    obtain ⟨a1, a2, a3, a4⟩ := rcLim_rt T fi (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m
      | none => restRt NumRt.rt s a m)
    refine ⟨a1, a2, ⟨fun a m _ => a3 a m, fun ho => ?_⟩, a4⟩
    rw [show knotRC T fi fns (n + 1) (sym "pg_free_big") = NumRt.free from funext fun a => funext fun m => by
      show rcLim T fi [] _ _ a m = _
      rw [rcLim_other h1 h2 h3 h4]
      have hb := hb ho
      simp only [hb]
      simp [restRt, ho]]
    exact NumRt.free_ok ho

theorem knotRC_zero_fn {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec") (hs3 : s ≠ sym "pg_free")
    (hs4 : s ≠ sym "pg_alloc") (hs5 : NumM.old = false → s ≠ sym "pg_free_big") (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns 0 s a m = .fail none := by
  show rcLim T fi [] _ s a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]; simp only [restRt]; rw [if_neg fun h => hs5 h.1 h.2]

theorem knotRC_succ_fn {fi n : Nat} {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray}
    {q : ByteArray × Nat × MFunc} (hs1 : s ≠ sym "pg_inc") (hs2 : s ≠ sym "pg_dec")
    (hs3 : s ≠ sym "pg_free") (hs4 : s ≠ sym "pg_alloc") (hq : fns.find? (fun q => q.1 == s) = some q)
    (a : Array RuntimeValue) (m : MemoryState) :
    knotRC T fi fns (n + 1) s a m = runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m := by
  show rcLim T fi [] _ s a m = _
  rw [rcLim_other hs1 hs2 hs3 hs4]
  simp only [hq]

end PureVeir.Proof.RcMain.Free
