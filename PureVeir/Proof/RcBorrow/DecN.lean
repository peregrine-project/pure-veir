module

public import PureVeir.Proof.RcBorrow.RenRun
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The knot with the emitter's `pg_dec`

The emitter with borrowing `compileProgRCB` emits `decFnN` (`Compiler/EmitRCN.lean`) at `pg_dec`; the
knot `knotRC` runs `decFnLit`. The two differ in one place: `decFnN` gives an object of tag 250 (a
number object of Lean's runtime) with count 1 to the external `pg_free_big`.

* `decFnNLit`: the literal of `decFnN` (that `decFnN` evaluates to it is tested in
  `PureVeirTest/RcBorrow/FreedEx.lean`, as for `decFnLit` in `PureVeirTest/RCLitCheck.lean`).
* `knotRCN`: the knot `knotRC` with `decFnNLit` at `pg_dec`; `limF_fix` shows that its runtime part is
  a fixed point.
* **`knotRCN_ref`**: when no function of the table has the symbol `pg_free_big`, every level of
  `knotRCN` refines the same level of `knotRC`, on every memory. So every `OkOrFail` specification of
  `knotRC` holds of `knotRCN` (`knotRCN_okOrFail`).

`pg_free_big` is not in the table, so **a call of it fails in the model**, as a call of the other
external functions on big numbers does (`RtFail`): nothing is stated about a run that frees a number
object of Lean's runtime.
-/

@[expose] public section

namespace PureVeir.Proof.Ren

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr}

/-! ## The literal -/

/-- The registers of `decFnLit` whose names differ in `decFnN`, with their names there. The last pair
    keeps the name `c42`, which is new in `decFnN`, out of the image. -/
def decPairs : List (String × String) :=
  [("a42", "a45"), ("v43", "v46"), ("v44", "v47"), ("a45", "a48"), ("c46", "c49"), ("k47", "k50"),
   ("v48", "v51"), ("c49", "c52"), ("v50", "v53"), ("a51", "a54"), ("v52", "v55"), ("v53", "v56"),
   ("c54", "c57"), ("v55", "v58"), ("v56", "v59"), ("c42", "-")]

/-- From the names of `decFnLit` to those of `decFnN`. -/
def rN (s : String) : String := ((decPairs.find? fun p => p.1 == s).map (·.2)).getD s

/-- From the names of `decFnN` to those of `decFnLit`. -/
def rN' (s : String) : String := ((decPairs.find? fun p => p.2 == s).map (·.1)).getD s

/-- The block `nctor` of `decFnN`: an object that is no closure goes to `big`. -/
def nctorN : MBlock :=
  { label := "nctor", args := [], ops := #[MOp.icmp "v41" 0 (MTy.i 64) "v14" "c15"],
    term := MTerm.condBr "v41" "clo" [] "big" [] }

/-- The test of tag 250. -/
def bigN : MBlock :=
  { label := "big", args := [],
    ops := #[MOp.const "c42" (MTy.i 64) 250, MOp.icmp "v43" 0 (MTy.i 64) "v14" "c42"],
    term := MTerm.condBr "v43" "bigf" [] "done" [] }

/-- The call of `pg_free_big`. -/
def bigfN : MBlock :=
  { label := "bigf", args := [], ops := #[MOp.call "v44" MTy.ptr "pg_free_big" [("o1", MTy.ptr)]],
    term := MTerm.br "done" [] }

/-- The function that `decFnN` emits: `decFnLit` with the registers from block `clo` on renumbered,
    and the blocks `nctorN`, `bigN`, `bigfN` in place of `nctor`. -/
def decFnNLit : MFunc :=
  { decFnLit with
    blocks := decFnLit.blocks.flatMap fun b =>
      if b.label == "nctor" then [nctorN, bigN, bigfN] else [renB rN b] }

/-! ## `decFnNLit` refines `decFnLit` -/

/-- The labels of `decFnLit`. -/
def decLabels : List String := decFnLit.blocks.map (·.label)

/-- Every block of `decFnLit` but `nctor` is in `decFnNLit`, renamed; its names are inverted by `rN'`
    and its targets are labels of `decFnLit`. -/
def decCheck : Bool :=
  decFnLit.blocks.all fun b =>
    decide (blockOf decFnLit.blocks b.label = some b) &&
    (b.label == "nctor" || (decide (blockOf decFnNLit.blocks b.label = some (renB rN b)) &&
      gdB rN rN' b && (termTargets b.term).all fun l => decLabels.contains l))

theorem decCheck_ok : decCheck = true := by decide +kernel

theorem dec_block {l : String} (hl : l ∈ decLabels) : ∃ b, blockOf decFnLit.blocks l = some b ∧
    (l = "nctor" ∨ (blockOf decFnNLit.blocks l = some (renB rN b) ∧ gdB rN rN' b = true ∧
      ∀ l' ∈ termTargets b.term, l' ∈ decLabels)) := by
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hl
  have h := List.all_eq_true.1 decCheck_ok b hb
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem] at h
  exact ⟨b, h.1, h.2.imp id fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem dec_nctor : blockOf decFnLit.blocks "nctor" = some
    { label := "nctor", args := [], ops := #[MOp.icmp "v41" 0 (MTy.i 64) "v14" "c15"],
      term := MTerm.condBr "v41" "clo" [] "done" [] } := by decide +kernel

theorem decN_nctor : blockOf decFnNLit.blocks "nctor" = some nctorN := by decide +kernel
theorem decN_big : blockOf decFnNLit.blocks "big" = some bigN := by decide +kernel
theorem decN_bigf : blockOf decFnNLit.blocks "bigf" = some bigfN := by decide +kernel

theorem fromNat_zero : LLVM.IntPred.fromNat 0 = some .eq := by
  simp [LLVM.IntPred.fromNat]

theorem icmp_val {w : Nat} (x y : BitVec w) (p : LLVM.IntPred) :
    ∃ b, LLVM.Int.icmp (.val x) (.val y) p = .val b := by
  simp [LLVM.Int.icmp, Id.run]

theorem icmp_poison_left {w : Nat} (y : LLVM.Int w) (p : LLVM.IntPred) :
    LLVM.Int.icmp .poison y p = .poison := by
  simp [LLVM.Int.icmp, Id.run]

theorem icmp_poison_right {w : Nat} (x : LLVM.Int w) (p : LLVM.IntPred) :
    LLVM.Int.icmp x .poison p = .poison := by
  cases x <;> simp [LLVM.Int.icmp, Id.run]

/-- `pg_free_big` fails. -/
def BigFail (c : CallOracle) : Prop := ∀ a m, ∃ e, c (sym "pg_free_big") a m = .fail e

/-- The block `bigf` fails. -/
theorem jmp_bigf {c : CallOracle} (hb : BigFail c) (f : Nat) (regs : Regs) (m : MemoryState) :
    ∃ e, jmp T c decFnNLit.blocks f "bigf" [] regs m = .fail e := by
  cases f with
  | zero => exact ⟨none, jmp_zero _ _ _ _ _ _⟩
  | succ f =>
    unfold jmp
    rw [decN_bigf]
    show ∃ e, runFrom T c decFnNLit.blocks (f + 1) [MOp.call "v44" MTy.ptr "pg_free_big" [("o1", MTy.ptr)]]
      (MTerm.br "done" []) regs m = .fail e
    rw [runFrom_jmp, execOps_cons]
    simp only [execOp]
    split
    · rename_i vs _
      obtain ⟨e, he⟩ := hb vs.toArray m
      rw [he]; exact ⟨e, rfl⟩
    · exact ⟨none, rfl⟩

/-- The block `big` on a tag that is no poison refines the jump to `done`. -/
theorem jmp_big {c' c : CallOracle} (hb : BigFail c') {f : Nat}
    (hJ : ∀ g, g < f → JR T rN rN' (· ∈ decLabels) c' c decFnNLit.blocks decFnLit.blocks g)
    {ri ro : Regs} (h : RR rN rN' ri ro) (m : MemoryState) {x : BitVec 64}
    (hx : ri.int "v14" 64 = some (.val x)) :
    RefR Eq (jmp T c' decFnNLit.blocks f "big" [] ri m) (jmp T c decFnLit.blocks f "done" [] ro m) := by
  cases f with
  | zero => rw [jmp_zero]; exact trivial
  | succ f =>
    have hd : RefR Eq (jmp T c' decFnNLit.blocks f "done" []
        ((ri.set "c42" (.int 64 (.val (BitVec.ofInt 64 250)))).set "v43"
          (.int 1 (LLVM.Int.icmp (.val x) (.val (BitVec.ofInt 64 250)) .eq))) m)
        (jmp T c decFnLit.blocks (f + 1) "done" [] ro m) :=
      (hJ f (Nat.lt_succ_self f) "done" (by decide +kernel) [] (by simp) _ ro m
        ((h.set_left (by decide +kernel) _).set_left (by decide +kernel) _)).of_fuel
        (jmp_fuel _ _ _ _ _ _ _)
    have h14 : (ri.set "c42" (.int 64 (.val (BitVec.ofInt 64 250)))).int "v14" 64 = some (.val x) := by
      rw [← hx]; exact Regs.int_ag (Regs.set_other _ _ (by decide)) 64
    have h42 : (ri.set "c42" (.int 64 (.val (BitVec.ofInt 64 250)))).int "c42" 64 =
        some (.val (BitVec.ofInt 64 250)) := Regs.int_of (Regs.set_same _ _ _)
    unfold jmp
    rw [decN_big]
    show RefR Eq (runFrom T c' decFnNLit.blocks (f + 1)
      [MOp.const "c42" (MTy.i 64) 250, MOp.icmp "v43" 0 (MTy.i 64) "v14" "c42"]
      (MTerm.condBr "v43" "bigf" [] "done" []) ri m) (jmp T c decFnLit.blocks (f + 1) "done" [] ro m)
    rw [runFrom_jmp, execOps_cons]
    simp only [execOp, Interp.bind_ok, execOps_cons, execOps_nil, h14, h42, fromNat_zero,
      termExit, Regs.set_same]
    obtain ⟨b, hbv⟩ := icmp_val x (BitVec.ofInt 64 250) .eq
    rw [hbv] at hd ⊢
    by_cases hb1 : b = 1
    · simp only [hb1, if_true, Interp.bind_ok]
      obtain ⟨e, he⟩ := jmp_bigf (T := T) hb f
        ((ri.set "c42" (.int 64 (.val (BitVec.ofInt 64 250)))).set "v43" (.int 1 (.val 1))) m
      rw [he]; exact trivial
    · simp only [hb1, if_false, Interp.bind_ok]
      exact hd

/-- **Every jump of `decFnNLit` refines the same jump of `decFnLit`.** -/
theorem jr_dec {c' c : CallOracle} (hc : ORef c' c) (hb : BigFail c') :
    ∀ f, JR T rN rN' (· ∈ decLabels) c' c decFnNLit.blocks decFnLit.blocks f := by
  intro f
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro l hl as ha ri ro m h
    cases f with
    | zero => rw [jmp_zero]; exact trivial
    | succ f =>
      obtain ⟨b, hbl, hcase⟩ := dec_block hl
      rcases hcase with rfl | ⟨hb', hg, ht⟩
      · -- the block `nctor`
        unfold jmp
        rw [dec_nctor, decN_nctor, h.mapM as ha]
        cases as.mapM (fun a => ro a.1) with
        | none => exact trivial
        | some vs =>
          cases vs with
          | cons v vs => exact trivial
          | nil =>
            show RefR Eq (runFrom T c' decFnNLit.blocks (f + 1) [MOp.icmp "v41" 0 (MTy.i 64) "v14" "c15"]
              (MTerm.condBr "v41" "clo" [] "big" []) ri m)
              (runFrom T c decFnLit.blocks (f + 1) [MOp.icmp "v41" 0 (MTy.i 64) "v14" "c15"]
              (MTerm.condBr "v41" "clo" [] "done" []) ro m)
            have e14 : ri.int "v14" 64 = ro.int "v14" 64 := h.int (a := "v14") (by decide +kernel) 64
            have e15 : ri.int "c15" 64 = ro.int "c15" 64 := h.int (a := "c15") (by decide +kernel) 64
            rw [runFrom_jmp, runFrom_jmp]
            simp only [execOps_cons, execOps_nil, execOp, e14, e15, fromNat_zero]
            cases hx : ro.int "v14" 64 with
            | none => exact trivial
            | some x =>
              cases ro.int "c15" 64 with
              | none => exact trivial
              | some y =>
                cases x with
                | poison =>
                  simp only [Interp.bind_ok, termExit, Regs.set_same, icmp_poison_left]
                  exact rfl
                | val x =>
                  cases y with
                  | poison =>
                    simp only [Interp.bind_ok, termExit, Regs.set_same, icmp_poison_right]
                    exact rfl
                  | val y =>
                    have h' : ∀ v, RR rN rN' (ri.set "v41" v) (ro.set "v41" v) := fun v =>
                      h.set (r := "v41") (by decide +kernel) v
                    obtain ⟨b, hbv⟩ := icmp_val x y .eq
                    simp only [Interp.bind_ok, execOps_nil, termExit, Regs.set_same, hbv]
                    by_cases hb1 : b = 1
                    · simp only [hb1, if_true, Interp.bind_ok]
                      exact ih f (Nat.lt_succ_self f) "clo" (by decide +kernel) [] (by simp) _ _ m (h' _)
                    · simp only [hb1, if_false, Interp.bind_ok]
                      refine jmp_big hb (fun g hg => ih g (by omega)) (h' _) m (x := x) ?_
                      rw [← hx, ← e14]
                      exact Regs.int_ag (Regs.set_other _ _ (by decide)) 64
      · exact jmp_ren hc (ih f (Nat.lt_succ_self f)) hbl hb' hg ht as ha h m

/-- **`decFnNLit` refines `decFnLit`**, on every memory, when `pg_free_big` fails. -/
theorem decFnNLit_ref {c' c : CallOracle} (hc : ORef c' c) (hb : BigFail c') (fuel : Nat)
    (args : Array RuntimeValue) (m : MemoryState) :
    RefR Eq (runFuncCFG T c' fuel decFnNLit args m) (runFuncCFG T c fuel decFnLit args m) := by
  cases fuel with
  | zero =>
    unfold runFuncCFG
    split
    · split <;> exact trivial
    · exact trivial
  | succ f =>
    show RefR Eq (match bindArgs (renA rN [("x0", MTy.ptr)]) args.toList with
        | some regs => runFrom T c' decFnNLit.blocks (f + 1) ([].map (renOp rN))
            (renT rN (.br "top" [("x0", MTy.ptr)])) regs { m with depth := m.depth + 1 } >>=
              fun r => pure (r.2.popFrame m.depth, #[r.1])
        | none => .fail none)
      (match bindArgs [("x0", MTy.ptr)] args.toList with
        | some regs => runFrom T c decFnLit.blocks (f + 1) []
            (.br "top" [("x0", MTy.ptr)]) regs { m with depth := m.depth + 1 } >>=
              fun r => pure (r.2.popFrame m.depth, #[r.1])
        | none => .fail none)
    have hbi := RR.bindArgs (ρ := rN) (ρ' := rN') [("x0", MTy.ptr)] args.toList
      (by intro a ha; simp only [List.mem_singleton] at ha; subst ha; decide +kernel)
    revert hbi
    cases bindArgs (renA rN [("x0", MTy.ptr)]) args.toList with
    | none => intro _; exact trivial
    | some ri =>
      cases bindArgs [("x0", MTy.ptr)] args.toList with
      | none => intro hbi; exact hbi.elim
      | some ro =>
        intro hbi
        refine RefR.bind (runFrom_ren hc (jr_dec hc hb f) [] (.br "top" [("x0", MTy.ptr)]) rfl
          (by decide +kernel) (by decide +kernel) hbi _) fun a b hab => ?_
        subst hab; exact RefR.refl _

/-! ## The limit of a functional on oracles -/

/-- The iterates of `F` from the oracle that fails everywhere. -/
def chainF (F : CallOracle → CallOracle) : Nat → CallOracle
  | 0 => fun _ _ _ => .fail none
  | n + 1 => F (chainF F n)

open Classical in
/-- The limit of the iterates, as `rcLim`. -/
noncomputable def limF (F : CallOracle → CallOracle) : CallOracle := fun s a m =>
  if h : ∃ n, chainF F n s a m ≠ .fail none then chainF F (Classical.choose h) s a m else .fail none

section
variable {F : CallOracle → CallOracle}

theorem chainF_le (hm : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂)) (i : Nat) :
    ∀ k, OFLe (chainF F i) (chainF F (i + k))
  | 0 => fun _ _ _ => .inr rfl
  | k + 1 => by
    have step : ∀ n, OFLe (chainF F n) (chainF F (n + 1)) := by
      intro n
      induction n with
      | zero => exact fun _ _ _ => .inl rfl
      | succ n ih => exact hm ih
    exact (chainF_le hm i k).trans (step (i + k))

theorem limF_eq (hm : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂)) {n : Nat} {s : ByteArray}
    {a : Array RuntimeValue} {m : MemoryState} (hn : chainF F n s a m ≠ .fail none) :
    limF F s a m = chainF F n s a m := by
  have h : ∃ n, chainF F n s a m ≠ .fail none := ⟨n, hn⟩
  unfold limF
  rw [dif_pos h]
  have hk := Classical.choose_spec h
  generalize Classical.choose h = k at hk ⊢
  rcases Nat.le_total k n with hkn | hkn
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact (chainF_le hm k j s a m).resolve_left hk
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hkn
    exact ((chainF_le hm n j s a m).resolve_left hn).symm

/-- **The limit is a fixed point** of a monotone and continuous functional. -/
theorem limF_fix (hm : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂))
    (hc : ∀ {c : Nat → CallOracle} {L}, Stable c L → ∀ s a m, F L s a m ≠ .fail none →
      ∃ N, ∀ n, N ≤ n → F (c n) s a m = F L s a m) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : F (limF F) s a m = limF F s a m := by
  have hle : ∀ n, OFLe (chainF F n) (limF F) := fun n s a m => by
    by_cases hn : chainF F n s a m = .fail none
    · exact .inl hn
    · exact .inr (limF_eq hm hn).symm
  have hex : ∀ {s a m}, limF F s a m ≠ .fail none → ∃ n, chainF F n s a m ≠ .fail none :=
    fun {s a m} hne => Classical.byContradiction fun h => hne (by unfold limF; rw [dif_neg h])
  have hst : Stable (chainF F) (limF F) := by
    intro s a m hne
    obtain ⟨k, hk⟩ := hex hne
    refine ⟨k, fun n hn => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [limF_eq hm hk]
    exact ((chainF_le hm k j s a m).resolve_left hk).symm
  by_cases hd : limF F s a m = .fail none
  · rw [hd]
    refine Classical.byContradiction fun hne => ?_
    obtain ⟨N, hN⟩ := hc hst s a m hne
    have h1 : chainF F (N + 1) s a m = F (limF F) s a m := hN N (Nat.le_refl _)
    have h2 : chainF F (N + 1) s a m ≠ .fail none := by rw [h1]; exact hne
    exact h2 (by rw [← limF_eq hm h2]; exact hd)
  · obtain ⟨k, hk⟩ := hex hd
    cases k with
    | zero => exact absurd rfl hk
    | succ k =>
      rw [limF_eq hm hk]
      exact ((hm (hle k) s a m).resolve_left hk).symm
end

/-! ## The knot -/

/-- `rcF` with the emitter's `pg_dec`. -/
noncomputable def rcFN (T : MTy → TypeAttr) (fi : Nat) (E : CallOracle) (c : CallOracle) :
    CallOracle := fun s a m =>
  if s = sym "pg_dec" then runFuncCFG T c (fi + 6) decFnNLit a m else rcF T fi [] E c s a m

theorem rcFN_mono {fi : Nat} {E c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) :
    OFLe (rcFN T fi E c₁) (rcFN T fi E c₂) := by
  intro s a m
  unfold rcFN
  split
  · exact runFuncCFG_fle h _ _ _ _
  · exact rcF_mono h s a m

theorem rcFN_cont {fi : Nat} {E : CallOracle} {c : Nat → CallOracle} {L : CallOracle}
    (hst : Stable c L) (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState)
    (hne : rcFN T fi E L s a m ≠ .fail none) :
    ∃ N, ∀ n, N ≤ n → rcFN T fi E (c n) s a m = rcFN T fi E L s a m := by
  unfold rcFN at hne ⊢
  split at hne
  · rename_i h; simp only [if_pos h]; exact runFuncCFG_cont hst _ _ _ _ hne
  · rename_i h; simp only [if_neg h]; exact rcF_cont hst s a m hne

/-- The levels of the knot over the functions `fns`, with the emitter's `pg_dec`; as `knotRC`. -/
noncomputable def knotRCN [OvfRt] (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    Nat → CallOracle
  | 0 => limF (rcFN T fi fun _ _ _ => .fail none)
  | n + 1 => limF (rcFN T fi fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotRCN T fi fns n) q.2.1 q.2.2 a m
      | none => if s = sym "lean_nat_overflow_mul" then ovfRt a m else .fail none)

/-- In `knotRCN`, `pg_dec` runs the emitter's function with the same level. -/
theorem knotRCN_dec [OvfRt] (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat)
    (a : Array RuntimeValue) (m : MemoryState) : knotRCN T fi fns n (sym "pg_dec") a m =
      runFuncCFG T (knotRCN T fi fns n) (fi + 6) decFnNLit a m := by
  cases n with
  | zero =>
    refine (limF_fix rcFN_mono rcFN_cont _ a m).symm.trans ?_
    unfold rcFN; rw [if_pos rfl]; rfl
  | succ n =>
    refine (limF_fix rcFN_mono rcFN_cont _ a m).symm.trans ?_
    unfold rcFN; rw [if_pos rfl]; rfl

theorem rcFN_big {fi : Nat} {E : CallOracle} (hE : BigFail E) (c : CallOracle) :
    BigFail (rcFN T fi E c) := by
  intro a m
  have h1 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
  simp only [rcFN, rcF, if_neg h1, if_neg h2, if_neg h3, if_neg h4, List.find?_nil]
  exact hE a m

theorem chain_ref {fi : Nat} {E' E : CallOracle} (hE : ORef E' E) (hb : BigFail E') :
    ∀ k, ORef (chainF (rcFN T fi E') k) (rcChain T fi [] E k) ∧ BigFail (chainF (rcFN T fi E') k)
  | 0 => ⟨fun _ _ _ => trivial, fun _ _ => ⟨none, rfl⟩⟩
  | k + 1 => by
    obtain ⟨ih, ihb⟩ := chain_ref hE hb k
    refine ⟨fun s a m => ?_, rcFN_big hb _⟩
    show RefR Eq (rcFN T fi E' (chainF (rcFN T fi E') k) s a m)
      (rcF T fi [] E (rcChain T fi [] E k) s a m)
    have hdi : sym "pg_dec" ≠ sym "pg_inc" := sym_ne (by decide)
    by_cases hd : s = sym "pg_dec"
    · subst hd
      simp only [rcFN, rcF, if_pos rfl, if_neg hdi]
      exact decFnNLit_ref ih ihb _ a m
    · simp only [rcFN, rcF, if_neg hd]
      split
      · exact runFuncCFG_oref ih _ _ a m
      · split
        · exact RefR.refl _
        · split
          · exact RefR.refl _
          · exact hE s a m

theorem lim_ref {fi : Nat} {E' E : CallOracle} (hE : ORef E' E) (hb : BigFail E') :
    ORef (limF (rcFN T fi E')) (rcLim T fi [] E) := by
  intro s a m
  by_cases hex : ∃ n, chainF (rcFN T fi E') n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [limF_eq rcFN_mono hn]
    have h := (chain_ref (T := T) (fi := fi) hE hb n).1 s a m
    by_cases hr : rcChain T fi [] E n s a m = .fail none
    · rw [hr] at h
      cases hx : chainF (rcFN T fi E') n s a m with
      | fail e => exact trivial
      | ok r => rw [hx] at h; exact h.elim
      | ub e => rw [hx] at h; exact h.elim
    · rw [rcLim_eq hr]; exact h
  · unfold limF; rw [dif_neg hex]; exact trivial

/-- No function of the table has the symbol `pg_free_big`. -/
def NoBig (fns : List (ByteArray × Nat × MFunc)) : Prop := ∀ q ∈ fns, q.1 ≠ sym "pg_free_big"

/-- **The knot with the emitter's `pg_dec` refines the knot `knotRC`**, at every level and on every
    memory, when no function of the table has the symbol `pg_free_big`. -/
theorem knotRCN_ref [OvfRt] (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (hno : NoBig fns) :
    ∀ n, ORef (knotRCN T fi fns n) (knotRC T fi fns n)
  | 0 => lim_ref (fun _ _ _ => trivial) fun _ _ => ⟨none, rfl⟩
  | n + 1 => by
    refine lim_ref (fun s a m => ?_) fun a m => ?_
    · cases fns.find? (fun q => q.1 == s) with
      | none => exact RefR.refl _
      | some q => exact runFuncCFG_oref (knotRCN_ref fi fns hno n) _ _ a m
    · have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
        rw [List.find?_eq_none]
        intro q hq; simpa using hno q hq
      simp only [h]
      rw [ite_eq_right (sym_ne (by decide))]
      exact ⟨none, rfl⟩

/-- **Every `OkOrFail` specification of `knotRC` holds of `knotRCN`.** -/
theorem knotRCN_okOrFail [OvfRt] {fi : Nat} {fns : List (ByteArray × Nat × MFunc)} (hno : NoBig fns) {n : Nat}
    {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (knotRC T fi fns n s a m) Q) :
    OkOrFail (knotRCN T fi fns n s a m) Q :=
  (knotRCN_ref fi fns hno n s a m).okOrFail h

end PureVeir.Proof.Ren
