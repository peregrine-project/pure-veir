module

public import PureVeir.Proof.RcLink.MainLink
public import PureVeir.Proof.RcBorrow.DecN
public import PureVeir.Proof.RcBlink.DecLink
import all Veir.Interpreter.Memory

/-!
# The knot with the emitter's `pg_dec` is below VeIR's interpreter

`knotRC_below` (the counting-link development) holds for every table, but `knotRCN` is not an instance of it: its `pg_dec`
is `decFnNLit`, not the `decFnLit` that `knotRC` runs for every table, and it calls the external
`pg_free_big`. That function has no signature in `sgRt`, so `decFnNLit` does not pass the typing check
that `decFnLit` passes (`decN_not_typed`). In addition the `pg_dec` of the module is `decFnI`: `decFnNLit` with the inline
path at its calls of itself. `DecLink.lean` has the rule for both.

**The inlined block in the functions of the table needs no rule**: it is ordinary code, which the
typing check and the shapes cover.

* `RcShapedN` (`DecLink.lean`): the shapes of the parsed functions, with `decFnI` at `pg_dec`.
* `knotRCN_below`, `knotRCN_le_interp`: the statements of `knotRC_below`, `knotRC_le_interp` for
  `knotRCN`, on the memories without live stack objects (`NLA`). The start memory of every program theorem is one.
-/

@[expose] public section

namespace PureVeir.Proof.RcBlink

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren

/-- The emitter's `pg_dec` is not typed without a signature of `pg_free_big`: the check that `dec_typed` states for
    `decFnLit` (the signatures `sgRt`, for every table) rejects `decFnNLit`. -/
theorem decN_not_typed (b : Nat → Bool) : fnTyB ⟨sgRt, true, b⟩ decFnNLit = false := by
  have h : fnTyB ⟨sgRt, true, fun _ => false⟩ decFnNLit = false := by decide +kernel
  exact h

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)}

theorem sgRt_big : sgRt (sym "pg_free_big") = none := by
  have h1 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
  simp [sgRt, h1, h2, h3, h4]

/-- The runtime part of `knotRCN` runs what `DecStep` asks. -/
theorem rcFN_step (hT : TOK T) (hM : RcHandlers M) (fi : Nat) (E : CallOracle) : DecStep M T E (rcFN T fi E) fi := by
  have h1 : sym "pg_inc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free" ≠ sym "pg_dec" := sym_ne (by decide)
  have h3 : sym "pg_free" ≠ sym "pg_inc" := sym_ne (by decide)
  have h4 : sym "pg_alloc" ≠ sym "pg_dec" := sym_ne (by decide)
  have h5 : sym "pg_alloc" ≠ sym "pg_inc" := sym_ne (by decide)
  have h6 : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  refine ⟨rcFN_mono, fun c a m => ?_, fun c a m => ?_, fun c a m r h => ?_, fun c a m r h => ?_, fun c s a m hs => ?_⟩
  · simp only [rcFN, ite_true]; rfl
  · simp only [rcFN, rcF, h1, ite_true, ite_false]
  · simp only [rcFN, rcF, h2, h3, ite_true, ite_false] at h
    exact ⟨⟨by rw [hM.free]; exact h, pgFree_conf hT h⟩, pgFreeModel_nla h⟩
  · simp only [rcFN, rcF, h4, h5, h6, ite_true, ite_false] at h
    obtain ⟨pa, hpa⟩ := hT.ptr
    exact ⟨⟨by rw [hM.alloc]; exact h, pgAlloc_conforms hpa h⟩, pgAlloc_nla h⟩
  · obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcFN, rcF, h1, h2, h3, h4]

/-- **The knot with the emitter's `pg_dec` is below VeIR's interpreter**, at every level, for every
    typed table, on the memories with `NLA`, and it keeps `NLA`. -/
theorem knotRCN_below (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (fi : Nat) :
    ∀ n, Below M T fns (nlaO (@knotRCN (ovfOf M) T fi fns n)) ∧ OracleNLA (@knotRCN (ovfOf M) T fi fns n) := by
  letI : OvfRt := ovfOf M
  exact knot_belowN (rcFN_step hT hM fi) hT (rt := mulRt ovfRt)
    (mulRt_below hT fun a m r h => ⟨ovfRt_le h, ovfRt_ok h⟩)
    (mulRt_nla fun a m r h hm => ⟨(ovfRt_iff.mp h).2.nla hm, (ovfRt_iff.mp h).2.depth⟩) hty hsh rfl
    fun n => ⟨_, rfl, fun s a m => rfl⟩

/-- **The link**: a returning run of the knot with the emitter's `pg_dec`, on arguments of the
    callee's types and from a memory with `NLA`, is the run of VeIR's interpreter on the parsed module. -/
theorem knotRCN_le_interp (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} (hm : NLA m) {r : MemoryState × Array RuntimeValue}
    (h : @knotRCN (ovfOf M) T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  nlaO_interp (knotRCN_below hT hM hty hsh fi n).1 hs ha hm h

theorem limF_other {fi : Nat} {E : CallOracle} {s : ByteArray} (h1 : s ≠ sym "pg_inc")
    (h2 : s ≠ sym "pg_dec") (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc")
    (a : Array RuntimeValue) (m : MemoryState) : limF (rcFN T fi E) s a m = E s a m := by
  refine (limF_fix rcFN_mono rcFN_cont s a m).symm.trans ?_
  simp [rcFN, rcF, h1, h2, h3, h4]

/-- A symbol of the table at which the knot returns without arguments has no parameters. -/
theorem knotRCN_nullary [OvfRt] (hty : typedRC fns = true) {fi n : Nat} {s : ByteArray} (hs : sgRt s = none)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : knotRCN T fi fns n s #[] m = .ok r) :
    ∃ rt, sgRC fns s = some ([], rt) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  cases n with
  | zero => unfold knotRCN at h; rw [limF_other h1 h2 h3 h4] at h; cases h
  | succ n =>
    unfold knotRCN at h
    rw [limF_other h1 h2 h3 h4] at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · split at h
      · have h2 := (ovfRt_ok h).1
        simp at h2
      · cases h

end PureVeir.Proof.RcBlink
