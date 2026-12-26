module

public import PureVeir.Proof.RcLink.MainLink
public import PureVeir.Proof.RcBorrow.DecN
import all Veir.Interpreter.Memory

/-!
# The knot with the emitter's `pg_dec` is below VeIR's interpreter

`knotRC_below` (the counting-link development) holds for every table, but `knotRCN` is not an instance of it: its `pg_dec`
is `decFnNLit`, not the `decFnLit` that `knotRC` runs for every table, and it calls the external
`pg_free_big`. That function has no signature in `sgRt`, so `decFnNLit` does not pass the typing check
that `decFnLit` passes (`decN_not_typed`). The rule for it:
`pg_free_big` fails in the model (`BigFail`), so on a returning run it can have any signature
(`sgBig`, `Below.maskBig`).

**The inlined block needs no rule**: it is ordinary code of the functions of the table, which the
typing check and the shapes cover.

* `RcShapedN`: the shapes of the parsed functions, with `decFnNLit` at `pg_dec`.
* `knotRCN_below`, `knotRCN_le_interp`: the statements of `knotRC_below`, `knotRC_le_interp` for
  `knotRCN`, for every table without the symbol `pg_free_big`.
-/

@[expose] public section

namespace PureVeir.Proof.RcBlink

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren

/-- The signatures of the runtime functions and of `pg_free_big`. -/
def sgBig (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_free_big" then some ([.ptr], .ptr) else sgRt s

/-- The emitter's `pg_dec` is typed when `pg_free_big` has its signature. -/
theorem decN_typed (b : Nat → Bool) : fnTyB ⟨sgBig, true, b⟩ decFnNLit = true := by
  have h : fnTyB ⟨sgBig, true, fun _ => false⟩ decFnNLit = true := by decide +kernel
  exact h

/-- Without that signature it is not: the check that `dec_typed` states for `decFnLit` (the signatures
    `sgRt`, for every table) rejects `decFnNLit`. -/
theorem decN_not_typed (b : Nat → Bool) : fnTyB ⟨sgRt, true, b⟩ decFnNLit = false := by
  have h : fnTyB ⟨sgRt, true, fun _ => false⟩ decFnNLit = false := by decide +kernel
  exact h

/-- The shapes of the parsed module: `pg_inc`, the emitter's `pg_dec` and the functions of the table. -/
def RcShapedN {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr)
    (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  FuncShapedC M T (tyFor fns incFnLit) incFnLit ∧ FuncShapedC M T (tyFor fns decFnNLit) decFnNLit ∧
    ∀ q ∈ fns, FuncShapedC M T (tyFor fns q.2.2) q.2.2

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)}

theorem sgRt_big : sgRt (sym "pg_free_big") = none := by
  have h1 : sym "pg_free_big" ≠ sym "pg_dec" := sym_ne (by decide)
  have h2 : sym "pg_free_big" ≠ sym "pg_inc" := sym_ne (by decide)
  have h3 : sym "pg_free_big" ≠ sym "pg_free" := sym_ne (by decide)
  have h4 : sym "pg_free_big" ≠ sym "pg_alloc" := sym_ne (by decide)
  simp [sgRt, h1, h2, h3, h4]

/-- `Below.maskA` with a failing `pg_free_big`. -/
theorem maskBig {c : CallOracle} (h : Below M T fns c) (hb : BigFail c) :
    TyLe T ⟨sgBig, true, ptrN fns⟩ c (maskOracle M T tyPtrAll) := by
  refine ⟨fun s ps rt a m r hs ha hr => ?_, fun hci s v m r hv hr => h.maskA.ind hci s v m r hv hr, h.maskA.ind3⟩
  have hs' : sgBig s = some (ps, rt) := hs
  unfold sgBig at hs'
  split at hs'
  · rename_i he; subst he
    obtain ⟨op, hf⟩ := hb a m
    rw [hf] at hr; cases hr
  · exact h.maskA.dir s ps rt a m r hs' ha hr

/-- The emitter's `pg_dec`: a returning run is the interpreter's run. -/
theorem decN_below (hT : TOK T) {c : CallOracle} (hc : Below M T fns c) (hb : BigFail c)
    (hsh : FuncShapedC M T (tyFor fns decFnNLit) decFnNLit) {fuel : Nat} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (ha : ConfL T [.ptr] a.toList)
    (h : runFuncCFG T c fuel decFnNLit a m = .ok r) :
    interpretSym M (sym "pg_dec") a m = .ok r ∧ RsConform T .ptr r.2 := by
  have hl := funcLinkMask_of_shaped hsh
  unfold tyFor at hl
  rw [ite_eq_left (by decide)] at hl
  have ha' : ConfL T decFnNLit.params a.toList := ha
  obtain ⟨h1, h2⟩ := runFuncCFG_typed hT (maskBig hc hb) (decN_typed _) ha' h
  exact ⟨hl a m fuel r ha'.fit h1, h2⟩

theorem rcFN_below (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnNLit) decFnNLit) {fi : Nat} {E c : CallOracle}
    (hE : BelowE M T fns E) (hc : Below M T fns c) (hb : BigFail c) :
    Below M T fns (rcFN T fi E c) := by
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a →
      rcFN T fi E c s a m = .ok r → interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha h
    unfold sgRt at hs
    simp only [rcFN, rcF] at h
    split at hs
    · rename_i h1; cases hs
      have h2 : s ≠ sym "pg_dec" := by rw [h1]; exact sym_ne (by decide)
      rw [ite_eq_right h2, ite_eq_left h1] at h; rw [h1]
      exact run_below hT hc (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h)) h
    · rename_i h1
      split at hs
      · rename_i h2; cases hs
        rw [ite_eq_left h2] at h; rw [h2]
        exact decN_below hT hc hb hdec (ha.one (runFuncCFG_size (decN_typed fun _ => false) h)) h
      · rename_i h2
        rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right h2] at h
        split at hs
        · rename_i h3; cases hs
          rw [ite_eq_left h3] at h; rw [h3, hM.free]
          exact ⟨h, pgFree_conf hT h⟩
        · rename_i h3
          rw [ite_eq_right h3] at h
          split at hs
          · rename_i h4; cases hs
            rw [ite_eq_left h4] at h; rw [h4, hM.alloc]
            obtain ⟨pa, hpa⟩ := hT.ptr
            exact ⟨h, pgAlloc_conforms hpa h⟩
          · cases hs
  have other : ∀ s a m, sgRt s = none → rcFN T fi E c s a m = E s a m := by
    intro s a m hs
    obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcFN, rcF, h1, h2, h3, h4]
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩
  · cases hrt : sgRt s with
    | some x =>
      have hs' : sgRC fns s = some (ps, rt) := hs
      rw [sgRC_of_rt hrt] at hs'
      cases hs'
      have := key s _ a m r hrt (.inl ha) h
      rwa [sgRt_ret hrt]
    | none => rw [other s a m hrt] at h; exact hE.dir s ps rt a m r hrt hs ha h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inl ⟨v, hv, rfl⟩)) h
    | none => rw [other s _ m hrt] at h; exact hE.ind s v m r hrt hv h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inr (ptrN_three h3))) h
    | none => rw [other s _ m hrt] at h; exact hE.ind3 s a m r hrt h3 ha h

/-- A result of the limit is a result of an iterate. -/
theorem limF_ok {F : CallOracle → CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : limF F s a m = .ok r) : ∃ n, chainF F n s a m = .ok r := by
  unfold limF at h
  split at h
  · exact ⟨_, h⟩
  · cases h

theorem limF_below (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns decFnNLit) decFnNLit) {fi : Nat} {E : CallOracle}
    (hE : BelowE M T fns E) (hb : BigFail E) : Below M T fns (limF (rcFN T fi E)) := by
  have hch : ∀ n, Below M T fns (chainF (rcFN T fi E) n) ∧ BigFail (chainF (rcFN T fi E) n) := by
    intro n
    induction n with
    | zero => exact ⟨⟨fun _ _ _ _ _ _ _ _ h => by simp [chainF] at h,
        fun _ _ _ _ _ _ h => by simp [chainF] at h, fun _ _ _ _ _ _ _ h => by simp [chainF] at h⟩,
        fun _ _ => ⟨none, rfl⟩⟩
    | succ n ih => exact ⟨rcFN_below hT hM hinc hdec hE ih.1 ih.2, rcFN_big hb _⟩
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩
  · obtain ⟨n, hn⟩ := limF_ok h; exact (hch n).1.dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := limF_ok h; exact (hch n).1.ind hci s v m r hv hn
  · obtain ⟨n, hk⟩ := limF_ok h; exact (hch n).1.ind3 hci s a m r h3 ha hk

/-- **The knot with the emitter's `pg_dec` is below VeIR's interpreter**, at every level, for every
    typed table without the symbol `pg_free_big`. -/
theorem knotRCN_below (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (hno : NoBig fns) (fi : Nat) :
    ∀ n, Below M T fns (@knotRCN (ovfOf M) T fi fns n) := by
  letI : OvfRt := ovfOf M
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact limF_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩ fun _ _ => ⟨none, rfl⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotRCN T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine limF_below hT hM hinc hdec
      ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
        fun s a m r hrt h3 ha h => ?_⟩ fun a m => ?_
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        split at h
        · rename_i hm
          subst hm
          exact ovfRt_below hT hrt hq hs h
        · cases h
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
        have hsz : 1 = q.2.2.params.length := by simpa using runFuncCFG_size h1.1.1 h
        rcases h1.2 with h2 | ⟨h2, h3⟩
        · exact absurd hsz.symm h2
        · rw [← hk, ← h3]
          exact step q hmem _ m r (by rw [h2]; exact ⟨hv, trivial⟩) h
      · split at h
        · have h2 := (ovfRt_ok h).1
          simp at h2
        · cases h
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · split at h
        · have h2 := (ovfRt_ok h).1
          have := ptrN_three h3
          omega
        · cases h
    · have h : fns.find? (fun q => q.1 == sym "pg_free_big") = none := by
        rw [List.find?_eq_none]
        intro q hq; simpa using hno q hq
      simp only [h]
      rw [ite_eq_right (sym_ne (by decide))]
      exact ⟨none, rfl⟩

/-- **The link**: a returning run of the knot with the emitter's `pg_dec`, on arguments of the
    callee's types, is the run of VeIR's interpreter on the parsed module. -/
theorem knotRCN_le_interp (hT : TOK T) (hM : RcHandlers M) (hty : typedRC fns = true)
    (hsh : RcShapedN M T fns) (hno : NoBig fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : @knotRCN (ovfOf M) T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  (knotRCN_below hT hM hty hsh hno fi n).dir s ps rt a m r hs ha h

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
