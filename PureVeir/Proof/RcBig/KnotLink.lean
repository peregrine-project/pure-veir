module

public import PureVeir.Proof.RcLink.KnotLink
public import PureVeir.Proof.RcBig.Mode
public import PureVeir.Proof.RcBig.RCKnot
import all Veir.Interpreter.Memory

/-!
# The counted knot is below VeIR's interpreter

* `RcHandlers M`: the two hypotheses on the runtime handlers of the parsed counted module `M`:
  `pg_alloc` is `pgAlloc`, `pg_free` is `pgFreeModel`. `rcHandlers_of_externals`: they hold when
  `M` has no body for the two symbols and binds them to these models.
* `sgRC fns`: the signatures of the module; `typedRC fns`: every function of the knot's table is
  typed (`fnTyB`), has its key as symbol, and returns a pointer if it has one parameter.
* `RcShaped M T fns`: the shapes of the parsed functions, for `pg_inc`, `pg_dec` and the table.
* `knotRC_le_interp`: **a run of the counted knot that returns, on arguments of the callee's
  types, is VeIR's `interpretSym M`**, at every level and fuel.

`pg_inc` and `pg_dec` are the limit of their iterates in the model; a result of the limit is a
result of an iterate (`rcLim_ok`), so the proof is by induction on the iterate, inside the
induction on the level.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable [NumMode]

/-! ## The handlers -/

/-! ## Signatures -/

/-! ## The two literals -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)}

/-! ## One function -/

/-! ## The externals -/

/-! ## The iterates and the limit -/

/-! ## The levels -/

/-- **The hypothesis on the runtime of the knot**: at the entry points (the symbols outside the table)
    its results are results of the module, of the declared types. -/
structure RtBelow (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) :
    Prop where
  le : OracleLe NumMode.rt (interpretSym M)
  ty : ∀ s ps rt a m r, sgRt s = none → fns.find? (fun q => q.1 == s) = none →
    sgRC fns s = some (ps, rt) → NumMode.rt s a m = .ok r → RsConform T rt r.2
  /-- Through a pointer the runtime answers a pointer. -/
  ind : ∀ s v m r, fns.find? (fun q => q.1 == s) = none → v.Conforms (T .ptr) →
    NumMode.rt s #[v] m = .ok r → RsConform T .ptr r.2
  /-- The same for three pointers or more. No entry point has three parameters, so that
      `rtBelow_bin` gives it without a further premise. -/
  ind3 : ∀ s (a : Array RuntimeValue) m r, fns.find? (fun q => q.1 == s) = none →
    ptrN fns a.size = true → ConfL T (List.replicate a.size .ptr) a.toList → NumMode.rt s a m = .ok r → RsConform T .ptr r.2

/-- **The counted knot is below VeIR's interpreter**, at every level. -/
theorem knotRC_below (hT : TOK T) (hM : RcHandlers M) (hrtb : RtBelow M T fns) (hty : typedRC fns = true)
    (hsh : RcShaped M T fns) (fi : Nat) : ∀ n, Below M T fns (knotRC T fi fns n) := by
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact rcLim_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotRC T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine rcLim_below hT hM hinc hdec ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
      fun s a m r hrt h3 ha h => ?_⟩
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        exact ⟨hrtb.le _ _ _ _ h, hrtb.ty s ps rt a m r hrt hq hs h⟩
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
      · rename_i hq
        exact ⟨hrtb.le _ _ _ _ h, hrtb.ind s v m r hq hv h⟩
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · rename_i hq
        exact ⟨hrtb.le _ _ _ _ h, hrtb.ind3 s a m r hq h3 ha h⟩

/-- **The link**: a run of the counted knot from a function of the table, on arguments of its
    parameter types, that returns, is the run of VeIR's interpreter on the parsed module. -/
theorem knotRC_le_interp (hT : TOK T) (hM : RcHandlers M) (hrt : RtBelow M T fns) (hty : typedRC fns = true)
    (hsh : RcShaped M T fns) (fi n : Nat) {s : ByteArray} {ps : List MTy} {rt : MTy}
    (hs : sgRC fns s = some (ps, rt)) {a : Array RuntimeValue} (ha : ConfL T ps a.toList)
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : knotRC T fi fns n s a m = .ok r) :
    interpretSym M s a m = .ok r ∧ RsConform T rt r.2 :=
  (knotRC_below hT hM hrt hty hsh fi n).dir s ps rt a m r hs ha h

end PureVeir.Proof.RcBig.RcLink
