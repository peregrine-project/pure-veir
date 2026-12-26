module

public import PureVeir.Proof.CTreeLink.FunTree
import all Init.Internal.Order.Basic
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls

/-!
# The choice tree of a VeIR module with calls

VeIR's oracle of a module, `interpretSym M` (`Veir/Interpreter/Calls.lean`), is the least fixpoint
of the call knot: a call of `s` runs the body of the function `s` of the module with its calls
resolved by `interpretSym M` itself, or the external `s` (a runtime entry point), and an unknown
symbol is `ub none`. The tree `symTree M s args mem` is Vellvm's construction of the same
semantics: the bodies are the trees `funT` with call events (`FunTree.lean`), `CTree.mrec` ties
the calls, and an external's outcome is the lifted outcome of the oracle `M.externals s` (an
event answered by the runtime's oracle, inlined by `mrec`).

**Adequacy** (`toOut_interpretSym`): `(interpretSym M s args mem).toOut = obs (symTree M s args mem)`.
Read through the predicates of `Pred.lean`:

* `interpretSym_eq_ok_iff`: the run returns `r` iff the tree returns `r`;
* `interpretSym_eq_fail_iff`: the run fails iff the tree reaches the error event;
* `interpretSym_eq_ub_some_iff`: the run is UB at some operation iff the tree reaches the UB event;
* `interpretSym_eq_ub_none_iff`: the run is VeIR's least element `ub none` iff the tree diverges.

The Kleene iterates of the knot in VeIR's monad, `symIter M n` (`n` nested calls at most), are
the iterates of the tree's knot (`toOut_symIter`), so every outcome of the tree is reached at some
iterate and the tree diverges iff every iterate is the least element
(`returns_symTree_iff_iterate`, `diverges_symTree_iff_iterate`).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

variable {ctx : WfIRContext OpCode}

/-- The body of a call event of the module `M`: the tree of the function's body, the lifted outcome
of an external, or the spin for an unknown symbol (VeIR's `ub none`). -/
def symBody (M : ModuleEnv ctx) (a : CallIn) : FTree (CallA a) :=
  match M.functions[a.1]?, M.externals a.1 with
  | some f, _ => funT (ModuleEnv.funcOp f) a.2.1 a.2.2 f.2.1
  | none, some e => liftI (e a.2.1 a.2.2)
  | none, none => liftI (.ub none)

/-- **The choice tree of the call of `s` in the module `M`.** -/
def symTree (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue) (mem : MemoryState) :
    BTree (MemoryState × Array RuntimeValue) :=
  CTree.mrec (symBody M) (s, args, mem)

/-- One unfolding of the knot of `interpretSym M` against the oracle `g`. -/
def symStepI (M : ModuleEnv ctx) (g : CallOracle) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match M.functions[s]?, M.externals s with
  | some f, _ => interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g)
  | none, some e => e a m
  | none, none => .ub none

/-- The Kleene iterates of VeIR's call knot: at most `n` nested calls. -/
def symIter (M : ModuleEnv ctx) : Nat → CallOracle
  | 0 => fun _ _ _ => .ub none
  | n + 1 => symStepI M (symIter M n)

/-- **Adequacy of one unfolding**: against any oracle, an unfolding of VeIR's knot is the run of the
body of the call event. -/
theorem toOut_symStepI (M : ModuleEnv ctx) (g : CallOracle) (a : CallIn) :
    (symStepI M g a.1 a.2.1 a.2.2).toOut = runH (H g) noCh (symBody M a) := by
  unfold symStepI symBody
  split
  · exact toOut_interpretFunction g _ _ _ _
  · exact (runH_liftI _ _).symm
  · exact (runH_liftI _ _).symm

theorem interpretSym_eq_symStepI (M : ModuleEnv ctx) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : interpretSym M s a m = symStepI M (interpretSym M) s a m := by
  rw [interpretSym.eq_1]; rfl

/-- VeIR's knot read in `Out` is the knot of the runs of the bodies. -/
theorem toOut_interpretSym_eq_knotO (M : ModuleEnv ctx) (a : CallIn) :
    (interpretSym M a.1 a.2.1 a.2.2).toOut = knotO (symBody M) h₀ noCh a := by
  apply Out.le_antisymm
  · have key : ∀ s args mem, (interpretSym M s args mem).toOut ⊑
        knotO (symBody M) h₀ noCh (s, args, mem) := by
      refine interpretSym.fixpoint_induct M
        (fun F => ∀ s args mem, (F s args mem).toOut ⊑ knotO (symBody M) h₀ noCh (s, args, mem))
        ?_ ?_
      · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun s fs => ∀ args mem, (fs args mem).toOut ⊑ knotO (symBody M) h₀ noCh (s, args, mem))
          fun s => ?_
        refine admissible_pi_apply (β := fun _ => MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun args fa => ∀ mem, (fa mem).toOut ⊑ knotO (symBody M) h₀ noCh (s, args, mem))
          fun args => ?_
        refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
          (fun mem fm => fm.toOut ⊑ knotO (symBody M) h₀ noCh (s, args, mem)) fun mem => ?_
        exact Interp.admissible_of_ub _ (Out.div_le _)
      · intro F hF s args mem
        change (symStepI M F s args mem).toOut ⊑ _
        rw [toOut_symStepI M F (s, args, mem), knotO.eq_1]
        exact runH_handler_mono noCh (callH_mono (fun a : CallIn => hF a.1 a.2.1 a.2.2) h₀) _
    exact key a.1 a.2.1 a.2.2
  · refine knotO.fixpoint_induct (symBody M) h₀ noCh
      (fun G => ∀ a, G a ⊑ (interpretSym M a.1 a.2.1 a.2.2).toOut) (Out.admissible_le_pi _) ?_ a
    intro G hG a
    rw [interpretSym_eq_symStepI, toOut_symStepI]
    exact runH_handler_mono noCh (callH_mono hG h₀) _

/-- **Adequacy of the choice tree of a module**: VeIR's run of a call, read in `Out`, is the
outcome of the call's choice tree. -/
theorem toOut_interpretSym (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) : (interpretSym M s args mem).toOut = obs (symTree M s args mem) := by
  rw [symTree, obs_mrec]
  exact toOut_interpretSym_eq_knotO M (s, args, mem)

theorem interpretSym_eq_ok_iff (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} {r : MemoryState × Array RuntimeValue} :
    interpretSym M s args mem = .ok r ↔ Returns (symTree M s args mem) r := by
  rw [← obs_eq_ret_iff, ← toOut_interpretSym]
  rcases interpretSym M s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

theorem interpretSym_eq_fail_iff (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    (∃ o, interpretSym M s args mem = .fail o) ↔ Fails (symTree M s args mem) := by
  rw [← obs_eq_err_iff, ← toOut_interpretSym]
  rcases interpretSym M s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

theorem interpretSym_eq_ub_some_iff (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    (∃ op, interpretSym M s args mem = .ub (some op)) ↔ UB (symTree M s args mem) := by
  rw [← obs_eq_ub_iff, ← toOut_interpretSym]
  rcases interpretSym M s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

/-- VeIR's least element `ub none` is exactly the divergence of the tree. -/
theorem interpretSym_eq_ub_none_iff (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    interpretSym M s args mem = .ub none ↔ Diverges (symTree M s args mem) := by
  rw [← obs_eq_div_iff, ← toOut_interpretSym, Interp.toOut_eq_div]

/-! ## The Kleene iterates -/

theorem toOut_symIter (M : ModuleEnv ctx) (n : Nat) (a : CallIn) :
    (symIter M n a.1 a.2.1 a.2.2).toOut = knotN (symBody M) h₀ noCh n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    show (symStepI M (symIter M n) a.1 a.2.1 a.2.2).toOut = _
    rw [toOut_symStepI]
    show runH (callH (gO (symIter M n)) h₀) noCh (symBody M a) =
      runH (callH (knotN (symBody M) h₀ noCh n) h₀) noCh (symBody M a)
    congr 2
    funext a'
    exact ih a'

/-- The tree returns `r` iff VeIR's knot returns `r` at some iterate (some number of nested calls). -/
theorem returns_symTree_iff_iterate (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} {r : MemoryState × Array RuntimeValue} :
    Returns (symTree M s args mem) r ↔ ∃ n, symIter M n s args mem = .ok r := by
  rw [symTree, returns_mrec_iff]
  refine exists_congr fun n => ?_
  rw [← toOut_symIter M n (s, args, mem)]
  rcases symIter M n s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

/-- The tree is UB iff VeIR's knot is UB (at some operation) at some iterate. -/
theorem ub_symTree_iff_iterate (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    UB (symTree M s args mem) ↔ ∃ n op, symIter M n s args mem = .ub (some op) := by
  rw [symTree, ub_mrec_iff]
  refine exists_congr fun n => ?_
  rw [← toOut_symIter M n (s, args, mem)]
  rcases symIter M n s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

/-- The tree fails iff VeIR's knot fails at some iterate. -/
theorem fails_symTree_iff_iterate (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    Fails (symTree M s args mem) ↔ ∃ n o, symIter M n s args mem = .fail o := by
  rw [symTree, fails_mrec_iff]
  refine exists_congr fun n => ?_
  rw [← toOut_symIter M n (s, args, mem)]
  rcases symIter M n s args mem with _ | (_ | _) | _ <;> simp [Interp.toOut]

/-- **Divergence**: the tree diverges iff every iterate of VeIR's knot is its least element. -/
theorem diverges_symTree_iff_iterate (M : ModuleEnv ctx) {s : ByteArray} {args : Array RuntimeValue}
    {mem : MemoryState} :
    Diverges (symTree M s args mem) ↔ ∀ n, symIter M n s args mem = .ub none := by
  rw [symTree, diverges_mrec_iff]
  refine forall_congr' fun n => ?_
  rw [← toOut_symIter M n (s, args, mem), Interp.toOut_eq_div]

end PureVeir.CTreeLink
