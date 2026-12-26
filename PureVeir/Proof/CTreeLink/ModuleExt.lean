module

public import PureVeir.Proof.CTreeLink.Module
public import PureVeir.Proof.CTreeLink.VeirTree
import all Init.Internal.Order.Basic
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls

/-!
# External calls as uninterpreted events

Vellvm's layering: the calls of the module's own functions are tied by `CTree.mrec`, and a call of
an external symbol (a runtime entry point) stays a visible event of the tree, `ExtA`, interpreted
afterwards by a handler. `symTreeX M s args mem` is that tree: its events are the external calls
and VeIR's base events. The handler `extO M` answers an external call by the outcome of the
runtime's oracle `M.externals s` (an unknown symbol, neither a function nor an external, is the
spin, VeIR's least element).

`toOut_interpretSym_ext`: VeIR's run of a call is the run of `symTreeX` under the handler of the
external calls. `obs_symTree_eq_ext`: interpreting the external events of `symTreeX` gives the
outcome of `symTree` (`Module.lean`), whose bodies run the externals in place.
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

variable {ctx : WfIRContext OpCode}

/-- The answer of an external call: the memory and the results after it. -/
abbrev ExtA : CallIn → Type := fun _ => MemoryState × Array RuntimeValue

/-- Trees with calls of the module's functions, external calls and base events. -/
abbrev XTree (X : Type) := CTree (CallA ⊕ₑ (ExtA ⊕ₑ (ErrorE ⊕ₑ UBE))) NoC X

/-- The handler of the external calls of the module `M`: the runtime's oracle. -/
def extO (M : ModuleEnv ctx) (a : CallIn) : Out (ExtA a) :=
  match M.externals a.1 with
  | some e => (e a.2.1 a.2.2).toOut
  | none => .div

/-- The handler of the trees after `mrec`: external calls by `extO M`, base events by `h₀`. -/
abbrev HX (M : ModuleEnv ctx) := callH (extO M) h₀

/-- Re-embedding of a tree with call events into one that also has external events. -/
def embedX {X : Type} (t : FTree X) : XTree X :=
  CTree.interp (fun i => match i with
    | .inl a => CTree.vis (.inl a) fun r => pure r
    | .inr j => CTree.vis (.inr (.inr j)) fun r => pure r) t

/-- The body of a call event: the tree of the function's body, or the external call event, or the
spin for an unknown symbol. -/
def symBodyX (M : ModuleEnv ctx) (a : CallIn) : XTree (CallA a) :=
  match M.functions[a.1]?, M.externals a.1 with
  | some f, _ => embedX (funT (ModuleEnv.funcOp f) a.2.1 a.2.2 f.2.1)
  | none, some _ => CTree.vis (.inr (.inl a)) fun r => pure r
  | none, none => CTree.spin

/-- **The tree of a call with the external calls as events.** -/
def symTreeX (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue) (mem : MemoryState) :
    CTree (ExtA ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (MemoryState × Array RuntimeValue) :=
  CTree.mrec (symBodyX M) (s, args, mem)

theorem runH_embedX (G : (a : CallIn) → Out (CallA a))
    (h : (i : CallIn ⊕ (ErrorEIn ⊕ UBEIn)) → Out ((ExtA ⊕ₑ (ErrorE ⊕ₑ UBE)) i))
    {X : Type} (t : FTree X) :
    runH (callH G h) noCh (embedX t) = runH (callH G (fun j => h (.inr j))) noCh t := by
  unfold embedX
  rw [runH_interp]
  apply runH_eq_of_handler
  intro i
  rcases i with a | j
  · simp only [runH_vis, runH_pure, callH_inl]; exact Out.bind_ret_right _
  · simp only [runH_vis, runH_pure, callH_inr]; exact Out.bind_ret_right _

/-- One unfolding of VeIR's knot against the run of the body with the external calls as events. -/
theorem toOut_symStepI_ext (M : ModuleEnv ctx) (g : CallOracle) (a : CallIn) :
    (symStepI M g a.1 a.2.1 a.2.2).toOut = runH (callH (gO g) (HX M)) noCh (symBodyX M a) := by
  unfold symStepI symBodyX
  rcases hf : M.functions[a.1]? with _ | f <;> rcases he : M.externals a.1 with _ | e <;>
    dsimp only
  · exact (runH_spin _).symm
  · simp only [runH_vis, runH_pure, callH_inr, callH_inl, extO, he]
    exact (Out.bind_ret_right _).symm
  · rw [runH_embedX]; exact toOut_interpretFunction g _ _ _ _
  · rw [runH_embedX]; exact toOut_interpretFunction g _ _ _ _

/-- VeIR's knot read in `Out` is the knot of the runs of the bodies with external events. -/
theorem toOut_interpretSym_eq_knotO_ext (M : ModuleEnv ctx) (a : CallIn) :
    (interpretSym M a.1 a.2.1 a.2.2).toOut = knotO (symBodyX M) (HX M) noCh a := by
  apply Out.le_antisymm
  · have key : ∀ s args mem, (interpretSym M s args mem).toOut ⊑
        knotO (symBodyX M) (HX M) noCh (s, args, mem) := by
      refine interpretSym.fixpoint_induct M
        (fun F => ∀ s args mem, (F s args mem).toOut ⊑ knotO (symBodyX M) (HX M) noCh (s, args, mem))
        ?_ ?_
      · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun s fs => ∀ args mem, (fs args mem).toOut ⊑
            knotO (symBodyX M) (HX M) noCh (s, args, mem)) fun s => ?_
        refine admissible_pi_apply (β := fun _ => MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun args fa => ∀ mem, (fa mem).toOut ⊑ knotO (symBodyX M) (HX M) noCh (s, args, mem))
          fun args => ?_
        refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
          (fun mem fm => fm.toOut ⊑ knotO (symBodyX M) (HX M) noCh (s, args, mem)) fun mem => ?_
        exact Interp.admissible_of_ub _ (Out.div_le _)
      · intro F hF s args mem
        change (symStepI M F s args mem).toOut ⊑ _
        rw [toOut_symStepI_ext M F (s, args, mem), knotO.eq_1]
        exact runH_handler_mono noCh
          (callH_mono (fun a : CallIn => hF a.1 a.2.1 a.2.2) (HX M)) _
    exact key a.1 a.2.1 a.2.2
  · refine knotO.fixpoint_induct (symBodyX M) (HX M) noCh
      (fun G => ∀ a, G a ⊑ (interpretSym M a.1 a.2.1 a.2.2).toOut) (Out.admissible_le_pi _) ?_ a
    intro G hG a
    rw [interpretSym_eq_symStepI, toOut_symStepI_ext]
    exact runH_handler_mono noCh (callH_mono hG (HX M)) _

/-- **Adequacy with the external calls as events**: VeIR's run of a call is the run of the call's
tree under the handler that answers the external calls by the runtime's oracle. -/
theorem toOut_interpretSym_ext (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) :
    (interpretSym M s args mem).toOut = runH (HX M) noCh (symTreeX M s args mem) := by
  rw [symTreeX, runH_mrec]
  exact toOut_interpretSym_eq_knotO_ext M (s, args, mem)

/-- Interpreting the external events gives the outcome of the tree with the externals in place. -/
theorem obs_symTree_eq_ext (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) : obs (symTree M s args mem) = runH (HX M) noCh (symTreeX M s args mem) := by
  rw [← toOut_interpretSym, toOut_interpretSym_ext]

end PureVeir.CTreeLink
