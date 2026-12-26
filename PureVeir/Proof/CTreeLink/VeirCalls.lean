module

public import PureVeir.VeirCompat
public import PureVeir.Proof.CTreeLink.VeirCFG
public import PureVeir.Proof.CTreeLink.Module
public import Veir.Interpreter.CTreeCalls
import all Init.Internal.Order.Basic
import all CTree.Iter
import all CTree.Interp
import all CTree.Defs
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls
import all Veir.Interpreter.CTree
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.CTreeCalls
import all Veir.Interpreter.VariableState
import all Veir.Dialects.LLVM.Interpreter

/-!
# VeIR's choice-tree interpreter with calls

In VeIR's choice-tree interpreter (b) a call operation is the event `CallE`
(`Veir/Interpreter/CTreeInterpreter.lean`), and `Veir/Interpreter/CTreeCalls.lean` ties the
functions of a module by `CTree.mrec`, the calls of other symbols staying events
(`interpretModuleCall`). For a context whose blocks hold LLVM operations other than
`llvm.freeze` (`BlocksLlvm`):

* `runH_interpretOpCall`: one operation, against (a)'s `interpretOpWith (some g)`;
* `runH_interpretCFGCall`, `runH_interpretRegionCall`, `runH_interpretFunctionCall`: the
  control-flow graph, the region and the function against (a)'s with the oracle `g`, for
  every oracle (so for every Kleene iterate of the knot); instances of `TreeLink` (`VeirCFG.lean`);
* `toOut_interpretSym_veirCall`: VeIR's run of a call of the module is the run of the module's
  tree with the external calls answered by the runtime's oracle (`extC M`).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

variable {ctx : WfIRContext OpCode}

/-- One operation with calls, for every opcode interpreter `I` whose trees run as VeIR's: the run of
`CTree.interpretOp I` is (a)'s `interpretOpWith (some g)`, for an LLVM operation other than
`llvm.freeze`. -/
theorem runH_interpretOp_calls {EIn : Type} {E : EIn → Type} [ErrorE -< E]
    {h : (i : EIn) → Out (E i)} (he : h (Subeffect.mapEff ErrorE E ErrorEIn.mk) = .err)
    (ch : (c : FreezeCIn) → FreezeC c) {I : Veir.CTree.OpCodeInterpreter E} (g : CallOracle)
    (hI : ∀ code props rt operands succ mem regions,
      runH h ch (I code props rt operands succ mem regions) =
        runH (HC (gC g)) ch (opI code props rt operands succ mem regions))
    (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (op : OperationPtr) (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw)
    (hg : GoodOp ctx op) :
    runH (callH hr h) ch (Veir.CTree.interpretOp I op state inBounds) =
      (interpretOpWith (some g) op state inBounds).toOut := by
  obtain ⟨o, hty, hne⟩ := hg
  rw [runH_interpretOp he]
  simp only [hI]
  by_cases hnc : o = .call
  · subst hnc
    rw [interpretOpWith_llvm_call g state inBounds hty, toOut_interpretCallWith]
    simp only [← runH_interpretCall _ ch]
    have key : ∀ (pr : (c : OpCode) → propertiesOf c) (code : OpCode), code = .llvm .call →
        ∀ rt operands succ mem regions, opI code (pr code) rt operands succ mem regions =
          Veir.interpretCall Llvm.callInterface (pr (.llvm .call)) operands mem := by
      intro pr code hc
      subst hc
      intros
      rfl
    have := key (fun c => op.getProperties! ctx.raw c) _ hty
    simp only [this]
  · rw [Veir.interpretOpWith_noCall inBounds (callee?_of_llvm hnc hty),
      ← runH_interpretOp_llvm (gC g) hr ch op state inBounds o hty hne hnc,
      runH_interpretOp (baseH_HC (gC g)).err]

/-- **One operation with calls**: the run of VeIR's `CTree.interpretOp` (calls answered by
`g`) is (a)'s `interpretOpWith (some g)`, for an LLVM operation other than `llvm.freeze`. -/
theorem runH_interpretOpCall
    (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (ch : (c : FreezeCIn) → FreezeC c) (g : CallOracle) (op : OperationPtr)
    (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw) (hg : GoodOp ctx op) :
    runH (callH hr (HC (gC g))) ch (Veir.CTree.interpretOp opI op state inBounds) =
      (interpretOpWith (some g) op state inBounds).toOut :=
  runH_interpretOp_calls (baseH_HC (gC g)).err ch g (fun _ _ _ _ _ _ _ => rfl) hr op state
    inBounds hg

/-! ## Control-flow graphs, regions, functions -/

section Region

variable (hB : BlocksLlvm ctx) (ch : (c : FreezeCIn) → FreezeC c) (g : CallOracle)
include hB

/-- The link with the oracle `g`. -/
theorem treeLink_some : TreeLink ctx (HC (gC g)) ch opI (some g) (GoodOp ctx) where
  err := (baseH_HC (gC g)).err
  blocks := hB
  op hr op state hin hg := runH_interpretOpCall hr ch g op state hin hg

/-- **(b)'s control-flow graph with calls is (a)'s**: for a context whose blocks hold LLVM
operations other than `llvm.freeze`, the run of VeIR's `CTree.interpretCFG` (calls answered by
the oracle `g`, any handler of region calls, any resolver of choices) is the outcome of VeIR's
`interpretRegion` with the oracle `g`. -/
theorem runH_interpretCFGCall (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : region.InBounds ctx.raw) :
    runH (callH hr (HC (gC g))) ch (Veir.CTree.interpretCFG opI region values state h) =
      (interpretRegion region values state h (some g)).toOut :=
  (treeLink_some hB ch g).interpretCFG hr region values state h

/-- **(b)'s region with calls is (a)'s**, for every call oracle. -/
theorem runH_interpretRegionCall (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : region.InBounds ctx.raw) :
    runH (HC (gC g)) ch (Veir.CTree.interpretRegion opI region values state h) =
      (interpretRegion region values state h (some g)).toOut :=
  (treeLink_some hB ch g).interpretRegion region values state h

/-- **(b)'s function with calls is (a)'s `interpretFunction`**, for every call oracle. -/
theorem runH_interpretFunctionCall {op : OperationPtr} {funcOp : FunctionOp ctx.raw op}
    (hf : FunctionOp.of? op ctx.raw = some funcOp)
    (values : Array RuntimeValue) (mem : MemoryState) (opIn : op.InBounds ctx.raw) :
    runH (HC (gC g)) ch (Veir.CTree.interpretFunction opI op values mem opIn) =
      (interpretFunction funcOp values mem opIn (some g)).toOut :=
  (treeLink_some hB ch g).interpretFunction hf values mem opIn

end Region

section Module

variable (hB : BlocksLlvm ctx) (ch : (c : FreezeCIn) → FreezeC c)
include hB

/-- The handler of the external calls of the module `M`: the runtime's oracle; a symbol that is
neither a function nor an external is VeIR's least element. -/
def extC (M : ModuleEnv ctx) (c : CallEIn) : Out (CallE c) :=
  match M.externals c.callee with
  | some e => (e c.arguments c.memory).toOut
  | none => .div

/-- The link of the opcode interpreter of the trees of a module, whose calls are answered by `g` and
whose external calls by `x`. -/
theorem treeLink_module (g : CallOracle) (x : (c : CallEIn) → Out (CallE c)) :
    TreeLink ctx (callH (gC g) (callH x h₀)) ch
      (fun code props rt operands succ mem regions =>
        Veir.CTree.toModuleTree (Veir.CTree.interpretOp' code props rt operands succ mem regions))
      (some g) (GoodOp ctx) where
  err := rfl
  blocks := hB
  op hr op state hin hg := by
    refine runH_interpretOp_calls (h := callH (gC g) (callH x h₀)) rfl ch g ?_ hr op state hin hg
    intro code props rt operands succ mem regions
    unfold Veir.CTree.toModuleTree
    rw [runH_interp]
    apply runH_eq_of_handler
    intro i
    rcases i with a | j
    · simp only [runH_vis, runH_pure, callH_inl]; exact Out.bind_ret_right _
    · simp only [runH_vis, runH_pure, callH_inr]; exact Out.bind_ret_right _

/-- One unfolding of VeIR's knot against the run of the body of a call in (b)'s module tree. -/
theorem toOut_symStepI_veirCall (M : ModuleEnv ctx) (g : CallOracle) (c : CallEIn) :
    (symStepI M g c.callee c.arguments c.memory).toOut =
      runH (callH (gC g) (callH (extC M) h₀)) ch (Veir.CTree.moduleCallBody M c) := by
  unfold symStepI Veir.CTree.moduleCallBody
  rcases hf : M.functions[c.callee]? with _ | f
  · dsimp only
    simp only [runH_vis, runH_pure, callH_inr, callH_inl, Out.bind_ret_right]
    unfold extC
    rcases he : M.externals c.callee with _ | e
    · rfl
    · rfl
  · dsimp only
    exact ((treeLink_module hB ch g (extC M)).interpretFunction
      (funcOp := ModuleEnv.funcOp f) (by simp [ModuleEnv.funcOp]) _ _ _).symm

/-- **Adequacy of (b)'s module tree with calls**: VeIR's run of a call of the module `M` is the run
of `interpretModuleCall M` with the external calls answered by the runtime's oracle. -/
theorem toOut_interpretSym_veirCall (M : ModuleEnv ctx) (s : ByteArray) (args : Array RuntimeValue)
    (mem : MemoryState) :
    (interpretSym M s args mem).toOut =
      runH (callH (extC M) h₀) ch (Veir.CTree.interpretModuleCall M s args mem) := by
  unfold Veir.CTree.interpretModuleCall
  rw [runH_mrec]
  apply Out.le_antisymm
  · have key : ∀ s args mem, (interpretSym M s args mem).toOut ⊑
        knotO (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch ⟨s, args, mem⟩ := by
      refine interpretSym.fixpoint_induct M
        (fun F => ∀ s args mem, (F s args mem).toOut ⊑
          knotO (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch ⟨s, args, mem⟩) ?_ ?_
      · refine admissible_pi_apply (β := fun _ => Array RuntimeValue → MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun s fs => ∀ args mem, (fs args mem).toOut ⊑
            knotO (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch ⟨s, args, mem⟩) fun s => ?_
        refine admissible_pi_apply (β := fun _ => MemoryState →
            Interp (MemoryState × Array RuntimeValue))
          (fun args fa => ∀ mem, (fa mem).toOut ⊑
            knotO (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch ⟨s, args, mem⟩)
          fun args => ?_
        refine admissible_pi_apply (β := fun _ => Interp (MemoryState × Array RuntimeValue))
          (fun mem fm => fm.toOut ⊑
            knotO (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch ⟨s, args, mem⟩)
          fun mem => ?_
        exact Interp.admissible_of_ub _ (Out.div_le _)
      · intro F hF s args mem
        change (symStepI M F s args mem).toOut ⊑ _
        rw [toOut_symStepI_veirCall hB ch M F ⟨s, args, mem⟩, knotO.eq_1]
        exact runH_handler_mono ch
          (callH_mono (fun c : CallEIn => hF c.callee c.arguments c.memory) _) _
    exact key s args mem
  · refine knotO.fixpoint_induct (Veir.CTree.moduleCallBody M) (callH (extC M) h₀) ch
      (fun G => ∀ c : CallEIn, G c ⊑ (interpretSym M c.callee c.arguments c.memory).toOut)
      (Out.admissible_le_pi _) ?_ ⟨s, args, mem⟩
    intro G hG c
    rw [interpretSym_eq_symStepI, toOut_symStepI_veirCall hB ch M _ c]
    exact runH_handler_mono ch (callH_mono hG _) _

end Module

end PureVeir.CTreeLink
