module

public import PureVeir.Proof.CTreeLink.Pred
public import Veir.Interpreter.Calls
import all Init.Internal.Order.Basic
import all Veir.Interpreter.Basic
import all Veir.Interpreter.Calls
import all Veir.Interpreter.CTree
import all CTree.Defs

/-!
# The choice tree of a VeIR function with call events

VeIR's interpreter of the route (`Veir/Interpreter/Basic.lean`) interprets a function body in the
monad `Interp` with a call oracle `g`: the operations by `interpretOpWith (some g)`, a chain of
operations by well-founded recursion (`interpretOpChain`), the blocks of the control-flow graph by
a least fixpoint (`interpretBlockCFG`). The tree `funT` interprets the same body as a choice
tree, in Vellvm's way: a call is the visible event `callEv s args mem` (answered by the handler),
an operation that is no call is VeIR's `interpretOp` lifted (`liftI`), and the control-flow graph
is `CTree.iter` over the blocks. `liftI` maps `ub none`, VeIR's value of a run that does not
terminate, to the silent spin.

The adequacy of each construct, against the handler `H g` that answers a call event by the
outcome of the oracle `g` (`Interp.toOut`):

* `runH_liftI`: a lifted outcome runs to itself;
* `toOut_interpretCall`, `toOut_interpretOpWith`: one operation;
* `toOut_interpretOpChain`: a chain of operations (well-founded induction);
* `toOut_interpretBlock`: a block;
* `toOut_interpretBlockCFG`: the control-flow graph (least fixpoint against `CTree.iter`, through
  `runH_iter`);
* `toOut_interpretRegion`, `toOut_interpretFunction`: a region and a function body (with the frame
  of the call pushed and popped as in VeIR's `interpretFunction`).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

/-! ## Call events -/

/-- A call event: the callee symbol, the argument values and the memory at the call. -/
abbrev CallIn := ByteArray × Array RuntimeValue × MemoryState

/-- The answer of a call event: the memory and the results after the call. -/
abbrev CallA : CallIn → Type := fun _ => MemoryState × Array RuntimeValue

/-- Trees with call events and VeIR's base events, without visible choice. -/
abbrev FTree (X : Type) := CTree (CallA ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC X

/-- The call event of `s` with the arguments `a` at the memory `m`. -/
def callEv (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) :
    FTree (MemoryState × Array RuntimeValue) :=
  CTree.vis (.inl (s, a, m)) fun r => pure r

/-- A call oracle of VeIR read as a handler of call events. -/
def gO (g : CallOracle) : (a : CallIn) → Out (CallA a) := fun a => (g a.1 a.2.1 a.2.2).toOut

/-- The handler of trees with call events: calls answered by `g`, base events by `h₀`. -/
abbrev H (g : CallOracle) := callH (gO g) h₀

/-- VeIR's outcome lifted to a tree: `ub none` (the least element) is the silent spin. -/
def liftI {X : Type} : Interp X → FTree X
  | .ok a => pure a
  | .fail _ => Veir.fail
  | .ub (some _) => Veir.ub
  | .ub none => CTree.spin

/-- The spin runs to `div`. -/
theorem runH_spin {EIn R : Type} {E : EIn → Type} (h : (i : EIn) → Out (E i)) :
    runH h noCh (CTree.spin : CTree E NoC R) = .div := by
  refine runH.fixpoint_induct h noCh (fun f => f CTree.spin = .div)
    (Out.admissible_at CTree.spin (· = .div) rfl) ?_
  intro f hf
  dsimp only
  rw [CTree.spin.eq_1]
  simp only [unfold_tau1]
  exact hf

theorem runH_liftI (G : (a : CallIn) → Out (CallA a)) {X : Type} (x : Interp X) :
    runH (callH G h₀) noCh (liftI x) = x.toOut := by
  rcases x with o | (_ | o) | a
  · simp only [liftI, Veir.fail, runH_bind, CTree.trigger_def, runH_vis]; rfl
  · exact runH_spin _
  · simp only [liftI, Veir.ub, runH_bind, CTree.trigger_def, runH_vis]; rfl
  · exact runH_pure _ _ _

theorem runH_callEv (G : (a : CallIn) → Out (CallA a)) (s : ByteArray) (a : Array RuntimeValue)
    (m : MemoryState) : runH (callH G h₀) noCh (callEv s a m) = G (s, a, m) := by
  simp only [callEv, runH_vis, runH_pure, callH_inl]
  exact Out.bind_ret_right _

variable {ctx : WfIRContext OpCode}

/-! ## Operations -/

/-- The tree of a call operation: VeIR's `interpretCallWith` with the oracle replaced by the call
event. -/
def callT {P : Type} (callOpInterface : CallOpInterface P) (properties : P) (op : OperationPtr)
    (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw) : FTree (InterpreterState ctx × Option ControlFlowAction) :=
  match state.variables.getOperandValues op with
  | none => liftI (.fail (some op))
  | some operands =>
    liftI ((resolveCallee callOpInterface properties operands state.memory).withBlame op) >>= fun sa =>
    callEv sa.1 sa.2 state.memory >>= fun mr =>
    liftI (Interp.withBlame op (state.variables.setResultValues? op mr.2 : Interp _)) >>=
      fun newVars => pure (⟨newVars, mr.1⟩, none)

/-- The tree of one operation. -/
def opT (op : OperationPtr) (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw) :
    FTree (InterpreterState ctx × Option ControlFlowAction) :=
  match HasOpInfo.callOpInterface? (op.getOpType! ctx.raw) with
  | some callOpInterface =>
    callT callOpInterface (op.getProperties! ctx.raw (op.getOpType! ctx.raw)) op state inBounds
  | none => liftI (interpretOp op state inBounds)

theorem toOut_interpretCall (g : CallOracle) {P : Type} (callOpInterface : CallOpInterface P)
    (properties : P) (op : OperationPtr)
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) :
    (interpretCallWith g callOpInterface properties op state h).toOut =
      runH (H g) noCh (callT callOpInterface properties op state h) := by
  unfold interpretCallWith callT
  rcases hop : state.variables.getOperandValues op with _ | operands
  · simp only [runH_liftI]
  · simp only []
    rw [Interp.toOut_bind, runH_bind, runH_liftI]
    congr 1; funext sa
    rcases sa with ⟨sym, args⟩
    dsimp only
    rw [Interp.toOut_bind, runH_bind, runH_callEv]
    congr 1; funext mr
    rcases mr with ⟨mem, results⟩
    dsimp only
    rw [Interp.toOut_bind, runH_bind, runH_liftI]
    congr 1; funext v
    simp only [runH_pure]; rfl

theorem toOut_interpretOpWith (g : CallOracle) (op : OperationPtr) (state : InterpreterState ctx)
    (h : op.InBounds ctx.raw) :
    (interpretOpWith (some g) op state h).toOut = runH (H g) noCh (opT op state h) := by
  unfold interpretOpWith opT
  dsimp only
  cases HasOpInfo.callOpInterface? (op.getOpType! ctx.raw) with
  | some callOpInterface => exact toOut_interpretCall g _ _ op state h
  | none => exact (runH_liftI _ _).symm

/-! ## Chains of operations and blocks -/

/-- The tree of a chain of operations, as VeIR's `interpretOpChain`. -/
def chainT (op : OperationPtr) (state : InterpreterState ctx) (opInBounds : op.InBounds ctx.raw) :
    FTree (InterpreterState ctx × ControlFlowAction) :=
  opT op state opInBounds >>= fun sa =>
  match sa.2 with
  | none =>
    match hn : op.getNextOp ctx.raw with
    | none => liftI (.fail none)
    | some next => chainT next sa.1 (by grind)
  | some action => pure (sa.1, action)
termination_by op.idxInParentFromTail ctx.raw
decreasing_by grind

theorem toOut_interpretOpChain (g : CallOracle) :
    ∀ (n : Nat) (op : OperationPtr) (state : InterpreterState ctx) (h : op.InBounds ctx.raw),
      op.idxInParentFromTail ctx.raw = n →
      (interpretOpChain op state h (some g)).toOut = runH (H g) noCh (chainT op state h) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro op state h hn
    rw [interpretOpChain.eq_1, chainT.eq_1, Interp.toOut_bind, runH_bind, toOut_interpretOpWith]
    congr 1; funext sa
    rcases sa with ⟨state', action⟩
    cases action with
    | some a => simp only [runH_pure]; rfl
    | none =>
      dsimp only
      split
      · rename_i hnx
        split
        · rw [runH_liftI]; rfl
        · rename_i next hn2; rw [hnx] at hn2; cases hn2
      · rename_i next hnx
        split
        · rename_i hn2; rw [hnx] at hn2; cases hn2
        · rename_i next2 hn2
          rw [hnx] at hn2; cases hn2
          exact ih _ (by grind) next state' _ rfl

/-- The tree of a block, as VeIR's `interpretBlock`. -/
def blockT (b : BlockPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (h : b.InBounds ctx.raw) : FTree (InterpreterState ctx × ControlFlowAction) :=
  liftI (liftM (state.variables.setArgumentValues? b values) : Interp _) >>= fun newVars =>
  match hf : b.getFirstOp ctx.raw with
  | none => liftI (.fail none)
  | some firstOp => chainT firstOp ⟨newVars, state.memory⟩ (by grind)

theorem toOut_interpretBlock (g : CallOracle) (b : BlockPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : b.InBounds ctx.raw) :
    (interpretBlock b values state h (some g)).toOut = runH (H g) noCh (blockT b values state h) := by
  unfold interpretBlock blockT
  rw [Interp.toOut_bind, runH_bind, runH_liftI]
  congr 1; funext newVars
  dsimp only
  split
  · rename_i hf
    split
    · rw [runH_liftI]; rfl
    · rename_i fo hf2; rw [hf] at hf2; cases hf2
  · rename_i firstOp hf
    split
    · rename_i hf2; rw [hf] at hf2; cases hf2
    · rename_i fo hf2
      rw [hf] at hf2; cases hf2
      exact toOut_interpretOpChain g _ _ _ _ rfl

/-! ## The control-flow graph -/

/-- A location of the control-flow graph: a block in bounds, its argument values, the state. -/
abbrev CfgLoc (ctx : WfIRContext OpCode) :=
  {b : BlockPtr // b.InBounds ctx.raw} × Array RuntimeValue × InterpreterState ctx

/-- One step of the control-flow graph: run a block, then return or branch. -/
def cfgStep (l : CfgLoc ctx) : FTree (CfgLoc ctx ⊕ (InterpreterState ctx × Array RuntimeValue)) :=
  blockT l.1.1 l.2.1 l.2.2 l.1.2 >>= fun sa =>
  match sa.2 with
  | .return res => pure (.inr (sa.1, res))
  | .branch res succ =>
    if hs : succ.InBounds ctx.raw then pure (.inl (⟨succ, hs⟩, res, sa.1)) else liftI (.fail none)

/-- The tree of a control-flow graph from a block: `CTree.iter` of `cfgStep`. -/
def cfgT (b : BlockPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (h : b.InBounds ctx.raw) : FTree (InterpreterState ctx × Array RuntimeValue) :=
  CTree.iter cfgStep (⟨b, h⟩, values, state)

/-- One step of the control-flow graph against the outcome of VeIR's block. -/
theorem runH_cfgStep (g : CallOracle) (l : CfgLoc ctx) :
    runH (H g) noCh (cfgStep l) = ((interpretBlock l.1.1 l.2.1 l.2.2 l.1.2 (some g)).toOut >>= fun sa =>
      match sa.2 with
      | .return res => .ret (.inr (sa.1, res))
      | .branch res succ =>
        if hs : succ.InBounds ctx.raw then .ret (.inl (⟨succ, hs⟩, res, sa.1)) else .err) := by
  unfold cfgStep
  rw [runH_bind, toOut_interpretBlock]
  congr 1; funext sa
  rcases sa with ⟨st, act⟩
  cases act with
  | «return» res => simp only [runH_pure]
  | branch res succ =>
    dsimp only
    split
    · simp only [runH_pure]
    · rw [runH_liftI]; rfl

theorem toOut_interpretBlockCFG (g : CallOracle) (b : BlockPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : b.InBounds ctx.raw) :
    (interpretBlockCFG b values state h (some g)).toOut = runH (H g) noCh (cfgT b values state h) := by
  rw [cfgT, runH_iter]
  apply Out.le_antisymm
  · refine interpretBlockCFG.fixpoint_induct (some g)
      (fun F => ∀ b values state h, (F b values state h).toOut ⊑
        loopO (fun j => runH (H g) noCh (cfgStep j)) (⟨b, h⟩, values, state)) ?_ ?_ b values state h
    · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState ctx →
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun b fb => ∀ values state h, (fb values state h).toOut ⊑
          loopO (fun j => runH (H g) noCh (cfgStep j)) (⟨b, h⟩, values, state)) fun b => ?_
      refine admissible_pi_apply (β := fun _ => InterpreterState ctx →
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun values fv => ∀ state h, (fv state h).toOut ⊑
          loopO (fun j => runH (H g) noCh (cfgStep j)) (⟨b, h⟩, values, state)) fun values => ?_
      refine admissible_pi_apply (β := fun _ =>
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun state fs => ∀ h, (fs h).toOut ⊑
          loopO (fun j => runH (H g) noCh (cfgStep j)) (⟨b, h⟩, values, state)) fun state => ?_
      refine admissible_pi_apply (β := fun _ => Interp (InterpreterState ctx × Array RuntimeValue))
        (fun h fh => fh.toOut ⊑
          loopO (fun j => runH (H g) noCh (cfgStep j)) (⟨b, h⟩, values, state)) fun h => ?_
      exact Interp.admissible_of_ub _ (Out.div_le _)
    · intro F hF b values state h
      rw [loopO_eq, runH_cfgStep]
      dsimp only
      rcases hb : interpretBlock b values state h (some g) with o | o | ⟨st, act⟩
      · exact PartialOrder.rel_refl
      · cases o <;> exact PartialOrder.rel_refl
      · simp only [Interp.toOut_ok, Out.bind_ret]
        cases act with
        | «return» res => simp only [Out.bind_ret, loopK]; exact PartialOrder.rel_refl
        | branch res succ =>
          by_cases hs : succ.InBounds ctx.raw
          · simp only [hs, ↓reduceDIte, Out.bind_ret, loopK]; exact hF _ _ _ _
          · simp only [hs, ↓reduceDIte, Interp.toOut_fail, Out.bind_err]; exact PartialOrder.rel_refl
  · refine loopO.fixpoint_induct (fun j => runH (H g) noCh (cfgStep j))
      (fun L => ∀ l : CfgLoc ctx, L l ⊑ (interpretBlockCFG l.1.1 l.2.1 l.2.2 l.1.2 (some g)).toOut)
      (Out.admissible_le_pi (B := fun _ => InterpreterState ctx × Array RuntimeValue) _) ?_
      (⟨b, h⟩, values, state)
    intro L hL l
    dsimp only
    rw [interpretBlockCFG.eq_1, runH_cfgStep]
    rcases hb : interpretBlock l.1.1 l.2.1 l.2.2 l.1.2 (some g) with o | o | ⟨st, act⟩
    · exact PartialOrder.rel_refl
    · cases o <;> exact PartialOrder.rel_refl
    · simp only [Interp.toOut_ok, Out.bind_ret]
      cases act with
      | «return» res => exact PartialOrder.rel_refl
      | branch res succ =>
        by_cases hs : succ.InBounds ctx.raw
        · simp only [hs, ↓reduceDIte, Out.bind_ret]; exact hL _
        · simp only [hs, ↓reduceDIte, Interp.toOut_fail, Out.bind_err]; exact PartialOrder.rel_refl

/-! ## Regions and functions -/

/-- The tree of a region, as VeIR's `interpretRegion`. -/
def regionT (region : RegionPtr) (values : Array RuntimeValue) (state : InterpreterState ctx)
    (h : region.InBounds ctx.raw) : FTree (InterpreterState ctx × Array RuntimeValue) :=
  match hb : region.getFirstBlock ctx.raw with
  | none => liftI (.fail none)
  | some block => cfgT block values state (by grind)

theorem toOut_interpretRegion (g : CallOracle) (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : region.InBounds ctx.raw) :
    (interpretRegion region values state h (some g)).toOut =
      runH (H g) noCh (regionT region values state h) := by
  unfold interpretRegion regionT
  split
  · rename_i hb
    split
    · rw [runH_liftI]; rfl
    · rename_i bl hb2; rw [hb] at hb2; cases hb2
  · rename_i block hb
    split
    · rename_i hb2; rw [hb] at hb2; cases hb2
    · rename_i bl hb2
      rw [hb] at hb2; cases hb2
      exact toOut_interpretBlockCFG g _ _ _ _

/-- The tree of a function body, as VeIR's `interpretFunction`: the body runs one frame deeper,
and the frame is popped on return. -/
def funT {op : OperationPtr} (funcOp : FunctionOp ctx.raw op) (values : Array RuntimeValue)
    (mem : MemoryState) (opIn : op.InBounds ctx.raw) : FTree (MemoryState × Array RuntimeValue) :=
  if h : op.getNumRegions ctx.raw ≠ 1 then liftI (.fail none) else
    regionT funcOp.getFunctionBody values ⟨.empty ctx, { mem with depth := mem.depth + 1 }⟩
      (by grind) >>= fun sr => pure (sr.1.memory.popFrame mem.depth, sr.2)

/-- **Adequacy of the tree of a function body** for every call oracle. -/
theorem toOut_interpretFunction (g : CallOracle) {op : OperationPtr} (funcOp : FunctionOp ctx.raw op)
    (values : Array RuntimeValue) (mem : MemoryState) (opIn : op.InBounds ctx.raw) :
    (interpretFunction funcOp values mem opIn (some g)).toOut =
      runH (H g) noCh (funT funcOp values mem opIn) := by
  unfold interpretFunction funT
  split
  · rw [runH_liftI]; rfl
  · rw [Interp.toOut_bind, runH_bind, toOut_interpretRegion]
    congr 1; funext sr
    rcases sr with ⟨st, res⟩
    simp only [runH_pure]; rfl

end PureVeir.CTreeLink
