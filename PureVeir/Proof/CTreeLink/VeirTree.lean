module

public import PureVeir.Proof.CTreeLink.FunTree
public import Veir.Interpreter.CTreeInterpreter
import all Init.Internal.Order.Basic
import all CTree.Iter
import all CTree.Interp
import all CTree.Defs
import all Veir.Interpreter.Basic
import all Veir.Interpreter.CTree
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Dialects.LLVM.Interpreter

/-!
# VeIR's choice-tree interpreter on the LLVM dialect

VeIR's choice-tree interpreter (`Veir/Interpreter/CTreeInterpreter.lean`, here "(b)") interprets
an operation by `Veir.CTree.interpretOp`: the dialect's tree interpreter (for the LLVM dialect,
`Llvm.interpretOpCTree`: a choice of `FreezeC` for `llvm.freeze`, the lifted `Interp` interpreter
otherwise), with its region calls and base events re-embedded by two `CTree.interp`s. The
route's interpreter (here "(a)") is `Veir.interpretOp` in the monad `Interp`.

* `runH_interp`: the run of `CTree.interp hh t` is the run of `t` under the handler that runs
  `hh` (Vellvm's `interp` law, for the run into `Out`);
* `runH_interpretOp_llvm`: for an operation of the LLVM dialect other than `llvm.freeze`, the run
  of (b)'s tree of the operation (any handler of region calls and of the choices, VeIR's handler
  `h₀` of the base events) is (a)'s outcome of the operation, read by `Interp.toOut`.

The operations that pure-veir's emitter produces are LLVM operations, none of them `llvm.freeze`
(`PureVeir/Compiler`), and calls, which (b) does not interpret as calls (it has no module
environment): `funT` (`FunTree.lean`) is (b)'s construction extended with call events, and with
the frame of a call pushed and popped as in (a)'s `interpretFunction` (b's `interpretFunction`
runs the body at the caller's frame depth).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

/-! ## The run of `CTree.interp` -/

section Interp

variable {EIn FIn CIn : Type} {E : EIn → Type} {F : FIn → Type} {C : CIn → Type} {X : Type}
  (h : (i : FIn) → Out (F i)) (ch : (c : CIn) → C c) (hh : (i : EIn) → CTree F C (E i))

/-- One step of `CTree.interp`. -/
def interpStep (t : CTree E C X) : CTree F C (CTree E C X ⊕ X) :=
  match t.unfold with
  | .ret r => return (.inr r)
  | .tau i k => .tauG i (fun x => return (.inl (k x)))
  | .vis i k => do
      let o ← hh i
      return (.inl (k o))

theorem interp_eq_iter : CTree.interp hh = CTree.iter (interpStep hh) (X := X) := by
  unfold CTree.interp interpStep
  congr 1; funext t
  cases t <;> simp only [unfold_pure, unfold_tauG, unfold_vis]

/-- **Interpretation law**: running `CTree.interp hh t` under `h` is running `t` under the handler
that runs the trees `hh i` under `h`. -/
theorem runH_interp (t : CTree E C X) :
    runH h ch (CTree.interp hh t) = runH (fun i => runH h ch (hh i)) ch t := by
  rw [interp_eq_iter, runH_iter]
  apply Out.le_antisymm
  · refine loopO.fixpoint_induct (fun t => runH h ch (interpStep hh t))
      (fun L => ∀ t, L t ⊑ runH (fun i => runH h ch (hh i)) ch t)
      (Out.admissible_le_pi (B := fun _ => X) _) ?_ t
    intro L hL t
    dsimp only
    cases t with
    | ret r =>
      simp only [interpStep, unfold_pure, runH_pure, Out.bind_ret]
      exact PartialOrder.rel_refl
    | tau c k =>
      rcases c with (c | c)
      · cases c
        simp only [interpStep, unfold_tauG, runH_tauG_inl, runH_pure, Out.bind_ret]
        exact hL _
      · simp only [interpStep, unfold_tauG, runH_tauG_inr, runH_pure, Out.bind_ret]
        exact hL _
    | vis i k =>
      simp only [interpStep, unfold_vis, runH_vis, runH_bind, runH_pure, Out.bind_assoc,
        Out.bind_ret]
      exact Out.bind_rel PartialOrder.rel_refl fun _ => hL _
  · refine runH.fixpoint_induct (fun i => runH h ch (hh i)) ch
      (fun f => ∀ t, f t ⊑ loopO (fun t => runH h ch (interpStep hh t)) t)
      (Out.admissible_le_pi (B := fun _ => X) _) ?_ t
    intro f hf t
    rw [loopO.eq_1]
    cases t with
    | ret r =>
      simp only [interpStep, unfold_pure, runH_pure, Out.bind_ret]
      exact PartialOrder.rel_refl
    | tau c k =>
      rcases c with (c | c)
      · cases c
        simp only [interpStep, unfold_tauG, runH_tauG_inl, runH_pure, Out.bind_ret]
        exact hf _
      · simp only [interpStep, unfold_tauG, runH_tauG_inr, runH_pure, Out.bind_ret]
        exact hf _
    | vis i k =>
      simp only [interpStep, unfold_vis, runH_bind, runH_pure, Out.bind_assoc, Out.bind_ret]
      exact Out.bind_rel PartialOrder.rel_refl fun _ => hf _

end Interp

/-! ## One operation of the LLVM dialect -/

/-- VeIR's outcome read with every UB as `ub`: the reading of an outcome lifted to a tree by
VeIR's `monadLift`, and of an outcome blamed on an operation. -/
def Interp.toOutU {α : Type} : Interp α → Out α
  | .ok a => .ret a
  | .fail _ => .err
  | .ub _ => .ub

theorem Interp.toOutU_bind {α β : Type} (x : Interp α) (f : α → Interp β) :
    Interp.toOutU (x >>= f) = (Interp.toOutU x >>= fun a => Interp.toOutU (f a)) := by
  rcases x with _ | _ | _ <;> rfl

theorem Interp.toOut_withBlame' {α : Type} (op : OperationPtr) (x : Interp α) :
    (x.withBlame op).toOut = Interp.toOutU x := by
  rcases x with (_ | _) | (_ | _) | _ <;> rfl

section Op

variable {EIn CIn : Type} {E : EIn → Type} {C : CIn → Type}

/-- A handler that maps VeIR's error event to `err` runs a failure to `err`. -/
theorem runH_veirFail' [ErrorE -< E] {h : (i : EIn) → Out (E i)}
    (he : h (Subeffect.mapEff ErrorE E ErrorEIn.mk) = .err) (ch : (c : CIn) → C c) {X : Type} :
    runH h ch (Veir.fail : CTree E C X) = .err := by
  simp only [Veir.fail, runH_bind, CTree.trigger_def, runH_vis, he]; rfl

/-- An event of `E` triggered in a tree with the further events `A` runs to the answer of the
handler. -/
theorem runH_trigger_inr {AIn : Type} {A : AIn → Type}
    (h : (i : AIn ⊕ EIn) → Out ((A ⊕ₑ E) i)) (ch : (c : CIn) → C c) (i : EIn) :
    runH h ch (CTree.trigger (SubE := E) i : CTree (A ⊕ₑ E) C (E i)) = h (.inr i) := by
  simp only [CTree.trigger_def, runH_vis, Subeffect.mapEff, Subeffect.mapCont,
    CTree.ret_pure, runH_pure]
  exact Out.bind_ret_right _

variable [ErrorE -< E] [UBE -< E]

/-- A handler that maps VeIR's error event to `err` and its UB event to `ub`. -/
structure BaseH (h : (i : EIn) → Out (E i)) : Prop where
  err : h (Subeffect.mapEff ErrorE E ErrorEIn.mk) = .err
  ub : h (Subeffect.mapEff UBE E UBEIn.mk) = .ub

theorem runH_veirFail {h : (i : EIn) → Out (E i)} (hb : BaseH h) (ch : (c : CIn) → C c) {X : Type} :
    runH h ch (Veir.fail : CTree E C X) = .err :=
  runH_veirFail' hb.err ch

theorem runH_veirUb {h : (i : EIn) → Out (E i)} (hb : BaseH h) (ch : (c : CIn) → C c) {X : Type} :
    runH h ch (Veir.ub : CTree E C X) = .ub := by
  simp only [Veir.ub, runH_bind, CTree.trigger_def, runH_vis, hb.ub]; rfl

/-- A lifted outcome runs to its reading with every UB as `ub`. -/
theorem runH_monadLift {h : (i : EIn) → Out (E i)} (hb : BaseH h) (ch : (c : CIn) → C c)
    {X : Type} (x : Interp X) : runH h ch (monadLift x : CTree E C X) = Interp.toOutU x := by
  rcases x with _ | _ | a
  · exact runH_veirFail hb ch
  · exact runH_veirUb hb ch
  · exact runH_pure h ch a

end Op

theorem baseH_h₀ : BaseH h₀ := ⟨rfl, rfl⟩

theorem runH_eq_of_handler {EIn CIn X : Type} {E : EIn → Type} {C : CIn → Type}
    {h h' : (i : EIn) → Out (E i)} (e : ∀ i, h i = h' i) (ch : (c : CIn) → C c)
    (t : CTree E C X) : runH h ch t = runH h' ch t := by
  rw [funext e]

/-! ### The opcode interpreter -/

/-- A handler of VeIR's call events, with `h₀` for the base events. -/
abbrev HC (G : (c : CallEIn) → Out (CallE c)) := callH G h₀

theorem baseH_HC (G : (c : CallEIn) → Out (CallE c)) :
    BaseH (HC G : (i : CallEIn ⊕ (ErrorEIn ⊕ UBEIn)) → Out _) := ⟨rfl, rfl⟩

/-- A call oracle as the handler of VeIR's call events. -/
def gC (g : CallOracle) : (c : CallEIn) → Out (CallE c) :=
  fun c => (g c.callee c.arguments c.memory).toOut

/-- VeIR's `CTree.interpretOp'` as an opcode interpreter (its last argument has a default value). -/
abbrev opI : Veir.CTree.OpCodeInterpreter (CallE ⊕ₑ (ErrorE ⊕ₑ UBE)) :=
  fun code props rt operands succ mem regions =>
    Veir.CTree.interpretOp' code props rt operands succ mem regions

/-- (b)'s tree of an LLVM operation other than `llvm.freeze` and `llvm.call` is the lifted `Interp`
interpreter, whatever answers the calls. -/
theorem runH_interpretOp'_llvm (G : (c : CallEIn) → Out (CallE c))
    (ch : (c : FreezeCIn) → FreezeC c)
    (o : Veir.Llvm) (hne : o ≠ .freeze) (hnc : o ≠ .call) (props : propertiesOf (OpCode.llvm o))
    (rt : Array TypeAttr) (operands : Array RuntimeValue) (succ : Array BlockPtr)
    (mem : MemoryState) (regions : Array RegionPtr) :
    runH (HC G) ch (Veir.CTree.interpretOp' (.llvm o) props rt operands succ mem regions) =
      Interp.toOutU (Veir.interpretOp' (.llvm o) props rt operands succ mem) := by
  show runH (HC G) ch (Llvm.interpretOpCTree o props rt operands succ mem) = _
  unfold Llvm.interpretOpCTree
  split
  · exact absurd rfl hne
  · exact absurd rfl hnc
  · exact runH_monadLift (baseH_HC G) ch _

/-- (b)'s tree of a call operation: the callee is resolved as in (a), and the call is answered by
`G`. -/
theorem runH_interpretCall (G : (c : CallEIn) → Out (CallE c)) (ch : (c : FreezeCIn) → FreezeC c)
    {P : Type} (callOpInterface : CallOpInterface P) (properties : P)
    (operands : Array RuntimeValue) (mem : MemoryState) :
    runH (HC G) ch (Veir.interpretCall callOpInterface properties operands mem :
        FunctionTree (Array RuntimeValue × MemoryState × Option ControlFlowAction)) =
      (Interp.toOutU (resolveCallee callOpInterface properties operands mem) >>= fun sa =>
        G ⟨sa.1, sa.2, mem⟩ >>= fun mr => .ret (mr.2, mr.1, none)) := by
  have hev : ∀ c : CallEIn, runH (HC G) ch
      (CTree.trigger (SubE := CallE) c : FunctionTree (CallE c)) = G c := by
    intro c
    simp only [CTree.trigger_def, runH_vis, Subeffect.mapEff, Subeffect.mapCont,
      CTree.ret_pure, runH_pure]
    exact Out.bind_ret_right _
  unfold Veir.interpretCall resolveCallee
  dsimp only
  split
  · rename_i ref hc
    simp only [hc]
    cases ref.getName? with
    | none => simp only [runH_bind, runH_veirFail (baseH_HC G) ch]; rfl
    | some name =>
      simp only [runH_bind, runH_pure, Out.bind_ret, hev]; rfl
  · rename_i ptr hc
    simp only [hc]
    cases mem.globalAt? ptr with
    | none => simp only [runH_bind, runH_veirUb (baseH_HC G) ch]; rfl
    | some name =>
      simp only [runH_bind, runH_pure, Out.bind_ret, hev]; rfl
  · rename_i hc
    simp only [hc]
    simp only [runH_bind, runH_veirUb (baseH_HC G) ch]; rfl
  · rename_i h1 h2 h3
    split
    · rename_i hc; exact (h1 _ hc).elim
    · rename_i hc; exact (h2 _ hc).elim
    · rename_i hc; exact (h3 hc).elim
    · simp only [runH_bind, runH_veirFail (baseH_HC G) ch]; rfl

/-! ### An operation, for every opcode interpreter -/

/-- The run of VeIR's `CTree.interpretOp` with the opcode interpreter `I`, for a handler `h` of its
events and any handler of the region calls: the operands are read, `I`'s tree of the opcode is run
by `h`, and the results are set. -/
theorem runH_interpretOp {EIn : Type} {E : EIn → Type} [ErrorE -< E] {h : (i : EIn) → Out (E i)}
    (he : h (Subeffect.mapEff ErrorE E ErrorEIn.mk) = .err)
    (I : Veir.CTree.OpCodeInterpreter E) {ctx : WfIRContext OpCode}
    (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (ch : (c : FreezeCIn) → FreezeC c) (op : OperationPtr) (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw) :
    runH (callH hr h) ch (Veir.CTree.interpretOp I op state inBounds) =
      match state.variables.getOperandValues op with
      | none => .err
      | some operands =>
        runH h ch (I (op.getOpType! ctx.raw) (op.getProperties! ctx.raw (op.getOpType! ctx.raw))
          (op.getResultTypes! ctx.raw) operands (op.getSuccessors! ctx.raw) state.memory
          (op.getRegions! ctx.raw)) >>= fun r =>
        match state.variables.setResultValues? op r.1 inBounds with
        | none => .err
        | some vars => .ret (⟨vars, r.2.1⟩, r.2.2) := by
  have he' : (callH hr h) (Subeffect.mapEff ErrorE (RunRegionE ctx (InterpreterState ctx) ⊕ₑ E)
      ErrorEIn.mk) = .err := he
  unfold Veir.CTree.interpretOp
  rcases hop : state.variables.getOperandValues op with _ | operands
  · simp only [runH_veirFail' he' ch]
  · simp only []
    rw [runH_bind, runH_interp, runH_interp, runH_eq_of_handler (h' := h) ?e ch]
    case e =>
      intro j
      exact (runH_trigger_inr _ ch j).trans (runH_trigger_inr _ ch j)
    rw [OperationPtr.getOpType!_eq_getOpType inBounds,
      OperationPtr.getProperties!_eq_getProperties inBounds (by grind),
      OperationPtr.getResultTypes!_eq_getResultTypes inBounds,
      OperationPtr.getSuccessors!_eq_getSuccessors inBounds,
      OperationPtr.getRegions!_eq_getRegions inBounds]
    congr 1; funext x
    rcases x with ⟨rv, mem, act⟩
    dsimp only
    rcases hs : state.variables.setResultValues? op rv inBounds with _ | vars
    · simp only [runH_veirFail' he' ch]
    · simp only [runH_pure]

/-- (a)'s `interpretOp` in the form of `runH_interpretOp`. -/
theorem toOut_interpretOp {ctx : WfIRContext OpCode} (op : OperationPtr)
    (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw) :
    (Veir.interpretOp op state inBounds).toOut =
      match state.variables.getOperandValues op with
      | none => .err
      | some operands =>
        Interp.toOutU (op.interpret ctx operands state.memory) >>= fun r =>
        match state.variables.setResultValues? op r.1 inBounds with
        | none => .err
        | some vars => .ret (⟨vars, r.2.1⟩, r.2.2) := by
  unfold Veir.interpretOp
  rw [Interp.toOut_withBlame']
  rcases hop : state.variables.getOperandValues op with _ | operands
  · rfl
  · simp only []
    rw [Interp.toOutU_bind]
    congr 1; funext x
    rcases x with ⟨rv, mem, act⟩
    dsimp only
    rcases hs : state.variables.setResultValues? op rv inBounds with _ | vars <;> rfl

/-- (a)'s `interpretCallWith` in the form of `runH_interpretOp`. -/
theorem toOut_interpretCallWith (g : CallOracle) {P : Type} (callOpInterface : CallOpInterface P)
    (properties : P) {ctx : WfIRContext OpCode} (op : OperationPtr)
    (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw) :
    (interpretCallWith g callOpInterface properties op state inBounds).toOut =
      match state.variables.getOperandValues op with
      | none => .err
      | some operands =>
        (Interp.toOutU (resolveCallee callOpInterface properties operands state.memory) >>=
          fun sa => gC g ⟨sa.1, sa.2, state.memory⟩ >>= fun mr =>
            .ret (mr.2, mr.1, (none : Option ControlFlowAction))) >>= fun r =>
        match state.variables.setResultValues? op r.1 inBounds with
        | none => .err
        | some vars => .ret (⟨vars, r.2.1⟩, r.2.2) := by
  unfold interpretCallWith
  rcases hop : state.variables.getOperandValues op with _ | operands
  · rfl
  · simp only []
    rw [Interp.toOut_bind, Interp.toOut_withBlame']
    simp only [Out.bind_assoc, Out.bind_ret]
    congr 1; funext sa
    rcases sa with ⟨s, args⟩
    dsimp only
    rw [Interp.toOut_bind]
    simp only [gC]
    congr 1; funext mr
    rcases mr with ⟨mem, results⟩
    dsimp only
    rw [Interp.toOut_bind, Interp.toOut_withBlame']
    rcases hs : state.variables.setResultValues? op results inBounds with _ | vars <;> rfl

/-- **(b)'s tree of one LLVM operation is (a)'s outcome**: for an operation of the LLVM dialect
other than `llvm.freeze` and `llvm.call`, the run of VeIR's `CTree.interpretOp` under any handler of
region calls and of calls, and any resolver of choices, is the outcome of VeIR's `interpretOp`. -/
theorem runH_interpretOp_llvm {ctx : WfIRContext OpCode}
    (G : (c : CallEIn) → Out (CallE c))
    (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (ch : (c : FreezeCIn) → FreezeC c) (op : OperationPtr) (state : InterpreterState ctx)
    (inBounds : op.InBounds ctx.raw) (o : Veir.Llvm) (hty : op.getOpType! ctx.raw = .llvm o)
    (hne : o ≠ .freeze) (hnc : o ≠ .call) :
    runH (callH hr (HC G)) ch (Veir.CTree.interpretOp opI op state inBounds) =
      (Veir.interpretOp op state inBounds).toOut := by
  rw [runH_interpretOp (baseH_HC G).err, toOut_interpretOp]
  unfold OperationPtr.interpret
  generalize op.getProperties! ctx.raw (op.getOpType! ctx.raw) = props
  generalize op.getOpType! ctx.raw = code at hty props
  subst hty
  simp only [runH_interpretOp'_llvm G ch o hne hnc]

end PureVeir.CTreeLink
