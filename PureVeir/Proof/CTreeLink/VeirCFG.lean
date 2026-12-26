module

public import PureVeir.Proof.CTreeLink.VeirTree
import all Init.Internal.Order.Basic
import all CTree.Iter
import all CTree.Interp
import all CTree.Defs
import all Veir.Interpreter.Basic
import all Veir.Interpreter.CTree
import all Veir.Interpreter.CTreeInterpreter
import all Veir.Interpreter.VariableState

/-!
# VeIR's choice-tree interpreter of a control-flow graph

VeIR's choice-tree interpreter (b) runs a region by `CTree.iter` over locations, one step per block
entry or operation (`Veir.CTree.interpretCFG`), ties the region calls by `CTree.mrec`
(`Veir.CTree.interpretRegion`), and runs a function body one frame deeper than the caller's memory
(`Veir.CTree.interpretFunction`). It takes the interpreter of an opcode as an argument. VeIR's
interpreter (a) runs the blocks by a least fixpoint and the operations of a block by well-founded
recursion, and takes an optional oracle for the calls.

The proof is generic (`TreeLink`): for an opcode interpreter `I` with a handler `h` of its events,
and an optional oracle `go` of (a), such that (b)'s operation is (a)'s for the operations of the
blocks,

* `TreeLink.interpretCFG`: (b)'s control-flow graph is (a)'s region, under any handler of region
  calls;
* `TreeLink.interpretRegion`: (b)'s region is (a)'s;
* `TreeLink.interpretFunction`: (b)'s function is (a)'s.

The instances here are without an oracle, for a context whose blocks hold LLVM operations other
than `llvm.freeze` and `llvm.call` (`runH_interpretCFG`, `runH_interpretRegion`,
`runH_interpretFunction`): in (b) a call is an event, in (a) without an oracle it fails.
`VeirCalls.lean` has the instances with calls.
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

variable {ctx : WfIRContext OpCode}

/-- An LLVM operation other than `llvm.freeze`. -/
def GoodOp (ctx : WfIRContext OpCode) (op : OperationPtr) : Prop :=
  ∃ o, op.getOpType! ctx.raw = .llvm o ∧ o ≠ .freeze

/-- An LLVM operation other than `llvm.freeze` and `llvm.call`. -/
def GoodOpNC (ctx : WfIRContext OpCode) (op : OperationPtr) : Prop :=
  ∃ o, op.getOpType! ctx.raw = .llvm o ∧ o ≠ .freeze ∧ o ≠ .call

/-- The operations of the blocks of `ctx` satisfy `P`: the first operation of every block, and the
next operation of each of them. -/
structure BlocksOf (P : OperationPtr → Prop) (ctx : WfIRContext OpCode) : Prop where
  first : ∀ (b : BlockPtr) (hb : b.InBounds ctx.raw) (op : OperationPtr),
    b.getFirstOp ctx.raw hb = some op → P op
  next : ∀ (op : OperationPtr) (h : op.InBounds ctx.raw) (n : OperationPtr),
    P op → op.getNextOp ctx.raw h = some n → P n

/-- The operations of the blocks of `ctx` are LLVM operations other than `llvm.freeze`. -/
abbrev BlocksLlvm (ctx : WfIRContext OpCode) : Prop := BlocksOf (GoodOp ctx) ctx

/-- The operations of the blocks of `ctx` are LLVM operations other than `llvm.freeze` and
`llvm.call`. -/
abbrev BlocksLlvmNC (ctx : WfIRContext OpCode) : Prop := BlocksOf (GoodOpNC ctx) ctx

/-- The continuation of a block in VeIR's `interpretBlockCFG`, with the blocks run by `F`. -/
def kcfgF (F : (b : BlockPtr) → Array RuntimeValue → InterpreterState ctx → b.InBounds ctx.raw →
      Interp (InterpreterState ctx × Array RuntimeValue))
    (p : InterpreterState ctx × ControlFlowAction) :
    Interp (InterpreterState ctx × Array RuntimeValue) :=
  match p.2 with
  | .return res => .ok (p.1, res)
  | .branch res succ => if hs : succ.InBounds ctx.raw then F succ res p.1 hs else .fail none

theorem interpretBlockCFG_eq_bind' (go : Option CallOracle) (b : BlockPtr)
    (vals : Array RuntimeValue) (st : InterpreterState ctx) (hb : b.InBounds ctx.raw) :
    interpretBlockCFG b vals st hb go =
      (interpretBlock b vals st hb go >>= kcfgF (fun b v s h => interpretBlockCFG b v s h go)) := by
  rw [interpretBlockCFG.eq_1]
  rcases interpretBlock b vals st hb go with _ | _ | ⟨st', act⟩
  · rfl
  · rfl
  · cases act <;> rfl

/-- (a)'s run from a location of (b)'s control-flow graph. -/
def aOut (go : Option CallOracle) :
    (Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx) →
      Out (InterpreterState ctx × Array RuntimeValue)
  | (.inl (⟨b, hb⟩, vals), st) => (interpretBlockCFG b vals st hb go).toOut
  | (.inr ⟨op, h⟩, st) =>
    (interpretOpChain op st h go >>= kcfgF (fun b v s h => interpretBlockCFG b v s h go)).toOut

/-- The locations of the control-flow graph whose operation satisfies `P`. -/
def GoodLoc (P : OperationPtr → Prop) : Veir.CTree.interpretCFG.StateLocation ctx → Prop
  | .inl _ => True
  | .inr ⟨op, _⟩ => P op

/-- A relation on outcomes that is reflexive and compatible with sequencing (`⊑` and its
converse). -/
structure OutRel (r : Out (InterpreterState ctx × Array RuntimeValue) →
    Out (InterpreterState ctx × Array RuntimeValue) → Prop) : Prop where
  refl : ∀ x, r x x
  bind : ∀ {α : Type} (x : Out α) (f g : α → Out (InterpreterState ctx × Array RuntimeValue)),
    (∀ a, r (f a) (g a)) → r (x >>= f) (x >>= g)

theorem outRel_le : OutRel (ctx := ctx) (· ⊑ ·) :=
  ⟨fun _ => PartialOrder.rel_refl, fun _ _ _ h => Out.bind_rel PartialOrder.rel_refl h⟩

theorem outRel_ge : OutRel (ctx := ctx) (fun a b => b ⊑ a) :=
  ⟨fun _ => PartialOrder.rel_refl, fun _ _ _ h => Out.bind_rel PartialOrder.rel_refl h⟩

/-- **The link of an opcode interpreter `I` with (a)**, on the operations that satisfy `P`: the
handler `h` runs a failure to `err`, the operations of the blocks satisfy `P`, and (b)'s operation
with `I`, run by `h`, is (a)'s operation with the oracle `go`. -/
structure TreeLink (ctx : WfIRContext OpCode) {EIn : Type} {E : EIn → Type} [ErrorE -< E]
    (h : (i : EIn) → Out (E i)) (ch : (c : FreezeCIn) → FreezeC c)
    (I : Veir.CTree.OpCodeInterpreter E) (go : Option CallOracle) (P : OperationPtr → Prop) :
    Prop where
  err : h (Subeffect.mapEff ErrorE E ErrorEIn.mk) = .err
  blocks : BlocksOf P ctx
  op : ∀ (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i)) (op : OperationPtr)
      (state : InterpreterState ctx) (inBounds : op.InBounds ctx.raw), P op →
    runH (callH hr h) ch (Veir.CTree.interpretOp I op state inBounds) =
      (interpretOpWith go op state inBounds).toOut

section CFG

variable {EIn : Type} {E : EIn → Type} [ErrorE -< E] {h : (i : EIn) → Out (E i)}
  {ch : (c : FreezeCIn) → FreezeC c} {I : Veir.CTree.OpCodeInterpreter E}
  {go : Option CallOracle} {P : OperationPtr → Prop}

/-- One step of (b)'s control-flow graph, run. -/
def bStep (h : (i : EIn) → Out (E i)) (ch : (c : FreezeCIn) → FreezeC c)
    (I : Veir.CTree.OpCodeInterpreter E)
    (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (x : Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx) :
    Out ((Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
      (InterpreterState ctx × Array RuntimeValue)) :=
  runH (callH hr h) ch (Veir.CTree.interpretCFG.iter I x.1 x.2)

variable (L : TreeLink ctx h ch I go P)
  (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
    Out (RunRegionE ctx (InterpreterState ctx) i))
include L

theorem TreeLink.fail {X : Type} :
    runH (callH hr h) ch (Veir.fail : RegionTree E ctx (InterpreterState ctx) X) = .err :=
  runH_veirFail' (show (callH hr h) (Subeffect.mapEff ErrorE
    (RunRegionE ctx (InterpreterState ctx) ⊕ₑ E) ErrorEIn.mk) = .err from L.err) ch

/-- The block step of (b) against (a)'s block entry. -/
theorem bStep_block {r : Out (InterpreterState ctx × Array RuntimeValue) →
    Out (InterpreterState ctx × Array RuntimeValue) → Prop} (hR : OutRel r) (b : BlockPtr)
    (hb : b.InBounds ctx.raw) (vals : Array RuntimeValue) (st : InterpreterState ctx)
    (K : (Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
      (InterpreterState ctx × Array RuntimeValue) → Out (InterpreterState ctx × Array RuntimeValue))
    (KA : InterpreterState ctx × ControlFlowAction → Interp (InterpreterState ctx × Array RuntimeValue))
    (hK : ∀ (op : OperationPtr) (h : op.InBounds ctx.raw) vars, b.getFirstOp ctx.raw hb = some op →
      r (K (.inl (.inr ⟨op, h⟩, ⟨vars, st.memory⟩)))
        (interpretOpChain op ⟨vars, st.memory⟩ h go >>= KA).toOut) :
    r (bStep h ch I hr (.inl (⟨b, hb⟩, vals), st) >>= K)
      (interpretBlock b vals st hb go >>= KA).toOut := by
  unfold bStep interpretBlock
  simp only [Veir.CTree.interpretCFG.iter]
  by_cases hsz : vals.size = b.getNumArguments ctx.raw hb
  · simp only [hsz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    rcases hset : st.variables.setArgumentValues? b vals hb with _ | vars
    · simp only [L.fail hr, Out.bind_err]
      exact hR.refl _
    · simp only [liftM, monadLift, MonadLift.monadLift, Interp.bind_ok]
      split
      · rename_i fo hfo
        split
        · rename_i hfo2; rw [hfo] at hfo2; cases hfo2
        · rename_i fo2 hfo2
          rw [hfo] at hfo2; cases hfo2
          simp only [runH_pure, Out.bind_ret]
          exact hK _ _ _ hfo
      · rename_i hfo
        split
        · simp only [L.fail hr, Out.bind_err]
          exact hR.refl _
        · rename_i fo2 hfo2
          exact (hfo _ hfo2).elim
  · have hset : st.variables.setArgumentValues? b vals hb = none := by
      simp only [VariableState.setArgumentValues?, BlockPtr.getNumArguments!_eq_getNumArguments hb, hsz,
        ↓reduceIte]
    have hne : (vals.size != b.getNumArguments ctx.raw hb) = true := by simpa using hsz
    simp only [hne, ↓reduceIte, hset, L.fail hr, Out.bind_err]
    exact hR.refl _

/-- The operation step of (b) against (a)'s chain of operations. -/
theorem bStep_op {r : Out (InterpreterState ctx × Array RuntimeValue) →
    Out (InterpreterState ctx × Array RuntimeValue) → Prop} (hR : OutRel r) (op : OperationPtr)
    (hin : op.InBounds ctx.raw) (hg : P op) (st : InterpreterState ctx)
    (K : (Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx) ⊕
      (InterpreterState ctx × Array RuntimeValue) → Out (InterpreterState ctx × Array RuntimeValue))
    (KA : InterpreterState ctx × ControlFlowAction → Interp (InterpreterState ctx × Array RuntimeValue))
    (hret : ∀ st' res, r (K (.inr (st', res))) (KA (st', .return res)).toOut)
    (hbr : ∀ st' args dest (hd : dest.InBounds ctx.raw),
      r (K (.inl (.inl (⟨dest, hd⟩, args), st'))) (KA (st', .branch args dest)).toOut)
    (hbr' : ∀ st' args dest, ¬ dest.InBounds ctx.raw → (KA (st', .branch args dest)).toOut = .err)
    (hnext : ∀ st' (n : OperationPtr) (hn : n.InBounds ctx.raw), op.getNextOp ctx.raw hin = some n →
      r (K (.inl (.inr ⟨n, hn⟩, st'))) (interpretOpChain n st' hn go >>= KA).toOut) :
    r (bStep h ch I hr (.inr ⟨op, hin⟩, st) >>= K)
      (interpretOpChain op st hin go >>= KA).toOut := by
  unfold bStep
  simp only [Veir.CTree.interpretCFG.iter]
  rw [runH_bind, L.op hr op st hin hg, interpretOpChain.eq_1, Interp.toOut_bind, Interp.toOut_bind]
  simp only [Out.bind_assoc]
  refine hR.bind _ _ _ fun p => ?_
  rcases p with ⟨st', act⟩
  dsimp only
  rcases act with _ | (res | ⟨args, dest⟩)
  · dsimp only
    split
    · rename_i n hn
      split
      · rename_i hn2; rw [hn] at hn2; cases hn2
      · rename_i n2 hn2
        rw [hn] at hn2; cases hn2
        simp only [runH_pure, Out.bind_ret]
        rw [← Interp.toOut_bind]
        exact hnext _ _ _ hn
    · rename_i hn
      split
      · simp only [L.fail hr, Out.bind_err]
        exact hR.refl _
      · rename_i n2 hn2
        exact (hn _ hn2).elim
  · simp only [runH_pure, Out.bind_ret]
    exact hret _ _
  · by_cases hd : dest.InBounds ctx.raw
    · simp only [hd, ↓reduceDIte, runH_pure, Out.bind_ret]
      exact hbr _ _ _ hd
    · simp only [hd, ↓reduceDIte, L.fail hr, Out.bind_err,
        Interp.pure_eq, Interp.toOut_ok, Out.bind_ret, hbr' _ _ _ hd]
      exact hR.refl _

/-- (b)'s loop is below (a) at the locations of the operations of `P`. -/
theorem loopO_bStep_le (x : Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx)
    (hx : GoodLoc P x.1) : loopO (bStep h ch I hr) x ⊑ aOut go x := by
  refine loopO.fixpoint_induct (bStep h ch I hr) (fun F => ∀ x, GoodLoc P x.1 → F x ⊑ aOut go x)
    (admissible_pi_apply (β := fun _ => Out (InterpreterState ctx × Array RuntimeValue))
      (fun x y => GoodLoc P x.1 → y ⊑ aOut go x) fun x => Out.admissible_of_div _ fun _ => Out.div_le _)
    ?_ x hx
  intro F hF x hx
  rcases x with ⟨loc, st⟩
  dsimp only
  rcases loc with ⟨⟨b, hb⟩, vals⟩ | ⟨op, hin⟩
  · show _ ⊑ (interpretBlockCFG b vals st hb go).toOut
    rw [interpretBlockCFG_eq_bind']
    refine bStep_block L hr outRel_le b hb vals st _ _ fun op h vars hfo => ?_
    exact hF _ (L.blocks.first b hb op hfo)
  · show _ ⊑ (interpretOpChain op st hin go >>= kcfgF _).toOut
    refine bStep_op L hr outRel_le op hin hx st _ _ ?_ ?_ ?_ ?_
    · intro st' res; exact PartialOrder.rel_refl
    · intro st' args dest hd
      simp only [kcfgF, hd, ↓reduceDIte]
      exact hF _ trivial
    · intro st' args dest hd
      simp only [kcfgF, hd, ↓reduceDIte]; rfl
    · intro st' n hn hnx
      exact hF _ (L.blocks.next op hin n hx hnx)

/-- (a)'s chain of operations, with the blocks run by `F` below (b)'s loop, is below (b)'s loop. -/
theorem chain_le_loopO (F : (b : BlockPtr) → Array RuntimeValue → InterpreterState ctx →
      b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
    (hF : ∀ b vals st hb, (F b vals st hb).toOut ⊑
      loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) :
    ∀ (n : Nat) (op : OperationPtr) (st : InterpreterState ctx) (hin : op.InBounds ctx.raw),
      P op → op.idxInParentFromTail ctx.raw = n →
      (interpretOpChain op st hin go >>= kcfgF F).toOut ⊑
        loopO (bStep h ch I hr) (.inr ⟨op, hin⟩, st) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro op st hin hg hn
    rw [loopO_eq]
    refine bStep_op L hr outRel_ge op hin hg st _ _ ?_ ?_ ?_ ?_
    · intro st' res; exact PartialOrder.rel_refl
    · intro st' args dest hd
      simp only [kcfgF, hd, ↓reduceDIte]
      exact hF _ _ _ _
    · intro st' args dest hd
      simp only [kcfgF, hd, ↓reduceDIte]; rfl
    · intro st' m hm hnx
      exact ih _ (by grind) m st' hm (L.blocks.next op hin m hg hnx) rfl

/-- (a) is below (b)'s loop at the locations of the operations of `P`. -/
theorem aOut_le_loopO (x : Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx)
    (hx : GoodLoc P x.1) : aOut go x ⊑ loopO (bStep h ch I hr) x := by
  have hblk : ∀ b vals st hb, (interpretBlockCFG b vals st hb go).toOut ⊑
      loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st) := by
    refine interpretBlockCFG.fixpoint_induct go
      (fun F => ∀ b vals st hb, (F b vals st hb).toOut ⊑
        loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) ?_ ?_
    · refine admissible_pi_apply (β := fun b => Array RuntimeValue → InterpreterState ctx →
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun b fb => ∀ vals st hb, (fb vals st hb).toOut ⊑
          loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) fun b => ?_
      refine admissible_pi_apply (β := fun _ => InterpreterState ctx →
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun vals fv => ∀ st hb, (fv st hb).toOut ⊑
          loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) fun vals => ?_
      refine admissible_pi_apply (β := fun _ =>
          b.InBounds ctx.raw → Interp (InterpreterState ctx × Array RuntimeValue))
        (fun st fs => ∀ hb, (fs hb).toOut ⊑
          loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) fun st => ?_
      refine admissible_pi_apply (β := fun _ => Interp (InterpreterState ctx × Array RuntimeValue))
        (fun hb fh => fh.toOut ⊑ loopO (bStep h ch I hr) (.inl (⟨b, hb⟩, vals), st)) fun hb => ?_
      exact Interp.admissible_of_ub _ (Out.div_le _)
    · intro F hF b vals st hb
      dsimp only
      refine PartialOrder.rel_trans
        (y := (interpretBlock b vals st hb go >>= kcfgF (fun b v s h => F b v s h)).toOut)
        (Out.rel_iff.mpr (.inr (congrArg Interp.toOut ?e))) ?_
      · rcases interpretBlock b vals st hb go with _ | _ | ⟨st', act⟩
        · rfl
        · rfl
        · cases act <;> rfl
      rw [loopO_eq]
      refine bStep_block L hr outRel_ge b hb vals st _ _ fun op h vars hfo => ?_
      exact chain_le_loopO L hr (fun b v s h => F b v s h) hF _ op _ h (L.blocks.first b hb op hfo) rfl
  rcases x with ⟨⟨⟨b, hb⟩, vals⟩ | ⟨op, hin⟩, st⟩
  · exact hblk b vals st hb
  · exact chain_le_loopO L hr _ hblk _ op st hin hx rfl

/-- **(b)'s control-flow graph is (a)'s**, for every link of an opcode interpreter: the run of VeIR's
`CTree.interpretCFG` (under any handler of region calls) is the outcome of VeIR's
`interpretRegion`. -/
theorem TreeLink.interpretCFG (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (hin : region.InBounds ctx.raw) :
    runH (callH hr h) ch (Veir.CTree.interpretCFG I region values state hin) =
      (Veir.interpretRegion region values state hin go).toOut := by
  unfold Veir.CTree.interpretCFG Veir.interpretRegion
  split
  · rename_i fb hfb
    split
    · rename_i hfb2; rw [hfb] at hfb2; cases hfb2
    · rename_i fb2 hfb2
      rw [hfb] at hfb2; cases hfb2
      rw [runH_iter]
      have hstep : (fun j : Veir.CTree.interpretCFG.StateLocation ctx × InterpreterState ctx =>
          runH (callH hr h) ch ((fun x => match x with
            | (next, state) => Veir.CTree.interpretCFG.iter I next state) j)) =
              bStep h ch I hr := by
        funext j; rcases j with ⟨_, _⟩; rfl
      rw [hstep]
      exact Out.le_antisymm (loopO_bStep_le L hr (.inl (⟨fb, _⟩, values), state) trivial)
        (aOut_le_loopO L hr (.inl (⟨fb, _⟩, values), state) trivial)
  · rename_i hfb
    split
    · simp only [L.fail hr]; rfl
    · rename_i fb2 hfb2
      exact (hfb _ hfb2).elim

/-- **(b)'s region is (a)'s**: the run of VeIR's `CTree.interpretRegion` (the region calls tied by
`CTree.mrec`) is the outcome of VeIR's `interpretRegion`. -/
theorem TreeLink.interpretRegion (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (hin : region.InBounds ctx.raw) :
    runH h ch (Veir.CTree.interpretRegion I region values state hin) =
      (Veir.interpretRegion region values state hin go).toOut := by
  unfold Veir.CTree.interpretRegion
  rw [runH_mrec, knotO.eq_1]
  exact L.interpretCFG _ region values state hin

/-- **(b)'s function is (a)'s**: the run of VeIR's `CTree.interpretFunction` is the outcome of VeIR's
`interpretFunction`. Both run the body one frame deeper and pop the frame on return. -/
theorem TreeLink.interpretFunction {op : OperationPtr} {funcOp : FunctionOp ctx.raw op}
    (hf : FunctionOp.of? op ctx.raw = some funcOp) (values : Array RuntimeValue)
    (mem : MemoryState) (opIn : op.InBounds ctx.raw) :
    runH h ch (Veir.CTree.interpretFunction I op values mem opIn) =
      (Veir.interpretFunction funcOp values mem opIn go).toOut := by
  unfold Veir.CTree.interpretFunction Veir.interpretFunction
  simp only [hf]
  split
  · simp only [runH_veirFail' L.err ch]; rfl
  · rw [runH_bind, L.interpretRegion, Interp.toOut_bind]
    congr 1; funext sr
    rcases sr with ⟨st, res⟩
    simp only [runH_pure]; rfl

end CFG

/-! ## Without an oracle -/

section NoCalls

variable (hB : BlocksLlvmNC ctx) (G : (c : CallEIn) → Out (CallE c))
  (ch : (c : FreezeCIn) → FreezeC c)
include hB

/-- The link without an oracle: no operation is a call, so any `G` may answer the calls. -/
theorem treeLink_none : TreeLink ctx (HC G) ch opI none (GoodOpNC ctx) where
  err := (baseH_HC G).err
  blocks := hB
  op := by
    rintro hr op state hin ⟨o, hty, hne, hnc⟩
    rw [interpretOpWith_none]
    exact runH_interpretOp_llvm G hr ch op state hin o hty hne hnc

/-- **(b)'s control-flow graph is (a)'s**: for a context whose blocks hold LLVM operations other
than `llvm.freeze` and `llvm.call`, the run of VeIR's `CTree.interpretCFG` (under any handler of
region calls and of calls, and any resolver of choices) is the outcome of VeIR's `interpretRegion`
without a call oracle. -/
theorem runH_interpretCFG (hr : (i : RunRegionEIn ctx (InterpreterState ctx)) →
      Out (RunRegionE ctx (InterpreterState ctx) i))
    (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : region.InBounds ctx.raw) :
    runH (callH hr (HC G)) ch (Veir.CTree.interpretCFG opI region values state h) =
      (interpretRegion region values state h none).toOut :=
  (treeLink_none hB G ch).interpretCFG hr region values state h

/-- **(b)'s region is (a)'s**, without a call oracle. -/
theorem runH_interpretRegion (region : RegionPtr) (values : Array RuntimeValue)
    (state : InterpreterState ctx) (h : region.InBounds ctx.raw) :
    runH (HC G) ch (Veir.CTree.interpretRegion opI region values state h) =
      (interpretRegion region values state h none).toOut :=
  (treeLink_none hB G ch).interpretRegion region values state h

/-- **(b)'s function is (a)'s `interpretFunction`**, without a call oracle. -/
theorem runH_interpretFunction {op : OperationPtr} (opIn : op.InBounds ctx.raw)
    {funcOp : FunctionOp ctx.raw op} (hf : FunctionOp.of? op ctx.raw = some funcOp)
    (values : Array RuntimeValue) (mem : MemoryState) :
    runH (HC G) ch (Veir.CTree.interpretFunction opI op values mem opIn) =
      (interpretFunction funcOp values mem opIn none).toOut :=
  (treeLink_none hB G ch).interpretFunction hf values mem opIn

end NoCalls

end PureVeir.CTreeLink
