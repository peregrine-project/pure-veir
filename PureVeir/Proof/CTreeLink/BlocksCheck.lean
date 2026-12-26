module

public import PureVeir.Proof.CTreeLink.VeirCFG

/-!
# A check of `BlocksLlvm`

`BlocksLlvm ctx` (`VeirCFG.lean`), the hypothesis of the link of VeIR's own choice-tree
interpreter to the route's interpreter, asks the first operation of every block and the next
operation of every such operation to be an LLVM operation other than `llvm.freeze`. `blocksLlvmB`
decides a sufficient condition on the context: the first operation of every block of the context
is such an operation, and so is the next operation of every such operation of the context.
`blocksLlvm_of_check`: the check gives `BlocksLlvm`.
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Veir

/-- An LLVM operation other than `llvm.freeze`, decided. -/
def goodOpB (ctx : WfIRContext OpCode) (op : OperationPtr) : Bool :=
  match op.getOpType! ctx.raw with
  | .llvm o => decide (o ≠ .freeze)
  | _ => false

theorem goodOp_of_goodOpB {ctx : WfIRContext OpCode} {op : OperationPtr}
    (h : goodOpB ctx op = true) : GoodOp ctx op := by
  unfold goodOpB at h
  split at h
  · rename_i o ho
    exact ⟨o, ho, of_decide_eq_true h⟩
  · cases h

/-- **The check**: over the blocks and the operations of the context. -/
def blocksLlvmB (ctx : WfIRContext OpCode) : Bool :=
  ctx.raw.blocks.keys.all (fun b => match b.getFirstOp! ctx.raw with
    | none => true
    | some op => goodOpB ctx op) &&
  ctx.raw.operations.keys.all (fun op => !goodOpB ctx op || match op.getNextOp! ctx.raw with
    | none => true
    | some n => goodOpB ctx n)

/-- The check gives `BlocksLlvm`. -/
theorem blocksLlvm_of_check {ctx : WfIRContext OpCode} (h : blocksLlvmB ctx = true) :
    BlocksLlvm ctx := by
  unfold blocksLlvmB at h
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at h
  obtain ⟨hb, ho⟩ := h
  refine ⟨fun b hin op hop => ?_, fun op hin n hg hn => ?_⟩
  · have hk : b ∈ ctx.raw.blocks.keys := Std.HashMap.mem_keys.mpr (BlockPtr.inBounds_def.mp hin)
    have := hb b hk
    rw [BlockPtr.getFirstOp!_eq_getFirstOp hin, hop] at this
    exact goodOp_of_goodOpB this
  · have hk : op ∈ ctx.raw.operations.keys := Std.HashMap.mem_keys.mpr (OperationPtr.inBounds_def.mp hin)
    have := ho op hk
    obtain ⟨o, hty, hne⟩ := hg
    have hgb : goodOpB ctx op = true := by
      unfold goodOpB; rw [hty]; exact decide_eq_true hne
    rw [hgb, OperationPtr.getNextOp!_eq_getNextOp hin, hn] at this
    exact goodOp_of_goodOpB (by simpa using this)

end PureVeir.CTreeLink
