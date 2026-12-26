module

public import PureVeir.Proof.InlineDec.Knot
import all Veir.Interpreter.Memory
public import Veir.Dialects.LLVM.Module
import all Veir.Dialects.LLVM.Module

/-!
# `NLA` holds where a run starts

The premise `NLA m` of `inlineDec_refines`, `knotRC_inl` and `callSpecCB_inl` holds on every memory
without frame objects (`NLA.of_noFrame`), in particular on the memory of a module that VeIR's harness
starts from (`MemoryState.ofModule`: one object per function and global, none with a frame,
`nla_ofModule`); every level of the knot keeps it (`knotRC_nla`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem NLA.of_noFrame {m : MemoryState} (h : ∀ o ∈ m.objects, o.frame = none) : NLA m :=
  fun o ho k hk _ => by rw [h o ho] at hk; cases hk

theorem noFrame_addSymbol {m : MemoryState} (h : ∀ o ∈ m.objects, o.frame = none) (s : ByteArray)
    (n : Nat) : ∀ o ∈ (m.addSymbol s n).objects, o.frame = none := by
  intro o ho
  simp only [MemoryState.addSymbol, Array.mem_push] at ho
  rcases ho with ho | rfl
  · exact h o ho
  · rfl

theorem noFrame_fillBytes {m : MemoryState} (h : ∀ o ∈ m.objects, o.frame = none) (b : UInt64)
    (init : ByteArray) : ∀ o ∈ (m.fillBytes b init).objects, o.frame = none := by
  unfold MemoryState.fillBytes
  exact h

/-- **The memory of a module has `NLA`.** -/
theorem nla_ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (heapLimit : Nat) :
    NLA (MemoryState.ofModule M heapLimit) := by
  apply NLA.of_noFrame
  unfold MemoryState.ofModule
  have h0 : ∀ o ∈ ({ MemoryState.empty with heapLimit } : MemoryState).objects, o.frame = none := by
    intro o ho
    simp [MemoryState.empty] at ho
    rw [ho]
  have h1 : ∀ (ks : List ByteArray) (m : MemoryState), (∀ o ∈ m.objects, o.frame = none) →
      ∀ o ∈ (ks.foldl (fun m s => m.addSymbol s 0) m).objects, o.frame = none := by
    intro ks
    induction ks with
    | nil => intro m h; exact h
    | cons k ks ih => intro m h; exact ih _ (noFrame_addSymbol h k 0)
  have h2 : ∀ (gs : List (ByteArray × ByteArray)) (m : MemoryState), (∀ o ∈ m.objects, o.frame = none) →
      ∀ o ∈ (gs.foldl (fun m g =>
        (m.addSymbol g.1 g.2.size).fillBytes m.nextBase.toUInt64 g.2) m).objects,
        o.frame = none := by
    intro gs
    induction gs with
    | nil => intro m h; exact h
    | cons g gs ih =>
      intro m h
      exact ih _ (noFrame_fillBytes (noFrame_addSymbol h g.1 _) _ _)
  exact h2 _ _ (h1 _ _ h0)

end PureVeir.Proof
