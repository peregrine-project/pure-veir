module

public import PureVeir.Proof.Load
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.IR.Attribute
import all Veir.Data.Pointer.Basic

/-!
# Integer loads from scalar fields

`i8`, `i32` and `i64` loads of the bytes of a `ScalarAt` (the run-time model development has `i16` and pointers).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

theorem ptrAt_ne_null' {m : MemoryState} {a : Nat} {bs : List UInt8} (hb : BytesAt m a bs)
    (ha : a ≠ 0) : ptrAt a ≠ .null := by
  have hlt := hb.1.lt
  intro h
  have := congrArg (fun p : Pointer => p.address.toNat) h
  simp only [Pointer.null] at this
  rw [ptrAt_address (by omega)] at this
  exact ha (by simpa using this)

/-- An `i64` load from the 8 bytes of `w`. -/
theorem llvmLoad_i64_of_wordAt {m : MemoryState} {a w : Nat} (hw : WordAt m a w) (ha : a ≠ 0)
    {ty : TypeAttr} {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨64, sg⟩) :
    m.llvmLoad (ptrAt a) ty = .ok (.int 64 (.val (BitVec.ofNat 64 w))) := by
  obtain ⟨hq, hb⟩ := hw
  have hnull := ptrAt_ne_null' hb ha
  obtain ⟨hl, hp⟩ := load_of_bytesAt hb (by simp)
  simp only [leBytes_length] at hl hp
  unfold MemoryState.llvmLoad
  simp only [hnull, ite_false]
  rw [hty]
  simp only
  rw [show (8 : UInt64) = UInt64.ofNat 8 from rfl, hl,
    MemoryState.hasPoison_of_zero hp (fun j hj => by
      simp only [ByteArray.size, List.size_toArray, List.length_replicate] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl)]
  simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, Interp.ok.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, true_and]
  rw [leBytes_eight_eq, UInt64.toUInt64LE_toByteArrayLE]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt64.toNat_ofNat']
  simp at hq; omega

/-- An `i8` load from the byte of `w`. -/
theorem llvmLoad_i8_of_scalarAt {m : MemoryState} {a w : Nat} (hw : ScalarAt m a 1 w)
    (ha : a ≠ 0) {ty : TypeAttr} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨8, sg⟩) :
    m.llvmLoad (ptrAt a) ty = .ok (.int 8 (.val (BitVec.ofNat 8 w))) := by
  obtain ⟨hq, hb⟩ := hw
  have hnull := ptrAt_ne_null' hb ha
  obtain ⟨hl, hp⟩ := load_of_bytesAt hb (by simp)
  simp only [leBytes_length] at hl hp
  unfold MemoryState.llvmLoad
  simp only [hnull, ite_false]
  rw [hty]
  simp only
  rw [show (1 : UInt64) = UInt64.ofNat 1 from rfl, hl,
    MemoryState.hasPoison_of_zero hp (fun j hj => by
      simp only [ByteArray.size, List.size_toArray, List.length_replicate] at hj
      rcases (by omega : j = 0) with rfl; rfl)]
  simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, Interp.ok.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, true_and]
  have h0 : ({ data := (leBytes 1 w).toArray } : ByteArray)[0]! = UInt8.ofNat w := by
    simp [leBytes]; rfl
  rw [h0]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, UInt8.toNat_ofNat', Nat.cast]
  simp at hq ⊢

end PureVeir.Proof
