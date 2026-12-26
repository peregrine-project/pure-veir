module

public import PureVeir.Proof.ScalarLoad
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic


/-! An `i32` load from the 4 bytes of a scalar field. -/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data

/-- An `i32` load from the 4 bytes of `w`. -/
theorem llvmLoad_i32_of_scalarAt {m : MemoryState} {a w : Nat} (hw : ScalarAt m a 4 w) (ha : a ≠ 0)
    {ty : TypeAttr} {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨32, sg⟩) :
    m.llvmLoad (ptrAt a) ty = .ok (.int 32 (.val (BitVec.ofNat 32 w))) := by
  obtain ⟨hq, hb⟩ := hw
  have hlt := hb.1.lt
  have hnull : ptrAt a ≠ .null := by
    intro h
    have := congrArg (fun p : Pointer => p.address.toNat) h
    simp only [Pointer.null] at this
    rw [ptrAt_address (by simp at hlt; omega)] at this
    exact ha (by simpa using this)
  obtain ⟨hl, hp⟩ := load_of_bytesAt hb (by simp)
  simp only [leBytes_length] at hl hp
  unfold MemoryState.llvmLoad
  simp only [hnull, ite_false]
  rw [hty]
  simp only
  rw [show (4 : UInt64) = UInt64.ofNat 4 from rfl, hl,
    MemoryState.hasPoison_of_zero hp (fun j hj => by
      simp only [ByteArray.size, List.size_toArray, List.length_replicate] at hj
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;> rfl)]
  simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, Interp.ok.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, true_and]
  have h0 : (leBytes 4 w)[0]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 32 w).extractLsb' (8 * 0) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have h1 : (leBytes 4 w)[1]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 32 w).extractLsb' (8 * 1) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have h2 : (leBytes 4 w)[2]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 32 w).extractLsb' (8 * 2) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have h3 : (leBytes 4 w)[3]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 32 w).extractLsb' (8 * 3) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have hl4 : (leBytes 4 w).toArray = #[(leBytes 4 w)[0]'(by simp), (leBytes 4 w)[1]'(by simp),
      (leBytes 4 w)[2]'(by simp), (leBytes 4 w)[3]'(by simp)] := by
    apply Array.ext <;> simp
    intro i h1 h2; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  rw [hl4, ByteArray.toBitVecLE_four, h0, h1, h2, h3]
  simp only [UInt8.toBitVec_ofBitVec, Nat.mul_zero, Nat.mul_one]
  congr 1
  exact BitVec.bytes_roundtrip32 _

end PureVeir.Proof
