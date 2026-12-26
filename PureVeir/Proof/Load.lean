module

public import PureVeir.Proof.Alloc
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.Pointer.Basic

/-!
# Loads against the heap predicates

`llvmLoad` of a pointer from `PtrAt`/`WordAt` bytes, and of an `i16` from `HalfAt` bytes, return
the stored value (`llvmLoad_ptr_of_wordAt`, `llvmLoad_i16_of_halfAt`). The types are parameters
with the shape that `llvmLoad` dispatches on, as in VeIR's load/store lemmas.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

theorem HeapHolds.holds {m : MemoryState} {a n : Nat} (h : HeapHolds m a n) :
    ∃ o ∈ m.objects, o.live = true ∧ o.holds (ptrAt a).address n := by
  obtain ⟨o, ho, hl, -, h1, h2, h3⟩ := h
  refine ⟨o, ho, hl, ?_⟩
  simp only [MemoryObject.holds, decide_eq_true_eq]
  rw [ptrAt_address (by omega)]; omega

theorem checkAccess_of_heapHolds {m : MemoryState} {a n : Nat} (h : HeapHolds m a n)
    (hn : n < 2 ^ 64) : m.checkAccess (ptrAt a) (UInt64.ofNat n) = .ok () := by
  obtain ⟨o, ho, hl, hh⟩ := h.holds
  exact MemoryState.checkAccess_ok_of_holds ho hl (by rw [UInt64.toNat_ofNat_of_lt' hn]; exact hh)

/-- The bytes and poison masks that `load` and `loadPoison` read from `BytesAt` bytes. -/
theorem load_of_bytesAt {m : MemoryState} {a : Nat} {bs : List UInt8} (hb : BytesAt m a bs)
    (hn : bs.length < 2 ^ 64) :
    m.load (ptrAt a) (UInt64.ofNat bs.length) = .ok ⟨bs.toArray⟩ ∧
      m.loadPoison (ptrAt a) (UInt64.ofNat bs.length) =
        .ok ⟨(List.replicate bs.length (0 : UInt8)).toArray⟩ := by
  have hc := checkAccess_of_heapHolds hb.1 hn
  have hlt := hb.1.lt
  have hlen : (UInt64.ofNat bs.length).toNat = bs.length := UInt64.toNat_ofNat_of_lt' hn
  have hbyte : ∀ (i : Nat) (hi : i < bs.length),
      m.byte ((ptrAt a).address + i.toUInt64) = ⟨bs[i], 0⟩ := fun i hi => by
    rw [ptrAt_add (by omega)]; exact hb.2 i hi
  constructor
  · simp only [MemoryState.load, hc, Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq,
      ByteArray.mk.injEq]
    apply Array.ext
    · simp [hlen]
    · intro i h1 h2
      simp only [Array.getElem_ofFn, List.getElem_toArray]
      rw [hbyte i (by simpa using h2)]
  · simp only [MemoryState.loadPoison, hc, Interp.bind_ok, Interp.pure_eq, Interp.ok.injEq,
      ByteArray.mk.injEq]
    apply Array.ext
    · simp [hlen]
    · intro i h1 h2
      simp only [Array.getElem_ofFn, List.getElem_toArray]
      rw [hbyte i (by simp [hlen] at h1; exact h1)]
      simp

theorem leBytes_eight_eq (q : Nat) :
    (⟨(leBytes 8 q).toArray⟩ : ByteArray) = (UInt64.ofNat q).toByteArrayLE := by
  have hsz : (UInt64.ofNat q).toByteArrayLE.size = 8 := uint64_toByteArrayLE_size _
  rw [← ByteArray.mk_ofFn_getElem! (UInt64.ofNat q).toByteArrayLE 8 hsz]
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_ofFn, List.getElem_toArray]
    have hi : i < 8 := by simpa using h1
    rw [leBytes_getElem, uint64_toByteArrayLE_getElem! _ hi]
    apply UInt8.toNat_inj.mp
    simp only [UInt8.toNat_ofNat', UInt64.toNat_ofNat']
    have h : 2 ^ 64 = 2 ^ (8 * i) * 2 ^ (64 - 8 * i) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
    exact Nat.pow_dvd_pow 2 (by omega)

theorem replicate_eight_eq :
    (⟨(List.replicate 8 (0 : UInt8)).toArray⟩ : ByteArray) = (0 : UInt64).toByteArrayLE := by
  decide

/-- A pointer load from the 8 bytes of `q`. -/
theorem llvmLoad_ptr_of_wordAt {m : MemoryState} {a q : Nat} (hw : WordAt m a q) (ha : a ≠ 0)
    {ty : TypeAttr} {pa : LLVM.PointerType} (hty : ty.val = .llvmPointerType pa) :
    m.llvmLoad (ptrAt a) ty = .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := by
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
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  rw [show ((64 / 8 : Nat).toUInt64) = UInt64.ofNat 8 from rfl, hl, hp, leBytes_eight_eq,
    replicate_eight_eq]
  simp only [Interp.bind_ok, Interp.pure_eq, UInt64.toBitVecLE_toByteArrayLE]
  simp [MemoryState.ptrOfByte, MemoryState.decode, Data.LLVM.Byte.toUInt64]
  congr
  have : q < 2 ^ 64 := by simpa using hq
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_and, UInt64.toNat_ofNat']
  rw [show UInt64.toNat (OfNat.ofNat 18446744073709551615) = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

/-- An `i16` load from the 2 bytes of `w`. -/
theorem llvmLoad_i16_of_halfAt {m : MemoryState} {a w : Nat} (hw : HalfAt m a w) (ha : a ≠ 0)
    {ty : TypeAttr} {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨16, sg⟩) :
    m.llvmLoad (ptrAt a) ty = .ok (.int 16 (.val (BitVec.ofNat 16 w))) := by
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
  rw [show (2 : UInt64) = UInt64.ofNat 2 from rfl, hl,
    MemoryState.hasPoison_of_zero hp (fun j hj => by
      simp only [ByteArray.size, List.size_toArray, List.length_replicate] at hj
      rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> rfl)]
  simp only [Interp.bind_ok, Bool.false_eq_true, ite_false, Interp.pure_eq, Interp.ok.injEq,
    RuntimeValue.int.injEq, heq_eq_eq, true_and]
  have h0 : (leBytes 2 w)[0]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 16 w).extractLsb' (8 * 0) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have h1 : (leBytes 2 w)[1]'(by simp) = UInt8.ofBitVec ((BitVec.ofNat 16 w).extractLsb' (8 * 1) 8) := by
    rw [leBytes_getElem, uint8_ofBitVec_extract_ofNat w (by omega)]
  have hl2 : (leBytes 2 w).toArray = #[(leBytes 2 w)[0]'(by simp), (leBytes 2 w)[1]'(by simp)] := by
    apply Array.ext <;> simp
    intro i h1 h2; rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> rfl
  rw [hl2, ByteArray.toBitVecLE_two, h0, h1]
  simp only [UInt8.toBitVec_ofBitVec, Nat.mul_zero, Nat.mul_one]
  congr 1
  exact BitVec.bytes_roundtrip16 _

end PureVeir.Proof
