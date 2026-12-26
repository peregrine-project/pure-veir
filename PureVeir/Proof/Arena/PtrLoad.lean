module

public import PureVeir.Proof.Arena.Mem
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Pointer loads from words of the equal kind

`llvmLoad_ptr_poison`: a pointer load of bytes with a poison bit is poison. `load_ptr_clean`: a pointer
load from a word of the equal kind gives a value of the equal kind.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- Eight bytes are the bytes of a number. -/
theorem exists_leBytes8 (f : Nat → UInt8) : ∃ q, q < 2 ^ 64 ∧ ∀ i, i < 8 →
    UInt8.ofNat (q / 2 ^ (8 * i)) = f i := by
  refine ⟨(f 0).toNat + 2 ^ 8 * (f 1).toNat + 2 ^ 16 * (f 2).toNat + 2 ^ 24 * (f 3).toNat +
    2 ^ 32 * (f 4).toNat + 2 ^ 40 * (f 5).toNat + 2 ^ 48 * (f 6).toNat + 2 ^ 56 * (f 7).toNat, ?_, ?_⟩
  · have h0 := (f 0).toNat_lt; have h1 := (f 1).toNat_lt; have h2 := (f 2).toNat_lt
    have h3 := (f 3).toNat_lt; have h4 := (f 4).toNat_lt; have h5 := (f 5).toNat_lt
    have h6 := (f 6).toNat_lt; have h7 := (f 7).toNat_lt
    omega
  · intro i hi
    have h0 := (f 0).toNat_lt; have h1 := (f 1).toNat_lt; have h2 := (f 2).toNat_lt
    have h3 := (f 3).toNat_lt; have h4 := (f 4).toNat_lt; have h5 := (f 5).toNat_lt
    have h6 := (f 6).toNat_lt; have h7 := (f 7).toNat_lt
    apply UInt8.toNat_inj.mp
    rw [UInt8.toNat_ofNat']
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Eight bytes, one of them not zero, are not the bit vector zero. -/
theorem toBitVecLE_ne_zero (f : Nat → UInt8) {i : Nat} (hi : i < 8) (h : f i ≠ 0) :
    (⟨Array.ofFn fun (j : Fin (8 : UInt64).toNat) => f j.val⟩ : ByteArray).toBitVecLE 64 ≠ 0 := by
  obtain ⟨q, hq, hb⟩ := exists_leBytes8 f
  have e : (⟨Array.ofFn fun (j : Fin (8 : UInt64).toNat) => f j.val⟩ : ByteArray) =
      (UInt64.ofNat q).toByteArrayLE := by
    rw [← leBytes_eight_eq]
    congr 1
    apply Array.ext
    · simp
    · intro j h1 h2
      have hj : j < 8 := by simpa using h2
      simp only [Array.getElem_ofFn, List.getElem_toArray, leBytes_getElem, hb j hj]
  rw [e, UInt64.toBitVecLE_toByteArrayLE]
  intro h0
  apply h
  have : q = 0 := by
    have := congrArg BitVec.toNat h0
    simpa [Nat.mod_eq_of_lt hq] using this
  rw [← hb i hi, this]; simp

variable {m : MemoryState} {p : Pointer}

/-- A pointer load of bytes with a poison bit. -/
theorem llvmLoad_ptr_poison {ty : TypeAttr} {pa : LLVM.PointerType} (hty : ty.val = .llvmPointerType pa)
    (hp : p ≠ .null) (hc : m.checkAccess p 8 = .ok ()) {i : Nat} (hi : i < 8)
    (h : (m.byte (p.address + i.toUInt64)).poison ≠ 0) : m.llvmLoad p ty = .ok (.addr .poison) := by
  have hne := toBitVecLE_ne_zero (fun j => (m.byte (p.address + j.toUInt64)).poison) hi h
  unfold MemoryState.llvmLoad
  simp only [hp, ite_false]
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false,
    MemoryState.loadPoison, MemoryState.load]
  rw [show ((64 / 8 : Nat).toUInt64) = 8 from rfl, hc]
  simp only [Interp.bind_ok, Interp.pure_eq, MemoryState.ptrOfByte]
  rw [if_neg hne]

variable {M : W → MemoryState}

/-- **A pointer load from a word of the equal kind.** -/
theorem load_ptr_clean {c : Cell} (hA : Acc M m c) {ty : TypeAttr} {pa : LLVM.PointerType}
    (hty : ty.val = .llvmPointerType pa) {off : Nat} (ho : off + 8 ≤ c.n)
    (hcl : ∀ i, i < 8 → CleanB M m c (off + i)) :
    ∃ x u : LLVM.Ptr, (∀ w, (M w).llvmLoad (ptrAt (c.base w + off)) ty = .ok (.addr x)) ∧
      m.llvmLoad (ptrAt (c.y + off)) ty = .ok (.addr u) ∧ VLe (.addr x) (.addr u) := by
  have hnM : ∀ w, ptrAt (c.base w + off) ≠ .null := fun w => by
    have := hA.posb w; exact ptrAt_ne (by omega) (by omega)
  have hnA : ptrAt (c.y + off) ≠ .null := by have := hA.posy; exact ptrAt_ne (by omega) (by omega)
  have hcM : ∀ w, (M w).checkAccess (ptrAt (c.base w + off)) 8 = .ok () :=
    fun w => hA.checkM (k := 8) ho (by decide) w
  have hcA : m.checkAccess (ptrAt (c.y + off)) 8 = .ok () := hA.checkA (k := 8) ho (by decide)
  obtain ⟨u, hu⟩ := llvmLoad_ptr_ok hty hnA hcA
  by_cases hp : ∃ i, i < 8 ∧ ((M none).byte (UInt64.ofNat (c.base none + (off + i)))).poison ≠ 0
  · obtain ⟨i, hi, hp⟩ := hp
    refine ⟨.poison, u, fun w => ?_, hu, .inr (.inr ⟨u, rfl, rfl⟩)⟩
    refine llvmLoad_ptr_poison hty (hnM w) (hcM w) hi ?_
    obtain ⟨x, hx, -⟩ := hcl i hi
    rw [ptrAt_add', Nat.add_assoc, hx w, ← hx none]; exact hp
  · refine ⟨u, u, fun w => ?_, hu, .inl rfl⟩
    rw [← hu]
    refine llvmLoad_shift_ptr hty (hnM w) hnA (hcM w) hcA fun i hi => ?_
    obtain ⟨x, hx, hy⟩ := hcl i hi
    rw [ptrAt_add', ptrAt_add', Nat.add_assoc, Nat.add_assoc, hx w]
    refine (hy (Classical.not_not.1 fun h0 => hp ⟨i, hi, ?_⟩)).symm
    rw [hx none]; exact h0

end PureVeir.Proof.Arena
