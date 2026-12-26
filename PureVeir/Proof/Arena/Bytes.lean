module

public import PureVeir.Proof.Arena.Rel
public import PureVeir.Proof.Memcpy
public import PureVeir.Proof.NoUB
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Loads at different addresses

A load depends only on the bytes that it reads. `llvmLoad_shift_int`, `llvmLoad_shift_ptr`: loads of
equal bytes at two addresses of two memories have equal results. `llvmLoad_int_poison`,
`llvmLoad_ptr_poison`: a load of bytes with a poison bit is poison.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {m m' : MemoryState} {p p' : Pointer}

theorem load_shift {n : UInt64} (hc : m.checkAccess p n = .ok ()) (hc' : m'.checkAccess p' n = .ok ())
    (h : ∀ i, i < n.toNat → m.byte (p.address + i.toUInt64) = m'.byte (p'.address + i.toUInt64)) :
    m.load p n = m'.load p' n ∧ m.loadPoison p n = m'.loadPoison p' n := by
  constructor
  · unfold MemoryState.load
    rw [hc, hc']
    simp only [Interp.bind_ok]
    congr 3; funext i; rw [h i.1 i.2]
  · unfold MemoryState.loadPoison
    rw [hc, hc']
    simp only [Interp.bind_ok]
    congr 3; funext i; rw [h i.1 i.2]

theorem hasPoison_shift {n : UInt64} (hc : m.checkAccess p n = .ok ())
    (hc' : m'.checkAccess p' n = .ok ())
    (h : ∀ i, i < n.toNat → m.byte (p.address + i.toUInt64) = m'.byte (p'.address + i.toUInt64)) :
    m.hasPoison p n = m'.hasPoison p' n := by
  unfold MemoryState.hasPoison
  rw [(load_shift hc hc' h).2]

/-- Integer loads of equal bytes. -/
theorem llvmLoad_shift_int {ty : TypeAttr} {w : Nat} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨w, sg⟩) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hp : p ≠ .null) (hp' : p' ≠ .null) (hc : m.checkAccess p (w / 8).toUInt64 = .ok ())
    (hc' : m'.checkAccess p' (w / 8).toUInt64 = .ok ())
    (h : ∀ i, i < w / 8 → m.byte (p.address + i.toUInt64) = m'.byte (p'.address + i.toUInt64)) :
    m.llvmLoad p ty = m'.llvmLoad p' ty := by
  have h' : ∀ i, i < (w / 8).toUInt64.toNat →
      m.byte (p.address + i.toUInt64) = m'.byte (p'.address + i.toUInt64) := by
    intro i hi; apply h
    rcases hw with rfl | rfl | rfl | rfl <;> exact hi
  have h1 := load_shift hc hc' h'
  have h2 := hasPoison_shift hc hc' h'
  unfold MemoryState.llvmLoad
  simp only [hp, hp', ite_false]
  rw [hty]
  rcases hw with rfl | rfl | rfl | rfl
  · exact (by simp only; rw [show (1 : UInt64) = (8 / 8 : Nat).toUInt64 from rfl, h1.1, h2])
  · exact (by simp only; rw [show (2 : UInt64) = (16 / 8 : Nat).toUInt64 from rfl, h1.1, h2])
  · exact (by simp only; rw [show (4 : UInt64) = (32 / 8 : Nat).toUInt64 from rfl, h1.1, h2])
  · exact (by simp only; rw [show (8 : UInt64) = (64 / 8 : Nat).toUInt64 from rfl, h1.1, h2])

/-- Pointer loads of equal bytes. -/
theorem llvmLoad_shift_ptr {ty : TypeAttr} {pa : LLVM.PointerType} (hty : ty.val = .llvmPointerType pa)
    (hp : p ≠ .null) (hp' : p' ≠ .null) (hc : m.checkAccess p 8 = .ok ())
    (hc' : m'.checkAccess p' 8 = .ok ())
    (h : ∀ i, i < 8 → m.byte (p.address + i.toUInt64) = m'.byte (p'.address + i.toUInt64)) :
    m.llvmLoad p ty = m'.llvmLoad p' ty := by
  have h1 := load_shift hc hc' h
  unfold MemoryState.llvmLoad
  simp only [hp, hp', ite_false]
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  rw [show ((64 / 8 : Nat).toUInt64) = 8 from rfl, h1.1, h1.2]
  rfl

/-- The loop of `hasPoison`. -/
theorem poison_loop (a : ByteArray) : ∀ (i : Nat) (h : i ≤ a.size),
    (∃ j, a.size - i ≤ j ∧ ∃ hj : j < a.size, a[j] ≠ 0) →
    ByteArray.forIn.loop (m := Interp) a
      (fun b r => if b ≠ 0 then Interp.ok (ForInStep.done true) else Interp.ok (ForInStep.yield r)) i h false =
      Interp.ok true
  | 0, h, ⟨j, h1, h2, _⟩ => by omega
  | i + 1, h, ⟨j, h1, h2, h3⟩ => by
    unfold ByteArray.forIn.loop
    by_cases h0 : a[a.size - 1 - i]'(by omega) = 0
    · simp only [h0, ne_eq, not_true_eq_false, ite_false, Interp.bind_ok]
      apply poison_loop a i (by omega)
      refine ⟨j, ?_, h2, h3⟩
      rcases Nat.lt_or_ge j (a.size - i) with h4 | h4
      · exfalso
        have : j = a.size - 1 - i := by omega
        subst this; exact h3 h0
      · exact h4
    · simp only [ne_eq, h0, not_false_eq_true, ite_true, Interp.bind_ok]
      rfl

/-- A poison bit in the range makes `hasPoison` true. -/
theorem hasPoison_true {n : UInt64} (hc : m.checkAccess p n = .ok ()) {i : Nat} (hi : i < n.toNat)
    (h : (m.byte (p.address + i.toUInt64)).poison ≠ 0) : m.hasPoison p n = .ok true := by
  unfold MemoryState.hasPoison MemoryState.loadPoison
  rw [hc]
  simp only [Interp.bind_ok, Interp.pure_eq]
  have := poison_loop ⟨Array.ofFn fun (i : Fin n.toNat) => (m.byte (p.address + i.val.toUInt64)).poison⟩
    _ (Nat.le_refl _) ⟨i, by omega, by simpa [ByteArray.size] using hi, by
      simpa [ByteArray.getElem_eq_getElem_data] using h⟩
  simp only [ForIn.forIn, ByteArray.forIn]
  rw [this]
  rfl

/-- An integer load of bytes with a poison bit. -/
theorem llvmLoad_int_poison {ty : TypeAttr} {w : Nat} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨w, sg⟩) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hp : p ≠ .null) (hc : m.checkAccess p (w / 8).toUInt64 = .ok ()) {i : Nat} (hi : i < w / 8)
    (h : (m.byte (p.address + i.toUInt64)).poison ≠ 0) : m.llvmLoad p ty = .ok (.int w .poison) := by
  have hi' : i < (w / 8).toUInt64.toNat := by
    rcases hw with rfl | rfl | rfl | rfl <;> exact hi
  have h2 := hasPoison_true hc hi' h
  have h1 : ∃ b, m.load p (w / 8).toUInt64 = .ok b := by
    unfold MemoryState.load; rw [hc]; exact ⟨_, rfl⟩
  obtain ⟨b, h1⟩ := h1
  unfold MemoryState.llvmLoad
  simp only [hp, ite_false]
  rw [hty]
  rcases hw with rfl | rfl | rfl | rfl
  · simp only; rw [show (1 : UInt64) = (8 / 8 : Nat).toUInt64 from rfl, h1, h2]; rfl
  · simp only; rw [show (2 : UInt64) = (16 / 8 : Nat).toUInt64 from rfl, h1, h2]; rfl
  · simp only; rw [show (4 : UInt64) = (32 / 8 : Nat).toUInt64 from rfl, h1, h2]; rfl
  · simp only; rw [show (8 : UInt64) = (64 / 8 : Nat).toUInt64 from rfl, h1, h2]; rfl

/-- An integer load whose accesses are allowed returns an integer of the width. -/
theorem llvmLoad_int_ok {ty : TypeAttr} {w : Nat} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨w, sg⟩) (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hp : p ≠ .null) (hc : m.checkAccess p (w / 8).toUInt64 = .ok ()) :
    ∃ v : LLVM.Int w, m.llvmLoad p ty = .ok (.int w v) := by
  have h1 : ∃ b, m.load p (w / 8).toUInt64 = .ok b := by
    unfold MemoryState.load; rw [hc]; exact ⟨_, rfl⟩
  have h2 : ∃ b, m.hasPoison p (w / 8).toUInt64 = .ok b := by
    by_cases h : ∃ i, i < (w / 8).toUInt64.toNat ∧ (m.byte (p.address + i.toUInt64)).poison ≠ 0
    · obtain ⟨i, hi, h⟩ := h; exact ⟨_, hasPoison_true hc hi h⟩
    · refine ⟨false, MemoryState.hasPoison_of_zero (mask := ⟨Array.ofFn fun
        (i : Fin (w / 8).toUInt64.toNat) => (m.byte (p.address + i.val.toUInt64)).poison⟩) ?_ ?_⟩
      · unfold MemoryState.loadPoison; rw [hc]; rfl
      · intro j hj
        have hj' : j < (w / 8).toUInt64.toNat := by simpa [ByteArray.size] using hj
        have := Classical.not_not.1 fun h0 => h ⟨j, hj', h0⟩
        simpa [ByteArray.getElem_eq_getElem_data] using this
  obtain ⟨b, h1⟩ := h1
  obtain ⟨c, h2⟩ := h2
  unfold MemoryState.llvmLoad
  simp only [hp, ite_false]
  rw [hty]
  rcases hw with rfl | rfl | rfl | rfl
  · simp only; rw [show (1 : UInt64) = (8 / 8 : Nat).toUInt64 from rfl, h1, h2]
    cases c <;> exact ⟨_, rfl⟩
  · simp only; rw [show (2 : UInt64) = (16 / 8 : Nat).toUInt64 from rfl, h1, h2]
    cases c <;> exact ⟨_, rfl⟩
  · simp only; rw [show (4 : UInt64) = (32 / 8 : Nat).toUInt64 from rfl, h1, h2]
    cases c <;> exact ⟨_, rfl⟩
  · simp only; rw [show (8 : UInt64) = (64 / 8 : Nat).toUInt64 from rfl, h1, h2]
    cases c <;> exact ⟨_, rfl⟩

end PureVeir.Proof.Arena
