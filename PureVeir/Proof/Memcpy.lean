module

public import PureVeir.Proof.Load
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Std.Data.ByteSlice
import all Init.Data.ByteArray.Extra
import all Veir.Data.LLVM.Byte.Basic
import all Veir.IR.Attribute
import all Veir.Data.Pointer.Basic

/-!
# `llvm.intr.memcpy` on clean bytes

`MemoryState.memcpy` is a loop of `b8` loads and stores (`copyLoop`, `memcpy_eq`). A copy of a
byte without poison bit writes the same byte (`copyLoop_spec`); the bytes outside the destination
are kept. Used for the copy of the closure (`partial` branch of `pg_apply_1`) and of its fixed
arguments (`full` branch).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

/-- The loop of `memcpy` over the offsets `l`. -/
def copyLoop (dst src : Pointer) : List Nat → MemoryState → Interp MemoryState
  | [], m => .ok m
  | i :: is, m => do
    let v ← m.llvmLoad (src.addBytes i) byte8Type
    let m ← m.llvmStore (dst.addBytes i) v
    copyLoop dst src is m

theorem forIn_copy (dst src : Pointer) : ∀ (l : List Nat) (m : MemoryState),
    forIn l m (fun i r => do
      let v ← r.llvmLoad (src.addBytes i) byte8Type
      let r ← r.llvmStore (dst.addBytes i) v
      Interp.ok (ForInStep.yield r)) = copyLoop dst src l m
  | [], m => rfl
  | i :: is, m => by
    simp only [List.forIn_cons, copyLoop]
    cases m.llvmLoad (src.addBytes i) byte8Type with
    | fail _ => rfl
    | ub _ => rfl
    | ok v =>
      simp only [Interp.bind_ok]
      cases m.llvmStore (dst.addBytes i) v with
      | fail _ => rfl
      | ub _ => rfl
      | ok m1 => simp only [Interp.bind_ok]; exact forIn_copy dst src is m1

/-- `memcpy` without forbidden overlap is `copyLoop` over `0, …, len - 1`. -/
theorem memcpy_eq (m : MemoryState) (dst src : Pointer) (len : Nat)
    (hov : ¬(dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len)) :
    m.memcpy dst src len = copyLoop dst src (List.range' 0 len) m := by
  unfold MemoryState.memcpy
  simp only [hov, ite_false, Std.Legacy.Range.forIn_eq_forIn_range', Interp.pure_eq,
    Interp.bind_ok]
  rw [show ∀ x : Interp MemoryState, (x >>= fun s => Interp.ok s) = x from
    fun x => by cases x <;> rfl]
  rw [forIn_copy]
  simp [Std.Legacy.Range.size]

theorem toBitVecLE_one (b : UInt8) : (ByteArray.mk #[b]).toBitVecLE 8 = b.toBitVec := by
  have hs : ({ data := #[b] } : ByteArray).size = 1 := rfl
  simp only [ByteArray.toBitVecLE, ByteSlice.foldr, ByteSlice.foldrM, Id.run]
  rw [ByteSlice.foldrM.loop]
  simp [ByteArray.toByteSlice, ByteSlice.size, hs, ByteSlice.start, ByteSlice.stop]
  rw [ByteSlice.foldrM.loop]
  simp [ByteSlice.size, ByteSlice.start, ByteSlice.stop, GetElem.getElem, ByteSlice.get,
    ByteSlice.byteArray]
  rfl

/-- A `b8` load of a byte without poison bit. -/
theorem llvmLoad_b8_clean {m : MemoryState} {p : Pointer} {v : UInt8}
    (hb : m.byte p.address = ⟨v, 0⟩) {r : RuntimeValue}
    (h : m.llvmLoad p byte8Type = .ok r) : r = .byte 8 ⟨v.toBitVec, 0, by simp⟩ := by
  unfold MemoryState.llvmLoad at h
  by_cases hnull : p = .null
  · simp [hnull] at h
  simp only [hnull, ite_false] at h
  have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
  rw [hty] at h
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false] at h
  unfold MemoryState.loadPoison MemoryState.load at h
  cases hc : m.checkAccess p ((8 / 8 : Nat).toUInt64) with
  | fail _ => rw [hc] at h; cases h
  | ub _ => rw [hc] at h; cases h
  | ok u =>
    rw [hc] at h
    have e1 : (⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
        (m.byte (p.address + i.val.toUInt64)).value⟩ : ByteArray) = ⟨#[v]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp [hb]
    have e2 : (⟨Array.ofFn fun i : Fin ((8 / 8 : Nat).toUInt64).toNat =>
        (m.byte (p.address + i.val.toUInt64)).poison⟩ : ByteArray) = ⟨#[0]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp [hb]
    simp only [Interp.bind_ok, Interp.pure_eq, e1, e2, toBitVecLE_one] at h
    cases h
    congr 2
    rw [show ~~~UInt8.toBitVec 0 = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]

theorem llvmLoad_b8_shape {m : MemoryState} {p : Pointer} {r : RuntimeValue}
    (h : m.llvmLoad p byte8Type = .ok r) : ∃ b, r = .byte 8 b := by
  unfold MemoryState.llvmLoad at h
  by_cases hnull : p = .null
  · simp [hnull] at h
  simp only [hnull, ite_false] at h
  have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
  rw [hty] at h
  simp only at h
  obtain ⟨b, -, h⟩ := Interp.bind_eq_ok h
  cases h
  exact ⟨b, rfl⟩

/-- A `b8` store writes its byte. -/
theorem llvmStore_b8_byte {m m' : MemoryState} {p : Pointer} {b : Data.LLVM.Byte 8}
    (hs : m.llvmStore p (.byte 8 b) = .ok m') :
    m'.byte p.address = ⟨UInt8.ofBitVec b.val, UInt8.ofBitVec b.poison⟩ := by
  unfold MemoryState.llvmStore at hs
  by_cases hnull : p = .null
  · simp [hnull] at hs
  simp only [hnull, ite_false] at hs
  obtain ⟨-, rfl⟩ := MemoryState.store_ok_inv hs
  have := MemoryState.byte_writeBytes_at m p.address
    (ByteArray.empty.push (UInt8.ofBitVec b.val)) (ByteArray.empty.push (UInt8.ofBitVec b.poison))
    (i := 0) (by simp) (by simp)
  simp only [Nat.toUInt64_eq] at this
  rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at this
  rw [this]; rfl

/-- `copyLoop` over offsets without repetition, from a source disjoint from the destination:
    the objects and symbols are kept, the bytes outside the destination are kept, and a byte of
    the source without poison bit is copied. -/
theorem copyLoop_spec (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState},
    copyLoop dst src l m = .ok m' → l.Nodup →
    (∀ i ∈ l, dst.address.toNat + i < 2 ^ 64 ∧ src.address.toNat + i < 2 ^ 64) →
    (∀ i ∈ l, ∀ j ∈ l, src.address.toNat + i ≠ dst.address.toNat + j) →
    m'.objects = m.objects ∧ m'.globals = m.globals ∧
    (∀ b, b < 2 ^ 64 → (∀ i ∈ l, b ≠ dst.address.toNat + i) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    (∀ i ∈ l, ∀ v, m.byte (UInt64.ofNat (src.address.toNat + i)) = ⟨v, 0⟩ →
      m'.byte (UInt64.ofNat (dst.address.toNat + i)) = ⟨v, 0⟩)
  | [], m, m', h, _, _, _ => by
    simp only [copyLoop, Interp.ok.injEq] at h; subst h
    exact ⟨rfl, rfl, fun _ _ _ => rfl, fun i hi => by simp at hi⟩
  | i :: is, m, m', h, hnd, hlt, hdisj => by
    simp only [copyLoop] at h
    obtain ⟨v, hv, h⟩ := Interp.bind_eq_ok h
    obtain ⟨m1, hs, h⟩ := Interp.bind_eq_ok h
    have hnd' := (List.nodup_cons.mp hnd)
    obtain ⟨ho, hg, hb, hc⟩ := copyLoop_spec dst src is h hnd'.2
      (fun j hj => hlt j (by simp [hj])) (fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb]))
    obtain ⟨ho1, hg1, -, -⟩ := MemoryState.llvmStore_objects hs
    have hi := hlt i (by simp)
    have hdi : (dst.addBytes i).address = UInt64.ofNat (dst.address.toNat + i) :=
      UInt64.ofNat_add_toUInt64 dst.address i
    have hsi : (src.addBytes i).address = UInt64.ofNat (src.address.toNat + i) :=
      UInt64.ofNat_add_toUInt64 src.address i
    -- the store of step `i` writes only the byte `dst + i`
    have hother : ∀ b, b < 2 ^ 64 → b ≠ dst.address.toNat + i →
        m1.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
      intro b hb64 hne
      obtain ⟨val, poison, hsize, -, rfl⟩ := MemoryState.llvmStore_writes hs
        (by rcases llvmLoad_b8_shape hv with ⟨b', rfl⟩; simp)
      apply MemoryState.byte_writeBytes_of_ne
      intro j hj heq
      have hsb : storeBytes v ≤ 1 := by
        rcases llvmLoad_b8_shape hv with ⟨b', rfl⟩; simp [storeBytes]
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hdi] at heq
      simp only [Nat.toUInt64_eq] at heq
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at heq
      exact hne (UInt64.ofNat_inj_of_lt hi.1 hb64 heq).symm
    refine ⟨ho.trans ho1, hg.trans hg1, fun b hb64 hbne => ?_, fun j hj w hw => ?_⟩
    · rw [hb b hb64 (fun k hk => hbne k (by simp [hk])),
        hother b hb64 (hbne i (by simp))]
    · rcases List.mem_cons.mp hj with rfl | hj
      · rw [hb _ (by omega) (fun k hk heq => hnd'.1 (by
          have : j = k := by omega
          exact this ▸ hk))]
        rw [← hsi] at hw
        rw [llvmLoad_b8_clean hw hv] at hs
        rw [← hdi, llvmStore_b8_byte hs]
        simp
      · apply hc j hj w
        rw [hother _ (by have := hlt j (by simp [hj]); omega)
          (hdisj j (by simp [hj]) i (by simp))]
        exact hw

end PureVeir.Proof
