module

public import PureVeir.Proof.Rv
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.ForLean
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Stores and allocation against the heap predicates

The bytes that `llvmStore` writes for an integer of 8, 16, 32 or 64 bits and for a pointer
(`llvmStore_int_bytes`, `llvmStore_ptr_bytes`), the bytes it leaves (`llvmStore_byte_other`),
and the extension lemmas: allocation (`extends_alloc`), a store into bytes that no heap object of
an earlier memory holds (`extends_llvmStore`). Addresses are natural numbers below `2^64`,
converted by `UInt64.ofNat`; `ptrAt a` is the pointer to address `a`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

/-- The pointer to the address `a`. -/
def ptrAt (a : Nat) : Pointer := ⟨UInt64.ofNat a⟩

theorem UInt64.ofNat_add_toUInt64 (u : UInt64) (i : Nat) :
    u + i.toUInt64 = UInt64.ofNat (u.toNat + i) := by
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_add]

theorem UInt64.ofNat_inj_of_lt {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : UInt64.ofNat a = UInt64.ofNat b) : a = b := by
  have := congrArg UInt64.toNat h
  rwa [UInt64.toNat_ofNat_of_lt' ha, UInt64.toNat_ofNat_of_lt' hb] at this

theorem ptrAt_address {a : Nat} (ha : a < 2 ^ 64) : (ptrAt a).address.toNat = a :=
  UInt64.toNat_ofNat_of_lt' ha

/-- The byte `i` of the bits of `x`. -/
theorem uint8_ofBitVec_extract {w : Nat} (x : BitVec w) {i : Nat} (hi : 8 * i + 8 ≤ w) :
    UInt8.ofBitVec (x.extractLsb' (8 * i) 8) = UInt8.ofNat (x.toNat / 2 ^ (8 * i)) := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
    UInt8.toNat_ofNat']

theorem uint8_ofBitVec_extract_ofNat {w : Nat} (x : Nat) {i : Nat} (hi : 8 * i + 8 ≤ w) :
    UInt8.ofBitVec ((BitVec.ofNat w x).extractLsb' (8 * i) 8) =
      UInt8.ofNat (x / 2 ^ (8 * i)) := by
  rw [uint8_ofBitVec_extract _ hi, BitVec.toNat_ofNat]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat']
  have h : 2 ^ w = 2 ^ (8 * i) * 2 ^ (w - 8 * i) := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [h, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd]
  exact Nat.pow_dvd_pow 2 (by omega)

theorem uint8_ofBitVec_extract_zero {w : Nat} {i : Nat} (hi : 8 * i + 8 ≤ w) :
    UInt8.ofBitVec ((0#w).extractLsb' (8 * i) 8) = 0 := by
  rw [uint8_ofBitVec_extract _ hi]; simp

/-- The bytes that a store of a `w`-bit integer writes (`w ∈ {8, 16, 32, 64}`). -/
theorem llvmStore_int_bytes {m m' : MemoryState} {p : Pointer} {w : Nat}
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) {v : BitVec w}
    (hs : m.llvmStore p (.int w (.val v)) = .ok m') {i : Nat} (hi : i < w / 8) :
    m'.byte (p.address + i.toUInt64) = ⟨UInt8.ofNat (v.toNat / 2 ^ (8 * i)), 0⟩ := by
  have hnull : p ≠ .null := by
    rintro rfl; simp [MemoryState.llvmStore] at hs
  rw [MemoryState.llvmStore_int_val hnull hw] at hs
  obtain ⟨-, rfl⟩ := MemoryState.store_ok_inv hs
  have hsz : (bitsBytes v).size = w / 8 := bitsBytes_size v
  rw [MemoryState.byte_writeBytes_at _ _ _ _ (by omega) (by omega)]
  have h8 : 8 * i + 8 ≤ w := by omega
  rw [bitsBytes_getElem! v hi, bitsBytes_getElem! _ hi, uint8_ofBitVec_extract _ h8,
    uint8_ofBitVec_extract_zero h8]

theorem uint64_toByteArrayLE_size (u : UInt64) : u.toByteArrayLE.size = 8 := by
  simp [UInt64.toByteArrayLE, ByteArray.size]

theorem uint64_toByteArrayLE_getElem! (u : UInt64) {i : Nat} (hi : i < 8) :
    u.toByteArrayLE[i]! = UInt8.ofNat (u.toNat / 2 ^ (8 * i)) := by
  rw [getElem!_pos u.toByteArrayLE i (by rw [uint64_toByteArrayLE_size]; exact hi)]
  apply UInt8.toNat_inj.mp
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  simp [UInt64.toByteArrayLE, UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, ByteArray.getElem_eq_getElem_data] <;> rfl

/-- The bytes that a store of a pointer writes. -/
theorem llvmStore_ptr_bytes {m m' : MemoryState} {p q : Pointer}
    (hs : m.llvmStore p (.addr (.val q)) = .ok m') {i : Nat} (hi : i < 8) :
    m'.byte (p.address + i.toUInt64) = ⟨UInt8.ofNat (q.address.toNat / 2 ^ (8 * i)), 0⟩ := by
  have hnull : p ≠ .null := by
    rintro rfl; simp [MemoryState.llvmStore] at hs
  simp only [MemoryState.llvmStore, hnull, ite_false, MemoryState.storeByte64] at hs
  obtain ⟨-, rfl⟩ := MemoryState.store_ok_inv hs
  rw [MemoryState.byte_writeBytes_at _ _ _ _ (by rw [uint64_toByteArrayLE_size]; exact hi)
    (by rw [uint64_toByteArrayLE_size]; omega)]
  rw [uint64_toByteArrayLE_getElem! _ hi, uint64_toByteArrayLE_getElem! _ hi]
  simp [Data.LLVM.Ptr.toByte, Data.LLVM.Byte.fromUInt64, Data.LLVM.Byte.fromBitVec]

/-- A store leaves every byte outside the bytes it writes. -/
theorem llvmStore_byte_other {m m' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : m.llvmStore p v = .ok m') {a : Nat} (ha : a < 2 ^ 64)
    (hp : p.address.toNat + storeBytes v ≤ 2 ^ 64)
    (hd : a < p.address.toNat ∨ p.address.toNat + storeBytes v ≤ a) :
    m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a) := by
  apply MemoryState.byte_llvmStore_of_ne hs
  intro j hj heq
  rw [UInt64.ofNat_add_toUInt64] at heq
  have := UInt64.ofNat_inj_of_lt (by omega) ha heq
  omega

/-! ## Extension lemmas -/

theorem List.find?_congr' {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp)]
    rw [List.find?_congr' fun y hy => h y (by simp [hy])]

/-- `globalAt?` depends only on the globals and on the objects that they name. -/
theorem globalAt?_congr {m m' : MemoryState} (hg : GlobalsInRange m)
    (hglob : m'.globals = m.globals)
    (hobj : ∀ i < m.objects.size, m'.objects[i]? = m.objects[i]?) (p : Pointer) :
    m'.globalAt? p = m.globalAt? p :=
  globalAt?_of_bases hglob (fun s i hs => by rw [hobj i (hg s i hs)]) p

/-- A successful allocation: the object appended at a base past every object, below `2^64`. -/
theorem alloc_ok {m m' : MemoryState} {n : UInt64} {frame : Option Nat} {p : Pointer}
    (h : m.alloc n frame = .ok (m', p)) :
    m' = { m with objects := m.objects.push { base := p.address, size := n.toNat, frame } } ∧
      p.address.toNat + n.toNat < 2 ^ 64 ∧
      (∀ o ∈ m.objects, o.base.toNat + o.size < p.address.toNat) ∧ p.address.toNat % 16 = 0 ∧
      65536 ≤ p.address.toNat := by
  obtain ⟨hal, hnb, hobjs, hbytes, hglob, hlim, hdep, hpast, -⟩ := MemoryState.alloc_spec h
  have harena : 65536 ≤ p.address.toNat := by
    rw [hnb]; exact MemoryState.arena_le_nextBase m
  have hlt : p.address.toNat + n.toNat < 2 ^ 64 := by
    unfold MemoryState.alloc at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hc
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      have : m.nextBase < 2 ^ 64 := by omega
      rw [UInt64.toNat_ofNat_of_lt' this]; omega
  refine ⟨?_, hlt, hpast, hal, harena⟩
  apply MemoryState.ext <;> simp_all

/-- Allocation extends the memory and keeps the invariant. -/
theorem extends_alloc {m m' : MemoryState} {n : UInt64} {frame : Option Nat} {p : Pointer}
    (hinv : HeapInv m) (h : m.alloc n frame = .ok (m', p)) : Extends m m' ∧ HeapInv m' := by
  obtain ⟨rfl, hlt, -, -, harena⟩ := alloc_ok h
  have hobj : ∀ i < m.objects.size,
      (m.objects.push { base := p.address, size := n.toNat, frame })[i]? = m.objects[i]? :=
    fun i hi => by rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hga := globalAt?_congr (m' := { m with objects := m.objects.push { base := p.address, size := n.toNat, frame } }) hinv.1 rfl hobj
  refine ⟨⟨fun i o hi _ => ?_, fun a _ => rfl, fun q s hq => by rw [hga]; exact hq, rfl⟩, ?_, ?_⟩
  · have : i < m.objects.size := by
      rcases Nat.lt_or_ge i m.objects.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    rw [hobj i this]; exact hi
  · intro s i hs
    have := hinv.1 s i hs
    simp; omega
  · intro o ho
    simp only [Array.mem_push] at ho
    rcases ho with ho | rfl
    · exact hinv.2 o ho
    · exact ⟨hlt, fun _ => show 0 < p.address.toNat by omega⟩

/-- The object of an allocation with frame `none` is a live heap object. -/
theorem alloc_heapHolds {m m' : MemoryState} {n : UInt64} {p : Pointer}
    (h : m.alloc n none = .ok (m', p)) : HeapHolds m' p.address.toNat n.toNat := by
  obtain ⟨rfl, hlt, -, -⟩ := alloc_ok h
  exact ⟨_, Array.mem_push_self, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hlt⟩

/-- **A new heap object of `n` bytes at `p`**: `m'` is `m` with the
    object appended, `p` aligned to 8 bytes (Lean's object alignment; the allocation development: VeIR's 16 is
    too strong for an allocator with Lean's size classes), above the arena, the bytes
    `[p, p + n)` disjoint from
    every live object of `m` (not necessarily past the dead ones: an allocator may reuse their
    memory), the object below `2^64`. VeIR's allocation (`alloc_ok`, past every object) is a case
    (`allocAt_of_alloc`). -/
def AllocAt (m : MemoryState) (n : Nat) (m' : MemoryState) (p : Pointer) : Prop :=
  m' = { m with objects := m.objects.push { base := p.address, size := n, frame := none } } ∧
    p.address.toNat + n < 2 ^ 64 ∧
    (∀ o ∈ m.objects, o.live = true →
      o.base.toNat + o.size ≤ p.address.toNat ∨ p.address.toNat + n ≤ o.base.toNat) ∧
    p.address.toNat % 8 = 0 ∧ 65536 ≤ p.address.toNat

/-- VeIR's allocation places its object as `AllocAt` states. -/
theorem allocAt_of_alloc {m m' : MemoryState} {n : UInt64} {p : Pointer}
    (h : m.alloc n none = .ok (m', p)) : AllocAt m n.toNat m' p := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := alloc_ok h
  exact ⟨h1, h2, fun o ho _ => .inl (Nat.le_of_lt (h3 o ho)), by omega, h5⟩

/-- `extends_alloc` for an object placed as `AllocAt` states. -/
theorem extends_allocAt {m m' : MemoryState} {n : Nat} {p : Pointer}
    (hinv : HeapInv m) (h : AllocAt m n m' p) : Extends m m' ∧ HeapInv m' := by
  obtain ⟨rfl, hlt, -, -, harena⟩ := h
  have hobj : ∀ i < m.objects.size,
      (m.objects.push { base := p.address, size := n, frame := none })[i]? = m.objects[i]? :=
    fun i hi => by rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hga := globalAt?_congr
    (m' := { m with objects := m.objects.push { base := p.address, size := n, frame := none } })
    hinv.1 rfl hobj
  refine ⟨⟨fun i o hi _ => ?_, fun a _ => rfl, fun q s hq => by rw [hga]; exact hq, rfl⟩, ?_, ?_⟩
  · have : i < m.objects.size := by
      rcases Nat.lt_or_ge i m.objects.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hi
    rw [hobj i this]; exact hi
  · intro s i hs
    have := hinv.1 s i hs
    simp; omega
  · intro o ho
    simp only [Array.mem_push] at ho
    rcases ho with ho | rfl
    · exact hinv.2 o ho
    · exact ⟨hlt, fun _ => show 0 < p.address.toNat by omega⟩

/-- `alloc_heapHolds` for an object placed as `AllocAt` states. -/
theorem allocAt_heapHolds {m m' : MemoryState} {n : Nat} {p : Pointer}
    (h : AllocAt m n m' p) : HeapHolds m' p.address.toNat n := by
  obtain ⟨rfl, hlt, -, -⟩ := h
  exact ⟨_, Array.mem_push_self, rfl, rfl, Nat.le_refl _, Nat.le_refl _, hlt⟩

/-- A store leaves `HeapHolds`. -/
theorem HeapHolds.of_llvmStore {m m' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : m.llvmStore p v = .ok m') {a n : Nat} (h : HeapHolds m a n) : HeapHolds m' a n := by
  unfold HeapHolds; rw [(MemoryState.llvmStore_objects hs).1]; exact h

theorem HeapInv.of_llvmStore {m m' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : m.llvmStore p v = .ok m') (h : HeapInv m) : HeapInv m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  unfold HeapInv GlobalsInRange; rw [ho, hg]; exact h

/-- A store into bytes past every heap object of `m₀` keeps the extension of `m₀`. -/
theorem extends_llvmStore {m₀ m m' : MemoryState} (he : Extends m₀ m) {q : Pointer}
    {v : RuntimeValue} (hs : m.llvmStore q v = .ok m')
    (hq : q.address.toNat + storeBytes v ≤ 2 ^ 64)
    (hfresh : ∀ a, HeapHolds m₀ a 1 → a < q.address.toNat) : Extends m₀ m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨fun i o hi hf => by rw [ho]; exact he.objects i o hi hf, fun a ha => ?_,
    fun p s hp => ?_, hg.trans he.globals⟩
  · have hlt : a < 2 ^ 64 := by obtain ⟨o, -, -, -, h1, h2, h3⟩ := ha; omega
    rw [llvmStore_byte_other hs hlt hq (.inl (hfresh a ha))]
    exact he.bytes a ha
  · have : m'.globalAt? p = m.globalAt? p := by
      unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [ho, hg]
    rw [this]; exact he.globalAt p s hp

/-- `extends_llvmStore` for a store whose bytes are disjoint from the live heap objects of `m₀`
    (not necessarily past them; the allocator-split development). -/
theorem extends_llvmStoreD {m₀ m m' : MemoryState} (he : Extends m₀ m) {q : Pointer}
    {v : RuntimeValue} (hs : m.llvmStore q v = .ok m')
    (hq : q.address.toNat + storeBytes v ≤ 2 ^ 64)
    (hfresh : ∀ a, HeapHolds m₀ a 1 → a < q.address.toNat ∨ q.address.toNat + storeBytes v ≤ a) :
    Extends m₀ m' := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨fun i o hi hf => by rw [ho]; exact he.objects i o hi hf, fun a ha => ?_,
    fun p s hp => ?_, hg.trans he.globals⟩
  · have hlt : a < 2 ^ 64 := by obtain ⟨o, -, -, -, h1, h2, h3⟩ := ha; omega
    rw [llvmStore_byte_other hs hlt hq (hfresh a ha)]
    exact he.bytes a ha
  · have : m'.globalAt? p = m.globalAt? p := by
      unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [ho, hg]
    rw [this]; exact he.globalAt p s hp

end PureVeir.Proof
