module

public import PureVeir.Proof.Arena.MemRel
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Stores under the relation

`sb v i`: the byte `i` that a store of `v` writes. `store_all`: a store through the cell `c` in all worlds
that is allowed there is allowed in the arena; it writes `sb`, and nothing outside its range.
`Stored.clean`: values of the equal kind give bytes of the equal kind. `Stored.ptr`: the base of a heap
cell gives a word that holds it.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The values that the emitted code stores. -/
def Storable : RuntimeValue → Prop
  | .int w _ => w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64
  | .addr _ => True
  | _ => False

/-- The byte `i` that a store of `v` writes. -/
def sb (v : RuntimeValue) (i : Nat) : MemoryByte :=
  match v with
  | .int _ (.val x) => ⟨UInt8.ofNat (x.toNat / 2 ^ (8 * i)), 0⟩
  | .addr (.val q) => ⟨UInt8.ofNat (q.address.toNat / 2 ^ (8 * i)), 0⟩
  | .int _ .poison => ⟨0, 0xff⟩
  | _ => ⟨(UInt64.ofBitVec (LLVM.Ptr.toByte .poison).val).toByteArrayLE[i]!, 0xff⟩

variable {m m' : MemoryState}

theorem replicate_getElem! (n i : Nat) (v : UInt8) (hi : i < n) :
    (ByteArray.replicate n v)[i]! = v := by
  have h : i < (ByteArray.replicate n v).size := by simpa using hi
  rw [getElem!_pos _ i h]
  exact Veir.ByteArray.getElem_replicate ..

theorem poison_bits : LLVM.Ptr.poison.toByte.poison = BitVec.allOnes 64 := by
  unfold LLVM.Ptr.toByte LLVM.Byte.allPoison; rfl

/-- **The bytes that a store writes.** -/
theorem llvmStore_sb {p : Pointer} {v : RuntimeValue} (hv : Storable v)
    (hs : m.llvmStore p v = .ok m') {i : Nat} (hi : i < storeBytes v) :
    m'.byte (p.address + i.toUInt64) = sb v i := by
  have hnull : p ≠ .null := by rintro rfl; simp [MemoryState.llvmStore] at hs
  cases v with
  | int w x =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hv
    cases x with
    | val x =>
      refine llvmStore_int_bytes hw hs ?_
      simp only [storeBytes] at hi
      rcases hw with rfl | rfl | rfl | rfl <;> exact hi
    | poison =>
      simp only [MemoryState.llvmStore, hnull, ite_false, MemoryState.storeInt, MemoryState.empoison] at hs
      obtain ⟨-, rfl⟩ := MemoryState.store_ok_inv hs
      have hi' : i < 8 * ((w + 7) / 8) / 8 := by simp only [storeBytes] at hi; omega
      rw [MemoryState.byte_writeBytes_at _ _ _ _ (by simpa using hi') (by simp; omega),
        replicate_getElem! _ _ _ hi', replicate_getElem! _ _ _ hi']
      rfl
  | addr q =>
    have hi8 : i < 8 := hi
    cases q with
    | val q => exact llvmStore_ptr_bytes hs hi8
    | poison =>
      simp only [MemoryState.llvmStore, hnull, ite_false, MemoryState.storeByte64] at hs
      obtain ⟨-, rfl⟩ := MemoryState.store_ok_inv hs
      rw [MemoryState.byte_writeBytes_at _ _ _ _ (by rw [uint64_toByteArrayLE_size]; exact hi8)
        (by rw [uint64_toByteArrayLE_size]; omega)]
      simp only [sb]
      congr 1
      rw [poison_bits, uint64_toByteArrayLE_getElem! _ hi8]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  | _ => exact hv.elim

/-- A store is allowed if its range is. -/
theorem llvmStore_ok {p : Pointer} {v : RuntimeValue} (hv : Storable v) (hp : p ≠ .null)
    (hc : m.checkAccess p (UInt64.ofNat (storeBytes v)) = .ok ()) : ∃ m', m.llvmStore p v = .ok m' := by
  cases v with
  | int w x =>
    have hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64 := hv
    cases x with
    | val x =>
      rw [MemoryState.llvmStore_int_val hp hw]
      apply store_ok_of_check
      rw [bitsBytes_size]
      rcases hw with rfl | rfl | rfl | rfl <;> exact hc
    | poison =>
      simp only [MemoryState.llvmStore, hp, ite_false, MemoryState.storeInt, MemoryState.empoison]
      apply store_ok_of_check
      have : (ByteArray.replicate (8 * ((w + 7) / 8) / 8) 0).size = (w + 7) / 8 := by simp
      rw [this]; exact hc
  | addr q =>
    simp only [MemoryState.llvmStore, hp, ite_false, MemoryState.storeByte64]
    apply store_ok_of_check
    rw [uint64_toByteArrayLE_size]; exact hc
  | _ => exact hv.elim

/-- A store that succeeds had access to its range. Not for vectors, whose lanes are single accesses
(`not_llvmStore_writes_vec`). -/
theorem llvmStore_check {p : Pointer} {v : RuntimeValue} (hs : m.llvmStore p v = .ok m')
    (hv : ∀ w lanes, v ≠ .vec w lanes) :
    m.checkAccess p (UInt64.ofNat (storeBytes v)) = .ok () := by
  obtain ⟨val, poison, h1, h2, -⟩ := MemoryState.llvmStore_writes hs hv
  rw [h1] at h2; exact h2

theorem sameOutside_store {a : Nat} {v : RuntimeValue} (hs : m.llvmStore (ptrAt a) v = .ok m')
    (ha : a < 2 ^ 64) (hk : a + storeBytes v ≤ 2 ^ 64) : SameOutside m m' a (storeBytes v) := by
  obtain ⟨h1, h2, -, -⟩ := MemoryState.llvmStore_objects hs
  have e : (ptrAt a).address.toNat = a := ptrAt_address ha
  exact ⟨h1, h2, fun b hb hd => llvmStore_byte_other hs hb (by rw [e]; exact hk) (by rw [e]; exact hd)⟩

/-- A poison bit in the byte of the worlds, or the same byte. -/
theorem sb_le {x u : RuntimeValue} (h : VLe x u) {i : Nat} (h0 : (sb x i).poison = 0) : sb u i = sb x i := by
  rcases h with rfl | ⟨w, v, rfl, rfl⟩ | ⟨p, rfl, rfl⟩
  · rfl
  · exact absurd h0 (by simp only [sb]; decide)
  · exact absurd h0 (by simp only [sb]; decide)

/-! ## A store in all worlds and in the arena -/

variable {lo hi : Nat} {Comp : ByteArray → Prop} {H L : List Cell} {M M' : W → MemoryState}
  {pd : Option Cell}

/-- The memories after a store of `v`, `u` (of `k` bytes) at the offset `off` of the cell `c`. -/
structure Stored (M M' : W → MemoryState) (m m' : MemoryState) (c : Cell) (off k : Nat)
    (v : W → RuntimeValue) (u : RuntimeValue) : Prop where
  sM : ∀ w, SameOutside (M w) (M' w) (c.base w + off) k
  sA : SameOutside m m' (c.y + off) k
  lM : ∀ w, (M' w).heapLimit = (M w).heapLimit
  dM : ∀ w, (M' w).depth = (M w).depth
  dA : m'.depth = m.depth
  bM : ∀ i, i < k → ∀ w, (M' w).byte (UInt64.ofNat (c.base w + (off + i))) = sb (v w) i
  bA : ∀ i, i < k → m'.byte (UInt64.ofNat (c.y + (off + i))) = sb u i

/-- **A store in the range of the cell `c`** succeeds in all worlds and in the arena. -/
theorem store_all {c : Cell} (hA : Acc M m c) {off k : Nat} (hk : off + k ≤ c.n) (hk0 : k < 2 ^ 64)
    {v : W → RuntimeValue} {u : RuntimeValue} (hv : ∀ w, Storable (v w) ∧ storeBytes (v w) = k)
    (hu : Storable u ∧ storeBytes u = k) :
    ∃ M' m', (∀ w, (M w).llvmStore (ptrAt (c.base w + off)) (v w) = .ok (M' w)) ∧
      m.llvmStore (ptrAt (c.y + off)) u = .ok m' ∧ (0 < k → Stored M M' m m' c off k v u) := by
  have hM : ∀ w, ∃ x, (M w).llvmStore (ptrAt (c.base w + off)) (v w) = .ok x := fun w => by
    have := hA.posb w
    exact llvmStore_ok (hv w).1 (ptrAt_ne (by omega) (by omega))
      (by rw [(hv w).2]; exact hA.checkM hk hk0 w)
  have hAy := hA.posy
  obtain ⟨m', hm'⟩ := llvmStore_ok hu.1 (ptrAt_ne (a := c.y + off) (by omega) (by omega))
    (by rw [hu.2]; exact hA.checkA hk hk0)
  refine ⟨fun w => Classical.choose (hM w), m', fun w => Classical.choose_spec (hM w), hm', fun hk1 => ?_⟩
  have hs := fun w => Classical.choose_spec (hM w)
  refine ⟨fun w => ?_, ?_, fun w => (MemoryState.llvmStore_objects (hs w)).2.2.1,
    fun w => (MemoryState.llvmStore_objects (hs w)).2.2.2, (MemoryState.llvmStore_objects hm').2.2.2,
    fun i hi w => ?_, fun i hi => ?_⟩
  · have := hA.posb w
    have := sameOutside_store (hs w) (by omega) (by rw [(hv w).2]; omega)
    rwa [(hv w).2] at this
  · have := sameOutside_store hm' (by omega) (by rw [hu.2]; omega)
    rwa [hu.2] at this
  · have := llvmStore_sb (hv w).1 (hs w) (i := i) (by rw [(hv w).2]; exact hi)
    rwa [ptrAt_add', Nat.add_assoc] at this
  · have := llvmStore_sb hu.1 hm' (i := i) (by rw [hu.2]; exact hi)
    rwa [ptrAt_add', Nat.add_assoc] at this

variable {m : MemoryState} {c : Cell} {off k : Nat} {v : W → RuntimeValue} {u : RuntimeValue}

theorem Stored.clean (h : Stored M M' m m' c off k v u) (hc : VClean v u) {i : Nat} (hi : i < k) :
    CleanB M' m' c (off + i) := by
  obtain ⟨x, hx, hle⟩ := hc
  exact ⟨sb x i, fun w => by rw [h.bM i hi w, hx w], fun h0 => by rw [h.bA i hi, sb_le hle h0]⟩

theorem Stored.ptr {j : Nat} (h : Stored M M' m m' c (8 * j) 8 v u) {t : Cell} (ht : t ∈ H)
    (hf : t.fr = none) (hb : ∀ w, t.base w < 2 ^ 64) (hy : t.y < 2 ^ 64)
    (hv : ∀ w, v w = .addr (.val (ptrAt (t.base w)))) (hu : u = .addr (.val (ptrAt t.y))) :
    PtrW M' m' H c j := by
  refine ⟨t, ht, hf, fun w i hi => ?_, fun i hi => ?_⟩
  · rw [h.bM i hi w, hv w]
    simp only [sb, ptrAt_address (hb w)]
  · rw [h.bA i hi, hu]
    simp only [sb, ptrAt_address hy]

end PureVeir.Proof.Arena
