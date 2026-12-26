module

public import PureVeir.Proof.Mpn.Mem
public import PureVeir.Proof.SimCases
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The limb representation of runtime numbers

`limbRep : NatRep`: the number object of value `n ≥ 2^63` at `a` is

| offset | bytes | content |
|---|---|---|
| 0 | 8 | the header (`HeaderAt m a 250 0`: tag 250 in byte 7) |
| 8 | 1 | the sign, 0 (a C `bool`; the 7 padding bytes are not constrained) |
| 16 | 8 | the limb count `k` |
| 24 | 8 | the pointer `d` to the limbs |

and `d` points into a live heap object with the `k` words of the normal form of `n`.

This is the object layout of Lean's runtime built without GMP (`mpz_object`: `lean_object`, then
`mpz` with `bool m_sign; size_t m_size; mpn_digit * m_digits`). Differences:

* `mpn_digit` of that runtime is a 32-bit `unsigned int`, and `m_size` counts these; here the count
  is of 64-bit limbs. The digit bytes are the same (little-endian); the count differs, and Lean's
  digit array has an odd length when the top 32 bits are zero. (Stated from the sources of Lean's
  runtime as remembered; they are not in this checkout. The representation development is to confirm.)
* The reference count is 0 (persistent) as `HeaderAt` of the emitted objects requires; Lean's
  runtime allocates with count 1.
* The digit array is an object of its own, as in Lean's runtime.
* `NatObj` represents every number below `2^63` by a box, as Lean's runtime.

`limbRep_unique`: an object represents one number. `limbRep_exists`: in a memory with room, every
`n ≥ 2^63` has an object, in an extension of the memory.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-- The size of a number object, without its limbs. -/
def mpzBytes : Nat := 32
def signOff : Nat := 8
def sizeOff : Nat := 16
def digitsOff : Nat := 24

/-- The object at `a` has the header of tag 250, the sign 0, and the limbs `ls` at `d`, which is
    not in the first `2^16` bytes, as no address of an allocation is (`low`, the addition development: with it, the
    size in bytes of an array of a few limbs more does not wrap). -/
structure LimbObj (m : MemoryState) (a d : Nat) (ls : List Nat) : Prop where
  header : HeaderAt m a 250 0
  holds : HeapHolds m a mpzBytes
  sign : ScalarAt m (a + signOff) 1 0
  size : WordAt m (a + sizeOff) ls.length
  digits : PtrAt m (a + digitsOff) d
  limbs : LimbsAt m d ls
  low : 65536 ≤ d

theorem LimbObj.mono {m m' : MemoryState} (he : Extends m m') {a d : Nat} {ls : List Nat}
    (h : LimbObj m a d ls) : LimbObj m' a d ls :=
  ⟨h.header.mono he, h.holds.mono he, h.sign.mono he, h.size.mono he, h.digits.mono he,
    h.limbs.mono he, h.low⟩

theorem LimbObj.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a d : Nat}
    {ls : List Nat} (h : LimbObj m a d ls) : LimbObj m' a d ls :=
  ⟨h.header.up hm, h.holds.up hm, h.sign.up hm, ScalarAt.up hm h.size, ScalarAt.up hm h.digits,
    h.limbs.up hm, h.low⟩

/-- The object at `a` represents `n`: the limbs are the normal form of `n`, `n ≥ 2^63`. -/
def LimbAt (m : MemoryState) (a n : Nat) : Prop :=
  2 ^ 63 ≤ n ∧ ∃ d ls, LimbObj m a d ls ∧ Norm ls ∧ lval ls = n

/-- **The limb representation of runtime numbers.** -/
def limbRep : NatRep where
  At := LimbAt
  mono he h := ⟨h.1, h.2.imp fun _ h => h.imp fun _ h => ⟨h.1.mono he, h.2⟩⟩
  up hm h := ⟨h.1, h.2.imp fun _ h => h.imp fun _ h => ⟨h.1.up hm, h.2⟩⟩
  tag h := by
    obtain ⟨-, d, ls, h, -, -⟩ := h
    exact ⟨h.holds.sub (by omega) (by simp [mpzBytes]), h.header.2.2.2, tagByte h.header⟩

/-- The limb array of an object is determined by the memory. -/
theorem LimbObj.unique {m : MemoryState} {a d d' : Nat} {ls ls' : List Nat}
    (h : LimbObj m a d ls) (h' : LimbObj m a d' ls') : d = d' ∧ ls = ls' := by
  have hd : d = d' := scalarAt_unique h.digits h'.digits
  subst hd
  exact ⟨rfl, h.limbs.words.unique h'.limbs.words (scalarAt_unique h.size h'.size)⟩

/-- **An object represents one number.** -/
theorem limbRep_unique {m : MemoryState} {a n n' : Nat} (h : limbRep.At m a n)
    (h' : limbRep.At m a n') : n = n' := by
  obtain ⟨-, d, ls, ho, -, rfl⟩ := h
  obtain ⟨-, d', ls', ho', -, rfl⟩ := h'
  rw [(ho.unique ho').2]

/-- A pointer represents one number (boxes included). -/
theorem natObj_limbRep_unique {m : MemoryState} {a n n' : Nat} (h : NatObj limbRep m a n)
    (h' : NatObj limbRep m a n') : n = n' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [boxWord] at h4; omega
    · have := (limbRep.tag h4).2.1; simp only [boxWord] at this; omega
  · rcases h' with ⟨h3, rfl⟩ | ⟨h3, h4⟩
    · have := (limbRep.tag h2).2.1; simp only [boxWord] at this; omega
    · exact limbRep_unique h2 h4

/-- The limbs of a represented number: at least one, all but the count fixed by `n`. -/
theorem LimbAt.toLimbs {m : MemoryState} {a n : Nat} (h : LimbAt m a n) :
    ∃ d, LimbObj m a d (toLimbs n) := by
  obtain ⟨-, d, ls, ho, hn, rfl⟩ := h
  exact ⟨d, by rw [toLimbs_lval hn]; exact ho⟩

/-! ## Construction -/

/-- The allocation of a number object with the limbs `ls`: the object, its header, sign and
    count, the limb array, the limbs, the pointer to the array. -/
def mkObj (m : MemoryState) (ls : List Nat) : Interp (MemoryState × Pointer) := do
  let (m, p) ← m.alloc (UInt64.ofNat mpzBytes) none
  let m ← m.llvmStore (ptrAt p.address.toNat) (.int 64 (.val (BitVec.ofNat 64 (headerWord 250 0))))
  let m ← m.llvmStore (ptrAt (p.address.toNat + signOff)) (.int 64 (.val (BitVec.ofNat 64 0)))
  let m ← m.llvmStore (ptrAt (p.address.toNat + sizeOff)) (.int 64 (.val (BitVec.ofNat 64 ls.length)))
  let (m, d) ← m.alloc (UInt64.ofNat (8 * ls.length)) none
  let m ← storeLimbs m d.address.toNat ls
  let m ← m.llvmStore (ptrAt (p.address.toNat + digitsOff)) (.addr (.val d))
  return (m, p)

/-- An `i64` store of `w < 2^64` into a live heap object: it succeeds and writes the word. -/
theorem store_word {m : MemoryState} {a w : Nat} (hh : HeapHolds m a 8) (h0 : a ≠ 0)
    (hw : w < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt a) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m' ∧
      Writes m m' a 8 ∧ WordAt m' a w := by
  have hlt := hh.lt
  obtain ⟨m', hs⟩ := llvmStore_i64_ok (LiveHolds.of_heapHolds hh) h0 (BitVec.ofNat 64 w)
  have hW : Writes m m' a 8 := writes_llvmStore hs (by omega) (by simp [storeBytes]; omega)
  exact ⟨m', hs, hW, hw, by simpa using hW.heapHolds hh, fun i hi => by
    simp only [leBytes_length] at hi
    rw [leBytes_getElem]
    exact llvmStore_int_bytes' (by simp) hw (by omega) hs (by omega)⟩

/-- A pointer store into a live heap object: it succeeds and writes the pointer. -/
theorem store_ptr {m : MemoryState} {a : Nat} (hh : HeapHolds m a 8) (h0 : a ≠ 0) (q : Pointer) :
    ∃ m', m.llvmStore (ptrAt a) (.addr (.val q)) = .ok m' ∧
      Writes m m' a 8 ∧ PtrAt m' a q.address.toNat := by
  have hlt := hh.lt
  obtain ⟨m', hs⟩ := llvmStore_ptr_ok (LiveHolds.of_heapHolds hh) h0 q
  have hW : Writes m m' a 8 := writes_llvmStore hs (by omega) (by simp [storeBytes]; omega)
  exact ⟨m', hs, hW, UInt64.toNat_lt _, by simpa using hW.heapHolds hh, fun i hi => by
    simp only [leBytes_length] at hi
    rw [leBytes_getElem]
    have := llvmStore_ptr_bytes hs hi
    rwa [ptrAt_add (by omega)] at this⟩

theorem alloc_ne_ub (m : MemoryState) (n : UInt64) (f : Option Nat) (e : Option OperationPtr) :
    m.alloc n f ≠ .ub e := by
  unfold MemoryState.alloc
  dsimp only
  split <;> simp

/-- The allocation succeeds when there is room, and leaves the rest of the room. -/
theorem alloc_room {m : MemoryState} {n : Nat} (hn : n < 2 ^ 64)
    (h1 : m.nextBase + n + 1 ≤ 2 ^ 64) (h2 : m.nextBase + n + 1 ≤ m.heapLimit) :
    ∃ m' p, m.alloc (UInt64.ofNat n) none = .ok (m', p) ∧ m'.heapLimit = m.heapLimit ∧
      m'.nextBase ≤ m.nextBase + n + 16 := by
  have hn' : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' hn
  have hb : (UInt64.ofNat m.nextBase).toNat = m.nextBase := UInt64.toNat_ofNat_of_lt' (by
    show m.nextBase < 2 ^ 64; omega)
  refine ⟨{ m with objects := m.objects.push { base := UInt64.ofNat m.nextBase, size := n } },
    ⟨UInt64.ofNat m.nextBase⟩, by
      unfold MemoryState.alloc
      dsimp only
      rw [hn', ite_eq_right (by omega)]
      rfl, rfl, ?_⟩
  have hle : m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat ≤ m.nextBase := by
    rw [nextBase_eq]
    generalize m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat = x
    show x ≤ (x + 16 - 1) / 16 * 16
    omega
  rw [nextBase_eq]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  show (max _ ((UInt64.ofNat m.nextBase).toNat + n + 1) + 16 - 1) / 16 * 16 ≤ _
  rw [hb]
  omega

/-- **`mkObj` fails only where an allocation fails; otherwise it returns an object with the limbs
    `ls`, allocated outside the existing objects.** -/
theorem mkObj_spec {m : MemoryState} {ls : List Nat} (hinv : HeapInv m) (hl : Limbs ls)
    (hsz : 8 * ls.length < 2 ^ 64) :
    ((∃ e, mkObj m ls = .fail e) ∧ ¬ (m.nextBase + 8 * ls.length + 80 ≤ 2 ^ 64 ∧
        m.nextBase + 8 * ls.length + 80 ≤ m.heapLimit)) ∨
      ∃ m' p d, mkObj m ls = .ok (m', p) ∧ RtAlloc m m' ∧ LimbObj m' p.address.toNat d ls := by
  have h32 : (UInt64.ofNat mpzBytes).toNat = 32 := rfl
  have hk : (UInt64.ofNat (8 * ls.length)).toNat = 8 * ls.length := UInt64.toNat_ofNat_of_lt' hsz
  unfold mkObj
  cases ha : m.alloc (UInt64.ofNat mpzBytes) none with
  | ub e => exact absurd ha (alloc_ne_ub _ _ _ _)
  | fail e =>
    refine .inl ⟨⟨e, rfl⟩, fun hr => ?_⟩
    obtain ⟨m', p, h, -⟩ := alloc_room (m := m) (n := mpzBytes) (by decide)
      (by simp only [mpzBytes]; omega) (by simp only [mpzBytes]; omega)
    rw [h] at ha; cases ha
  | ok r =>
    obtain ⟨m1, p⟩ := r
    have hA := allocAt_of_alloc ha
    rw [h32] at hA
    obtain ⟨hr1, hf1⟩ := (RtAlloc.refl hinv).alloc hA
    have hh1 := allocAt_heapHolds hA
    obtain ⟨-, -, -, h8, h64k⟩ := id hA
    simp only [Interp.bind_ok]
    generalize hP : p.address.toNat = P at hf1 hh1 h8 h64k
    obtain ⟨m2, hs2, hw2, hd2⟩ := store_word (hh1.sub (Nat.le_refl _) (by omega)) (by omega)
      (headerWord_lt' (tag := 250) (other := 0) (by decide) (by decide))
    have hr2 := hr1.writes hw2 (hf1.sub (Nat.le_refl _) (by omega)) hinv
    have hh2 := hw2.heapHolds hh1
    obtain ⟨m3, hs3, hw3, hd3⟩ := store_word (a := P + signOff) (w := 0)
      (hh2.sub (by omega) (by simp only [signOff]; omega)) (by omega) (by decide)
    have hr3 := hr2.writes hw3 (hf1.sub (by omega) (by simp only [signOff]; omega)) hinv
    have hh3 := hw3.heapHolds hh2
    obtain ⟨m4, hs4, hw4, hd4⟩ := store_word (a := P + sizeOff) (w := ls.length)
      (hh3.sub (by omega) (by simp only [sizeOff]; omega)) (by omega) (by omega)
    have hr4 := hr3.writes hw4 (hf1.sub (by omega) (by simp only [sizeOff]; omega)) hinv
    have hh4 := hw4.heapHolds hh3
    simp only [hs2, hs3, hs4, Interp.bind_ok]
    cases hb : m4.alloc (UInt64.ofNat (8 * ls.length)) none with
    | ub e => exact absurd hb (alloc_ne_ub _ _ _ _)
    | fail e =>
      refine .inl ⟨⟨e, rfl⟩, fun hr => ?_⟩
      obtain ⟨m1', p', h1', hlim, hnb⟩ := alloc_room (m := m) (n := mpzBytes) (by decide)
        (by simp only [mpzBytes]; omega) (by simp only [mpzBytes]; omega)
      rw [h1'] at ha
      obtain ⟨rfl, rfl⟩ : m1' = m1 ∧ p' = p := by cases ha; exact ⟨rfl, rfl⟩
      have ho : m4.objects = m1'.objects := hw4.objects.trans (hw3.objects.trans hw2.objects)
      have hn4 : m4.nextBase = m1'.nextBase := by unfold MemoryState.nextBase; rw [ho]
      have hl4 : m4.heapLimit = m.heapLimit :=
        hw4.heapLimit.trans (hw3.heapLimit.trans (hw2.heapLimit.trans hlim))
      simp only [mpzBytes] at hnb
      obtain ⟨m', q, h, -⟩ := alloc_room (m := m4) (n := 8 * ls.length) hsz
        (by omega) (by omega)
      rw [h] at hb; cases hb
    | ok r =>
      obtain ⟨m5, d⟩ := r
      have hB := allocAt_of_alloc hb
      rw [hk] at hB
      obtain ⟨hr5, hf5⟩ := hr4.alloc hB
      obtain ⟨-, hf45⟩ := (RtAlloc.refl hr4.heap).alloc hB
      have hhd := allocAt_heapHolds hB
      obtain ⟨-, -, -, -, h64d⟩ := id hB
      have he5 := (extends_allocAt hr4.heap hB).1
      generalize hD : d.address.toNat = D at hf5 hf45 hhd h64d
      simp only [Interp.bind_ok, hD]
      obtain ⟨m6, hs6, hw6, hb6⟩ := storeLimbs_ok hl (LiveHolds.of_heapHolds hhd) (by omega)
      have hr6 := hr5.writes hw6 hf5 hinv
      -- the number object is a live object of `m4`, the limb array is disjoint from it
      have hsep : P + 32 ≤ D ∨ D + 8 * ls.length ≤ P := by
        obtain ⟨o, ho, hlo, -, h1, h2, -⟩ := hh4
        have := hf45 o ho hlo; omega
      have hh6 := hw6.heapHolds (hh4.mono he5)
      obtain ⟨m7, hs7, hw7, hd7⟩ := store_ptr (a := P + digitsOff)
        (hh6.sub (by omega) (by simp only [digitsOff]; omega)) (by omega) d
      have hr7 := hr6.writes hw7 (hf1.sub (by omega) (by simp only [digitsOff]; omega)) hinv
      refine .inr ⟨m7, p, D, by simp only [hs6, hs7, Interp.bind_ok]; rfl, hr7, ?_⟩
      rw [hP]
      simp only [signOff, sizeOff, digitsOff] at *
      have k1 : WordAt m7 P (headerWord 250 0) :=
        hw7.scalarAt (hw6.scalarAt (ScalarAt.mono he5 (hw4.scalarAt (hw3.scalarAt hd2
          (by omega)) (by omega))) (by omega)) (by omega)
      have k2 : WordAt m7 (P + 8) 0 :=
        hw7.scalarAt (hw6.scalarAt (ScalarAt.mono he5 (hw4.scalarAt hd3 (by omega)))
          (by omega)) (by omega)
      have k3 : WordAt m7 (P + 16) ls.length :=
        hw7.scalarAt (hw6.scalarAt (ScalarAt.mono he5 hd4) (by omega)) (by omega)
      refine ⟨⟨by decide, by decide, k1, by omega⟩, hw7.heapHolds hh6, ?_, k3, by
        rw [← hD]; exact hd7, hw7.limbsAt ⟨hw6.heapHolds hhd, hl, hb6⟩ (by omega), h64d⟩
      refine ⟨by decide, k2.2.1.sub (Nat.le_refl _) (by simp [signOff]), fun i hi => ?_⟩
      have := k2.2.2 i (by simp at hi ⊢; omega)
      rw [leBytes_getElem] at this ⊢
      exact this

/-- **Existence.** In a memory with room for the two objects, every `n ≥ 2^63` has an object, in
    an extension of the memory (`RtAlloc`: new objects only, the live objects unchanged). -/
theorem limbRep_exists {m : MemoryState} {n : Nat} (hinv : HeapInv m) (hn : 2 ^ 63 ≤ n)
    (h1 : m.nextBase + 8 * (toLimbs n).length + 80 ≤ 2 ^ 64)
    (h2 : m.nextBase + 8 * (toLimbs n).length + 80 ≤ m.heapLimit) :
    ∃ (m' : MemoryState) (p : Pointer), RtAlloc m m' ∧ limbRep.At m' p.address.toNat n := by
  obtain ⟨hN, hv⟩ := toLimbs_spec n
  rcases mkObj_spec hinv hN.1 (by omega) with ⟨-, h⟩ | ⟨m', p, d, -, hr, ho⟩
  · exact absurd ⟨h1, h2⟩ h
  · exact ⟨m', p, hr, hn, d, _, ho, hN, hv⟩

end PureVeir.Proof.Mpn
