module

public import PureVeir.Proof.PrimSpec
public import PureVeir.Proof.Mpn.Limbs
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Arrays of 64-bit words in VeIR's memory

`WordsAt m a ls`: a live object (heap or stack) of `m` holds the words `ls`, little-endian and
without poison, from the address `a`. `LimbsAt` is the same in a heap object. `readWords m a k`
reads `k` words; `storeLimbs m a ls` stores `ls` with `i64` stores. `Writes m m' a len`: `m'` is
`m` but for the bytes of `[a, a + len)`. `RtAlloc` (the frame condition of the runtime's entry
points) is kept by an allocation (`RtAlloc.alloc`) and by a write into an object that is new with
respect to the first memory (`RtAlloc.writes`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-- The bytes of the words `ls` from the address `a`. -/
def WordBytes (m : MemoryState) (a : Nat) (ls : List Nat) : Prop :=
  ∀ k (hk : k < ls.length) j, j < 8 →
    m.byte (UInt64.ofNat (a + 8 * k + j)) = ⟨UInt8.ofNat (ls[k] / 2 ^ (8 * j)), 0⟩

/-- A live object holds the words `ls` from `a`. -/
def WordsAt (m : MemoryState) (a : Nat) (ls : List Nat) : Prop :=
  LiveHolds m a (8 * ls.length) ∧ Limbs ls ∧ WordBytes m a ls

/-- A live heap object holds the words `ls` from `a`. -/
def LimbsAt (m : MemoryState) (a : Nat) (ls : List Nat) : Prop :=
  HeapHolds m a (8 * ls.length) ∧ Limbs ls ∧ WordBytes m a ls

theorem LimbsAt.words {m : MemoryState} {a : Nat} {ls : List Nat} (h : LimbsAt m a ls) :
    WordsAt m a ls := ⟨LiveHolds.of_heapHolds h.1, h.2⟩

/-- `m'` is `m` but for the bytes of `[a, a + len)`. -/
structure Writes (m m' : MemoryState) (a len : Nat) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  heapLimit : m'.heapLimit = m.heapLimit
  depth : m'.depth = m.depth
  bytes : ∀ b, b < 2 ^ 64 → (b < a ∨ a + len ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

theorem Writes.refl (m : MemoryState) (a len : Nat) : Writes m m a len :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem Writes.trans {m₁ m₂ m₃ : MemoryState} {a len : Nat} (h₁ : Writes m₁ m₂ a len)
    (h₂ : Writes m₂ m₃ a len) : Writes m₁ m₃ a len :=
  ⟨h₂.objects.trans h₁.objects, h₂.globals.trans h₁.globals, h₂.heapLimit.trans h₁.heapLimit,
    h₂.depth.trans h₁.depth, fun b hb hd => (h₂.bytes b hb hd).trans (h₁.bytes b hb hd)⟩

theorem Writes.widen {m m' : MemoryState} {a len a' len' : Nat} (h : Writes m m' a len)
    (h1 : a' ≤ a) (h2 : a + len ≤ a' + len') : Writes m m' a' len' :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun b hb hd => h.bytes b hb (by omega)⟩

theorem writes_llvmStore {m m' : MemoryState} {a : Nat} {v : RuntimeValue}
    (hs : m.llvmStore (ptrAt a) v = .ok m') (ha : a < 2 ^ 64) (hb : a + storeBytes v ≤ 2 ^ 64) :
    Writes m m' a (storeBytes v) := by
  obtain ⟨ho, hg, hl, hd⟩ := MemoryState.llvmStore_objects hs
  exact ⟨ho, hg, hl, hd, fun b hb' hd' => llvmStore_byte_other hs hb'
    (by rw [ptrAt_address ha]; exact hb) (by rw [ptrAt_address ha]; exact hd')⟩

theorem Writes.heapInv {m m' : MemoryState} {a len : Nat} (h : Writes m m' a len)
    (hinv : HeapInv m) : HeapInv m' := by
  unfold HeapInv GlobalsInRange; rw [h.objects, h.globals]; exact hinv

theorem Writes.heapHolds {m m' : MemoryState} {a len b n : Nat} (h : Writes m m' a len)
    (hh : HeapHolds m b n) : HeapHolds m' b n := by
  unfold HeapHolds; rw [h.objects]; exact hh

theorem Writes.scalarAt {m m' : MemoryState} {a len b k w : Nat} (h : Writes m m' a len)
    (hs : ScalarAt m b k w) (hd : b + k ≤ a ∨ a + len ≤ b) : ScalarAt m' b k w := by
  refine ⟨hs.1, h.heapHolds hs.2.1, fun i hi => ?_⟩
  have := hs.2.1.lt
  simp only [leBytes_length] at this hi
  rw [h.bytes _ (by omega) (by omega)]
  exact hs.2.2 i (by simpa using hi)

theorem Writes.wordBytes {m m' : MemoryState} {a len b : Nat} {ls : List Nat}
    (h : Writes m m' a len) (hs : WordBytes m b ls) (hlt : b + 8 * ls.length < 2 ^ 64)
    (hd : b + 8 * ls.length ≤ a ∨ a + len ≤ b) : WordBytes m' b ls := fun k hk j hj => by
  rw [h.bytes _ (by omega) (by omega)]; exact hs k hk j hj

theorem Writes.wordsAt {m m' : MemoryState} {a len b : Nat} {ls : List Nat}
    (h : Writes m m' a len) (hs : WordsAt m b ls) (hd : b + 8 * ls.length ≤ a ∨ a + len ≤ b) :
    WordsAt m' b ls :=
  ⟨hs.1.congr h.objects, hs.2.1, h.wordBytes hs.2.2 hs.1.lt hd⟩

theorem Writes.limbsAt {m m' : MemoryState} {a len b : Nat} {ls : List Nat}
    (h : Writes m m' a len) (hs : LimbsAt m b ls) (hd : b + 8 * ls.length ≤ a ∨ a + len ≤ b) :
    LimbsAt m' b ls :=
  ⟨h.heapHolds hs.1, hs.2.1, h.wordBytes hs.2.2 hs.1.lt hd⟩

theorem LimbsAt.mono {m m' : MemoryState} (he : Extends m m') {a : Nat} {ls : List Nat}
    (h : LimbsAt m a ls) : LimbsAt m' a ls :=
  ⟨h.1.mono he, h.2.1, fun k hk j hj => by
    rw [he.bytes _ (h.1.sub (by omega) (by omega))]; exact h.2.2 k hk j hj⟩

theorem LimbsAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a : Nat}
    {ls : List Nat} (h : LimbsAt m a ls) : LimbsAt m' a ls :=
  ⟨h.1.up hm, h.2.1, fun k hk j hj => by
    have := hm.1.2 (UInt64.ofNat (a + 8 * k + j))
    rw [h.2.2 k hk j hj] at this
    exact memoryByte_refines_clean this⟩

/-- One word of an array. -/
theorem LimbsAt.word {m : MemoryState} {a : Nat} {ls : List Nat} (h : LimbsAt m a ls) {k : Nat}
    (hk : k < ls.length) : WordAt m (a + 8 * k) ls[k] :=
  ⟨h.2.1 _ (List.getElem_mem hk), h.1.sub (by omega) (by simp; omega), fun i hi => by
    simp only [leBytes_length] at hi
    rw [leBytes_getElem]; exact h.2.2 k hk i hi⟩

/-! ## Reading -/

/-- The little-endian value of the `k` bytes from `a`. -/
def readLE (m : MemoryState) : Nat → Nat → Nat
  | _, 0 => 0
  | a, k + 1 => (m.byte (UInt64.ofNat a)).value.toNat + 256 * readLE m (a + 1) k

theorem readLE_eq {m : MemoryState} : ∀ (k a w : Nat),
    (∀ i, i < k → m.byte (UInt64.ofNat (a + i)) = ⟨UInt8.ofNat (w / 2 ^ (8 * i)), 0⟩) →
    readLE m a k = w % 2 ^ (8 * k)
  | 0, a, w, _ => by simp [readLE, Nat.mod_one]
  | k + 1, a, w, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    have ih := readLE_eq k (a + 1) (w / 256) fun i hi => by
      have := h (i + 1) (by omega)
      rw [show a + (i + 1) = a + 1 + i by omega, show 8 * (i + 1) = 8 + 8 * i by omega,
        Nat.pow_add, ← Nat.div_div_eq_div_mul] at this
      exact this
    simp only [readLE, h0, ih]
    rw [show 8 * (k + 1) = 8 + 8 * k by omega, Nat.pow_add, Nat.mod_mul]
    rfl

/-- The number of a scalar field is determined by its bytes. -/
theorem _root_.PureVeir.Proof.ScalarAt.readLE_eq {m : MemoryState} {a k w : Nat}
    (h : ScalarAt m a k w) : readLE m a k = w := by
  rw [Mpn.readLE_eq k a w fun i hi => by
    have := h.2.2 i (by simpa using hi)
    rw [leBytes_getElem] at this; exact this]
  exact Nat.mod_eq_of_lt h.1

theorem scalarAt_unique {m : MemoryState} {a k w w' : Nat} (h : ScalarAt m a k w)
    (h' : ScalarAt m a k w') : w = w' := h.readLE_eq.symm.trans h'.readLE_eq

/-- The `k` words from `a`. -/
def readWords (m : MemoryState) : Nat → Nat → List Nat
  | _, 0 => []
  | a, k + 1 => readLE m a 8 :: readWords m (a + 8) k

@[simp] theorem readWords_length (m : MemoryState) : ∀ k a, (readWords m a k).length = k
  | 0, _ => rfl
  | k + 1, a => by rw [readWords, List.length_cons, readWords_length m k]

theorem WordBytes.tail {m : MemoryState} {a x : Nat} {xs : List Nat}
    (h : WordBytes m a (x :: xs)) : WordBytes m (a + 8) xs := fun k hk j hj => by
  have := h (k + 1) (by simpa using hk) j hj
  rw [show a + 8 * (k + 1) + j = a + 8 + 8 * k + j by omega] at this
  simpa using this

theorem readWords_of_bytes {m : MemoryState} : ∀ {ls : List Nat} {a : Nat}, Limbs ls →
    WordBytes m a ls → readWords m a ls.length = ls
  | [], _, _, _ => rfl
  | x :: xs, a, hl, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp hl
    rw [List.length_cons, readWords, readWords_of_bytes hxs h.tail,
      readLE_eq 8 a x fun i hi => by
        have := h 0 (by simp) i hi
        rw [Nat.mul_zero, Nat.add_zero] at this
        exact this]
    rw [Nat.mod_eq_of_lt (by simpa using hx)]

theorem WordsAt.readWords_eq {m : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls) :
    readWords m a ls.length = ls := readWords_of_bytes h.2.1 h.2.2

/-- The words of an array of known length are determined by the memory. -/
theorem WordsAt.unique {m : MemoryState} {a : Nat} {xs ys : List Nat} (hx : WordsAt m a xs)
    (hy : WordsAt m a ys) (hl : xs.length = ys.length) : xs = ys := by
  rw [← hx.readWords_eq, ← hy.readWords_eq, hl]

theorem readLE_congr {m m' : MemoryState} : ∀ (k a : Nat),
    (∀ b, a ≤ b → b < a + k → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) →
    readLE m' a k = readLE m a k
  | 0, _, _ => rfl
  | k + 1, a, h => by
    rw [readLE, readLE, h a (by omega) (by omega),
      readLE_congr k (a + 1) fun b h1 h2 => h b (by omega) (by omega)]

theorem readWords_congr {m m' : MemoryState} : ∀ (k a : Nat),
    (∀ b, a ≤ b → b < a + 8 * k → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) →
    readWords m' a k = readWords m a k
  | 0, _, _ => rfl
  | k + 1, a, h => by
    rw [readWords, readWords, readLE_congr 8 a fun b h1 h2 => h b h1 (by omega),
      readWords_congr k (a + 8) fun b h1 h2 => h b (by omega) (by omega)]

/-! ## Writing -/

/-- `i64` stores of the words `ls` from `a`. -/
def storeLimbs (m : MemoryState) (a : Nat) : List Nat → Interp MemoryState
  | [] => pure m
  | x :: xs => do
    let m ← m.llvmStore (ptrAt a) (.int 64 (.val (BitVec.ofNat 64 x)))
    storeLimbs m (a + 8) xs

/-- The stores succeed in a live object, write the words and nothing else. -/
theorem storeLimbs_ok : ∀ {ls : List Nat} {m : MemoryState} {a : Nat}, Limbs ls →
    LiveHolds m a (8 * ls.length) → a ≠ 0 →
    ∃ m', storeLimbs m a ls = .ok m' ∧ Writes m m' a (8 * ls.length) ∧ WordBytes m' a ls
  | [], m, a, _, _, _ => ⟨m, rfl, Writes.refl _ _ _, fun k hk => absurd hk (by simp)⟩
  | x :: xs, m, a, hl, hh, h0 => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp hl
    have hlt := hh.lt
    simp only [List.length_cons] at hh hlt ⊢
    obtain ⟨m1, hs⟩ := llvmStore_i64_ok (hh.sub (Nat.le_refl _) (by omega)) h0 (BitVec.ofNat 64 x)
    have hw := writes_llvmStore hs (by omega) (by simp [storeBytes]; omega)
    have hw8 : Writes m m1 a 8 := hw
    obtain ⟨m', h1, h2, h3⟩ := storeLimbs_ok (m := m1) (a := a + 8) hxs
      ((hh.sub (by omega) (by omega)).congr hw.objects) (by omega)
    refine ⟨m', by simp only [storeLimbs, hs, Interp.bind_ok, h1],
      (hw8.widen (Nat.le_refl _) (by omega)).trans (h2.widen (by omega) (by omega)),
      fun k hk j hj => ?_⟩
    cases k with
    | zero =>
      rw [h2.bytes _ (by omega) (by omega)]
      simpa using llvmStore_int_bytes' (by simp) hx (by omega) hs hj
    | succ k =>
      have := h3 k (by simpa using hk) j hj
      rw [show a + 8 * (k + 1) + j = a + 8 + 8 * k + j by omega]
      simpa using this

/-! ## New objects -/

/-- The bytes `[a, a + n)` are disjoint from every live object of `m`. -/
def FreshIn (m : MemoryState) (a n : Nat) : Prop :=
  ∀ o ∈ m.objects, o.live = true → o.base.toNat + o.size ≤ a ∨ a + n ≤ o.base.toNat

theorem FreshIn.sub {m : MemoryState} {a n b k : Nat} (h : FreshIn m a n) (h1 : a ≤ b)
    (h2 : b + k ≤ a + n) : FreshIn m b k := fun o ho hl => by
  have := h o ho hl; omega

/-- An allocation keeps `RtAlloc`, and its object is new with respect to the first memory. -/
theorem _root_.PureVeir.Proof.RtAlloc.alloc {m m1 m2 : MemoryState} {n : Nat} {p : Pointer}
    (h : RtAlloc m m1) (ha : AllocAt m1 n m2 p) :
    RtAlloc m m2 ∧ FreshIn m p.address.toNat n := by
  obtain ⟨he, hinv⟩ := extends_allocAt h.heap ha
  obtain ⟨rfl, hlt, hd, -, -⟩ := ha
  refine ⟨⟨h.ext.trans he, hinv, fun i o hi => ?_, fun a ha => h.bytes a ha, h.depth⟩,
    fun o ho hl => ?_⟩
  · have h1 := h.objects i o hi
    have hlt' : i < m1.objects.size := by
      rcases Nat.lt_or_ge i m1.objects.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at h1; cases h1
    simp only
    rw [Array.getElem?_push_lt hlt', ← Array.getElem?_eq_getElem hlt']; exact h1
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    exact hd _ (Array.mem_of_getElem? (h.objects i _ (Array.getElem?_eq_getElem hi))) hl

/-- A write into bytes that no live object of the first memory holds keeps `RtAlloc`. -/
theorem _root_.PureVeir.Proof.RtAlloc.writes {m m1 m2 : MemoryState} {a len : Nat}
    (h : RtAlloc m m1) (hw : Writes m1 m2 a len) (hf : FreshIn m a len) (hinv : HeapInv m) :
    RtAlloc m m2 := by
  have hb : ∀ x, (∃ o ∈ m.objects, o.live = true ∧ o.base.toNat ≤ x ∧
      x < o.base.toNat + o.size) → m2.byte (UInt64.ofNat x) = m1.byte (UInt64.ofNat x) := by
    rintro x ⟨o, ho, hl, h1, h2⟩
    have := (hinv.2 o ho).1
    have := hf o ho hl
    exact hw.bytes x (by omega) (by omega)
  refine ⟨h.ext.of_bytes hw.objects hw.globals fun x ⟨o, ho, hl, _, h1, h2, _⟩ =>
      hb x ⟨o, ho, hl, h1, by omega⟩, hw.heapInv h.heap,
    fun i o hi => by rw [hw.objects]; exact h.objects i o hi,
    fun x hx => (hb x hx).trans (h.bytes x hx), hw.depth.trans h.depth⟩

theorem _root_.PureVeir.Proof.RtAlloc.trans {m₁ m₂ m₃ : MemoryState} (h₁ : RtAlloc m₁ m₂)
    (h₂ : RtAlloc m₂ m₃) : RtAlloc m₁ m₃ := by
  refine ⟨h₁.ext.trans h₂.ext, h₂.heap, fun i o h => h₂.objects i o (h₁.objects i o h),
    fun a ha => ?_, h₂.depth.trans h₁.depth⟩
  rw [← h₁.bytes a ha]
  obtain ⟨o, ho, hl, h1, h2⟩ := ha
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  exact h₂.bytes a ⟨_, Array.mem_of_getElem? (h₁.objects i _ (Array.getElem?_eq_getElem hi)),
    hl, h1, h2⟩

end PureVeir.Proof.Mpn
