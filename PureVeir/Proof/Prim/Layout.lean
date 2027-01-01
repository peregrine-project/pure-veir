module

public import PureVeir.Proof.Prim.Data
public import PureVeir.Proof.RcNumRt.Own
import all Veir.Interpreter.Memory

/-!
# The object of a word array

An array of `n` words is one heap object of `arrBytes n = 8 + 8 n` bytes:

| bytes | content |
|---|---|
| 0-3 | reference count (0: persistent) |
| 4-5 | size of the object (0: persistent, or `2^16` and more) |
| 6 | number of object fields: 0 |
| 7 | constructor index: 0 |
| `wordOff k = 8 + 8 k` | word `k`, little-endian, for `k < n` |

`ArrAt m a ws` states the part of this that does not depend on the count: the object is live and holds
`ws` from `a + 8`. It is what a caller of a kernel needs, on both routes:

* without counts, `robj_arr`: an object represents `ws` iff its header is `HeaderAt m a 0 0` and
  `ArrAt m a ws` holds;
* with counts and freeing, `CArr m e c ws`: the counted object `e` with count `c`. `CArr.arr` gives
  `ArrAt`, `CArr.setCount` changes the count, `CArr.free` is `pg_free`, and `arr_of_view` gives `ArrAt`
  in the counted memory from the representation in the persistent view.

`ArrAt.data` is the flat buffer that is passed to a kernel: the address `a + 8`.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (LimbsAt Limbs WordBytes Writes argPtr argWord)
open PureVeir.Proof.RcBig (Grow)

/-- The size of the object of `n` words. -/
def arrBytes (n : Nat) : Nat := 8 + 8 * n

/-- The offset of the word `k`. -/
def wordOff (k : Nat) : Nat := 8 + 8 * k

/-- The words as numbers. -/
def nats (ws : List UInt64) : List Nat := ws.map UInt64.toNat

@[simp] theorem nats_length (ws : List UInt64) : (nats ws).length = ws.length := by simp [nats]

theorem nats_limbs (ws : List UInt64) : Limbs (nats ws) := by
  intro x hx
  obtain ⟨w, -, rfl⟩ := List.mem_map.mp hx
  exact w.toNat_lt

/-- **The words of an array object**, whatever its count is. -/
structure ArrAt (m : MemoryState) (a : Nat) (ws : List UInt64) : Prop where
  holds : HeapHolds m a (arrBytes ws.length)
  words : FlatAt m (a + 8) ws

/-- A flat buffer is an array of limbs. -/
theorem flatAt_iff {m : MemoryState} {a : Nat} {ws : List UInt64}
    (hh : HeapHolds m a (8 * ws.length)) : FlatAt m a ws ↔ LimbsAt m a (nats ws) := by
  constructor
  · intro h
    refine ⟨by simpa using hh, nats_limbs ws, fun k hk j hj => ?_⟩
    have hk' : k < ws.length := by simpa using hk
    have := (h k hk').2.2 j (by simpa using hj)
    rw [leBytes_getElem] at this
    simpa [nats] using this
  · intro h k hk
    have := h.word (k := k) (by simpa using hk)
    simpa [nats] using this

section
variable {m m' : MemoryState} {a : Nat} {ws : List UInt64}

/-- The flat buffer of the object. -/
theorem ArrAt.data (h : ArrAt m a ws) : HeapHolds m (a + 8) (8 * ws.length) ∧ FlatAt m (a + 8) ws :=
  ⟨h.holds.sub (by omega) (by unfold arrBytes; omega), h.words⟩

/-- The word `k` is at the offset `wordOff k`. -/
theorem ArrAt.word (h : ArrAt m a ws) {k : Nat} (hk : k < ws.length) :
    WordAt m (a + wordOff k) ws[k].toNat := by
  have := h.words k hk
  rwa [show a + 8 + 8 * k = a + wordOff k by unfold wordOff; omega] at this

theorem ArrAt.lt (h : ArrAt m a ws) : a + arrBytes ws.length < 2 ^ 64 := h.holds.lt

theorem ArrAt.limbs (h : ArrAt m a ws) : LimbsAt m (a + 8) (nats ws) := (flatAt_iff h.data.1).mp h.words

theorem arrAt_iff : ArrAt m a ws ↔ HeapHolds m a (arrBytes ws.length) ∧ LimbsAt m (a + 8) (nats ws) :=
  ⟨fun h => ⟨h.holds, h.limbs⟩, fun h =>
    ⟨h.1, (flatAt_iff (h.1.sub (by omega) (by unfold arrBytes; omega))).mpr h.2⟩⟩

/-- The words are determined by the memory. -/
theorem ArrAt.unique {ws' : List UInt64} (h : ArrAt m a ws) (h' : ArrAt m a ws')
    (hl : ws.length = ws'.length) : ws = ws' := by
  have := h.limbs.words.unique h'.limbs.words (by simpa using hl)
  exact List.map_inj_right (fun _ _ => UInt64.toNat_inj.mp) |>.mp this

/-- An extension of the memory keeps the array. -/
theorem ArrAt.mono (he : Extends m m') (h : ArrAt m a ws) : ArrAt m' a ws :=
  ⟨h.holds.mono he, (flatAt_iff (h.data.1.mono he)).mpr (h.limbs.mono he)⟩

/-- A write outside the words keeps the array: also one of the header. -/
theorem ArrAt.writes {b len : Nat} (hw : Writes m m' b len) (h : ArrAt m a ws)
    (hd : a + arrBytes ws.length ≤ b ∨ b + len ≤ a + 8) : ArrAt m' a ws :=
  arrAt_iff.mpr ⟨hw.heapHolds h.holds, hw.limbsAt h.limbs (by simp; unfold arrBytes at hd; omega)⟩

/-- A change of the count keeps the array. -/
theorem ArrAt.setCount (hs : SameOutside m m' a 4) (h : ArrAt m a ws) : ArrAt m' a ws := by
  have hh : HeapHolds m' a (arrBytes ws.length) := by
    unfold HeapHolds; rw [hs.objects]; exact h.holds
  have hlt := h.lt
  unfold arrBytes at hlt
  refine arrAt_iff.mpr ⟨hh, ⟨by simpa using hh.sub (by omega) (by unfold arrBytes; omega), nats_limbs ws,
    fun k hk j hj => ?_⟩⟩
  have hk' : k < ws.length := by simpa using hk
  rw [hs.bytes _ (by omega) (by omega)]
  exact h.limbs.2.2 k hk j hj

end

/-! ## Without counts -/

/-- **An object represents the words `ws` iff it has the persistent header and holds `ws`.** `hw`: the
    emitter gives the scalar fields of the structure the width of a word. -/
theorem robj_arr {R : RtCtx} [NoKinds R] {m : MemoryState} {nm : Name} {n a : Nat} (hn : 0 < n)
    (hw : ∀ k, k < n → R.width nm (8 * k) = 8) (ws : Vector UInt64 n) :
    RObj R m ((wordsR nm n).val ws) a ↔ HeaderAt m a 0 0 ∧ ArrAt m a ws.toList := by
  rw [robj_words hn hw]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by simpa [arrBytes] using h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, by simpa [arrBytes] using h2, h3⟩

/-! ## With counts and freeing -/

/-- The entry of the array at `a` with `n` words, whose heap object has the index `i`. -/
def arrEnt (a i n : Nat) : CEnt := ⟨a, [], i, arrBytes n⟩

/-- **The counted array object** at `a` with count `c`: a counted constructor object without object
    fields, so that `pg_inc`, `pg_dec` and `pg_free` treat it as one, and the words. -/
structure CArr (m : MemoryState) (a i c : Nat) (ws : List UInt64) : Prop where
  obj : CObj m (arrEnt a i ws.length) c
  arr : ArrAt m a ws

section
variable {m m' : MemoryState} {a i c : Nat} {ws : List UInt64}

/-- `pg_inc` and `pg_dec` above count 1: the count word changes, the words do not. -/
theorem CArr.setCount {c' : Nat} (h : CArr m a i c ws) (hs : SameOutside m m' a 4)
    (hc : BytesVal m' a 4 c') : CArr m' a i c' ws := by
  have o := h.obj
  have hlt := h.arr.lt
  unfold arrBytes at hlt
  have hb : ∀ {b k v}, BytesVal m b k v → a + 4 ≤ b → b + k ≤ 2 ^ 64 → BytesVal m' b k v :=
    fun {b k v} hv h1 h2 => ⟨hv.1, fun j hj => by
      have hj' : j < k := by simpa using hj
      rw [hs.bytes _ (by omega) (by omega)]; exact hv.2 j hj⟩
  obtain ⟨t, ht, htag⟩ := o.tag
  refine ⟨⟨o.even, o.ne0, o.lt, o.len, o.size, ?_, ?_, hc, ⟨t, ht, hb htag (by simp [arrEnt]) (by simp [arrEnt]; omega)⟩,
    hb o.other (by simp [arrEnt]) (by simp [arrEnt]; omega), fun k hk => absurd hk (by simp [arrEnt]), ?_⟩,
    h.arr.setCount hs⟩
  · obtain ⟨x, hx⟩ := o.obj; exact ⟨x, by rw [hs.objects]; exact hx⟩
  · intro j x hj; rw [hs.objects] at hj; exact o.uniq j x hj
  · intro j x hj; rw [hs.objects] at hj; exact o.excl j x hj

/-- **`pg_free` of an array**: it returns, and only the liveness of this object changes. -/
theorem CArr.free (h : CArr m a i c ws) :
    pgFreeModel #[argPtr a] m = .ok (Mpn.Cnt.kill i m, #[argPtr a]) :=
  pgFree_at h.obj.obj (by simp only [arrEnt, arrBytes]; omega) h.obj.uniq

/-- Two arrays with different heap objects: freeing one keeps the other. -/
theorem CArr.free_other {b j d : Nat} {vs : List UInt64} (h : CArr m b j d vs) (hne : j ≠ i) :
    ArrAt (Mpn.Cnt.kill i m) b vs := by
  have ho := Mpn.Cnt.objAt_holds (Mpn.Cnt.objAt_kill h.obj.obj hne)
  have hs : HeapHolds (Mpn.Cnt.kill i m) (b + 8) (8 * vs.length) :=
    ho.sub (by simp [arrEnt]) (by simp only [arrEnt, arrBytes]; omega)
  exact arrAt_iff.mpr ⟨ho, by simpa using hs, h.arr.limbs.2⟩

/-- **From the persistent view to the counted memory**: a value of the view that represents `ws` at `a`
    is an array of the memory, when its object is not freed and no counted header lies in its words. -/
theorem arr_of_view {R : RtCtx} [NoKinds R] {C D : List Nat} {m₀ : MemoryState} {nm : Name} {n : Nat}
    (hv : CountViewD C D m₀ m) (hn : 0 < n) (hw : ∀ k, k < n → R.width nm (8 * k) = 8)
    {vs : Vector UInt64 n} (h : RObj R m₀ ((wordsR nm n).val vs) a) (hl : HeapHolds m a (arrBytes n))
    (hC : ∀ c ∈ C, c + 6 ≤ a + 8 ∨ a + arrBytes n ≤ c) : ArrAt m a vs.toList := by
  obtain ⟨-, h2⟩ := (robj_arr hn hw vs).mp h
  refine ⟨by simpa using hl, fun k hk => ?_⟩
  have hk' : k < n := by simpa using hk
  refine hv.scalarAt (h2.words k hk) (fun c hc => ?_) (hl.sub (by omega) (by unfold arrBytes; omega))
  have := hC c hc
  unfold arrBytes at this; omega

end

end PureVeir.Proof.Prim
