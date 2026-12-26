module

public import PureVeir.Proof.RCCount
public import PureVeir.Proof.Mpn.Rep
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Number objects beside the counted heap

A number of `2^63` or more is an object of the runtime (tag 250) with a pointer to a separate limb
array. It is an entry of the universe `U` of counted objects, without fields, that is **not** in the
list `G` of the live counted objects: its count is not tied to the number of references, because the
emitted `pg_dec` never frees an object with a tag above 245.

* `NumMode`: the representation of runtime numbers, whether number objects are persistent (`z`), and
  the runtime functions of the knot. `z` true is the VeIR runtime of the full number-runtime development, which allocates numbers with
  count 0; `z` false is a runtime that allocates them with a count (Lean's C runtime: count 1).
* `NumObj U m e`: the facts of the number object `e` in `m`.
* `NumOut U G m p`: `p` is the address of such an object.
* `NFrame U G m m'`: `m'` differs from `m` in count words and liveness of `G`, and in count words of
  number objects of `U` (in none of these when `z`).
* `NumOut.incRun`, `NumOut.decRun`: the emitted `pg_inc` and `pg_dec` on a number object.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- How the runtime represents numbers of `2^63` and more. -/
class NumMode where
  /-- The representation of number objects. -/
  nat : NatRep
  /-- Number objects are persistent (count 0). -/
  z : Prop
  /-- The runtime functions the knot calls. -/
  rt : CallOracle

variable [NumMode] {T : MTy → TypeAttr} {call : CallOracle}

/-- The tag byte of the entry `e` is that of a number object. -/
def NumTag (m : MemoryState) (e : CEnt) : Prop := BytesVal m (e.a + 7) 1 250

/-- The facts of the number object `e` in `m`, in the universe `U` of counted objects. -/
structure NumObj (U : List CEnt) (m : MemoryState) (e : CEnt) : Prop where
  even : e.a % 2 = 0
  ne0 : e.a ≠ 0
  size : 32 ≤ e.s
  obj : ObjAt m e.i e.a e.s
  count : ∃ c, BytesVal m e.a 4 c ∧ (NumMode.z → c = 0)
  exact : NumMode.z → BytesVal m e.a 8 (headerWord 250 0)
  tag : NumTag m e
  /-- No other object overlaps it. -/
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat
  /-- The `l` limbs at `d` lie in a live object `[b, b + s)` that is no counted object and overlaps
      none. The division returns digits in the middle of its work array, so `d` need not be `b`. -/
  arr : ∃ j b s d l, ObjAt m j b s ∧ BytesVal m (e.a + 16) 8 l ∧ BytesVal m (e.a + 24) 8 d ∧
    (b ≤ d ∧ d + 8 * l ≤ b + s) ∧ ∀ f ∈ U, j ≠ f.i ∧ (b + s ≤ f.a ∨ f.a + f.s ≤ b)

/-- `p` is the address of a number object: an entry of `U` that is not counted. -/
def NumOut (U G : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  NumMode.nat = Mpn.limbRep ∧ ∃ e ∈ U, e.a = p ∧ e.ws = [] ∧ p ∉ G.map CEnt.a ∧ NumObj U m e

/-- Without number objects there is no number object. -/
theorem NumOut.not_none {U G : List CEnt} {m : MemoryState} {p : Nat} (h : NumOut U G m p)
    (hN : NumMode.nat ≠ Mpn.limbRep) : False := hN h.1

theorem NumOut.even {U G : List CEnt} {m : MemoryState} {p : Nat} (h : NumOut U G m p) : p % 2 = 0 := by
  obtain ⟨-, e, -, rfl, -, -, hn⟩ := h; exact hn.even

/-- `NumOut` for fewer counted objects. -/
theorem NumOut.mono {U G G' : List CEnt} {m : MemoryState} {p : Nat} (h : NumOut U G m p)
    (hG : ∀ e ∈ G', e ∈ G) : NumOut U G' m p := by
  obtain ⟨hN, e, he, ha, hw, hp, hn⟩ := h
  refine ⟨hN, e, he, ha, hw, fun hm => hp ?_, hn⟩
  obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm
  exact List.mem_map.mpr ⟨g, hG g hg, hga⟩

omit [NumMode] in
/-- A counted object is no number object. -/
theorem not_numTag {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) : ¬ NumTag m e := by
  intro ht
  rcases h with c | c
  · obtain ⟨t, h1, h2⟩ := c.tag
    have := h2.byte_unique ht; omega
  · have := c.tag.byte_unique ht; omega

/-! ## The frame -/

/-- `m'` differs from `m` only in the count words of `G` and of the number objects of `U` (the
    latter not when `z`), and in the liveness of `G` and of objects with a frame. -/
structure NFrame (U G : List CEnt) (m m' : MemoryState) : Prop where
  size : m'.objects.size = m.objects.size
  objs : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → o.frame = none →
    (∀ e ∈ G, j ≠ e.i) → m'.objects[j]? = some o
  kill : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → ∃ o' : MemoryObject,
    m'.objects[j]? = some o' ∧ o'.base = o.base ∧ o'.size = o.size ∧ o'.frame = o.frame ∧
      (o'.live = true → o.live = true)
  bytes : ∀ b, b < 2 ^ 64 → (∀ e ∈ G, b < e.a ∨ e.a + 4 ≤ b) →
    (∀ e ∈ U, NumTag m e → b < e.a ∨ e.a + 4 ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  pers : NumMode.z → ∀ b, b < 2 ^ 64 → (∀ e ∈ G, b < e.a ∨ e.a + 4 ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  count : ∀ e ∈ U, NumTag m e → (∀ g ∈ G, e.a ≠ g.a) → (∃ c, BytesVal m e.a 4 c) →
    ∃ c, BytesVal m' e.a 4 c
  globals : m'.globals = m.globals

omit [NumMode] in
theorem lt_of_objAt {m : MemoryState} {i a s : Nat} (h : ObjAt m i a s) : a + s < 2 ^ 64 := by
  obtain ⟨o, -, -, -, -, -, h⟩ := h; exact h

omit [NumMode] in
theorem _root_.PureVeir.Proof.BytesVal.congrN {m m' : MemoryState} {b k v : Nat} (h : BytesVal m b k v)
    (hb : ∀ c, b ≤ c → c < b + k → m'.byte (UInt64.ofNat c) = m.byte (UInt64.ofNat c)) :
    BytesVal m' b k v := by
  refine ⟨h.1, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  rw [hb (b + j) (by omega) (by omega)]
  exact h.2 j (by simpa using hj)

/-- A frame of the counted heap is a frame here, when the changed objects hold no number. -/
theorem _root_.PureVeir.Proof.DFrame.toN {U G : List CEnt} {m m' : MemoryState} (h : DFrame G m m')
    (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U) (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) : NFrame U G m m' := by
  refine ⟨h.size, h.objs, h.kill, fun b hb h1 _ => h.bytes b hb h1, fun _ => h.bytes,
    fun e he _ hne hc => ?_, h.globals⟩
  obtain ⟨c, hc⟩ := hc
  refine ⟨c, hc.congrN fun b h1 h2 => h.bytes b ?_ fun g hg => ?_⟩
  · have := hlt e he; have := hU.size e he; omega
  · have := (hU.disj e he g (hG g hg) (hne g hg)).2
    have := hU.size e he; have := hU.size g (hG g hg); omega

section
variable {U G : List CEnt} {m m' m₁ m₂ : MemoryState}

/-- The tag byte of an entry of `U` is outside every frame. -/
theorem NFrame.tagByte (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) {e : CEnt} (he : e ∈ U) :
    m'.byte (UInt64.ofNat (e.a + 7)) = m.byte (UInt64.ofNat (e.a + 7)) := by
  have hs := hU.size e he
  have hd : ∀ g ∈ U, e.a + 7 < g.a ∨ g.a + 4 ≤ e.a + 7 := fun g hg => by
    by_cases hea : e.a = g.a
    · omega
    · have := (hU.disj e he g hg hea).2; have := hU.size g hg; omega
  exact h.bytes _ (by have := hlt e he; omega) (fun g hg => hd g (hG g hg)) fun g hg _ => hd g hg

theorem NFrame.numTag (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) {e : CEnt} (he : e ∈ U) : NumTag m' e ↔ NumTag m e := by
  have hb := h.tagByte hU hG hlt he
  constructor <;> intro ht <;> refine ht.congrN fun c h1 h2 => ?_ <;>
    obtain rfl : c = e.a + 7 := by omega
  · exact hb.symm
  · exact hb

theorem NFrame.refl (U G : List CEnt) (m : MemoryState) : NFrame U G m m :=
  ⟨rfl, fun _ _ h _ _ => h, fun _ o h => ⟨o, h, rfl, rfl, rfl, id⟩, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ h => h, rfl⟩

theorem NFrame.trans {G₁ G₂ : List CEnt} (h₁ : NFrame U G₁ m m₁) (h₂ : NFrame U G₂ m₁ m₂)
    (hs : ∀ e ∈ G₂, e ∈ G₁) (hU : UDisj U) (hG : ∀ e ∈ G₁, e ∈ U)
    (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) : NFrame U G₁ m m₂ := by
  refine ⟨h₂.size.trans h₁.size, fun j o hj hf hG => ?_, fun j o hj => ?_, fun b hb h1 h2 => ?_,
    fun hz b hb h1 => ?_, fun e he ht hne hc => ?_, h₂.globals.trans h₁.globals⟩
  · exact h₂.objs j o (h₁.objs j o hj hf hG) hf fun e he => hG e (hs e he)
  · obtain ⟨o₁, h1, b1, s1, f1, l1⟩ := h₁.kill j o hj
    obtain ⟨o₂, h2, b2, s2, f2, l2⟩ := h₂.kill j o₁ h1
    exact ⟨o₂, h2, b2.trans b1, s2.trans s1, f2.trans f1, fun h => l1 (l2 h)⟩
  · rw [h₂.bytes b hb (fun e he => h1 e (hs e he)) fun e he ht =>
      h2 e he ((h₁.numTag hU hG hlt he).mp ht), h₁.bytes b hb h1 h2]
  · rw [h₂.pers hz b hb (fun e he => h1 e (hs e he)), h₁.pers hz b hb h1]
  · exact h₂.count e he ((h₁.numTag hU hG hlt he).mpr ht) (fun g hg => hne g (hs g hg))
      (h₁.count e he ht hne hc)

theorem NFrame.mono {G' : List CEnt} (h : NFrame U G m m') (hs : ∀ e ∈ G, e ∈ G') :
    NFrame U G' m m' :=
  ⟨h.size, fun j o hj hf hG => h.objs j o hj hf fun e he => hG e (hs e he), h.kill,
    fun b hb h1 h2 => h.bytes b hb (fun e he => h1 e (hs e he)) h2,
    fun hz b hb h1 => h.pers hz b hb fun e he => h1 e (hs e he),
    fun e he ht hne hc => h.count e he ht (fun g hg => hne g (hs g hg)) hc, h.globals⟩

/-- The frame of a store into the count word of a number object. -/
theorem NFrame.ofCount {e : CEnt} (hz : ¬ NumMode.z) (hU : UDisj U)
    (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) (he : e ∈ U) (ht : NumTag m e) {c : Nat}
    (hs : SameOutside m m' e.a 4) (hc : BytesVal m' e.a 4 c) : NFrame U G m m' := by
  refine ⟨by rw [hs.objects], fun j o hj _ _ => by rw [hs.objects]; exact hj,
    fun j o hj => ⟨o, by rw [hs.objects]; exact hj, rfl, rfl, rfl, id⟩,
    fun b hb _ h2 => hs.bytes b hb (by have := h2 e he ht; omega), fun h => absurd h hz,
    fun f hf _ _ hcf => ?_, hs.globals⟩
  by_cases hfe : f.a = e.a
  · exact ⟨c, hfe ▸ hc⟩
  · obtain ⟨c', hc'⟩ := hcf
    refine ⟨c', hc'.congrN fun b h1 h2 => hs.bytes b ?_ ?_⟩
    · have := hlt f hf; have := hU.size f hf; omega
    · have := (hU.disj f hf e he hfe).2; have := hU.size f hf; have := hU.size e he; omega

theorem NFrame.objAt (h : NFrame U G m m') {i a s : Nat} (ho : ObjAt m i a s)
    (hG : ∀ e ∈ G, i ≠ e.i) : ObjAt m' i a s := by
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := ho
  exact ⟨o, h.objs i o hoi hf hG, hl, hf, hb, hs, hlt⟩

theorem NFrame.excl (h : NFrame U G m m') {i a s : Nat}
    (hx : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) :
    ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  intro j o' hj hji hs
  have hlt := (Array.getElem?_eq_some_iff.mp hj).1
  have hj₀ := Array.getElem?_eq_getElem (show j < m.objects.size by rw [← h.size]; exact hlt)
  obtain ⟨o₁, h1, hb, hs', -, -⟩ := h.kill j _ hj₀
  rw [hj] at h1; cases h1
  have := hx j _ hj₀ hji (by omega)
  rwa [← hb, ← hs'] at this

/-- Away from the count words of `U` the bytes do not change. -/
theorem NFrame.byteVal (h : NFrame U G m m') (hG : ∀ e ∈ G, e ∈ U) {b k v : Nat} (hb : BytesVal m b k v)
    (hlt : b + k ≤ 2 ^ 64) (hd : ∀ e ∈ U, b + k ≤ e.a ∨ e.a + 4 ≤ b) : BytesVal m' b k v :=
  hb.congrN fun c h1 h2 => h.bytes c (by omega) (fun e he => by have := hd e (hG e he); omega)
    fun e he _ => by have := hd e he; omega

/-- **A number object across a frame** that does not count it. -/
theorem NumObj.frame {e : CEnt} (hn : NumObj U m e) (h : NFrame U G m m') (hU : UDisj U)
    (hG : ∀ e ∈ G, e ∈ U) (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) (he : e ∈ U) (hne : ∀ g ∈ G, e.a ≠ g.a) :
    NumObj U m' e := by
  have hs := hn.size
  have hl := hlt e he
  have hd : ∀ b k, e.a + 4 ≤ b → b + k ≤ e.a + e.s → ∀ f ∈ U, b + k ≤ f.a ∨ f.a + 4 ≤ b := by
    intro b k h1 h2 f hf
    by_cases hfe : e.a = f.a
    · omega
    · have := (hU.disj e he f hf hfe).2; have := hU.size f hf; omega
  have hgd : ∀ b, e.a ≤ b → b < e.a + e.s → ∀ g ∈ G, b < g.a ∨ g.a + 4 ≤ b := by
    intro b h1 h2 g hg
    have := (hU.disj e he g (hG g hg) (hne g hg)).2; have := hU.size g (hG g hg); omega
  obtain ⟨c, hc, hz⟩ := hn.count
  obtain ⟨j, b₀, s, d, l, ho, h16, h24, hls, hjU⟩ := hn.arr
  refine ⟨hn.even, hn.ne0, hn.size, h.objAt hn.obj fun g hg => (hU.disj e he g (hG g hg) (hne g hg)).1,
    ?_, fun hz' => (hn.exact hz').congrN fun b h1 h2 => h.pers hz' b (by omega) (hgd b h1 (by omega)),
    (h.numTag hU hG hlt he).mpr hn.tag, h.excl hn.excl,
    ⟨j, b₀, s, d, l, h.objAt ho fun g hg => (hjU g (hG g hg)).1,
      h.byteVal hG h16 (by omega) (hd _ _ (by omega) (by omega)),
      h.byteVal hG h24 (by omega) (hd _ _ (by omega) (by omega)), hls, hjU⟩⟩
  by_cases hz' : NumMode.z
  · exact ⟨c, hc.congrN fun b h1 h2 => h.pers hz' b (by omega) (hgd b h1 (by omega)), hz⟩
  · obtain ⟨c', hc'⟩ := h.count e he hn.tag hne ⟨c, hc⟩
    exact ⟨c', hc', fun h => absurd h hz'⟩

theorem NumOut.frame {p : Nat} (hn : NumOut U G m p) {F : List CEnt} (h : NFrame U F m m') (hU : UDisj U)
    (hF : ∀ e ∈ F, e ∈ U) (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) (hne : ∀ f ∈ F, p ≠ f.a) :
    NumOut U G m' p := by
  obtain ⟨hN, e, he, rfl, hw, hp, hn⟩ := hn
  exact ⟨hN, e, he, rfl, hw, hp, hn.frame h hU hF hlt he hne⟩

/-! ## Counted objects across a frame -/

open Classical in
/-- A frame as a frame of `RCCount`: the changed objects are counted or number objects. -/
theorem NFrame.toD (h : NFrame U G m m') (hG : ∀ e ∈ G, e ∈ U) :
    ∃ F, (∀ f ∈ F, f ∈ U ∧ (f ∈ G ∨ NumTag m f)) ∧ DFrame F m m' := by
  refine ⟨G ++ U.filter fun e => decide (NumTag m e), fun f hf => ?_, h.size,
    fun j o hj hfr hF => h.objs j o hj hfr fun e he => hF e (List.mem_append_left _ he), h.kill,
    fun b hb hF => h.bytes b hb (fun e he => hF e (List.mem_append_left _ he)) fun e he ht =>
      hF e (List.mem_append_right _ (List.mem_filter.mpr ⟨he, by simpa using ht⟩)), h.globals⟩
  rcases List.mem_append.mp hf with hf | hf
  · exact ⟨hG f hf, .inl hf⟩
  · obtain ⟨h1, h2⟩ := List.mem_filter.mp hf
    exact ⟨h1, .inr (by simpa using h2)⟩

theorem NFrame.sep {e : CEnt} {n : Nat} (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (he : e ∈ U) (hne : ∀ g ∈ G, e.a ≠ g.a) (hc : CAny m e n) :
    ∃ F, DFrame F m m' ∧ (∀ f ∈ F, e.i ≠ f.i ∧ (e.a + e.s ≤ f.a ∨ f.a + f.s ≤ e.a)) ∧
      ∀ f ∈ F, 4 ≤ f.s := by
  obtain ⟨F, hF, hd⟩ := h.toD hG
  refine ⟨F, hd, fun f hf => ?_, fun f hf => by have := hU.size f (hF f hf).1; omega⟩
  refine hU.disj e he f (hF f hf).1 fun hea => ?_
  rcases (hF f hf).2 with h1 | h1
  · exact hne f h1 hea
  · exact not_numTag hc (by unfold NumTag at h1 ⊢; rw [hea]; exact h1)

theorem NFrame.cAny {e : CEnt} {n : Nat} (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (he : e ∈ U) (hne : ∀ g ∈ G, e.a ≠ g.a) (hc : CAny m e n) : CAny m' e n := by
  obtain ⟨F, hd, h1, h2⟩ := h.sep hU hG he hne hc
  exact hd.cAny hc h1 h2

theorem NFrame.cObj {e : CEnt} {n : Nat} (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (he : e ∈ U) (hne : ∀ g ∈ G, e.a ≠ g.a) (hc : CObj m e n) : CObj m' e n := by
  obtain ⟨F, hd, h1, h2⟩ := h.sep hU hG he hne (.inl hc)
  exact hd.cObj hc h1 h2

theorem NFrame.cClo {e : CEnt} {n : Nat} (h : NFrame U G m m') (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U)
    (he : e ∈ U) (hne : ∀ g ∈ G, e.a ≠ g.a) (hc : CClo m e n) : CClo m' e n := by
  obtain ⟨F, hd, h1, h2⟩ := h.sep hU hG he hne (.inr hc)
  exact hd.cClo hc h1 h2

theorem NumOut.not_mem {a : Nat} (ha : NumOut U G m a) : a ∉ G.map CEnt.a := by
  obtain ⟨-, -, -, -, -, h, -⟩ := ha; exact h

/-- An entry that is no number object has another address than a number object. -/
theorem NumOut.ne_of_tag {a : Nat} (ha : NumOut U G m a) {f : CEnt} (hf : ¬ NumTag m f) : a ≠ f.a := by
  intro haf
  obtain ⟨-, e, -, rfl, -, -, hn⟩ := ha
  exact hf (by have := hn.tag; unfold NumTag at this ⊢; rw [← haf]; exact this)

/-! ## The view -/

/-- A frame keeps the view, with the killed objects added to the freed ones. -/
theorem _root_.PureVeir.Proof.CountViewD.ofNFrame {D : List Nat} {m₀ : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hf : NFrame U G m m') (hG : ∀ e ∈ G, e ∈ U) :
    ∃ D', CountViewD (U.map CEnt.a) D' m₀ m' := by
  refine ⟨(List.range m₀.objects.size).filter fun i => m'.objects[i]?.map MemoryObject.live = some false,
    by rw [hf.size, hv.size], fun i hi => ?_, hv.globals.trans hf.globals.symm, fun b hb hC => ?_⟩
  · have hoi := hv.objects i hi
    obtain ⟨o', ho', hb', hs', hfr', hl'⟩ := hf.kill i _ hoi
    rw [ho']
    have hmem : i ∈ (List.range m₀.objects.size).filter
        (fun i => m'.objects[i]?.map MemoryObject.live = some false) ↔ o'.live = false := by
      simp [List.mem_filter, hi, ho']
    unfold killIf at hb' hs' hfr' hl' ⊢
    generalize m₀.objects[i] = o₀ at hb' hs' hfr' hl' ⊢
    obtain ⟨b₀, s₀, l₀, f₀⟩ := o₀
    obtain ⟨b', s', l', f'⟩ := o'
    by_cases hl : l' = false
    · rw [if_pos (hmem.mpr hl)]
      by_cases hD : i ∈ D <;> simp_all
    · rw [if_neg (fun h => hl (hmem.mp h))]
      have hl'' : l' = true := by simpa using hl
      by_cases hD : i ∈ D <;> simp_all
  · have hout : ∀ e ∈ U, b < e.a ∨ e.a + 4 ≤ b := fun e he => by
      have := hC e.a (List.mem_map.mpr ⟨e, he, rfl⟩); omega
    rw [hv.bytes b hb hC, hf.bytes b hb (fun e he => hout e (hG e he)) fun e he _ => hout e he]

end

/-! ## The emitted `pg_inc` and `pg_dec` on a number object -/

omit [NumMode] in
/-- `pg_inc` on an object whose count is the largest one: the count wraps to 0. -/
theorem incFnLit_wrap {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1))
    (hk : k + 2 = 2 ^ 32) :
    ∃ m', runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m =
        .ok (m'.popFrame m.depth, #[.addr (.val a)]) ∧
      ScalarAt m' a.address.toNat 4 0 ∧
      SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 := by
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := ({ m with depth := m.depth + 1 } : MemoryState))
    hs h0 (c := 0) (by omega)
  rw [ptrAt_toNat, show BitVec.ofNat 32 0 = BitVec.ofNat 32 (k + 2) by rw [hk]; rfl] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, incFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, ofNat32_succ_ne_zero (k := k) (by omega),
    LLVM.Int.add, ofNat32_add_one, hst]

variable {U G : List CEnt} {m : MemoryState}

/-- **`pg_inc` on a number object** returns it; at most its count word changes. -/
theorem NumOut.incRun {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hU : UDisj U) (hG : ∀ e ∈ G, e ∈ U) (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) {p : Nat}
    (hn : NumOut U G m p) :
    ∃ m', runFuncCFG T call (fi + 4) incFnLit #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
      .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ NFrame U G m m' := by
  obtain ⟨-, e, he, rfl, -, -, hn⟩ := hn
  have hl := hlt e he
  have hs := hn.size
  have hP : (⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat = e.a :=
    UInt64.toNat_ofNat_of_lt (show e.a < 2 ^ 64 by omega)
  have hd : NFrame U G m ({ m with depth := m.depth + 1 } : MemoryState) :=
    (DFrame.depth G m _).toN hU hG hlt
  have hp : ∀ m' : MemoryState, NFrame U G m' (m'.popFrame m.depth) := fun m' =>
    (DFrame.popFrame G m' _).toN hU hG hlt
  obtain ⟨c, hc, hz⟩ := hn.count
  have hsc : ScalarAt m e.a 4 c := hn.obj.scalarAt (by omega) (by omega) hc
  have hc32 : c < 2 ^ 32 := by simpa using hc.1
  match c, hc, hz, hsc, hc32 with
  | 0, _, _, hsc, _ =>
    exact ⟨callMem m, incFnLit_zero hT ⟨UInt64.ofNat e.a⟩ m (fi + 1) (by rw [hP]; exact hn.even)
      (by rw [hP]; exact hn.ne0) (by rw [hP]; exact hsc), hd.trans (hp _) (fun _ h => h) hU hG hlt⟩
  | k + 1, _, hz, hsc, hc32 =>
    have hz' : ¬ NumMode.z := fun h => absurd (hz h) (by omega)
    have hcount : ∀ (m' : MemoryState) (c' : Nat), ScalarAt m' e.a 4 c' →
        SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' e.a 4 →
        NFrame U G m (m'.popFrame m.depth) := fun m' c' h1 h2 =>
      (hd.trans (NFrame.ofCount hz' hU hlt he ((hd.numTag hU hG hlt he).mpr hn.tag) h2
        (BytesVal.of_scalarAt h1)) (fun _ h => h) hU hG hlt).trans (hp _) (fun _ h => h) hU hG hlt
    by_cases hk : k + 2 < 2 ^ 32
    · obtain ⟨m', hrun, h1, h2⟩ := incFnLit_count (call := call) hT ⟨UInt64.ofNat e.a⟩ m fi
        (by rw [hP]; exact hn.even) (by rw [hP]; exact hn.ne0) (by rw [hP]; exact hsc) hk
      rw [hP] at h1 h2
      exact ⟨_, hrun, hcount m' _ h1 h2⟩
    · obtain ⟨m', hrun, h1, h2⟩ := incFnLit_wrap (call := call) hT ⟨UInt64.ofNat e.a⟩ m fi
        (by rw [hP]; exact hn.even) (by rw [hP]; exact hn.ne0) (by rw [hP]; exact hsc) (by omega)
      rw [hP] at h1 h2
      exact ⟨_, hrun, hcount m' _ h1 h2⟩

/-- **`pg_dec` on a number object**, from the loop head: `x0` is returned, nothing is freed, at most
    the count word of the object changes. -/
theorem NumOut.decRun {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hU : UDisj U)
    (hlt : ∀ e ∈ U, e.a + e.s < 2 ^ 64) {p : Nat} (hn : NumOut U G m p) {regs : Regs}
    {x0v : RuntimeValue} (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat p⟩)))
    (hx : regs "x0" = some x0v) (F : Nat) :
    OkOrFail (runFrom T call decFnLit.blocks F decTop.ops.toList decTop.term regs m)
      (fun r => r.1 = x0v ∧ NFrame U G m r.2) := by
  obtain ⟨-, e, he, rfl, -, -, hn⟩ := hn
  have hl := hlt e he
  have hs := hn.size
  have hP : (⟨UInt64.ofNat e.a⟩ : Pointer).address.toNat = e.a :=
    UInt64.toNat_ofNat_of_lt (show e.a < 2 ^ 64 by omega)
  obtain ⟨c, hc, hz⟩ := hn.count
  have hsc : ScalarAt m e.a 4 c := hn.obj.scalarAt (by omega) (by omega) hc
  refine okOrFail_runFrom 6 (fun f => ?_) F
  match c, hc, hz, hsc with
  | 0, _, _, hsc =>
    rw [decTop_zero hT ⟨UInt64.ofNat e.a⟩ m (f + 3) regs hr (by rw [hP]; exact hn.even)
      (by rw [hP]; exact hn.ne0) (by rw [hP]; exact hsc) hx]
    exact OkOrFail.ok ⟨rfl, NFrame.refl U G m⟩
  | 1, _, _, hsc =>
    rw [decTop_other hT8 hT e.a (by omega) m f regs hr hx hn.even hn.ne0 hsc
      (hn.obj.scalarAt (by omega) (by omega) hn.tag) (by omega)]
    exact OkOrFail.ok ⟨rfl, NFrame.refl U G m⟩
  | k + 2, _, hz, hsc =>
    have hz' : ¬ NumMode.z := fun h => absurd (hz h) (by omega)
    obtain ⟨m', hrun, h1, h2⟩ := decTop_decr (call := call) hT ⟨UInt64.ofNat e.a⟩ m (f + 1) regs hr
      (by rw [hP]; exact hn.even) (by rw [hP]; exact hn.ne0) (by rw [hP]; exact hsc) hx
    rw [hP] at h1 h2
    rw [hrun]
    exact OkOrFail.ok ⟨rfl, NFrame.ofCount hz' hU hlt he hn.tag h2 (BytesVal.of_scalarAt h1)⟩

end PureVeir.Proof.RcBig
