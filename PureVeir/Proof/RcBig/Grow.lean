module

public import PureVeir.Proof.RCCtorRule
public import PureVeir.Proof.RcBig.RCCount
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The counted heap when the memory grows

`Grow m m'`: the objects of `m`, live or freed, are objects of `m'` with their bytes, and every new
object lies past all of them. An allocation (`NewObj`) is a growth; so is a call of a runtime
function on numbers, which allocates several objects.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- `m'` is `m` with new objects past all objects of `m`; the bytes of the objects of `m`, live or
    freed, are unchanged. -/
structure Grow (m m' : MemoryState) : Prop where
  objs : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → m'.objects[j]? = some o
  ord : ∀ (j : Nat) (o' : MemoryObject), m'.objects[j]? = some o' → m.objects.size ≤ j →
    ∀ (i : Nat) (o : MemoryObject), i < j → m'.objects[i]? = some o →
      o.base.toNat + o.size < o'.base.toNat
  bytes : ∀ b, b < 2 ^ 64 → (∃ o ∈ m.objects, o.base.toNat ≤ b ∧ b < o.base.toNat + o.size) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  globals : m'.globals = m.globals

theorem Grow.refl (m : MemoryState) : Grow m m :=
  ⟨fun _ _ h => h, fun j o h hj => by
    have := (Array.getElem?_eq_some_iff.mp h).1; omega, fun _ _ _ => rfl, rfl⟩

theorem Grow.size {m m' : MemoryState} (h : Grow m m') : m.objects.size ≤ m'.objects.size := by
  by_cases h0 : m.objects.size = 0
  · omega
  · have := h.objs (m.objects.size - 1) _ (Array.getElem?_eq_getElem (by omega))
    have := (Array.getElem?_eq_some_iff.mp this).1; omega

/-- A new object lies past every object of `m`. -/
theorem Grow.past {m m' : MemoryState} (h : Grow m m') (j : Nat) (o' : MemoryObject)
    (hj : m'.objects[j]? = some o') (hle : m.objects.size ≤ j) :
    ∀ o ∈ m.objects, o.base.toNat + o.size < o'.base.toNat := by
  intro o ho
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  exact h.ord j o' hj hle i _ (by omega) (h.objs i _ (Array.getElem?_eq_getElem hi))

/-- A new object overlaps no other object. -/
theorem Grow.excl_new {m m' : MemoryState} (h : Grow m m') {i a s : Nat} (ho : ObjAt m' i a s)
    (hi : m.objects.size ≤ i) :
    ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  intro j o hj hji _
  obtain ⟨o', hoi, -, -, rfl, rfl, -⟩ := ho
  rcases Nat.lt_or_gt_of_ne hji with h1 | h1
  · exact .inl (Nat.le_of_lt (h.ord i o' hoi hi j o h1 hj))
  · exact .inr (Nat.le_of_lt (h.ord j o hj (by omega) i o' h1 hoi))

theorem _root_.PureVeir.Proof.NewObj.grow {m m' : MemoryState} {e : CEnt} (h : NewObj m m' e) :
    Grow m m' := by
  obtain ⟨on, hpush, hb, -, -, -⟩ := h.objects
  refine ⟨fun j o hj => ?_, fun j o' hj hle i o hij hi => ?_, fun b hb ⟨o, ho, h1, h2⟩ =>
    h.bytes b hb (by have := h.past o ho; omega), h.globals⟩
  · have := (Array.getElem?_eq_some_iff.mp hj).1
    rw [hpush, Array.getElem?_push, if_neg (by omega)]; exact hj
  · rw [hpush, Array.getElem?_push] at hj hi
    split at hj
    · rw [if_neg (by omega)] at hi
      cases hj; rw [hb]; exact h.past o (Array.mem_of_getElem? hi)
    · have := (Array.getElem?_eq_some_iff.mp hj).1; omega

section
variable {m m' : MemoryState}

theorem Grow.trans {m₂ : MemoryState} (h₁ : Grow m m') (h₂ : Grow m' m₂) : Grow m m₂ := by
  have hs := h₁.size
  refine ⟨fun j o hj => h₂.objs j o (h₁.objs j o hj), fun j o' hj hle i o hij hi => ?_,
    fun b hb ⟨o, ho, h1, h2⟩ => ?_, h₂.globals.trans h₁.globals⟩
  · by_cases hj' : m'.objects.size ≤ j
    · exact h₂.ord j o' hj hj' i o hij hi
    · have h3 := h₂.objs j _ (Array.getElem?_eq_getElem (by omega))
      have h4 := h₂.objs i _ (Array.getElem?_eq_getElem (by omega))
      rw [hj] at h3; rw [hi] at h4; cases h3; cases h4
      exact h₁.ord j _ (Array.getElem?_eq_getElem (by omega)) hle i _ hij
        (Array.getElem?_eq_getElem (by omega))
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    rw [h₂.bytes b hb ⟨_, Array.mem_of_getElem? (h₁.objs i _ (Array.getElem?_eq_getElem hi)), h1, h2⟩,
      h₁.bytes b hb ⟨_, ho, h1, h2⟩]

theorem Grow.objAt (h : Grow m m') {i a s : Nat} (ho : ObjAt m i a s) : ObjAt m' i a s := by
  obtain ⟨o, hoi, hr⟩ := ho; exact ⟨o, h.objs i o hoi, hr⟩

/-- A value inside an object is kept. -/
theorem Grow.byteVal (h : Grow m m') {i a s b k v : Nat} (ho : ObjAt m i a s) (hb : BytesVal m b k v)
    (h1 : a ≤ b) (h2 : b + k ≤ a + s) : BytesVal m' b k v := by
  obtain ⟨o, hoi, -, -, hob, hos, hlt⟩ := ho
  exact hb.congrN fun c h3 h4 => h.bytes c (by omega) ⟨o, Array.mem_of_getElem? hoi, by omega, by omega⟩

theorem Grow.objUniq (h : Grow m m') {i a s : Nat} (ho : ObjAt m i a s) (hu : ObjUniq m i a) :
    ObjUniq m' i a := by
  intro j o' hj hb hf hl hs
  by_cases hjs : j < m.objects.size
  · have h3 := h.objs j _ (Array.getElem?_eq_getElem hjs)
    rw [hj] at h3; cases h3
    exact hu j _ (Array.getElem?_eq_getElem hjs) hb hf hl hs
  · obtain ⟨o, hoi, -, -, hob, -⟩ := ho
    have := h.past j o' hj (by omega) o (Array.mem_of_getElem? hoi); omega

theorem Grow.excl (h : Grow m m') {i a s : Nat} (ho : ObjAt m i a s)
    (hx : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) :
    ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  intro j o' hj hji hs
  by_cases hjs : j < m.objects.size
  · have h3 := h.objs j _ (Array.getElem?_eq_getElem hjs)
    rw [hj] at h3; cases h3
    exact hx j _ (Array.getElem?_eq_getElem hjs) hji hs
  · obtain ⟨o, hoi, -, -, hob, hos, -⟩ := ho
    have := h.past j o' hj (by omega) o (Array.mem_of_getElem? hoi); exact .inr (by omega)

theorem Grow.cAny (h : Grow m m') {e : CEnt} {n : Nat} (hc : CAny m e n) : CAny m' e n := by
  have ho := hc.obj
  rcases hc with c | c
  · have hs := c.size
    obtain ⟨t, ht, htv⟩ := c.tag
    exact .inl ⟨c.even, c.ne0, c.lt, c.len, c.size, h.objAt ho, h.objUniq ho c.uniq,
      h.byteVal ho c.count (by omega) (by omega), ⟨t, ht, h.byteVal ho htv (by omega) (by omega)⟩,
      h.byteVal ho c.other (by omega) (by omega),
      fun k hk => h.byteVal ho (c.fields k hk) (by omega) (by omega), h.excl ho c.excl⟩
  · have hs := c.size
    exact .inr ⟨c.even, c.ne0, c.lt, c.len, c.size, h.objAt ho, h.objUniq ho c.uniq,
      h.byteVal ho c.count (by omega) (by omega), h.byteVal ho c.tag (by omega) (by omega),
      h.byteVal ho c.nfix (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega),
      fun k hk => h.byteVal ho (c.fields k hk) (by unfold cloObjOff; omega) (by unfold cloObjOff; omega),
      h.excl ho c.excl⟩

/-- An entry of `U'` that is new in `m'`: past every object of `m`. -/
def NewEnt (m : MemoryState) (f : CEnt) : Prop :=
  m.objects.size ≤ f.i ∧ ∀ o ∈ m.objects, o.base.toNat + o.size < f.a

theorem _root_.PureVeir.Proof.NewObj.newEnt {e : CEnt} (h : NewObj m m' e) : NewEnt m e :=
  ⟨by rw [h.idx]; exact Nat.le_refl _, h.past⟩

variable [NumMode] {U U' G G' : List CEnt}

theorem NumObj.grow {e : CEnt} (hn : NumObj U m e) (h : Grow m m')
    (hU : ∀ f ∈ U', f ∈ U ∨ NewEnt m f) : NumObj U' m' e := by
  have hs := hn.size
  have ho := hn.obj
  obtain ⟨c, hc, hz⟩ := hn.count
  obtain ⟨j, b₀, s, d, l, hj, h16, h24, hls, hjU⟩ := hn.arr
  refine ⟨hn.even, hn.ne0, hn.size, h.objAt ho, ⟨c, h.byteVal ho hc (by omega) (by omega), hz⟩,
    fun hz => h.byteVal ho (hn.exact hz) (by omega) (by omega), h.byteVal ho hn.tag (by omega) (by omega),
    h.excl ho hn.excl, ⟨j, b₀, s, d, l, h.objAt hj, h.byteVal ho h16 (by omega) (by omega),
      h.byteVal ho h24 (by omega) (by omega), hls, fun f hf => ?_⟩⟩
  rcases hU f hf with hf | hf
  · exact hjU f hf
  · obtain ⟨o, hoj, -, -, hob, hos, -⟩ := hj
    have h1 := (Array.getElem?_eq_some_iff.mp hoj).1
    have h2 := hf.1
    have h3 := hf.2 o (Array.mem_of_getElem? hoj)
    exact ⟨by omega, .inl (by omega)⟩

/-- **A number object is kept** when the memory and the universe grow. -/
theorem NumOut.grow {p : Nat} (hn : NumOut U G m p) (h : Grow m m') (hUU : ∀ f ∈ U, f ∈ U')
    (hU : ∀ f ∈ U', f ∈ U ∨ NewEnt m f) (hG : ∀ g ∈ G', g ∈ G ∨ NewEnt m g) : NumOut U' G' m' p := by
  obtain ⟨hN, e, he, rfl, hw, hp, hn⟩ := hn
  refine ⟨hN, e, hUU e he, rfl, hw, fun hm => ?_, hn.grow h hU⟩
  obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm
  rcases hG g hg with hg | hg
  · exact hp (List.mem_map.mpr ⟨g, hg, hga⟩)
  · obtain ⟨o, hoj, -, -, hob, -⟩ := hn.obj
    have := hg.2 o (Array.mem_of_getElem? hoj); omega

theorem CHeap.old {T : List Nat} (h : CHeap U m G T) {f : CEnt} (hf : NewEnt m f) :
    ∀ e ∈ U, e.a + e.s < f.a ∧ e.i < m.objects.size := by
  intro e he
  obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
  have := hf.2 o (Array.mem_of_getElem? ho)
  exact ⟨by omega, (Array.getElem?_eq_some_iff.mp ho).1⟩

theorem CHeap.udisj_cons {T : List Nat} (h : CHeap U m G T) {e : CEnt} (hf : NewEnt m e) (hs : 8 ≤ e.s) :
    UDisj (e :: U) := by
  have hU := h.old hf
  have hi := hf.1
  refine ⟨?_, fun g hg => ?_, fun g hg g' hg' hne' => ?_⟩
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by
      obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; have := (hU g hg).1; omega, h.udisj.nodup⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact hs
    · exact h.udisj.size g hg
  · rcases List.mem_cons.mp hg with hge | hgU <;> rcases List.mem_cons.mp hg' with hge' | hgU'
    · exact absurd (by rw [hge, hge']) hne'
    · rw [hge]; have := hU g' hgU'; exact ⟨by omega, .inr (by omega)⟩
    · rw [hge']; have := hU g hgU; exact ⟨by omega, .inl (by omega)⟩
    · exact h.udisj.disj g hgU g' hgU' hne'

/-- **The counted heap when the memory grows** by objects that are not counted. -/
theorem CHeap.grow {T : List Nat} (h : CHeap U m G T) (hg : Grow m m') : CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => hg.cAny (h.obj e he), fun p hp => ?_, fun e he => ?_, h.ulim⟩
  · exact (h.valid p hp).imp id (Or.imp id fun h1 =>
      h1.grow hg (fun _ h => h) (fun _ h => .inl h) fun _ h => .inl h)
  · obtain ⟨o, ho, hr⟩ := h.uobj e he
    exact ⟨o, hg.objs _ o ho, hr⟩

/-- **The counted heap with a new number object** `e` and one reference to it. -/
theorem CHeap.allocNum {T : List Nat} (h : CHeap U m G T) (hg : Grow m m') {e : CEnt}
    (hN : NumMode.nat = Mpn.limbRep) (hf : NewEnt m e) (hw : e.ws = []) (hn : NumObj (e :: U) m' e) :
    CHeap (e :: U) m' G (e.a :: T) := by
  have hs := hn.size
  have hold := h.old hf
  have hUU : ∀ f ∈ e :: U, f ∈ U ∨ NewEnt m f := fun f h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr hf
    · exact .inl h
  have hne : e.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; have := (hold g (h.sub g hg)).1; omega
  refine ⟨h.udisj_cons hf (by omega), fun g hg => List.mem_cons_of_mem _ (h.sub g hg), h.nodup,
    fun g hG => ?_, fun p hp => ?_, fun g hG => ?_, fun g hG => ?_⟩
  · rw [refs_cons_ne (by have := (hold g (h.sub g hG)).1; omega)]; exact hg.cAny (h.obj g hG)
  · have hp' : p = e.a ∨ p ∈ T ++ G.flatMap CEnt.ws := by simpa [or_assoc] using hp
    rcases hp' with rfl | hp
    · exact .inr (.inr ⟨hN, e, List.mem_cons_self, rfl, hw, hne, hn⟩)
    · exact (h.valid p hp).imp id (Or.imp id fun h1 =>
        h1.grow hg (fun _ h => List.mem_cons_of_mem _ h) hUU fun _ h => .inl h)
  · rcases List.mem_cons.mp hG with rfl | hG
    · obtain ⟨o, ho, -, -, hb, hs, -⟩ := hn.obj; exact ⟨o, ho, hb, hs⟩
    · obtain ⟨o, ho, hr⟩ := h.uobj g hG
      exact ⟨o, hg.objs _ o ho, hr⟩
  · rcases List.mem_cons.mp hG with rfl | hG
    · exact lt_of_objAt hn.obj
    · exact h.ulim g hG

/-! ## The object behind an even reference -/

omit [NumMode] in
/-- The live object of an entry of `U`: a counted object of `G` or a number object. -/
structure LiveEnt (U : List CEnt) (m : MemoryState) (g : CEnt) : Prop where
  mem : g ∈ U
  size : 8 ≤ g.s
  ne0 : g.a ≠ 0
  obj : ObjAt m g.i g.a g.s
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ g.i → 0 < o.size →
    o.base.toNat + o.size ≤ g.a ∨ g.a + g.s ≤ o.base.toNat

theorem _root_.PureVeir.Proof.CAny.liveEnt {e : CEnt} {n : Nat} (hc : CAny m e n) (he : e ∈ U) :
    LiveEnt U m e := ⟨he, hc.size, hc.ne0, hc.obj, hc.excl⟩

theorem NumObj.liveEnt {e : CEnt} (hn : NumObj U m e) (he : e ∈ U) : LiveEnt U m e :=
  ⟨he, by have := hn.size; omega, hn.ne0, hn.obj, hn.excl⟩

/-- An even valid reference points to the start of a live object of the universe. -/
theorem CHeap.live {T : List Nat} (h : CHeap U m G T) {p : Nat} (hp : URef U G m p) (h2 : p % 2 = 0) :
    ∃ g, g.a = p ∧ LiveEnt U m g := by
  rcases hp with h1 | h1 | ⟨-, e, he, hea, -, -, hn⟩
  · omega
  · obtain ⟨g, hg, hga⟩ := List.mem_map.mp h1
    exact ⟨g, hga, (h.obj g hg).liveEnt (h.sub g hg)⟩
  · exact ⟨e, hea, hn.liveEnt he⟩

section
variable {D : List Nat} {m₀ : MemoryState} {g : CEnt}

/-- A range of the view that starts in the live object ends in it. -/
theorem LiveEnt.inObj {C : List Nat} (hl : LiveEnt U m g) (hv : CountViewD C D m₀ m) {b k : Nat}
    (hh : HeapHolds m₀ b k) (h1 : g.a ≤ b) (h2 : b < g.a + g.s) (hk : 0 < k) : b + k ≤ g.a + g.s := by
  obtain ⟨o, hom, -, -, hb, he, -⟩ := hh
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hom
  have hm := hv.objects j hj
  have hkb : (killIf D j m₀.objects[j]).base = m₀.objects[j].base := by
    unfold killIf; split <;> rfl
  have hks : (killIf D j m₀.objects[j]).size = m₀.objects[j].size := by
    unfold killIf; split <;> rfl
  by_cases hji : j = g.i
  · subst hji
    obtain ⟨o', ho', -, -, hob, hos, -⟩ := hl.obj
    rw [hm] at ho'; cases ho'
    rw [hkb] at hob; rw [hks] at hos
    omega
  · have := hl.excl j _ hm hji (by rw [hks]; omega)
    rw [hkb, hks] at this
    omega

/-- A scalar of the view inside the live object, past its count, is a scalar of the memory. -/
theorem LiveEnt.scalarAt (hl : LiveEnt U m g) (hU : UDisj U) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    {b k v : Nat} (hs : ScalarAt m₀ b k v) (h1 : g.a + 6 ≤ b) (h2 : b + k ≤ g.a + g.s) :
    ScalarAt m b k v := by
  refine hv.scalarAt hs (hU.rcAvoid hl.mem h1 h2) ?_
  obtain ⟨o, hoi, hl, hf, hob, hos, hlt⟩ := hl.obj
  exact ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

/-- **A number object is no constructor or closure of the view**: its tag is 250. -/
theorem NumOut.header_tag {p : Nat} (hn : NumOut U G m p) (hU : UDisj U)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) {t o : Nat} (hh : HeaderAt m₀ p t o) : t = 250 := by
  obtain ⟨-, e, he, rfl, -, -, hn⟩ := hn
  have hs := hn.size
  have := (hn.liveEnt he).scalarAt hU hv (tagByte hh) (by omega) (by omega)
  exact (BytesVal.of_scalarAt this).byte_unique hn.tag

end

end

end PureVeir.Proof.RcBig
