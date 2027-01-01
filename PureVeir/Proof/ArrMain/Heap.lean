module

public import PureVeir.Proof.RcFrontR.Mem
public import PureVeir.Proof.EmitReal.Kinds
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The update of an array in place on the main heap

The heap is that of the main route (`Reu.CHeapX`, `RcFrontR/Heap.lean`), in a mode whose objects can be arrays (`HasArr`):
constructor objects, closures, numbers of any size, arrays and the tokens of a reset at once.

* `InObj g m m'`: the memory changes only inside the object `g`; the other counted objects stay (`InObj.cAny`);
* `CHeapX.enterA`: a cell whose fields were taken out enters the heap again with other fields;
* **`CHeapX.upd1`: a change of the elements of an array of count 1 in place.** A new element may be younger than the
  array, so the order by age fails and the rank of `rankAny` is needed, as for a reuse. The tokens are kept.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **A mode with array objects.** -/
class HasArr [NumM] : Prop where
  yes : NumM.arr = true

instance hasArr_cntModeA [StartM] : @HasArr cntModeA := @HasArr.mk cntModeA rfl

/-- An array is a counted object of the mode. -/
theorem cArr_any [NumM] [h : HasArr] {m : MemoryState} {e : CEnt} {n : Nat} (c : CArr m e n) : CAny m e n :=
  .inr (.inr (.inr ⟨h.yes, .arr c⟩))

/-- A byte array is a counted object of the mode. -/
theorem cByt_any [NumM] [h : HasArr] {m : MemoryState} {e : CEnt} {n : Nat} (c : CByt m e n) : CAny m e n :=
  .inr (.inr (.inr ⟨h.yes, .byt c⟩))

namespace Arr

open PureVeir.Proof.RcMain.Free.Reu (rankAny)

attribute [local instance] rankAny

/-! ## The entries -/

section
variable {m m' : MemoryState} {e g : CEnt} {n n' : Nat}

theorem cArr_bounds (hc : CArr m e n) : ∃ cap, WordAt m (e.a + 16) cap ∧ e.ws.length ≤ cap ∧
    e.a + arrDataOff cap ≤ e.a + e.s ∧ e.a + e.s < 2 ^ 64 := by
  obtain ⟨cap, hcw, hcap, hin⟩ := hc.bounds
  exact ⟨cap, hcw, hcap, by unfold arrDataOff; omega, hc.lt⟩

/-- `m'` is `m` but for the bytes of the object `g`. -/
structure InObj (g : CEnt) (m m' : MemoryState) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  bytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

section
variable (h : InObj g m m')
include h

theorem InObj.objAt {i a s : Nat} (ho : ObjAt m i a s) : ObjAt m' i a s := by
  obtain ⟨o, hoi, hr⟩ := ho; exact ⟨o, by rw [h.objects]; exact hoi, hr⟩

theorem InObj.cObj (c : CObj m e n) (hd : e.a + e.s ≤ g.a ∨ g.a + g.s ≤ e.a) : CObj m' e n := by
  have hs := c.size
  have hlt := objAt_lt c.obj
  have hv : ∀ {b k v}, BytesVal m b k v → e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m' b k v :=
    fun hb h1 h2 => hb.congr fun j hj => h.bytes _ (by omega) (by omega)
  obtain ⟨t, ht, htv⟩ := c.tag
  exact ⟨c.even, c.ne0, c.lt, c.len, c.size, h.objAt c.obj,
    fun j o hj => c.uniq j o (by rw [← h.objects]; exact hj), hv c.count (by omega) (by omega),
    ⟨t, ht, hv htv (by omega) (by omega)⟩, hv c.other (by omega) (by omega),
    fun k hk => hv (c.fields k hk) (by omega) (by omega),
    fun j o hj => c.excl j o (by rw [← h.objects]; exact hj)⟩

/-- **The four kinds across a write into another object.** The digits of a number are not read by `CNum`; that
    their bytes stay is `Keep.write`. -/
theorem InObj.cAny [NumM] (hc : CAny m e n) (hd : e.a + e.s ≤ g.a ∨ g.a + g.s ≤ e.a) : CAny m' e n := by
  have hlt := hc.lt
  have h8 := hc.size
  have hv : ∀ {b k v}, BytesVal m b k v → e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m' b k v :=
    fun hb h1 h2 => hb.congr fun j hj => h.bytes _ (by omega) (by omega)
  have ho := h.objAt hc.obj
  have hu : ObjUniq m' e.i e.a := fun j o hj => hc.uniq j o (by rw [← h.objects]; exact hj)
  have hx : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat :=
    fun j o hj => hc.excl j o (by rw [← h.objects]; exact hj)
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h1, c⟩
  · exact .inl (h.cObj c hd)
  · have := c.size
    exact .inr (.inl ⟨c.even, c.ne0, c.lt, c.len, c.size, ho, hu, hv c.count (by omega) (by omega),
      hv c.tag (by omega) (by omega), hv c.nfix (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega),
      fun k hk => hv (c.fields k hk) (by unfold cloObjOff; omega) (by unfold cloObjOff; omega), hx⟩)
  · have hsz := c.size
    obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hxj⟩ := c.arr
    exact .inr (.inr (.inl ⟨k, ⟨c.even, c.ne0, c.size, ho, hu, hv c.count (by omega) (by omega),
      hv c.tag (by omega) (by omega), hv c.mid (by omega) (by omega), hx,
      ⟨j, b, s, d, l, hw, hji, h.objAt hoj, hv h16 (by omega) (by omega), hv h24 (by omega) (by omega), hdl,
        fun j' o hj' => hxj j' o (by rw [← h.objects]; exact hj')⟩,
      fun hst => (c.start hst).imp fun _ h' => h'.imp fun _ h' => h'.imp fun _ h' =>
        ⟨h'.1, h.objAt h'.2.1, hv h'.2.2.1 (by omega) (by omega), h'.2.2.2⟩⟩, hk⟩))
  · exact .inr (.inr (.inr ⟨h1, c.move ho hu hx (hv c.count (by omega) (by omega))
      fun b k v h1 h2 hb => hv hb (by omega) h2⟩))
end
end

/-! ## Closed heaps -/

section
variable {G : List CEnt} {T T' : List Nat}

/-- Closedness of the references with a new or changed object `e` whose fields are `Lf`. -/
theorem closed_enter {e : CEnt} {Lf : List Nat} (hcl : CClosed G (Lf ++ T)) (hws : e.ws = Lf) :
    CClosed (e :: G) (e.a :: T) := by
  intro p hp
  have hp' : p = e.a ∨ p ∈ (Lf ++ T) ++ G.flatMap CEnt.ws := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl rfl
      · exact .inr (List.mem_append_left _ (List.mem_append_right _ hp))
    · rw [List.flatMap_cons] at hp
      rcases List.mem_append.mp hp with hp | hp
      · rw [hws] at hp; exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
      · exact .inr (List.mem_append_right _ hp)
  rcases hp' with rfl | hp'
  · exact .inr (by simp)
  · rcases hcl p hp' with h1 | h1
    · exact .inl h1
    · exact .inr (by simp [h1])

theorem closed_perm (hcl : CClosed G T) (hp : T.Perm T') : CClosed G T' := fun p hq =>
  hcl p (by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
    · exact List.mem_append_right _ hq)

/-- The references that are left when the object `g` of count 1 is taken out of the heap. -/
theorem closed_detach {s t : List CEnt} {g : CEnt} (hcl : CClosed (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) : CClosed (s ++ t) (g.ws ++ T) := by
  obtain ⟨hT0, hws⟩ := refs_one_iff h1
  intro p hp
  have hp' : p ∈ (g.a :: T) ++ (s ++ g :: t).flatMap CEnt.ws ∧ p ≠ g.a := by
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_append.mp hp with hp | hp
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, by simp, hp⟩),
          fun he => hws g (by simp) (he ▸ hp)⟩
      · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ hp), fun he => hT0 (he ▸ hp)⟩
    · obtain ⟨e, he, hp⟩ := List.mem_flatMap.mp hp
      have he' : e ∈ s ++ g :: t := by
        rcases List.mem_append.mp he with he | he
        · exact List.mem_append_left _ he
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
      exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he', hp⟩), fun h => hws e he' (h ▸ hp)⟩
  rcases hcl p hp'.1 with h2 | h2
  · exact .inl h2
  · right
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp h2
    rcases List.mem_append.mp he with he | he
    · exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd rfl hp'.2
      · exact List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
end

/-! ## A cell enters the heap again -/

variable [NumM]

/-- A change of the words of the entries that keeps their heap objects keeps the universe. -/
theorem uDisj_map {U : List CEnt} {f : CEnt → CEnt} (hU : UDisj U) (ha : ∀ e, (f e).a = e.a)
    (hi : ∀ e, (f e).i = e.i) (hs : ∀ e, (f e).s = e.s) (hr : ∀ e ∈ U, arrI (f e) = arrI e) : UDisj (U.map f) := by
  have hx : ∀ e ∈ U, idxs (f e) = idxs e := fun e he => by simp only [idxs, hi, hr e he]
  refine ⟨?_, fun e he => ?_, fun e he e' he' hne => ?_, fun hal e he hn => ?_⟩
  · rw [List.map_map, show CEnt.a ∘ f = CEnt.a from funext ha]; exact hU.nodup
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    rw [hs]; exact hU.size g hg
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    obtain ⟨g', hg', rfl⟩ := List.mem_map.mp he'
    rw [ha, ha] at hne
    unfold Sep
    rw [ha, ha, hs, hs, hx g hg, hx g' hg']; exact hU.disj g hg g' hg' hne
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    rw [ha]; exact hU.al hal g hg (by rw [← hr g hg]; exact hn)

omit [NumM] in
theorem set_perm {l : List Nat} {k v : Nat} (hk : k < l.length) (T : List Nat) :
    (l ++ v :: T).Perm (l.set k v ++ l[k] :: T) := by
  have e1 : l = l.take k ++ l[k] :: l.drop (k + 1) := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  have e2 : l.set k v = l.take k ++ v :: l.drop (k + 1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hk]
  rw [e2]
  generalize l[k] = w at e1 ⊢
  generalize l.take k = p at e1 ⊢
  generalize l.drop (k + 1) = q at e1 ⊢
  subst e1
  refine List.perm_iff_count.mpr fun c => ?_
  simp only [List.count_append, List.count_cons]; omega

variable [LiveB] {K : List CEnt} {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {T : List Nat}

/-- **An object `e` with one heap object enters the heap** with the references `Lf` as its fields and one
    reference: a new object, or a cell whose fields were taken out. -/
theorem _root_.PureVeir.Proof.RcMain.Free.CHeapX.enterA {Lf : List Nat} {e : CEnt} {U' : List CEnt}
    (h : CHeapX (e.i :: X) U m G (Lf ++ T))
    (hcl : CClosed G (Lf ++ T)) (hws : e.ws = Lf) (hc : CAny m' e 1) (hU' : UDisj U')
    (heU : e ∈ U') (hUU : ∀ g ∈ G, g ∈ U') (heG : e.a ∉ G.map CEnt.a)
    (hobj : ∀ g ∈ G, ∀ n, CAny m g n → CAny m' g n)
    (huo : ∀ e ∈ U', ∃ o : MemoryObject, m'.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s)
    (hui : ∀ e ∈ U', ∀ i ∈ idxs e, i < m'.objects.size)
    (hall : ∀ (i : Nat) (o : MemoryObject), m'.objects[i]? = some o → i ≠ e.i → m.objects[i]? = some o) :
    CHeapX X U' m' (e :: G) (e.a :: T) ∧ CClosed (e :: G) (e.a :: T) := by
  have hcl' := closed_enter hcl hws
  have hno : e.a ∉ (Lf ++ T) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl e.a hm with h1 | h1
    · have := hc.even; omega
    · exact heG h1
  have hrefs : ∀ c, c ≠ e.a → refs (e :: G) (e.a :: T) c = refs G (Lf ++ T) c := by
    intro c hc
    rw [refs_cons_ne hc]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
    omega
  have hrefs_e : refs (e :: G) (e.a :: T) e.a = 1 := by
    have h0 : refs G (Lf ++ T) e.a = 0 := refs_zero hno
    rw [refs_cons_self]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws] at h0 ⊢
    omega
  have hne : ∀ g ∈ G, g.a ≠ e.a := fun g hg he => heG (he ▸ List.mem_map.mpr ⟨g, hg, rfl⟩)
  refine ⟨⟨hU', fun g hg => ?_, ?_, fun g hg => ?_, fun p hp => ?_, huo, hui, fun hon =>
    ⟨fun i o hi hbi hf hl hX => ?_, fun g hg ht => ?_, (h.live hon).ord.enter
      (fun g hg hm => hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hm⟩)))
      (fun hm => hno (List.mem_append_left _ (List.mem_append_left _ (hws ▸ hm)))) (.inl trivial)⟩⟩, hcl'⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact heU
    · exact hUU g hg
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨heG, h.nodup⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [hrefs_e]; exact hc
    · rw [hrefs g.a (hne g hg)]; exact hobj g hg _ (h.obj g hg)
  · rcases hcl' p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · by_cases hie : i = e.i
    · exact ⟨e, List.mem_cons_self, hie ▸ self_mem_idxs e⟩
    · obtain ⟨g, hg, hgi⟩ := (h.live hon).all i o (hall i o hi hie) hbi hf hl (by simp [hie, hX])
      exact ⟨g, List.mem_cons_of_mem _ hg, hgi⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [hrefs_e]; omega
    · rw [hrefs g.a (hne g hg)]; exact (h.live hon).pos g hg ht

/-! ## The write in place -/

/-- **A change of the elements of an array of count 1 in place, on the main heap.** The held references are the
    array and `T`; the array gets the elements `ws'`, and afterwards the array and `T'` are held, with the same
    references in all. The tokens `K` and the number objects stay. -/
theorem _root_.PureVeir.Proof.RcMain.Free.Reu.CHeapX.upd1 [HasArr] {s t : List CEnt} {g : CEnt} {ws' T' : List Nat}
    (h : Reu.CHeapX K X U m (s ++ g :: t) (g.a :: T)) (hcl : CClosed (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) (hperm : (g.ws ++ T).Perm (ws' ++ T')) (hw : InObj g m m')
    (hc : CArr m g 1) (hc' : CArr m' { g with ws := ws' } 1) :
    ∃ U', U'.map CEnt.a = U.map CEnt.a ∧
      Reu.CHeapX K X U' m' ({ g with ws := ws' } :: (s ++ t)) (g.a :: T') ∧
      CClosed ({ g with ws := ws' } :: (s ++ t)) (g.a :: T') ∧
      total ({ g with ws := ws' } :: (s ++ t)) (g.a :: T') = total (s ++ g :: t) (g.a :: T) := by
  have hn := cArr_arrI hc
  have hn' := cArr_arrI hc'
  obtain ⟨hch, -, -, hne⟩ := h.toCHeapX.detach h1 hn
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.sub g hgG
  have hch' := hch.perm hperm
  have hcl' := closed_perm (closed_detach hcl h1) hperm
  -- the universe with the new words
  let g' : CEnt := { g with ws := ws' }
  let f : CEnt → CEnt := fun e => if e.a = g.a then { e with ws := ws' } else e
  have fa : ∀ e, (f e).a = e.a := fun e => by simp only [f]; split <;> rfl
  have fi : ∀ e, (f e).i = e.i := fun e => by simp only [f]; split <;> rfl
  have fs : ∀ e, (f e).s = e.s := fun e => by simp only [f]; split <;> rfl
  have hfg : f g = g' := by simp [f, g']
  have hfn : ∀ e, e.a ≠ g.a → f e = e := fun e he => by simp [f, he]
  have hfr : ∀ e ∈ U, arrI (f e) = arrI e := fun e he => by
    by_cases hea : e.a = g.a
    · rw [h.udisj.eq_of_a he hgU hea, hfg, hn]; exact hn'
    · rw [hfn e hea]
  have hd : ∀ e ∈ s ++ t, e.a + e.s ≤ g.a ∨ g.a + g.s ≤ e.a := fun e he =>
    (h.udisj.disj e (hch.sub e he) g hgU (hne e he)).2
  obtain ⟨e1, e2⟩ := CHeapX.enterA (e := g') (U' := U.map f) (m' := m') hch' hcl' rfl (cArr_any hc')
    (uDisj_map h.udisj fa fi fs hfr) (hfg ▸ List.mem_map.mpr ⟨g, hgU, rfl⟩)
    (fun e he => List.mem_map.mpr ⟨e, hch.sub e he, hfn e (hne e he)⟩)
    (fun hm => by obtain ⟨e, he, hea⟩ := List.mem_map.mp hm; exact hne e he hea)
    (fun e he n c => hw.cAny c (hd e he))
    (fun e he => by
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [fa, fi, fs, hw.objects]; exact h.uobj e₀ he₀)
    (fun e he i hi => by
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [hw.objects]
      refine h.uidx e₀ he₀ i ?_
      simpa only [idxs, fi, hfr e₀ he₀] using hi)
    (fun i o hi _ => by rw [← hw.objects]; exact hi)
  refine ⟨U.map f, by rw [List.map_map, show CEnt.a ∘ f = CEnt.a from funext fa],
    ⟨e1, fun k hk => ?_, h.tnd⟩, e2, ?_⟩
  · have hk := h.toks k hk
    have hka : k.a ≠ g.a := (hk.notG g hgG).symm
    refine ⟨List.mem_map.mpr ⟨k, hk.mem, hfn k hka⟩, hk.ws, fun e he => ?_, hk.notX,
      hw.cObj hk.obj (h.udisj.disj k hk.mem g hgU hka).2⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact hk.notG g hgG
    · refine hk.notG e ?_
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
  · have h2 := hperm.length_eq
    have h3 : wlen g = g.ws.length := wlen_of_none hn
    have h4 : wlen g' = ws'.length := wlen_of_none hn'
    simp only [g'] at h4
    simp only [total, List.length_append, List.length_cons, List.map_append, List.map_cons,
      List.sum_append, List.sum_cons, h3, h4] at h2 ⊢
    omega

end Arr
end PureVeir.Proof.RcMain.Free
