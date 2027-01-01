module

public import PureVeir.Proof.RcFree.Obj
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The counted heap with number objects, without leaks

`CHeapX X U m G T`: the live counted objects `G` of `m` (constructor objects, closures, number objects)
have exact counts for the references `T` held outside the heap, and `CLive` over all objects: every live
heap object from index `b` on is an object of `G`, or the digits of a number object of `G`; every object of
`G` has a reference; references go to older objects. The heap objects with an index in `X` are exceptions:
those that are being freed or built. The rules use `CHeap := CHeapX []`.

It is the heap of `RcLive/Heap.lean` for the counted objects of `Obj.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The parameter of the memory statement: `b`, the number of objects at the start of the run. -/
class LiveB where
  b : Nat

/-- The order of the references between the counted objects. An update in place can store a younger object into
    an older one, so the heap with reset and reuse asks for some rank (`on`); without `on` the rank is the
    index: references go to older objects. -/
class RankM where
  on : Prop

/-- References go to older objects: the clause of every file that does not name the instance. -/
@[reducible] instance (priority := low) RankM.old : RankM := ⟨False⟩

/-- A rank decreases along the references between the objects of `G`: the index, or any when `RankM.on`. -/
def OrdOK [RankM] (G : List CEnt) : Prop :=
  ∃ rk : CEnt → Nat, (RankM.on ∨ rk = CEnt.i) ∧ ∀ e ∈ G, ∀ e' ∈ G, e'.a ∈ e.ws → rk e' < rk e

theorem rank_bound (rk : CEnt → Nat) : ∀ G : List CEnt, ∃ M, ∀ e ∈ G, rk e ≤ M
  | [] => ⟨0, fun _ h => nomatch h⟩
  | g :: G => by
    obtain ⟨M, hM⟩ := rank_bound rk G
    refine ⟨rk g + M, fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | he
    · omega
    · have := hM e he; omega

theorem OrdOK.sub [RankM] {G G' : List CEnt} (h : OrdOK G) (hs : ∀ e ∈ G', e ∈ G) : OrdOK G' := by
  obtain ⟨rk, h0, hr⟩ := h
  exact ⟨rk, h0, fun e he e' he' hm => hr e (hs e he) e' (hs e' he') hm⟩

/-- An object that nothing refers to enters: with the index as rank, it is the youngest. -/
theorem OrdOK.enter [RankM] {G : List CEnt} {e : CEnt} (h : OrdOK G) (hG : ∀ g ∈ G, e.a ∉ g.ws)
    (he : e.a ∉ e.ws) (hi : RankM.on ∨ ∀ g ∈ G, g.i < e.i) : OrdOK (e :: G) := by
  classical
  obtain ⟨rk, h0, hr⟩ := h
  have hne : ∀ g ∈ e :: G, ∀ g' ∈ e :: G, g'.a ∈ g.ws → g'.a ≠ e.a ∧ g' ∈ G := fun g hg g' hg' hm => by
    have h1 : g'.a ≠ e.a := fun h => by
      rw [h] at hm
      rcases List.mem_cons.mp hg with rfl | hg
      · exact he hm
      · exact hG g hg hm
    rcases List.mem_cons.mp hg' with rfl | hg'
    · exact absurd rfl h1
    · exact ⟨h1, hg'⟩
  rcases hi with hi | hi
  · obtain ⟨M, hM⟩ := rank_bound rk G
    refine ⟨fun g => if g.a = e.a then M + 1 else rk g, .inl hi, fun g hg g' hg' hm => ?_⟩
    obtain ⟨h1, h2⟩ := hne g hg g' hg' hm
    by_cases hge : g.a = e.a
    · simp only [h1, hge, ite_true, ite_false]; have := hM g' h2; omega
    · simp only [h1, hge, ite_false]
      rcases List.mem_cons.mp hg with rfl | hg
      · exact absurd rfl hge
      · exact hr g hg g' h2 hm
  · rcases h0 with h0 | rfl
    · obtain ⟨M, hM⟩ := rank_bound rk G
      refine ⟨fun g => if g.a = e.a then M + 1 else rk g, .inl h0, fun g hg g' hg' hm => ?_⟩
      obtain ⟨h1, h2⟩ := hne g hg g' hg' hm
      by_cases hge : g.a = e.a
      · simp only [h1, hge, ite_true, ite_false]; have := hM g' h2; omega
      · simp only [h1, hge, ite_false]
        rcases List.mem_cons.mp hg with rfl | hg
        · exact absurd rfl hge
        · exact hr g hg g' h2 hm
    · refine ⟨CEnt.i, .inr rfl, fun g hg g' hg' hm => ?_⟩
      obtain ⟨-, h2⟩ := hne g hg g' hg' hm
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hi g' h2
      · exact hr g hg g' h2 hm

variable [NumM] [RankM]

/-- `CLive` over all objects, with exceptions `X`. A number object of an uncounted mode can be without
    reference. -/
structure CLiveX (b : Nat) (X : List Nat) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  all : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none →
    o.live = true → i ∉ X → ∃ e ∈ G, i ∈ idxs e
  pos : ∀ e ∈ G, Tight e → 0 < refs G T e.a
  ord : OrdOK G

section
variable {b : Nat} {X : List Nat} {m m' : MemoryState} {G : List CEnt} {T : List Nat}

theorem CLiveX.dframe (h : CLiveX b X m G T) {F : List CEnt} (hf : DFrame F m m') :
    CLiveX b X m' G T := by
  refine ⟨fun i o' hi hb hfr hl hX => ?_, h.pos, h.ord⟩
  have hlt : i < m.objects.size := by rw [← hf.size]; exact (Array.getElem?_eq_some_iff.mp hi).1
  obtain ⟨o'', h1, -, -, f1, l1⟩ := hf.kill i m.objects[i] (Array.getElem?_eq_getElem hlt)
  rw [hi] at h1; cases h1
  exact h.all i _ (Array.getElem?_eq_getElem hlt) hb (by rw [← f1]; exact hfr) (l1 hl) hX

theorem CLiveX.setT (h : CLiveX b X m G T) {T' : List Nat} (hT : ∀ e ∈ G, Tight e → 0 < refs G T' e.a) :
    CLiveX b X m G T' := ⟨h.all, hT, h.ord⟩

theorem CLiveX.uncover {i : Nat} (h : CLiveX b (i :: X) m G T)
    (hi : ∀ o : MemoryObject, m.objects[i]? = some o → o.live = false) : CLiveX b X m G T := by
  refine ⟨fun j o hj hb hf hl hX => h.all j o hj hb hf hl fun hm => ?_, h.pos, h.ord⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [hi o hj] at hl; cases hl
  · exact hX hm

theorem CLiveX.weaken {X' : List Nat} (h : CLiveX b X m G T) (hX : ∀ i ∈ X, i ∈ X') :
    CLiveX b X' m G T :=
  ⟨fun j o hj hb hf hl hn => h.all j o hj hb hf hl fun hm => hn (hX j hm), h.pos, h.ord⟩
end

omit [NumM] [RankM] in
theorem refs_le_cons (G : List CEnt) (T : List Nat) (a c : Nat) : refs G T c ≤ refs G (a :: T) c := by
  have := List.count_le_count_cons (a := c) (b := a) (l := T)
  unfold refs; omega

omit [NumM] [RankM] in
theorem refs_new (G : List CEnt) (Lf Tk : List Nat) (e : CEnt) (hws : e.ws = Lf) (c : Nat) :
    refs G (Lf ++ Tk) c ≤ refs (e :: G) (e.a :: Tk) c := by
  refine Nat.le_trans ?_ (refs_le_cons _ _ _ _)
  simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
  omega

/-! ## The counted heap -/

variable [LiveB]

/-- **The counted heap with number objects**, without leaks but for the heap objects `X`. -/
structure CHeapX (X : List Nat) (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) :
    Prop where
  udisj : UDisj U
  sub : ∀ e ∈ G, e ∈ U
  nodup : (G.map CEnt.a).Nodup
  obj : ∀ e ∈ G, CAny m e (refs G T e.a)
  valid : ∀ p ∈ T ++ G.flatMap CEnt.ws, URef U G m p
  uobj : ∀ e ∈ U, ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s
  uidx : ∀ e ∈ U, ∀ i ∈ idxs e, i < m.objects.size
  live : NumM.tidy → CLiveX LiveB.b X m G T

/-- **The counted heap with number objects, without leaks.** -/
abbrev CHeap (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop := CHeapX [] U m G T

theorem cHeap_init (m : MemoryState) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) : CHeap [] m [] [] :=
  ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp, by simp, by simp, fun hon =>
    ⟨fun i o hi hbi _ _ _ => by
      have := (Array.getElem?_eq_some_iff.mp hi).1; have := hb hon; omega, by simp, ⟨CEnt.i, .inr rfl, by simp⟩⟩⟩

variable {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {T Tk : List Nat}

theorem CHeapX.frame {F : List CEnt} (h : CHeapX X U m G T) (hf : DFrame F m m')
    (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a) : CHeapX X U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_, fun e he => ?_,
    fun e he i hi => by rw [hf.size]; exact h.uidx e he i hi, fun hon => (h.live hon).dframe hf⟩
  · exact hf.cAny (h.obj e he) (fun f hfF => h.udisj.disj e (h.sub e he) f (hFU f hfF) (hFG e he f hfF))
      fun f hfF => by have := h.udisj.size f (hFU f hfF); omega
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hf.persOut hFU h.udisj.size h1))
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    obtain ⟨o', ho', hb', hs', -, -⟩ := hf.kill e.i o ho
    exact ⟨o', ho', by rw [hb']; exact hb, by rw [hs']; exact hs⟩

/-- Killing a heap object of an entry `g` that is not counted; it is no longer an exception. -/
theorem CHeapX.kill_idx {g : CEnt} {i : Nat} (h : CHeapX (i :: X) U m G T) (hi : i ∈ idxs g) (hgU : g ∈ U)
    (hne : ∀ e ∈ G, e.a ≠ g.a) :
    CHeapX X U ({ m with objects := m.objects.modify i fun o => { o with live := false } }) G T := by
  have h' := h.frame (DFrame.kill_idx hi) (by simpa using hgU) (by simpa using hne)
  refine ⟨h'.udisj, h'.sub, h'.nodup, h'.obj, h'.valid, h'.uobj, h'.uidx,
    fun hon => (h'.live hon).uncover fun o ho => ?_⟩
  simp only [Array.getElem?_modify, ite_true] at ho
  obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp ho
  rfl

theorem CHeapX.kill {g : CEnt} (h : CHeapX (g.i :: X) U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a) :
    CHeapX X U ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) G T :=
  h.kill_idx (self_mem_idxs g) hgU hne

/-- All heap objects of an entry `g` that is not counted die; they are no longer exceptions. -/
theorem CHeapX.killed {g : CEnt} (h : CHeapX (idxs g ++ X) U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a)
    (hf : DFrame [g] m m') (hd : ∀ i ∈ idxs g, ∀ o : MemoryObject, m'.objects[i]? = some o → o.live = false) :
    CHeapX X U m' G T := by
  have h' := h.frame hf (by simpa using hgU) (by simpa using hne)
  refine ⟨h'.udisj, h'.sub, h'.nodup, h'.obj, h'.valid, h'.uobj, h'.uidx, fun hon =>
    ⟨fun j o hj hb hf' hl hX => (h'.live hon).all j o hj hb hf' hl fun hm => ?_, (h'.live hon).pos,
      (h'.live hon).ord⟩⟩
  rcases List.mem_append.mp hm with hm | hm
  · rw [hd j hm o hj] at hl; cases hl
  · exact hX hm

theorem frame_one {g : CEnt} (h : CHeapX X U m G T) (hg : g ∈ G) (hf : DFrame [g] m m') {e : CEnt}
    (he : e ∈ G) (hea : e.a ≠ g.a) {n : Nat} (hc : CAny m e n) : CAny m' e n :=
  hf.cAny hc (fun f hfF => by
      rw [List.mem_singleton.mp hfF]; exact h.udisj.disj e (h.sub e he) g (h.sub g hg) hea)
    fun f hfF => by rw [List.mem_singleton.mp hfF]; have := h.udisj.size g (h.sub g hg); omega

/-- **The decrement.** -/
theorem CHeapX.decr {g : CEnt} (h : CHeapX X U m G (g.a :: T)) (hg : g ∈ G) (htg : Tight g) (hs : SameOutside m m' g.a 4)
    {k : Nat} (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) :
    CHeapX X U m' G T := by
  have hf := DFrame.ofSameOutside hs
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, fun e he => by rw [hs.objects]; exact h.uidx e he,
    fun hon => ((h.live hon).dframe hf).setT fun e he ht => ?_⟩
  · by_cases hea : e.a = g.a
    · have heg : e = g := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      subst heg
      rw [refs_cons_self] at hk
      exact (h.obj e he).setCount hs (by rw [show refs G T e.a = k + 1 by omega]; exact hn) htg
    · rw [← refs_cons_ne (a := g.a) hea]
      exact frame_one h hg hf he hea (h.obj e he)
  · have hp' : p ∈ (g.a :: T) ++ G.flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
      · exact List.mem_append_right _ hp
    rcases h.valid p hp' with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hf.persOut (fun f hfF => by rw [List.mem_singleton.mp hfF]; exact h.sub g hg)
        h.udisj.size h1))
  · by_cases hea : e.a = g.a
    · rw [refs_cons_self] at hk; rw [hea]; omega
    · rw [← refs_cons_ne (a := g.a) hea]; exact (h.live hon).pos e he ht

/-- **Detaching an object of count 1**: its heap objects become exceptions. -/
theorem CHeapX.detachN {s t : List CEnt} {g : CEnt} (h : CHeapX X U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) :
    CHeapX (idxs g ++ X) U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧
      (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  have hcnt : T.count g.a = 0 ∧ ∀ e ∈ s ++ g :: t, g.a ∉ e.ws := by
    simp only [refs, List.count_cons, beq_self_eq_true, ite_true] at h1
    have hsum : ((s ++ g :: t).map fun e => e.ws.count g.a).sum = 0 := by omega
    refine ⟨by omega, fun e he ha => ?_⟩
    have hle : e.ws.count g.a ≤ ((s ++ g :: t).map fun e => e.ws.count g.a).sum :=
      nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩)
    have := List.count_pos_iff.mpr ha
    omega
  obtain ⟨hT0, hws⟩ := hcnt
  have hsub : (s ++ t).Sublist (s ++ g :: t) := List.Sublist.append_left (List.sublist_cons_self g t) s
  have hmem : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he => hsub.subset he
  have hne : ∀ e ∈ s ++ t, e.a ≠ g.a := by
    intro e he hea
    have hn := h.nodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hn
    obtain ⟨-, hn2, hn3⟩ := hn
    rw [List.nodup_cons] at hn2
    rcases List.mem_append.mp he with he | he
    · exact hn3 e.a (List.mem_map.mpr ⟨e, he, rfl⟩) g.a (List.mem_cons_self) hea
    · exact hn2.1 (hea ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨⟨h.udisj, fun e he => h.sub e (hmem e he), (h.nodup).sublist (hsub.map _),
    fun e he => ?_, fun p hp => ?_, h.uobj, h.uidx, fun hon => ⟨fun i o hi hb hf hl hX => ?_, fun e he ht => ?_,
      (h.live hon).ord.sub hmem⟩⟩, hT0, hws, hne⟩
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (hne e he)]
    exact h.obj e (hmem e he)
  · have hp' : p ∈ (g.a :: T) ++ (s ++ g :: t).flatMap CEnt.ws ∧ p ≠ g.a := by
      simp only [List.mem_append, List.mem_flatMap] at hp
      rcases hp with (hp | hp) | ⟨e, he, hp⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, by simp, hp⟩),
          fun he => hws g (by simp) (he ▸ hp)⟩
      · exact ⟨List.mem_append_left _ (List.mem_cons_of_mem _ hp),
          fun he => by rw [he] at hp; exact absurd (List.count_pos_iff.mpr hp) (by omega)⟩
      · exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hmem e (List.mem_append.mpr he), hp⟩),
          fun he' => hws e (hmem e (List.mem_append.mpr he)) (he' ▸ hp)⟩
    rcases h.valid p hp'.1 with h1 | h1 | h1
    · exact .inl h1
    · refine .inr (.inl ?_)
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      rcases List.mem_append.mp he with he | he
      · exact List.mem_map.mpr ⟨e, List.mem_append_left _ he, rfl⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact absurd rfl hp'.2
        · exact List.mem_map.mpr ⟨e, List.mem_append_right _ he, rfl⟩
    · exact .inr (.inr h1)
  · simp only [List.mem_append, not_or] at hX
    obtain ⟨e, he, hei⟩ := (h.live hon).all i o hi hb hf hl hX.2
    refine ⟨e, ?_, hei⟩
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd hei hX.1
      · exact List.mem_append_right _ he
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (hne e he)]
    exact (h.live hon).pos e (hmem e he) ht

/-- Detaching an object that is no number object. -/
theorem CHeapX.detach {s t : List CEnt} {g : CEnt} (h : CHeapX X U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) (hn : arrI g = none) :
    CHeapX (g.i :: X) U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧
      (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  have := h.detachN h1
  rwa [idxs_of_none hn] at this

/-- Any number of references to an untracked number object. -/
theorem CHeapX.reT {g : CEnt} {T' : List Nat} (h : CHeapX X U m G T) (hg : g ∈ G) (htg : ¬ Tight g)
    (hr : ∀ c, c ≠ g.a → refs G T' c = refs G T c) (hT : ∀ p ∈ T', p = g.a ∨ p ∈ T) :
    CHeapX X U m G T' := by
  have he' : ∀ e ∈ G, e.a = g.a → e = g := fun e he h' => h.udisj.eq_of_a (h.sub e he) (h.sub g hg) h'
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_, h.uobj, h.uidx,
    fun hon => (h.live hon).setT fun e he ht => ?_⟩
  · by_cases hea : e.a = g.a
    · obtain rfl := he' e he hea
      exact (h.obj e he).re htg _
    · rw [hr _ hea]; exact h.obj e he
  · rcases List.mem_append.mp hp with hp | hp
    · rcases hT p hp with rfl | hp
      · exact .inr (.inl (List.mem_map.mpr ⟨g, hg, rfl⟩))
      · exact h.valid p (List.mem_append_left _ hp)
    · exact h.valid p (List.mem_append_right _ hp)
  · have hea : e.a ≠ g.a := fun h' => htg (he' e he h' ▸ ht)
    rw [hr _ hea]; exact (h.live hon).pos e he ht

/-- A store into the count of an untracked number object. -/
theorem CHeapX.touch {g : CEnt} (h : CHeapX X U m G T) (hg : g ∈ G) (htg : ¬ Tight g)
    (hs : SameOutside m m' g.a 4) {c : Nat} (hn : BytesVal m' g.a 4 c) (hk : ∀ n, CntOK n c) :
    CHeapX X U m' G T := by
  have hf := DFrame.ofSameOutside hs
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, fun e he => by rw [hs.objects]; exact h.uidx e he,
    fun hon => (h.live hon).dframe hf⟩
  · by_cases hea : e.a = g.a
    · obtain rfl := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      obtain ⟨c', hc, -⟩ := (h.obj e he).num_of_loose htg
      exact .inr (.inr (.inl ⟨c, hc.setCount hs hn, hk _⟩))
    · exact frame_one h hg hf he hea (h.obj e he)
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (hf.persOut (fun f hfF => by rw [List.mem_singleton.mp hfF]; exact h.sub g hg)
        h.udisj.size h1))

theorem CHeapX.drop {a : Nat} (h : CHeapX X U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeapX X U m G T := by
  have hne : ∀ e ∈ G, e.a ≠ a := fun e he he' => ha (he' ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => h.valid p ?_, h.uobj, h.uidx,
    fun hon => (h.live hon).setT fun e he ht => ?_⟩
  · rw [← refs_cons_ne (a := a) (hne e he)]; exact h.obj e he
  · rcases List.mem_append.mp hp with hp | hp
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hp)
    · exact List.mem_append_right _ hp
  · rw [← refs_cons_ne (a := a) (hne e he)]; exact (h.live hon).pos e he ht

theorem CHeapX.not_mem_of_odd {a : Nat} (h : CHeapX X U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  have := (h.obj e he).even; omega

theorem CHeapX.not_mem_of_pers {a : Nat} (h : CHeapX X U m G T) (ha : PersOut U m a) :
    a ∉ G.map CEnt.a := by
  intro hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
  obtain ⟨-, -, -, j, b, s, -, -, -, hU⟩ := ha
  have h1 := (hU e (h.sub e he)).2
  have h2 := h.udisj.size e (h.sub e he)
  omega

theorem CHeapX.cons_odd {p : Nat} (h : CHeapX X U m G Tk) (hp : p % 2 = 1) : CHeapX X U m G (p :: Tk) := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun q hq => ?_, h.uobj, h.uidx,
    fun hon => (h.live hon).setT fun e he ht => Nat.lt_of_lt_of_le ((h.live hon).pos e he ht) (refs_le_cons _ _ _ _)⟩
  · rw [refs_cons_ne (fun he' => by have := (h.obj e he).even; omega)]; exact h.obj e he
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact .inl hp
      · exact h.valid q (List.mem_append_left _ hq)
    · exact h.valid q (List.mem_append_right _ hq)

/-- **The increment.** -/
theorem CHeapX.incr {g : CEnt} (h : CHeapX X U m G Tk) (hg : g ∈ G) (htg : Tight g) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeapX X U m' G (g.a :: Tk) := by
  have hf := DFrame.ofSameOutside hs
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, fun e he => by rw [hs.objects]; exact h.uidx e he,
    fun hon => ((h.live hon).dframe hf).setT fun e he ht =>
      Nat.lt_of_lt_of_le ((h.live hon).pos e he ht) (refs_le_cons _ _ _ _)⟩
  · by_cases hea : e.a = g.a
    · have heg : e = g := h.udisj.eq_of_a (h.sub e he) (h.sub g hg) hea
      subst heg
      exact (h.obj e he).setCount hs (by rw [refs_cons_self, hk]; exact hn) htg
    · rw [refs_cons_ne hea]
      exact frame_one h hg hf he hea (h.obj e he)
  · have hval : ∀ q ∈ Tk ++ G.flatMap CEnt.ws, URef U G m' q := fun q hq => by
      rcases h.valid q hq with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (hf.persOut (fun f hfF => by rw [List.mem_singleton.mp hfF]; exact h.sub g hg)
          h.udisj.size h1))
    rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (.inl (List.mem_map.mpr ⟨g, hg, rfl⟩))
      · exact hval p (List.mem_append_left _ hp)
    · exact hval p (List.mem_append_right _ hp)

theorem CHeapX.perm {Tk' : List Nat} (h : CHeapX X U m G Tk) (hp : Tk.Perm Tk') : CHeapX X U m G Tk' := by
  have hr : ∀ c, refs G Tk' c = refs G Tk c := fun c => by simp [refs, hp.count_eq]
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => by rw [hr]; exact h.obj e he, fun p hq => h.valid p ?_,
    h.uobj, h.uidx, fun hon => (h.live hon).setT fun e he => fun ht => by rw [hr]; exact (h.live hon).pos e he ht⟩
  rcases List.mem_append.mp hq with hq | hq
  · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
  · exact List.mem_append_right _ hq

theorem refs_le_total (h : CHeapX X U m G T) (Tk : List Nat) {c : Nat} (hc : c % 2 = 0) :
    refs G Tk c ≤ total G Tk := by
  have h1 := List.count_le_length (a := c) (l := Tk)
  have h2 : ∀ L : List CEnt, (∀ e ∈ L, e ∈ G) → (L.map fun e => e.ws.count c).sum ≤ (L.map wlen).sum := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      intro hL
      have := ih fun e he => hL e (List.mem_cons_of_mem _ he)
      have := count_le_wlen e hc (h.obj e (hL e List.mem_cons_self)).numWs
      simp only [List.map_cons, List.sum_cons]; omega
  have := h2 G fun _ h => h
  unfold refs total; omega

/-! ## New objects -/

/-- A counted object that was an exception enters the heap. -/
theorem CHeapX.addCore {Lf : List Nat} {e : CEnt} (h : CHeapX (idxs e ++ X) U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ ∀ i ∈ idxs g, ∀ k ∈ idxs e, i < k)
    (h16 : NumM.al → arrI e = none → e.a % 16 = 0) :
    CHeapX X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) := by
  have hne : ∀ g ∈ U, g.a ≠ e.a := fun g hg => by have := (hU g hg).1; omega
  have heG : e.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm
    exact hne g (h.sub g hg) hga
  have hno : e.a ∉ (Lf ++ Tk) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl e.a hm with h1 | h1
    · have := hc.even; omega
    · exact heG h1
  have hcl' : CClosed (e :: G) (e.a :: Tk) := by
    intro p hp
    have hp' : p = e.a ∨ p ∈ (Lf ++ Tk) ++ G.flatMap CEnt.ws := by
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
  have hrefs : ∀ c, c ≠ e.a → refs (e :: G) (e.a :: Tk) c = refs G (Lf ++ Tk) c := by
    intro c hc
    rw [refs_cons_ne hc]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
    omega
  have hrefs_e : refs (e :: G) (e.a :: Tk) e.a = 1 := by
    have h0 : refs G (Lf ++ Tk) e.a = 0 := refs_zero hno
    rw [refs_cons_self]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws] at h0 ⊢
    omega
  have hud : UDisj (e :: U) := by
    refine ⟨?_, fun g hg => ?_, fun g hg g' hg' hne' => ?_, fun ha g hg hgn => by
      rcases List.mem_cons.mp hg with rfl | hg
      · exact h16 ha hgn
      · exact h.udisj.al ha g hg hgn⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact hne g hg hga, h.udisj.nodup⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · have := hc.size; omega
      · exact h.udisj.size g hg
    · rcases List.mem_cons.mp hg with hge | hgU <;> rcases List.mem_cons.mp hg' with hge' | hgU'
      · exact absurd (by rw [hge, hge']) hne'
      · rw [hge]; have := hU g' hgU'
        exact ⟨fun i hi hi' => Nat.lt_irrefl _ (this.2 i hi' i hi), .inr (by omega)⟩
      · rw [hge']; have := hU g hgU
        exact ⟨fun i hi hi' => Nat.lt_irrefl _ (this.2 i hi i hi'), .inl (by omega)⟩
      · exact h.udisj.disj g hgU g' hgU' hne'
  refine ⟨⟨hud, fun g hg => ?_, ?_, fun g hg => ?_, fun p hp => ?_, fun g hg => ?_, fun g hg => ?_,
    fun hon => ⟨fun i o hi hbi hf hl hX => ?_, fun g hg ht => ?_, (h.live hon).ord.enter
      (fun g hg hm => hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hm⟩)))
      (fun hm => hno (List.mem_append_left _ (List.mem_append_left _ (hws ▸ hm))))
      (.inr fun g hg => (hU g (h.sub g hg)).2 _ (self_mem_idxs g) _ (self_mem_idxs e))⟩⟩, hcl'⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.sub g hg)
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨heG, h.nodup⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [hrefs_e]; exact hc
    · rw [hrefs g.a (hne g (h.sub g hg))]; exact h.obj g hg
  · rcases hcl' p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨o, ho, -, -, hb, hs, -⟩ := hc.obj; exact ⟨o, ho, hb, hs⟩
    · exact h.uobj g hg
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact hc.idx_lt
    · exact h.uidx g hg
  · by_cases hie : i ∈ idxs e
    · exact ⟨e, List.mem_cons_self, hie⟩
    · obtain ⟨g, hg, hgi⟩ := (h.live hon).all i o hi hbi hf hl (by simp [hie, hX])
      exact ⟨g, List.mem_cons_of_mem _ hg, hgi⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [refs_cons_self]; omega
    · exact Nat.lt_of_lt_of_le ((h.live hon).pos g hg ht) (refs_new G Lf Tk e hws g.a)

omit [LiveB] in
theorem wlen_of_none {e : CEnt} (h : arrI e = none) : wlen e = e.ws.length := by simp [wlen, h]

theorem total_new (G : List CEnt) (Lf Tk : List Nat) (e : CEnt) (hws : e.ws = Lf) (hn : arrI e = none) :
    total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  have := wlen_of_none hn
  rw [hws] at this
  simp only [total, List.length_cons, List.length_append, List.map_cons, List.sum_cons]
  omega

/-- An object built outside the counted heap (an exception) enters it. -/
theorem CHeapX.addAny {Lf : List Nat} {e : CEnt} (h : CHeapX (e.i :: X) U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ ∀ i ∈ idxs g, i < e.i) (hn : arrI e = none)
    (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2⟩ := CHeapX.addCore (X := X) (by rw [idxs_of_none hn]; exact h) hcl hws hc (fun g hg =>
    ⟨(hU g hg).1, fun i hi k hk => by
      rw [idxs_of_none hn, List.mem_singleton] at hk; rw [hk]; exact (hU g hg).2 i hi⟩) fun ha _ => h16 ha
  exact ⟨h1, h2, total_new G Lf Tk e hws hn⟩

/-- **A new number object enters the heap** with one reference. -/
theorem CHeapX.addNum {e : CEnt} (h : CHeapX (idxs e ++ X) U m G Tk) (hcl : CClosed G Tk) {c : Nat}
    (hc : CNum m e c) (hk : CntOK 1 c)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ ∀ i ∈ idxs g, ∀ k ∈ idxs e, i < k) :
    CHeapX X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G Tk + 1 := by
  obtain ⟨j, -, -, -, -, hw, -⟩ := id hc.arr
  obtain ⟨h1, h2⟩ := CHeapX.addCore (X := X) (Lf := [numWord j]) (Tk := Tk) (h.cons_odd (numWord_odd j))
    (fun p hp => by
      rcases List.mem_cons.mp (show p ∈ numWord j :: (Tk ++ G.flatMap CEnt.ws) from hp) with rfl | hp
      · exact .inl (numWord_odd j)
      · exact hcl p hp) hw (.inr (.inr (.inl ⟨c, hc, hk⟩))) hU fun _ h => by simp [arrI_num hw] at h
  refine ⟨h1, h2, ?_⟩
  have : wlen e = 0 := by simp [wlen, arrI_num hw]
  simp only [total, List.length_cons, List.map_cons, List.sum_cons, this]
  omega

/-- The heap beyond a fresh region: the live heap objects of the region become exceptions. -/
theorem CHeapX.freshX {X' : List Nat} (h : CHeapX X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hX : ∀ i ∈ X, i ∈ X') (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o →
      m.objects.size ≤ j → o.frame = none → o.live = true → j ∈ X') : CHeapX X' U m' G T := by
  have hsz : ∀ i, i < m.objects.size → i < m'.objects.size := fun i hi =>
    (Array.getElem?_eq_some_iff.mp (hF.objs i _ (Array.getElem?_eq_getElem hi))).1
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => (h.obj e he).fresh hF, fun p hp => ?_, fun e he => ?_,
    fun e he i hi => hsz i (h.uidx e he i hi), fun hon =>
      ⟨fun i o hi hb hf hlv hn => ?_, (h.live hon).pos, (h.live hon).ord⟩⟩
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := h1
      have hbs : b + s < A := by
        obtain ⟨o, hoi, -, -, hob, hos, -⟩ := ho
        have := hF.past o (Array.mem_of_getElem? hoi); omega
      exact .inr (.inr ⟨h2, h0, hF.byteVal hb (by omega), j, b, s, hF.objAt ho, h3, h4, hU⟩)
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    exact ⟨o, hF.objs _ _ ho, hb, hs⟩
  · by_cases his : i < m.objects.size
    · have hi' : m.objects[i]? = some m.objects[i] := Array.getElem?_eq_getElem his
      have := hF.objs i _ hi'
      rw [hi] at this; cases this
      exact (h.live hon).all i _ hi' hb hf hlv fun hm => hn (hX i hm)
    · exact absurd (hnew i o hi (by omega) hf hlv) hn

/-- The heap beyond a fresh region of stack objects. -/
theorem CHeapX.fresh (h : CHeapX X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
      o.frame ≠ none) : CHeapX X U m' G T :=
  h.freshX hF (fun _ h => h) fun j o hj hs hf _ => absurd hf (hnew j o hj hs)

/-- Every entry lies below a fresh region, with smaller indices. -/
theorem CHeapX.below (h : CHeapX X U m G T) {A : Nat} (hpast : ∀ o ∈ m.objects, o.base.toNat + o.size < A) :
    ∀ g ∈ U, g.a + g.s < A ∧ ∀ i ∈ idxs g, i < m.objects.size := fun g hg => by
  obtain ⟨o, ho, hb, hs⟩ := h.uobj g hg
  have := hpast o (Array.mem_of_getElem? ho)
  exact ⟨by omega, h.uidx g hg⟩

theorem CHeapX.allocAny {Lf : List Nat} {e : CEnt} (h : CHeapX X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CAny m' e 1)
    (hn : arrI e = none) (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  have hF := hN.freshAbove (by have := hc.lt; omega)
  refine (h.freshX (X' := e.i :: X) hF (fun i hi => List.mem_cons_of_mem _ hi) fun j o hj hs _ _ => ?_).addAny
    hcl hws hc (fun g hg => by rw [hN.idx]; exact h.below hN.past g hg) hn h16
  obtain ⟨on, hpush, -⟩ := hN.objects
  have hlt := (Array.getElem?_eq_some_iff.mp hj).1
  rw [hpush, Array.size_push] at hlt
  rw [hN.idx, show j = m.objects.size by omega]; exact List.mem_cons_self

theorem CHeapX.alloc {Lf : List Nat} {e : CEnt} (h : CHeapX X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CObj m' e 1)
    (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 :=
  h.allocAny hcl hN hws (Or.inl hc) (cObj_arrI hc) h16

theorem CHeapX.allocClo {m'' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer} {P : Pointer}
    (h : CHeapX X U m G (qs.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (qs.map (·.address.toNat) ++ Tk))
    (hal : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    CHeapX X (cloEnt m qs P :: U) m'' (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      CClosed (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      total (cloEnt m qs P :: G) (P.address.toNat :: Tk) =
        total G (qs.map (·.address.toNat) ++ Tk) + 1 := by
  obtain ⟨hN, hc, -⟩ := cloInit_facts hal hlen hs
  exact h.allocAny hcl hN rfl (Or.inr (Or.inl hc)) (cClo_arrI hc) fun _ => (allocPap_facts hal hlen).2.2.2.1

/-- Closedness after `pg_dec`. -/
theorem CClosed.after {G' : List CEnt} {p : Nat} (hcl : CClosed G (p :: Tk)) (hsub : G'.Sublist G)
    (h' : CHeapX X U m' G' Tk) (hGU : ∀ e ∈ G, e ∈ U) : CClosed G' Tk := by
  intro q hq
  have hq' : q ∈ (p :: Tk) ++ G.flatMap CEnt.ws := by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (List.mem_cons_of_mem _ hq)
    · obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hsub.subset he, hqe⟩)
  rcases hcl q hq' with h1 | h1
  · exact .inl h1
  · rcases h'.valid q hq with h2 | h2 | h2
    · exact .inl h2
    · exact .inr h2
    · exfalso
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      obtain ⟨-, -, -, j, b, s, -, -, -, hU⟩ := h2
      have := (hU e (hGU e he)).2
      have := h'.udisj.size e (hGU e he)
      omega

theorem CHeapX.scalarAt {D : List Nat} {m₀ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeapX X U m G Tk) {g : CEnt} (hg : g ∈ G) {b k v : Nat} (h : ScalarAt m₀ b k v)
    (h1 : g.a + 8 ≤ b) (h2 : b + k ≤ g.a + g.s) : ScalarAt m b k v := by
  refine hv.scalarAt h (hch.udisj.rcAvoid (hch.sub g hg) (by omega) h2) ?_
  obtain ⟨o, hoi, hl, hf, hob, hos, hlt⟩ := (hch.obj g hg).obj
  exact ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

/-! ## What is live at the end -/

/-- The object `e` of `G` is reachable from the references `T`, or it is an untracked number object. -/
theorem CHeapX.reach (hon : NumM.tidy) (h : CHeap U m G T) : ∀ e ∈ G, Reach G T e ∨ ¬ Tight e := by
  obtain ⟨rk, -, hrk⟩ := (h.live hon).ord
  obtain ⟨M, hM⟩ := rank_bound rk G
  have key : ∀ n, ∀ e ∈ G, M + 1 - rk e ≤ n → Reach G T e ∨ ¬ Tight e := by
    intro n
    induction n with
    | zero => intro e he hn; have := hM e he; omega
    | succ n ih =>
      intro e he hn
      by_cases ht : Tight e
      · rcases RcMain.ref_cases ((h.live hon).pos e he ht) with hT | ⟨e', he', hw⟩
        · exact .inl (.root e he hT)
        · have h1 := hrk e' he' e he hw
          have h2 := hM e' he'
          rcases ih e' he' (by omega) with hr | hr
          · exact .inl (.step e' e hr he hw)
          · exfalso
            obtain ⟨c, hc, -⟩ := (h.obj e' he').num_of_loose hr
            obtain ⟨j, -, -, -, -, hw', -⟩ := hc.arr
            rw [hw', List.mem_singleton] at hw
            have := (h.obj e he).even; have := numWord_odd j; omega
      · exact .inr ht
  exact fun e he => key _ e he (Nat.le_refl _)

/-- **If the references from outside are boxes and numbers, every live heap object of the run is a number
    object or its digits**, in each mode of a tidy runtime. -/
theorem CHeapX.live_num (hon : NumM.tidy) (h : CHeap U m G T)
    (hT : ∀ e ∈ G, e.a ∈ T → ∃ c, CNum m e c) {i : Nat} {o : MemoryObject} (hi : m.objects[i]? = some o)
    (hb : LiveB.b ≤ i) (hf : o.frame = none) (hl : o.live = true) :
    ∃ e ∈ G, i ∈ idxs e ∧ ∃ c, CNum m e c := by
  obtain ⟨e, he, hie⟩ := (h.live hon).all i o hi hb hf hl (by simp)
  refine ⟨e, he, hie, ?_⟩
  rcases CHeapX.reach hon h e he with hr | hr
  · clear hi he hie
    induction hr with
    | root e he hT' => exact hT e he hT'
    | step e₁ e₂ _ he₂ hw₂ ih =>
      obtain ⟨c, hc⟩ := ih
      obtain ⟨j, -, -, -, -, hw, -⟩ := hc.arr
      rw [hw, List.mem_singleton] at hw₂
      have := (h.obj e₂ he₂).even; have := numWord_odd j; omega
  · obtain ⟨c, hc, -⟩ := (h.obj e he).num_of_loose hr
    exact ⟨c, hc⟩

/-- Every entry is tight when no number has count 0. -/
theorem CHeapX.tight (hcn : NumM.cnt ≠ .zero) {X : List Nat} (h : CHeapX X U m G T) {e : CEnt} (he : e ∈ G) :
    Tight e := by
  by_cases ht : Tight e
  · exact ht
  · obtain ⟨c, -, hk⟩ := (h.obj e he).num_of_loose ht
    exact absurd (hk.eq_zero fun h => ht (.inl h)).2 hcn

/-- **If the result is a box, every heap object of the run is freed**, when numbers are counted or there are
    none. -/
theorem CHeapX.none_of_box (hon : NumM.tidy) (hcn : NumM.cnt ≠ .zero) {p : Nat} (h : CHeap U m G [p])
    (hp : p % 2 = 1) {i : Nat}
    {o : MemoryObject} (hi : m.objects[i]? = some o) (hb : LiveB.b ≤ i) (hf : o.frame = none) :
    o.live = false := by
  cases hl : o.live with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨e, he, -⟩ := (h.live hon).all i o hi hb hf hl (by simp)
    have hr := (CHeapX.reach hon h e he).resolve_right fun h' => h' (h.tight hcn he)
    clear hi he
    induction hr with
    | root e he hT =>
      have := (h.obj e he).even
      simp only [List.mem_singleton] at hT
      omega
    | step e e' _ _ _ ih => exact ih

/-- **If the result is a number object, it is the only counted object**, when numbers are counted: its
    count is 1, and the live heap objects of the run are the number object and its digits. -/
theorem CHeapX.only_num (hon : NumM.tidy) (hcn : NumM.cnt = .counted) {e : CEnt} (h : CHeap U m G [e.a])
    (he : e ∈ G) {n : Nat}
    (hc : CNum m e n) : G = [e] ∧ CNum m e 1 ∧ ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o →
      LiveB.b ≤ i → o.frame = none → o.live = true → i ∈ idxs e := by
  obtain ⟨j, b, s, d, l, hw, -⟩ := id hc.arr
  have hall : ∀ e' ∈ G, e' = e := by
    intro e' he'
    have hr := (CHeapX.reach hon h e' he').resolve_right fun h => h (.inl hcn)
    clear he'
    induction hr with
    | root e' he' hT =>
      exact h.udisj.eq_of_a (h.sub e' he') (h.sub e he) (by simpa using hT)
    | step e₁ e₂ _ he₂ hw₂ ih =>
      subst ih
      rw [hw, List.mem_singleton] at hw₂
      have := (h.obj e₂ he₂).even; have := numWord_odd j; omega
  have hG : G = [e] := by
    have hn := h.nodup
    match G, hall, hn, he with
    | [x], hall, _, _ => rw [hall x (by simp)]
    | x :: y :: G', hall, hn, _ =>
      rw [hall x (by simp), hall y (by simp)] at hn
      simp at hn
  subst hG
  have h1 : refs [e] [e.a] e.a = 1 := by
    have : numWord j ≠ e.a := fun hh => by have := hc.even; have := numWord_odd j; omega
    simp [refs, hw, this]
  refine ⟨rfl, ?_, fun i o hi hb hf hl => ?_⟩
  · have := h.obj e (by simp)
    rw [h1] at this
    obtain ⟨c, hc', hk⟩ := this.cNum_of_tag hc.tag
    rw [hk.eq hcn] at hc'; exact hc'
  · obtain ⟨e', he', hi'⟩ := (h.live hon).all i o hi hb hf hl (by simp)
    rw [List.mem_singleton.mp he'] at hi'; exact hi'

end PureVeir.Proof.RcMain.Free
