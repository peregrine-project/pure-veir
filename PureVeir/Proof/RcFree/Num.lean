module

public import PureVeir.Proof.RcFree.PrimRun
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Counted numbers in the heap and in the view

* `cntRep`: the representation of numbers of `2^63` and more: that of `Mpn.limbRep` without the header
  word, of which it fixes the tag byte only. The count is free, so a number of the view, where counts are
  masked, is the number of the memory (`CHeapX.natObj`).
* `CHeapX.growX`: the counted heap when the memory grows.
* `CHeapX.rtResult`: **the result of a runtime call with the contract `CntMem`** is a new reference of the
  counted heap, and the right number in a view that extends the view before.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow enterF)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The representation -/

/-- The number object at `a` with the limbs `ls` at `d`, with any count. -/
structure CntObj (m : MemoryState) (a d : Nat) (ls : List Nat) : Prop where
  even : a % 2 = 0
  holds : HeapHolds m a 32
  tag : ScalarAt m (a + 7) 1 250
  sign : ScalarAt m (a + 8) 1 0
  size : ScalarAt m (a + 16) 8 ls.length
  digits : ScalarAt m (a + 24) 8 d
  limbs : Mpn.LimbsAt m d ls
  low : 65536 ≤ d

/-- The object at `a` represents `n ≥ 2^63`. -/
def CntAt (m : MemoryState) (a n : Nat) : Prop :=
  2 ^ 63 ≤ n ∧ ∃ d ls, CntObj m a d ls ∧ Mpn.Norm ls ∧ Mpn.lval ls = n

/-- **The representation of counted numbers.** -/
def cntRep : NatRep where
  At := CntAt
  mono he h := ⟨h.1, h.2.imp fun _ h => h.imp fun _ h =>
    ⟨⟨h.1.even, h.1.holds.mono he, h.1.tag.mono he, h.1.sign.mono he, h.1.size.mono he, h.1.digits.mono he,
      h.1.limbs.mono he, h.1.low⟩, h.2⟩⟩
  up hm h := ⟨h.1, h.2.imp fun _ h => h.imp fun _ h =>
    ⟨⟨h.1.even, h.1.holds.up hm, h.1.tag.up hm, h.1.sign.up hm, h.1.size.up hm, h.1.digits.up hm,
      h.1.limbs.up hm, h.1.low⟩, h.2⟩⟩
  tag h := by
    obtain ⟨-, d, ls, h, -, -⟩ := h
    exact ⟨h.holds.sub (by omega) (by omega), h.even, h.tag⟩

/-- A number object with count 0 is one of `cntRep`. -/
theorem cntAt_of_limbAt {m : MemoryState} {a n : Nat} (h : Mpn.limbRep.At m a n) : cntRep.At m a n := by
  have ht := Mpn.limbRep.tag h
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := h
  exact ⟨h63, d, ls, ⟨ht.2.1, ho.holds, ht.2.2, ho.sign, ho.size, ho.digits, ho.limbs, ho.low⟩, hN, hl⟩

theorem cntRep_unique {m : MemoryState} {a n n' : Nat} (h : cntRep.At m a n) (h' : cntRep.At m a n') :
    n = n' := by
  obtain ⟨-, d, ls, ho, -, rfl⟩ := h
  obtain ⟨-, d', ls', ho', -, rfl⟩ := h'
  have hd : d = d' := Mpn.scalarAt_unique ho.digits ho'.digits
  subst hd
  rw [ho.limbs.words.unique ho'.limbs.words (Mpn.scalarAt_unique ho.size ho'.size)]

theorem natObj_cntRep_unique {m : MemoryState} {a n n' : Nat} (h : NatObj cntRep m a n)
    (h' : NatObj cntRep m a n') : n = n' := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · rcases h' with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · simp only [boxWord] at h4; omega
    · have := (cntRep.tag h4).2.1; simp only [boxWord] at this; omega
  · rcases h' with ⟨h3, rfl⟩ | ⟨h3, h4⟩
    · have := (cntRep.tag h2).2.1; simp only [boxWord] at this; omega
    · exact cntRep_unique h2 h4

/-! ## The counted objects when the memory grows -/

section
variable {m m' : MemoryState} [NumM]

theorem CNum.grow (hg : Grow m m') {e : CEnt} {n : Nat} (c : CNum m e n) : CNum m' e n := by
  have hs := c.size
  have ho := c.obj
  obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hx⟩ := c.arr
  exact ⟨c.even, c.ne0, c.size, hg.objAt ho, hg.objUniq ho c.uniq, hg.byteVal ho c.count (by omega) (by omega),
    hg.byteVal ho c.tag (by omega) (by omega), hg.byteVal ho c.mid (by omega) (by omega), hg.excl ho c.excl,
    ⟨j, b, s, d, l, hw, hji, hg.objAt hoj, hg.byteVal ho h16 (by omega) (by omega),
      hg.byteVal ho h24 (by omega) (by omega), hdl, hg.excl hoj hx⟩,
    fun h => (c.start h).imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
      ⟨h.1, hg.objAt h.2.1, hg.byteVal ho h.2.2.1 (by omega) (by omega), h.2.2.2⟩⟩

/-- An array of either kind when the memory grows. -/
theorem cSeq_grow (hg : Grow m m') {e : CEnt} {n : Nat} (c : CSeq m e n) : CSeq m' e n :=
  have hs := c.size
  c.move (hg.objAt c.obj) (hg.objUniq c.obj c.uniq) (hg.excl c.obj c.excl)
    (hg.byteVal c.obj c.count (by omega) (by omega)) fun _ _ _ h1 h2 h => hg.byteVal c.obj h (by omega) h2

theorem CAny.grow (hg : Grow m m') {e : CEnt} {n : Nat} (hc : CAny m e n) : CAny m' e n := by
  rcases hc with c | c | c | ⟨h1, c⟩
  · rcases hg.cAny (.inl c) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases hg.cAny (.inr c) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inl (c.imp fun _ h => ⟨h.1.grow hg, h.2⟩)))
  · exact .inr (.inr (.inr ⟨h1, cSeq_grow hg c⟩))

variable [LiveB] [RankM] {X : List Nat} {U G : List CEnt} {T : List Nat}

/-- The counted heap when the memory grows: the new live heap objects become exceptions. -/
theorem CHeapX.growX {X' : List Nat} (h : CHeapX X U m G T) (hg : Grow m m')
    (hX : ∀ i ∈ X, i ∈ X') (hnew : NumM.tidy → ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o →
      m.objects.size ≤ j → o.frame = none → o.live = true → j ∈ X') : CHeapX X' U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => (h.obj e he).grow hg, fun p hp => ?_, fun e he => ?_,
    fun e he i hi => Nat.lt_of_lt_of_le (h.uidx e he i hi) hg.size, fun hon =>
      ⟨fun i o hi hb hf hlv hn => ?_, (h.live hon).pos, (h.live hon).ord⟩⟩
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := h1
      exact .inr (.inr ⟨h2, h0, hg.byteVal ho hb h3 h4, j, b, s, hg.objAt ho, h3, h4, hU⟩)
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    exact ⟨o, hg.objs _ _ ho, hb, hs⟩
  · by_cases his : i < m.objects.size
    · have hi' : m.objects[i]? = some m.objects[i] := Array.getElem?_eq_getElem his
      have := hg.objs i _ hi'
      rw [hi] at this; cases this
      exact (h.live hon).all i _ hi' hb hf hlv fun hm => hn (hX i hm)
    · exact absurd (hnew hon i o hi (by omega) hf hlv) hn

theorem CHeapX.quiet (h : CHeapX X U m G T) (hq : Quiet m m') : CHeapX X U m' G T :=
  h.growX hq.grow (fun _ h => h) fun hon j o hj hs hf hl => by
    rw [hq.dead hon j o hj hs hf] at hl; cases hl

/-- **A new number object of a runtime call enters the heap.** -/
theorem CHeapX.newNum (h : CHeapX X U m G T) (hcl : CClosed G T) {e : CEnt} (hn : NewNum m m' e) :
    CHeapX X (e :: U) m' (e :: G) (e.a :: T) ∧ CClosed (e :: G) (e.a :: T) ∧
      total (e :: G) (e.a :: T) = total G T + 1 := by
  obtain ⟨c, hnum, hk⟩ := hn.num
  obtain ⟨o, hoi, -, -, hb, -, -⟩ := hnum.obj
  have hpast := hn.grow.past e.i o hoi (hn.new _ (self_mem_idxs e))
  rw [hb] at hpast
  refine (h.growX (X' := idxs e ++ X) hn.grow (fun i hi => List.mem_append_right _ hi)
    fun hon j o hj hs hf hl => List.mem_append_left _ (hn.dead hon j o hj hs hf hl)).addNum hcl hnum hk fun g hg => ?_
  obtain ⟨h1, h2⟩ := h.below hpast g hg
  exact ⟨h1, fun i hi k hk => Nat.lt_of_lt_of_le (h2 i hi) (hn.new k hk)⟩

/-! ## Numbers of the view and of the memory -/

variable {D : List Nat} {m₀ : MemoryState}

/-- An even reference to a number of the view is a counted number object. -/
theorem CHeapX.cNum_of_at (h : CHeapX X U m G T) (hv : CountViewD (U.map CEnt.a) D m₀ m) {g : CEnt}
    (hg : g ∈ G) {N : NatRep} {n : Nat} (hn : N.At m₀ g.a n) : ∃ c, CNum m g c ∧ CntOK (refs G T g.a) c := by
  have hc := h.obj g hg
  have hs := hc.size
  have ht := hv.scalarAt (N.tag hn).2.2 (h.udisj.rcAvoid (h.sub g hg) (by omega) (by omega))
    (hc.obj.holds (by omega) (by omega))
  exact hc.cNum_of_tag (BytesVal.of_scalarAt ht)

/-- **A number of the view is the number of the memory.** -/
theorem CHeapX.cntAt (h : CHeapX X U m G T) (hv : CountViewD (U.map CEnt.a) D m₀ m) {g : CEnt}
    (hg : g ∈ G) {n : Nat} (hn : cntRep.At m₀ g.a n) : cntRep.At m g.a n := by
  obtain ⟨_, hc, -⟩ := h.cNum_of_at hv hg hn
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := hn
  have hs := hc.size
  have hgU := h.sub g hg
  have hsc : ∀ {b k v}, ScalarAt m₀ b k v → g.a + 6 ≤ b → b + k ≤ g.a + g.s → ScalarAt m b k v :=
    fun h' h1 h2 => hv.scalarAt h' (h.udisj.rcAvoid hgU h1 h2) (hc.obj.holds (by omega) h2)
  obtain ⟨j, b, s, d', l, hw, hji, hoj, h16, h24, ⟨-, hb1, hb2⟩, hx⟩ := hc.arr
  have k2 := hsc ho.size (by omega) (by omega)
  have k3 := hsc ho.digits (by omega) (by omega)
  have e1 : l = ls.length := Mpn.scalarAt_unique (h16.scalar (hc.obj.holds (by omega) (by omega))) k2
  have e2 : d' = d := Mpn.scalarAt_unique (h24.scalar (hc.obj.holds (by omega) (by omega))) k3
  subst e1 e2
  have hdl := objAt_lt hoj
  -- the digits avoid the counts of all entries
  have hav : ∀ f ∈ U, b + s ≤ f.a ∨ f.a + f.s ≤ b := by
    intro f hf
    obtain ⟨o, hoi, hob, hos⟩ := h.uobj f hf
    have h8 := h.udisj.size f hf
    have hne : f.i ≠ j := by
      intro hfj
      have hj : j ∈ idxs g := by rw [idxs_num hw]; simp
      by_cases hfg : f.a = g.a
      · rw [h.udisj.eq_of_a hf hgU hfg] at hfj; exact hji hfj.symm
      · exact (h.udisj.disj f hf g hgU hfg).1 f.i (self_mem_idxs f) (hfj ▸ hj)
    have := hx f.i o hoi hne (by omega)
    omega
  refine ⟨h63, d', ls, ⟨hc.even, hc.obj.holds (Nat.le_refl _) (by omega), hsc ho.tag (by omega) (by omega),
    hsc ho.sign (by omega) (by omega), k2, k3, ⟨hoj.holds hb1 hb2, ho.limbs.2.1, fun k hk i hi => ?_⟩,
    ho.low⟩, hN, hl⟩
  rw [← hv.bytes _ (by omega) fun c hc' => ?_]
  · exact ho.limbs.2.2 k hk i hi
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc'
    have := hav f hf; have := h.udisj.size f hf; omega

/-- A number of the view, box or object, is the number of the memory. -/
theorem CHeapX.natObj (h : CHeapX X U m G T) (hv : CountViewD (U.map CEnt.a) D m₀ m) {p n : Nat}
    (hp : p % 2 = 1 ∨ p ∈ G.map CEnt.a) (hn : NatObj cntRep m₀ p n) : NatObj cntRep m p n :=
  hn.imp id fun ⟨h1, h2⟩ => ⟨h1, by
    rcases hp with hp | hp
    · have := (cntRep.tag h2).2.1; omega
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hp
      exact h.cntAt hv hg h2⟩

omit [LiveB] [RankM] in
/-- A new number of the memory is a number of the view. -/
theorem NewNum.cntAt_up {C : List Nat} {e : CEnt} {n : Nat} (h : NewNum m m' e)
    (hv : CountViewD C D m₀ m') (hC : ∀ c ∈ C, ∀ i b s, ObjAt m' i b s → m.objects.size ≤ i → c + 6 ≤ b)
    (hn : cntRep.At m' e.a n) : cntRep.At m₀ e.a n := by
  obtain ⟨_, hnum, -⟩ := h.num
  have hs := hnum.size
  obtain ⟨j, b, s, d', l, hw, hji, hoj, h16, h24, ⟨-, hb1, hb2⟩, hx⟩ := hnum.arr
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := hn
  have ha := fun c hc => hC c hc e.i e.a e.s hnum.obj (h.new _ (self_mem_idxs e))
  have hd := fun c hc => hC c hc j b s hoj (h.new j (by rw [idxs_num hw]; simp))
  have e2 : d' = d := Mpn.scalarAt_unique (h24.scalar (hnum.obj.holds (by omega) (by omega))) ho.digits
  subst e2
  have hsc : ∀ {b k v}, ScalarAt m' b k v → e.a ≤ b → ScalarAt m₀ b k v := fun h' h1 =>
    hv.scalarAt_up h' fun c hc => by have := ha c hc; omega
  have hlt := ho.limbs.1.lt
  refine ⟨h63, d', ls, ⟨ho.even, hv.heapHolds_up ho.holds, hsc ho.tag (by omega), hsc ho.sign (by omega),
    hsc ho.size (by omega), hsc ho.digits (by omega),
    ⟨hv.heapHolds_up ho.limbs.1, ho.limbs.2.1, fun k hk i hi => ?_⟩, ho.low⟩, hN, hl⟩
  rw [hv.bytes _ (by omega) fun c hc => by have := hd c hc; omega]
  exact ho.limbs.2.2 k hk i hi

/-! ## The result of a runtime call -/

theorem CHeapX.ulim (h : CHeapX X U m G T) (hinv : HeapInv m) : ∀ c ∈ U.map CEnt.a, c + 6 ≤ 2 ^ 64 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
  have := (hinv.2 o (Array.mem_of_getElem? ho)).1
  have := h.udisj.size e he; omega

omit [LiveB] [RankM] in
/-- A reference is counted. -/
theorem refs_pos {p : Nat} (hp : p ∈ T ++ G.flatMap CEnt.ws) : 1 ≤ refs G T p := by
  unfold refs
  rcases List.mem_append.mp hp with hp | hp
  · have := List.count_pos_iff.mpr hp; omega
  · obtain ⟨e, he, hpe⟩ := List.mem_flatMap.mp hp
    have := nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he, rfl⟩ : e.ws.count p ∈ G.map fun e => e.ws.count p)
    have := List.count_pos_iff.mpr hpe; omega


/-- Two references to numbers are equal, or refer to separate number objects. -/
theorem CHeapX.numSep (h : CHeapX X U m G T) (hcl : CClosed G T) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    {p q : Pointer} (hp : p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ T ++ G.flatMap CEnt.ws)
    (hq : q.address.toNat % 2 = 1 ∨ q.address.toNat ∈ T ++ G.flatMap CEnt.ws) {a b : Nat}
    (ha : NatObj cntRep m₀ p.address.toNat a) (hb : NatObj cntRep m₀ q.address.toNat b) :
    NumSep m p q := by
  by_cases h2 : p.address.toNat % 2 = 1
  · exact .inl h2
  by_cases h3 : q.address.toNat % 2 = 1
  · exact .inr (.inl h3)
  by_cases hpq : p.address.toNat = q.address.toNat
  · refine .inr (.inr (.inl ?_))
    obtain ⟨p⟩ := p; obtain ⟨q⟩ := q
    exact congrArg _ (UInt64.toNat_inj.mp hpq)
  obtain ⟨g, hg, hga⟩ := List.mem_map.mp ((hcl _ (hp.resolve_left h2)).resolve_left h2)
  obtain ⟨f, hf, hfa⟩ := List.mem_map.mp ((hcl _ (hq.resolve_left h3)).resolve_left h3)
  have key : ∀ {x n : Nat}, x % 2 ≠ 1 → NatObj cntRep m₀ x n → cntRep.At m₀ x n := fun hx hn => by
    rcases hn with ⟨-, h4⟩ | ⟨-, h4⟩
    · exact absurd (by rw [h4]; unfold boxWord; omega) hx
    · exact h4
  obtain ⟨_, c1, -⟩ := h.cNum_of_at hv hg (hga ▸ key h2 ha)
  obtain ⟨_, c2, -⟩ := h.cNum_of_at hv hf (hfa ▸ key h3 hb)
  exact .inr (.inr (.inr ⟨g, f, _, _, hga, hfa, c1, c2,
    h.udisj.disj g (h.sub g hg) f (h.sub f hf) (by omega)⟩))

/-- The arguments of a runtime call: boxes, and references to counted objects. -/
theorem CHeapX.numArg (h : CHeapX X U m G T) (hcl : CClosed G T) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    {inc : Prop} (hb : inc → total G T + 1 < 2 ^ 32) {p : Pointer}
    (hp : p.address.toNat % 2 = 1 ∨ p.address.toNat ∈ T ++ G.flatMap CEnt.ws)
    {n : Nat} (hn : NatObj cntRep m₀ p.address.toNat n) : NumArg inc m p := by
  by_cases h2 : p.address.toNat % 2 = 1
  · exact .inl h2
  have hp := hp.resolve_left h2
  obtain ⟨g, hg, hga⟩ := List.mem_map.mp ((hcl _ hp).resolve_left h2)
  rcases hn with ⟨-, h3⟩ | ⟨-, h3⟩
  · exact absurd (by rw [h3]; unfold boxWord; omega) h2
  · have h1 := refs_pos hp
    rw [← hga] at h3 h1
    obtain ⟨c, hc, hk⟩ := h.cNum_of_at hv hg h3
    have := refs_le_total h T hc.even
    exact .inr ⟨g, refs G T g.a, c, hga, hc, hk, h1,
      fun hi => by have := hb hi; omega⟩

/-- **The number result of a runtime call**: the result is a new reference of the counted heap, and it is
    the number `n` in a view that extends `m₀`. -/
theorem CHeapX.rtResult (hch : CHeap U m G T) (hcl : CClosed G T)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hbd : total G T + 1 < 2 ^ 32)
    {A : Pointer → Prop} {r : MemoryState × Array RuntimeValue} (hr : CntMem A m r) {p : Pointer} {n : Nat}
    (hrp : r.2 = #[.addr (.val p)]) (hn : NatObj cntRep r.1 p.address.toNat n)
    (hA : ∀ x, A x → (x.address.toNat % 2 = 1 ∨ x.address.toNat ∈ T ++ G.flatMap CEnt.ws) ∧
      ∃ k, NatObj cntRep m₀ x.address.toNat k) :
    ∃ U' D' m₀' G', CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
      CHeap U' r.1 G' (p.address.toNat :: T) ∧ CClosed G' (p.address.toNat :: T) ∧
      total G' (p.address.toNat :: T) = total G T + 1 ∧ (∀ g ∈ G, g ∈ G') ∧
      NatObj cntRep m₀' p.address.toNat n := by
  obtain ⟨m', rs⟩ := r
  obtain ⟨hinv', hr⟩ := hr
  simp only at hrp hn hinv' hr
  subst hrp
  have hC := hch.ulim (hv.heapInv hinv)
  have hodd : ∀ {q : Nat}, q % 2 = 1 → CClosed G (q :: T) := fun hq x hx => by
    rcases List.mem_cons.mp (show x ∈ _ :: (T ++ G.flatMap CEnt.ws) from hx) with rfl | hx
    · exact .inl hq
    · exact hcl x hx
  have htot : ∀ q : Nat, total G (q :: T) = total G T + 1 := fun q => by
    simp only [total, List.length_cons]; omega
  have hbox : ∀ {q k : Nat}, q % 2 = 1 → NatObj cntRep m' q k → ∀ M, NatObj cntRep M q k :=
    fun hq hk M => hk.imp id fun ⟨_, h⟩ => by have := (cntRep.tag h).2.1; omega
  rcases hr with ⟨hq, hb⟩ | ⟨x, hx, hAx, h2, m₁, hq, hso, hcnt⟩ | ⟨x, e, hx, hex, hN⟩
  · have hp := hb p rfl
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv' hC hq.grow
    exact ⟨U, D', m₀', G, hv', hinv₀', hext, (hch.quiet hq).cons_odd hp, hodd hp, htot _, fun _ h => h,
      hbox hp hn _⟩
  · obtain rfl : p = x := by simpa using hx
    obtain ⟨hpr, k, hk⟩ := hA p hAx
    have hpr : p.address.toNat ∈ T ++ G.flatMap CEnt.ws := by
      rcases hpr with h | h
      · omega
      · exact h
    have hpG : p.address.toNat ∈ G.map CEnt.a := (hcl _ hpr).resolve_left (by omega)
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hpG
    have hinv₁ : HeapInv m₁ := by
      refine ⟨fun s i hs => ?_, fun o ho => hinv'.2 o (by rw [hso.objects]; exact ho)⟩
      rw [← hso.objects]; exact hinv'.1 s i (by rw [hso.globals]; exact hs)
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv₁ hC hq.grow
    have h1 : 1 ≤ refs G T g.a := hga ▸ refs_pos hpr
    obtain ⟨c, hc⟩ : ∃ c, refs G T g.a = c + 1 := ⟨refs G T g.a - 1, by omega⟩
    obtain ⟨c0, hcg, hk0⟩ := hch.cNum_of_at hv hg (n := k) (by
      rcases hk with ⟨-, h4⟩ | ⟨-, h4⟩
      · unfold boxWord at h4; omega
      · rwa [hga])
    rw [← hga] at hso hcnt
    obtain ⟨c', hc', hk'⟩ := hcnt _ _ hcg.count hk0
    have hch' : CHeap U m' G (g.a :: T) := by
      by_cases htg : Tight g
      · have hcn : NumM.cnt = .counted := htg.resolve_right fun h => by
          obtain ⟨j, -, -, -, -, hw, -⟩ := hcg.arr
          rw [arrI_num hw] at h; cases h
        exact (hch.quiet hq).incr hg htg hso hc (by rw [hk'.eq hcn, hc] at hc'; exact hc')
      · exact ((hch.quiet hq).touch hg htg hso hc' (hk'.re fun h => htg (.inl h))).reT hg htg
          (fun c hc => refs_cons_ne hc) fun p hp => List.mem_cons.mp hp
    have hf := DFrame.ofSameOutside hso
    obtain ⟨D'', hv''⟩ := hf.view hv' (by simpa using hch.sub g hg)
    have hcl' : CClosed G (g.a :: T) := fun x hx => by
      rcases List.mem_cons.mp (show x ∈ _ :: (T ++ G.flatMap CEnt.ws) from hx) with rfl | hx
      · exact .inr (hga ▸ hpG)
      · exact hcl x hx
    have hk' := hk.mono hext
    have hkn : k = n := natObj_cntRep_unique (hch'.natObj hv'' (.inr hpG) hk') hn
    subst hkn
    rw [hga] at hch' hcl'
    exact ⟨U, D'', m₀', G, hv'', hinv₀', hext, hch', hcl', htot _, fun _ h => h, hk'⟩
  · obtain rfl : p = x := by simpa using hx
    obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv' hC hN.grow
    obtain ⟨h1, h2, h3⟩ := hch.newNum hcl hN
    rw [hex] at h1 h2 h3
    refine ⟨e :: U, D', m₀', e :: G, hv'.mono fun c hc => List.mem_cons_of_mem _ hc, hinv₀', hext, h1, h2,
      h3, fun g hg => List.mem_cons_of_mem _ hg, hn.imp id fun ⟨h4, h5⟩ => ⟨h4, ?_⟩⟩
    rw [← hex] at h5 ⊢
    refine hN.cntAt_up hv' (fun c hc i b s ho hi => ?_) h5
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
    obtain ⟨o, hoi, -, -, hb, -, -⟩ := ho
    have := (hch.below (A := b) (fun o' ho' => by rw [← hb]; exact hN.grow.past i o hoi hi o' ho') f hf).1
    have := hch.udisj.size f hf; omega

end

end PureVeir.Proof.RcMain.Free
