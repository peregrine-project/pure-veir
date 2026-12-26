module

public import PureVeir.Proof.RCCode

/-!
# The counting invariant across `reset`/`reuse`

The owned-only counted heap `CHeap U m G T` (the live counted objects `G`, the references `T` held outside
the heap, each count the number of references) across the pair `w := reset x; …; reuse w in
ctor_t ys` of `PureVeir.Compiler.RCReuse` with the masked reset that has removed the increments of
all fields (Lean's fast path when every field of `x` was projected, `_rcb_resetm.n.M` with all bits
of `M`):

* `reset_unique`: when the head reference `x = g.a` is the only reference to `g`
  (`refs … g.a = 1`), the reset's store of `m_other := 0` leaves `g` outside the heap, its fields
  become references held outside (they are the projections, whose increments were removed), and
  the memory of `g` is the token (`Token`: the object, count word `1`, no other object over it);
* `reset_shared`: otherwise (count `k + 2`) the reset decrements `x` (the owned-only `CHeap.decr`); the
  increments of the projections are those of the slow path (`incCall_spec`, `CHeap.incr`);
* `reuse_inplace`: the in-place `reuse` of a token of the same size writes the header (count `1`,
  tag, number of fields) and the fields `ys`: the object `{g with ws := ys}` joins the heap with the
  reference of the result, and the references `ys` move into its fields.

The memory changes are hypotheses on the stores (`SameOutside` and the bytes written); that the
emitted functions `resetMFn`/`reuseFn` make these stores, and the fragment rules of the owned-only
simulation for `reset`/`reuse`, are not proved here.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- A value of bytes outside the changed range of a store is kept. -/
theorem BytesVal.of_sameOutside {m m' : MemoryState} {q len b k v : Nat}
    (hs : SameOutside m m' q len) (hv : BytesVal m b k v) (hk : b + k ≤ 2 ^ 64)
    (hd : b + k ≤ q ∨ q + len ≤ b) : BytesVal m' b k v := by
  refine ⟨hv.1, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  rw [hs.bytes (b + j) (by omega) (by omega)]
  exact hv.2 j (by simpa using hj)

/-- A counted object whose memory lies outside the range of a store is kept. -/
theorem CObj.of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat} (hc : CObj m e n)
    (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CObj m' e n := by
  have hlt := hc.lt
  have hsz := hc.size
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hes : e.a + e.s < 2 ^ 64 := holt
  have hb : ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h1 h2 hv => hv.of_sameOutside hs (by omega) (by omega)
  obtain ⟨t, ht, htv⟩ := hc.tag
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size,
    ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj),
    hb _ _ _ (by omega) (by omega) hc.count, ⟨t, ht, hb _ _ _ (by omega) (by omega) htv⟩,
    hb _ _ _ (by omega) (by omega) hc.other,
    fun k hk => hb _ _ _ (by omega) (by omega) (hc.fields k hk),
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- A closure of the counted heap across a store outside it (as `CObj.of_sameOutside`). -/
theorem CClo.of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat} (hc : CClo m e n)
    (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CClo m' e n := by
  have hlt := hc.lt
  have hsz := hc.size
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hes : e.a + e.s < 2 ^ 64 := holt
  have hb : ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h1 h2 hv => hv.of_sameOutside hs (by omega) (by omega)
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size,
    ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj),
    hb _ _ _ (by omega) (by omega) hc.count, hb _ _ _ (by omega) (by omega) hc.tag,
    hb _ _ _ (by simp only [cloNumFixedOff]; omega) (by simp only [cloNumFixedOff]; omega) hc.nfix,
    fun k hk => hb _ _ _ (by simp only [cloObjOff]; omega) (by simp only [cloObjOff]; omega)
      (hc.fields k hk),
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- A counted entry of either kind across a store outside it. -/
theorem CAny.of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat} (hc : CAny m e n)
    (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CAny m' e n :=
  hc.imp (fun h => h.of_sameOutside hs hd) (fun h => h.of_sameOutside hs hd)

/-- The tag byte of a counted entry `g` survives a frame of `pg_inc`/`pg_dec` on the heap
    (`DFrame`: only count bytes of `G` change). -/
theorem CHeap.tag_frame {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G T) (hgG : g ∈ G) (hf : DFrame G m m') {t : Nat}
    (ht : BytesVal m (g.a + 7) 1 t) : BytesVal m' (g.a + 7) 1 t := by
  have hgU := h.sub g hgG
  have hg8 := h.udisj.size g hgU
  refine hf.byteVal ht ?_ fun e he => ?_
  · have := (h.obj g hgG).lt
    omega
  · have heU := h.sub e he
    have he8 := h.udisj.size e heU
    by_cases hea : e.a = g.a
    · right; omega
    · rcases (h.udisj.disj e heU g hgU hea).2 with h1 | h1
      · right; omega
      · left; omega

/-- **The counted heap across a store inside the object of a counted object `g` outside `G`.** -/
theorem CHeap.frameIn {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a) {q len : Nat}
    (hs : SameOutside m m' q len) (hq : g.a ≤ q) (hql : q + len ≤ g.a + g.s) : CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he⟩
  · have hd := (h.udisj.disj e (h.sub e he) g hgU (hgG e he)).2
    exact (h.obj e he).of_sameOutside hs (by omega)
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · refine .inr (.inr ?_)
      obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := h1
      have hgd := (hU g hgU).2
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := ho
      exact ⟨h2, h0, hb.of_sameOutside hs (by omega) (by omega), j, b, s,
        ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩, h3, h4, hU⟩

/-- The memory of a detached counted object held by a reset token: its heap object, the count
    word `1`, the bound of its fields, and no other object over it. -/
structure Token (m : MemoryState) (g : CEnt) : Prop where
  even : g.a % 2 = 0
  ne0 : g.a ≠ 0
  lt : g.a + 8 + 8 * g.ws.length < 2 ^ 64
  len : g.ws.length < 256
  size : 8 + 8 * g.ws.length ≤ g.s
  obj : ObjAt m g.i g.a g.s
  uniq : ObjUniq m g.i g.a
  count : BytesVal m g.a 4 1
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ g.i → 0 < o.size →
    o.base.toNat + o.size ≤ g.a ∨ g.a + g.s ≤ o.base.toNat

/-- **`reset` of a unique object** (the fast path of the masked reset with every field projected):
    the store of `m_other := 0` into the object `g` of count `1` leaves the heap without `g`, with
    the fields of `g` as references held outside, and the memory of `g` as the token. -/
theorem reset_unique {U s t : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m (s ++ g :: t) (g.a :: T)) (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1)
    {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hs : SameOutside m m' (g.a + 6) 1) :
    CHeap U m' (s ++ t) (g.ws ++ T) ∧ Token m' g ∧ T.count g.a = 0 ∧ g.a ∉ g.ws ∧
      (∀ e ∈ s ++ t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  obtain ⟨hd, hT0, hws, hne⟩ := CHeap.detach h h1
  have hgG : g ∈ s ++ g :: t := by simp
  have hgU : g ∈ U := h.sub g hgG
  have hc : CObj m g 1 := ((h1 ▸ h.obj g hgG : CAny m g 1)).cObj_of_tag htg h245
  have h8 := h.udisj.size g hgU
  have hsz := hc.size
  refine ⟨hd.frameIn hgU hne hs (by omega) (by omega), ?_, hT0, hws g hgG,
    fun e he => hws e (by
      rcases List.mem_append.mp he with he | he
      · exact List.mem_append_left _ he
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ he)), hne⟩
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  exact ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size,
    ⟨o, by rw [hs.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
    fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj),
    hc.count.of_sameOutside hs (by omega) (by omega),
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)⟩

/-- **`reset` of a shared object**: the decrement of `x` (count `k + 2`), the owned-only `CHeap.decr`. -/
theorem reset_shared {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    (h : CHeap U m G (g.a :: T)) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) : CHeap U m' G T :=
  CHeap.decr h hg hs hk hn

/-- The bytes that the in-place `reuse` of the token `g` writes: the header (count `1`, `m_other` the
    number of fields, a tag below 245) and the fields `ys`; nothing outside the object. -/
structure ReuseStores (m m' : MemoryState) (g : CEnt) (ys : List Nat) : Prop where
  same : SameOutside m m' g.a (8 + 8 * ys.length)
  count : BytesVal m' g.a 4 1
  tag : ∃ t, t < 245 ∧ BytesVal m' (g.a + 7) 1 t
  other : BytesVal m' (g.a + 6) 1 ys.length
  fields : ∀ k (h : k < ys.length), BytesVal m' (g.a + 8 + 8 * k) 8 ys[k]

theorem refs_reuse (G : List CEnt) (g : CEnt) (ys T : List Nat) {c : Nat} (hc : c ≠ g.a) :
    refs ({ g with ws := ys } :: G) (g.a :: T) c = refs G (ys ++ T) c := by
  simp only [refs, List.count_cons, beq_iff_eq, Ne.symm hc, ite_false, List.map_cons,
    List.sum_cons, List.count_append]
  omega

theorem sum_map_zero {G : List CEnt} {f : CEnt → Nat} (h : ∀ e ∈ G, f e = 0) :
    (G.map f).sum = 0 := by
  induction G with
  | nil => rfl
  | cons e G ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h e (by simp), ih fun e' he' => h e' (by simp [he'])]

/-- The universe after the in-place reuse of `g` with fields `ys`: the entry of `g` has the new
    fields; addresses, objects and sizes are unchanged. -/
def reuseU (U : List CEnt) (g : CEnt) (ys : List Nat) : List CEnt :=
  U.map fun e => if e.a = g.a then { e with ws := ys } else e

theorem mem_reuseU {U : List CEnt} {g : CEnt} (ys : List Nat) {e : CEnt} (he : e ∈ U) :
    (if e.a = g.a then { e with ws := ys } else e) ∈ reuseU U g ys :=
  List.mem_map.mpr ⟨e, he, rfl⟩

theorem reuseU_mem {U : List CEnt} {g : CEnt} {ys : List Nat} {e' : CEnt} (he : e' ∈ reuseU U g ys) :
    ∃ e ∈ U, e'.a = e.a ∧ e'.i = e.i ∧ e'.s = e.s := by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  refine ⟨e0, he0, ?_⟩
  split <;> exact ⟨rfl, rfl, rfl⟩

theorem UDisj.of_reuseU {U : List CEnt} (h : UDisj U) (g : CEnt) (ys : List Nat) :
    UDisj (reuseU U g ys) := by
  refine ⟨?_, fun e he => ?_, fun e he e' he' hne => ?_⟩
  · have : (reuseU U g ys).map CEnt.a = U.map CEnt.a := by
      simp only [reuseU, List.map_map]
      apply List.map_congr_left
      intro e _; simp only [Function.comp]; split <;> rfl
    rw [this]; exact h.nodup
  · obtain ⟨e0, he0, -, -, hs⟩ := reuseU_mem he
    rw [hs]; exact h.size e0 he0
  · obtain ⟨e0, he0, ha, hi, hs⟩ := reuseU_mem he
    obtain ⟨e1, he1, ha', hi', hs'⟩ := reuseU_mem he'
    rw [ha, hi, hs, ha', hi', hs']
    exact h.disj e0 he0 e1 he1 (fun h' => hne (by rw [ha, ha']; exact h'))

theorem PersOut.of_reuseU {U : List CEnt} {m : MemoryState} {p : Nat} (h : PersOut U m p) (g : CEnt)
    (ys : List Nat) : PersOut (reuseU U g ys) m p := by
  obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := h
  refine ⟨h2, h0, hb, j, b, s, ho, h3, h4, fun e he => ?_⟩
  obtain ⟨e0, he0, ha, hi, hs⟩ := reuseU_mem he
  rw [ha, hi, hs]; exact hU e0 he0

/-- **`reuse` in place**: the token `g` (detached by `reset_unique`), with as many fields `ys`
    as `g` had, written by `ReuseStores`, joins the heap as `{g with ws := ys}` with the reference
    of the result; the references `ys` held outside move into its fields. -/
theorem reuse_inplace {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    {ys : List Nat} (h : CHeap U m G (ys ++ T)) (hgU : g ∈ U) (htok : Token m g)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) (hT0 : T.count g.a = 0) (hws : ∀ e ∈ G, g.a ∉ e.ws)
    (hys : g.a ∉ ys) (hlen : ys.length = g.ws.length) (hst : ReuseStores m m' g ys) :
    CHeap (reuseU U g ys) m' ({ g with ws := ys } :: G) (g.a :: T) := by
  have h8 := h.udisj.size g hgU
  have hsz := htok.size
  have hlt := htok.lt
  have hfr : CHeap U m' G (ys ++ T) :=
    h.frameIn hgU hgG hst.same (Nat.le_refl _) (by omega)
  have hg'U : ({ g with ws := ys } : CEnt) ∈ reuseU U g ys := by
    have := mem_reuseU ys hgU (g := g); simpa using this
  have hGU : ∀ e ∈ G, e ∈ reuseU U g ys := fun e he => by
    have := mem_reuseU ys (hfr.sub e he) (g := g); simpa [hgG e he] using this
  have hcount : refs ({ g with ws := ys } :: G) (g.a :: T) g.a = 1 := by
    simp only [refs, List.count_cons_self, List.map_cons, List.sum_cons]
    have h1 : ys.count g.a = 0 := List.count_eq_zero.mpr hys
    have h2 : (G.map fun e => e.ws.count g.a).sum = 0 :=
      sum_map_zero fun e he => List.count_eq_zero.mpr (hws e he)
    simp only [hT0, h1, h2]
  refine ⟨h.udisj.of_reuseU g ys, fun e he => ?_, ?_, fun e he => ?_, fun p hp => ?_,
    fun e he => ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hg'U
    · exact hGU e he
  · simp only [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by
      obtain ⟨e, he, hea⟩ := List.mem_map.mp hm
      exact hgG e he hea, hfr.nodup⟩
  · rcases List.mem_cons.mp he with rfl | he
    · rw [hcount]
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := htok.obj
      refine .inl ?_
      exact ⟨htok.even, htok.ne0, by simpa [hlen] using hlt, by simpa [hlen] using htok.len,
        by simpa [hlen] using hsz, ⟨o, by rw [hst.same.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
        fun j o' hj => htok.uniq j o' (by rw [← hst.same.objects]; exact hj), hst.count, hst.tag,
        hst.other, fun k hk => hst.fields k hk,
        fun j o' hj => htok.excl j o' (by rw [← hst.same.objects]; exact hj)⟩
    · rw [refs_reuse G g ys T (hgG e he)]
      exact hfr.obj e he
  · rcases List.mem_append.mp hp with hp | hp
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (.inl (List.mem_cons_self))
      · rcases hfr.valid p (List.mem_append_left _ (List.mem_append_right _ hp)) with h1 | h1 | h1
        · exact .inl h1
        · exact .inr (.inl (List.mem_cons_of_mem _ h1))
        · exact .inr (.inr (h1.of_reuseU g ys))
    · simp only [List.flatMap_cons, List.mem_append] at hp
      have hp' : p ∈ (ys ++ T) ++ G.flatMap CEnt.ws := by
        rcases hp with hp | hp
        · exact List.mem_append_left _ (List.mem_append_left _ hp)
        · exact List.mem_append_right _ hp
      rcases hfr.valid p hp' with h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl (List.mem_cons_of_mem _ h1))
      · exact .inr (.inr (h1.of_reuseU g ys))
  · obtain ⟨e0, he0, ha, hi, hs⟩ := reuseU_mem he
    obtain ⟨o, ho, hb, hos⟩ := hfr.uobj e0 he0
    exact ⟨o, by rw [hi]; exact ho, by rw [ha]; exact hb, by rw [hs]; exact hos⟩

/-- **The pair**: `reset` of a unique object followed by the in-place `reuse` with as many fields
    keeps the counting invariant; the references of the projections (the old fields) are held
    outside in between, and the new fields `ys` are consumed. -/
theorem reset_reuse_unique {U s t : List CEnt} {m m₁ m₂ : MemoryState} {T T' : List Nat}
    {g : CEnt} {ys : List Nat} (h : CHeap U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) {tg : Nat} (htg : BytesVal m (g.a + 7) 1 tg)
    (h245 : tg ≠ 245) (hs : SameOutside m m₁ (g.a + 6) 1)
    (hT : g.ws ++ T = ys ++ T') (hys : g.a ∉ ys) (hlen : ys.length = g.ws.length)
    (hst : ReuseStores m₁ m₂ g ys) :
    CHeap (reuseU U g ys) m₂ ({ g with ws := ys } :: (s ++ t)) (g.a :: T') := by
  obtain ⟨hc, htok, hT0, hself, hws, hne⟩ := reset_unique h h1 htg h245 hs
  have hT0' : T'.count g.a = 0 := by
    have h0 : (g.ws ++ T).count g.a = 0 := by
      rw [List.count_append, hT0, List.count_eq_zero.mpr hself]
    rw [hT, List.count_append] at h0; omega
  exact reuse_inplace (hT ▸ hc) (h.sub g (by simp)) htok hne hT0' hws hys hlen hst

end PureVeir.Proof
