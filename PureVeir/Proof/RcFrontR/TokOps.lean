module

public import PureVeir.Proof.RcFrontR.Mem
public import PureVeir.Proof.RcReuse.TokOps
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# How a cell leaves and enters the counted heap with tokens and number objects

The operations of `RcReuse/TokOps.lean` over the heap of `RcFrontR/Heap.lean`. A cell that is written again is
no number object (`arrI g = none`) and its new fields are addresses, so its heap objects stay those of its
entry (`idxs`), and its address stays 0 modulo 16 in a mode with `al`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

variable [NumM]

/-- A number object beside a store. -/
theorem _root_.PureVeir.Proof.RcMain.Free.CNum.of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat}
    (hc : CNum m e n) (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CNum m' e n := by
  have hlt := objAt_lt hc.obj
  have hsz := hc.size
  have hb : ∀ {b k v}, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun h1 h2 hv => hv.congr fun j hj => hs.bytes _ (by omega) (by omega)
  have ho : ∀ {i a s : Nat}, ObjAt m i a s → ObjAt m' i a s := fun ⟨o, h1, h2⟩ =>
    ⟨o, by rw [hs.objects]; exact h1, h2⟩
  obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hx⟩ := hc.arr
  exact ⟨hc.even, hc.ne0, hc.size, ho hc.obj, fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj),
    hb (by omega) (by omega) hc.count, hb (by omega) (by omega) hc.tag, hb (by omega) (by omega) hc.mid,
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj),
    ⟨j, b, s, d, l, hw, hji, ho hoj, hb (by omega) (by omega) h16,
      hb (by omega) (by omega) h24, hdl, fun j o' hj => hx j o' (by rw [← hs.objects]; exact hj)⟩,
    fun h => (hc.start h).imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
      ⟨h.1, ho h.2.1, hb (by omega) (by omega) h.2.2.1, h.2.2.2⟩⟩

omit [NumM] in
/-- An array of either kind beside a store. -/
theorem cSeq_of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat}
    (hc : CSeq m e n) (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CSeq m' e n := by
  have hlt := hc.lt
  have hsz := hc.size
  have hb : ∀ {b k v}, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun h1 h2 hv => hv.congr fun j hj => hs.bytes _ (by omega) (by omega)
  obtain ⟨o, h1, h2⟩ := hc.obj
  exact hc.move ⟨o, by rw [hs.objects]; exact h1, h2⟩ (fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj))
    (fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)) (hb (Nat.le_refl _) (by omega) hc.count)
    fun _ _ _ h1 h2 hv => hb (by omega) h2 hv

theorem _root_.PureVeir.Proof.RcMain.Free.CAny.of_sameOutside {m m' : MemoryState} {e : CEnt} {n q len : Nat}
    (hc : CAny m e n) (hs : SameOutside m m' q len) (hd : e.a + e.s ≤ q ∨ q + len ≤ e.a) : CAny m' e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h1, c⟩
  · exact .inl (c.of_sameOutside hs hd)
  · exact .inr (.inl (c.of_sameOutside hs hd))
  · exact .inr (.inr (.inl ⟨k, c.of_sameOutside hs hd, hk⟩))
  · exact .inr (.inr (.inr ⟨h1, cSeq_of_sameOutside c hs hd⟩))

/-! ## The universe with other fields -/

omit [NumM] in
theorem reuseU_mem' {U : List CEnt} (hnd : ∀ e ∈ U, ∀ e' ∈ U, e.a = e'.a → e = e') {g : CEnt} {ys : List Nat}
    (hgU : g ∈ U) (hn : arrI g = none) (hys : ∀ y ∈ ys, y < 2 ^ 64) {e' : CEnt} (he : e' ∈ reuseU U g ys) :
    ∃ e ∈ U, e'.a = e.a ∧ e'.i = e.i ∧ e'.s = e.s ∧ arrI e' = arrI e ∧ idxs e' = idxs e := by
  obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp he
  refine ⟨e0, he0, ?_⟩
  split
  · rename_i ha
    obtain rfl := hnd e0 he0 g hgU ha
    have h1 : arrI ({ e0 with ws := ys } : CEnt) = none := arrI_none hys
    exact ⟨rfl, rfl, rfl, by rw [h1, hn], by rw [idxs_of_none h1, idxs_of_none hn]⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem _root_.PureVeir.Proof.RcMain.Free.UDisj.of_reuseU {U : List CEnt} (h : UDisj U) {g : CEnt}
    {ys : List Nat} (hgU : g ∈ U) (hn : arrI g = none) (hys : ∀ y ∈ ys, y < 2 ^ 64) : UDisj (reuseU U g ys) := by
  have hm := fun e' he => reuseU_mem' (fun e he e' he' => h.eq_of_a he he') hgU hn hys (e' := e') he
  refine ⟨by rw [reuseU_map_a]; exact h.nodup, fun e he => ?_, fun e he e' he' hne => ?_, fun hal e he ha => ?_⟩
  · obtain ⟨e0, he0, -, -, hs, -⟩ := hm e he
    rw [hs]; exact h.size e0 he0
  · obtain ⟨e0, he0, ha, -, hs, -, hi⟩ := hm e he
    obtain ⟨e1, he1, ha', -, hs', -, hi'⟩ := hm e' he'
    unfold Sep
    rw [ha, hi, hs, ha', hi', hs']
    exact h.disj e0 he0 e1 he1 (fun h' => hne (by rw [ha, ha']; exact h'))
  · obtain ⟨e0, he0, ha', -, -, hr, -⟩ := hm e he
    rw [ha']; exact h.al hal e0 he0 (by rw [← hr]; exact ha)

theorem _root_.PureVeir.Proof.RcMain.Free.PersOut.of_reuseU {U : List CEnt} (h : UDisj U) {g : CEnt}
    {ys : List Nat} (hgU : g ∈ U) (hn : arrI g = none) (hys : ∀ y ∈ ys, y < 2 ^ 64) {m : MemoryState} {p : Nat}
    (hp : PersOut U m p) : PersOut (reuseU U g ys) m p := by
  obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := hp
  refine ⟨h2, h0, hb, j, b, s, ho, h3, h4, fun e he => ?_⟩
  obtain ⟨e0, he0, ha, -, hs, -, hi⟩ := reuseU_mem' (fun e he e' he' => h.eq_of_a he he') hgU hn hys he
  rw [ha, hi, hs]; exact hU e0 he0

variable [LiveB] {K : List CEnt} {X : List Nat} {U G G' : List CEnt} {m m' : MemoryState} {T Tk : List Nat}
  {g : CEnt}

/-! ## The operations -/

/-- A store inside a cell that is outside the heap. -/
theorem CHeapX.frameIn (h : CHeapX K X U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hgK : ∀ k ∈ K, k.a ≠ g.a) {q len : Nat} (hs : SameOutside m m' q len) (hq : g.a ≤ q)
    (hql : q + len ≤ g.a + g.s) : CHeapX K X U m' G T := by
  refine ⟨⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact h.uobj e he, fun e he => by rw [hs.objects]; exact h.uidx e he,
    fun hon => ⟨fun i o hi => (h.live hon).all i o (by rw [← hs.objects]; exact hi), (h.live hon).pos,
      (h.live hon).ord⟩⟩, fun k hk => ?_, h.tnd⟩
  · have hd := (h.udisj.disj e (h.sub e he) g hgU (hgG e he)).2
    exact (h.obj e he).of_sameOutside hs (by omega)
  · rcases h.valid p hp with h1 | h1 | ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · have hd := (hU g hgU).2
      have hlt := objAt_lt ho
      obtain ⟨o, h5, h6⟩ := ho
      exact .inr (.inr ⟨h2, h0, hb.congr fun j hj => hs.bytes _ (by omega) (by omega), j, b, s,
        ⟨o, by rw [hs.objects]; exact h5, h6⟩, h3, h4, hU⟩)
  · have hk' := h.toks k hk
    have hd := (h.udisj.disj k hk'.mem g hgU (hgK k hk)).2
    exact ⟨hk'.mem, hk'.ws, hk'.notG, hk'.notX, hk'.obj.of_sameOutside hs (by omega)⟩

/-- The entry of a cell that is outside the heap gets other fields. -/
theorem CHeapX.reU (h : CHeapX K X U m G T) (hgU : g ∈ U) (hn : arrI g = none) (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hgK : ∀ k ∈ K, k.a ≠ g.a) {ys : List Nat} (hys : ∀ y ∈ ys, y < 2 ^ 64) :
    CHeapX K X (reuseU U g ys) m G T := by
  have hmem : ∀ e ∈ U, e.a ≠ g.a → e ∈ reuseU U g ys := fun e he hne => by
    have := mem_reuseU ys he (g := g); simpa [hne] using this
  have hm := fun e' he => reuseU_mem' (fun e he e' he' => h.udisj.eq_of_a he he') hgU hn hys (e' := e') he
  refine ⟨⟨h.udisj.of_reuseU hgU hn hys, fun e he => hmem e (h.sub e he) (hgG e he), h.nodup, h.obj,
    fun p hp => ?_, fun e he => ?_, fun e he => ?_, h.live⟩, fun k hk => ?_, h.tnd⟩
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (h1.of_reuseU h.udisj hgU hn hys))
  · obtain ⟨e0, he0, ha, hi, hs, -⟩ := hm e he
    obtain ⟨o, ho, hb, hos⟩ := h.uobj e0 he0
    exact ⟨o, by rw [hi]; exact ho, by rw [ha]; exact hb, by rw [hs]; exact hos⟩
  · obtain ⟨e0, he0, -, -, -, -, hi⟩ := hm e he
    rw [hi]; exact h.uidx e0 he0
  · have hk' := h.toks k hk
    exact ⟨hmem k hk'.mem (hgK k hk), hk'.ws, hk'.notG, hk'.notX, hk'.obj⟩

/-- An exception enters the heap with its fields. -/
theorem CHeapX.enter (h : CHeapX K (g.i :: X) U m G (g.ws ++ Tk)) (hcl : CClosed G (g.ws ++ Tk))
    (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hgK : ∀ k ∈ K, k.a ≠ g.a) (hc : CObj m g 1) :
    CHeapX K X U m (g :: G) (g.a :: Tk) ∧ CClosed (g :: G) (g.a :: Tk) ∧
      total (g :: G) (g.a :: Tk) = total G (g.ws ++ Tk) + 1 := by
  have hn := cObj_arrI hc
  have hgG' : g.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨e, he, hea⟩ := List.mem_map.mp hm; exact hgG e he hea
  have heven := hc.even
  have hno : g.a ∉ (g.ws ++ Tk) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl g.a hm with h1 | h1
    · omega
    · exact hgG' h1
  have hcount : refs (g :: G) (g.a :: Tk) g.a = 1 := by
    simp only [refs, List.count_cons_self, List.map_cons, List.sum_cons]
    have h1 : g.ws.count g.a = 0 := List.count_eq_zero.mpr fun h =>
      hno (List.mem_append_left _ (List.mem_append_left _ h))
    have h2 : (G.map fun e => e.ws.count g.a).sum = 0 :=
      sum_map_zero fun e he => List.count_eq_zero.mpr fun h =>
        hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, h⟩))
    have h3 : Tk.count g.a = 0 := List.count_eq_zero.mpr fun h =>
      hno (List.mem_append_left _ (List.mem_append_right _ h))
    simp only [h1, h2, h3]
  have hcl' : CClosed (g :: G) (g.a :: Tk) := by
    intro p hp
    have hold : p = g.a ∨ p ∈ (g.ws ++ Tk) ++ G.flatMap CEnt.ws := by
      simp only [List.flatMap_cons, List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with (hp | hp) | hp | hp
      · exact .inl hp
      · exact .inr (.inl (.inr hp))
      · exact .inr (.inl (.inl hp))
      · exact .inr (.inr hp)
    rcases hold with rfl | hp
    · exact .inr List.mem_cons_self
    · exact (hcl p hp).imp id (List.mem_cons_of_mem _)
  refine ⟨⟨⟨h.udisj, fun e he => ?_, ?_, fun e he => ?_, fun p hp => ?_, h.uobj, h.uidx, fun hon =>
    ⟨fun i o hi hbi hf hl hX => ?_, fun e he ht => ?_, (h.live hon).ord.enter
      (fun e he hm => hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hm⟩)))
      (fun hm => hno (List.mem_append_left _ (List.mem_append_left _ hm))) (.inl trivial)⟩⟩, fun k hk => ?_,
    h.tnd⟩, hcl', total_new G g.ws Tk g rfl hn⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hgU
    · exact h.sub e he
  · rw [List.map_cons, List.nodup_cons]; exact ⟨hgG', h.nodup⟩
  · rcases List.mem_cons.mp he with rfl | he
    · rw [hcount]; exact .inl hc
    · have := refs_reuse G g g.ws Tk (hgG e he)
      rw [show ({ g with ws := g.ws } : CEnt) = g from rfl] at this
      rw [this]; exact h.obj e he
  · exact (hcl' p hp).imp id .inl
  · by_cases hig : i = g.i
    · exact ⟨g, List.mem_cons_self, hig ▸ self_mem_idxs g⟩
    · obtain ⟨e, he, hei⟩ := (h.live hon).all i o hi hbi hf hl fun hm => by
        rcases List.mem_cons.mp (show i ∈ g.i :: (X ++ K.map CEnt.i) from hm) with hm | hm
        · exact hig hm
        · exact hX hm
      exact ⟨e, List.mem_cons_of_mem _ he, hei⟩
  · rcases List.mem_cons.mp he with rfl | he
    · rw [hcount]; exact Nat.one_pos
    · exact Nat.lt_of_lt_of_le ((h.live hon).pos e he ht) (refs_new G g.ws Tk g rfl e.a)
  · have hk' := h.toks k hk
    refine ⟨hk'.mem, hk'.ws, fun e he => ?_, fun hm => hk'.notX (List.mem_cons_of_mem _ hm), hk'.obj⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Ne.symm (hgK k hk)
    · exact hk'.notG e he

/-- An exception without fields becomes a token. -/
theorem CHeapX.toTok (h : CHeapX K (g.i :: X) U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hgK : ∀ k ∈ K, k.a ≠ g.a) (hX : g.i ∉ X) (hws : g.ws = []) (hc : CObj m g 1) :
    CHeapX (g :: K) X U m G T := by
  refine ⟨weakenX h.toCHeapX fun i hi => ?_, fun k hk => ?_, ?_⟩
  · simp only [List.cons_append, List.map_cons, List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨hgU, hws, hgG, hX, hc⟩
    · have hk' := h.toks k hk
      exact ⟨hk'.mem, hk'.ws, hk'.notG, fun hm => hk'.notX (List.mem_cons_of_mem _ hm), hk'.obj⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨k, hk, hka⟩ := List.mem_map.mp hm; exact hgK k hk hka, h.tnd⟩

/-- A token becomes an exception. -/
theorem CHeapX.fromTok (h : CHeapX (g :: K) X U m G T) :
    CHeapX K (g.i :: X) U m G T ∧ ∀ k ∈ K, k.a ≠ g.a := by
  have hg := h.toks g List.mem_cons_self
  have hn := h.tnd
  rw [List.map_cons, List.nodup_cons] at hn
  have hne : ∀ k ∈ K, k.a ≠ g.a := fun k hk he => hn.1 (List.mem_map.mpr ⟨k, hk, he⟩)
  refine ⟨⟨weakenX h.toCHeapX fun i hi => ?_, fun k hk => ?_, hn.2⟩, hne⟩
  · simp only [List.cons_append, List.map_cons, List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)
  · have hk' := h.toks k (List.mem_cons_of_mem _ hk)
    refine ⟨hk'.mem, hk'.ws, hk'.notG, fun hm => ?_, hk'.obj⟩
    rcases List.mem_cons.mp hm with hm | hm
    · exact (h.udisj.disj k hk'.mem g hg.mem (hne k hk)).1 k.i (self_mem_idxs k) (hm ▸ self_mem_idxs g)
    · exact hk'.notX hm

/-- **A token enters the heap as an object without fields**, with the reference of the variable that holds
    it. -/
theorem CHeapX.tokObj (h : CHeapX (g :: K) X U m G Tk) (hcl : CClosed G Tk) :
    CHeapX K X U m (g :: G) (g.a :: Tk) ∧ CClosed (g :: G) (g.a :: Tk) ∧
      total (g :: G) (g.a :: Tk) = total G Tk + 1 := by
  obtain ⟨h', hne⟩ := h.fromTok
  have hg := h.toks g List.mem_cons_self
  have := CHeapX.enter (g := g) (Tk := Tk) (by rw [hg.ws]; exact h') (by rw [hg.ws]; exact hcl) hg.mem
    hg.notG hne hg.obj
  rwa [hg.ws, List.nil_append] at this

/-- Closedness of a part of the heap, from references of the whole. -/
theorem CClosed.part (hcl : CClosed G T) (hsub : ∀ e ∈ G', e ∈ G) (h' : CHeapX K X U m G' Tk)
    (hGU : ∀ e ∈ G, e ∈ U) (hT : ∀ p ∈ Tk, p ∈ T ++ G.flatMap CEnt.ws) : CClosed G' Tk := by
  intro q hq
  have hq' : q ∈ T ++ G.flatMap CEnt.ws := by
    rcases List.mem_append.mp hq with hq | hq
    · exact hT q hq
    · obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hsub e he, hqe⟩)
  rcases hcl q hq' with h1 | h1
  · exact .inl h1
  · rcases h'.valid q hq with h2 | h2 | ⟨-, -, -, j, b, s, -, -, -, hU⟩
    · exact .inl h2
    · exact .inr h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      have := (hU e (hGU e he)).2
      have := h'.udisj.size e (hGU e he)
      omega

/-- The addresses that the code holds or that are fields are words. -/
theorem CHeapX.fields_lt (h : CHeapX K X U m G T) {e : CEnt} (he : e ∈ G) (hn : arrI e = none) :
    ∀ w ∈ e.ws, w < 2 ^ 64 := by
  intro w hw
  rcases h.obj e he with c | c | ⟨k, c, -⟩ | ⟨-, c⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw; simpa using (c.fields k hk).1
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw; simpa using (c.fields k hk).1
  · obtain ⟨j, -, -, -, -, hws, -⟩ := c.arr
    rw [arrI_num hws] at hn; cases hn
  · exact c.ws_lt w hw

export PureVeir.Proof.RcMain.Live.Reu (view_store8)

end PureVeir.Proof.RcMain.Free.Reu
