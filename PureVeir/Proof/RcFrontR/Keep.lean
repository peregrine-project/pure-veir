module

public import PureVeir.Proof.RcFrontR.Heap
public import PureVeir.Proof.RcReuse.SVal
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# What a run keeps when cells are written again, with number objects

`Keep` of `RcReuse/Keep.lean` for the heap of `RcFrontR/Heap.lean`. An object that the references `T₀` hold
keeps the bytes of **all its heap objects**: for a number object these are the header and the digits. So a
number at a held address stays the same number (`RObj_keep`). `Held` and `EntryOK` do not mention the heap and
are those of the reuse development; the values are those of `SVal`, where a number has no bound.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

export PureVeir.Proof.RcMain.Live.Reu (Held EntryOK SVal SVals SVals_iff eq_of_nodup_a)

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

attribute [local instance] rankAny

/-- The numbers of `2^63` and more are counted number objects. -/
class CntR (R : RtCtx) : Prop where
  nat : R.nat = cntRep

/-- **What is kept**, for the objects that `T₀` holds. -/
structure Keep (G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (G : List CEnt) (m₀ : MemoryState) :
    Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), M.objects[i]? = some o → o.frame = none → m₀.objects[i]? = some o
  globalAt : ∀ (p : Pointer) (s : ByteArray), M.globalAt? p = some s → m₀.globalAt? p = some s
  globals : m₀.globals = M.globals
  cell : ∀ e ∈ G₀, Held G₀ T₀ e.a → e ∈ G
  bytes : ∀ e ∈ G₀, Held G₀ T₀ e.a → ∀ i ∈ idxs e, ∀ o : MemoryObject, M.objects[i]? = some o →
    o.frame = none → ∀ b, o.base.toNat ≤ b → b < o.base.toNat + o.size →
    m₀.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b)

/-- The objects of an entry. -/
theorem CAny.idx_obj [NumM] {m : MemoryState} {e : CEnt} {n : Nat} (hc : CAny m e n) :
    ∀ i ∈ idxs e, ∃ a s, ObjAt m i a s := by
  intro i hi
  rcases hc with c | c | ⟨k, c, -⟩ | ⟨-, c⟩
  rotate_left 3
  · rw [idxs_of_none (cSeq_arrI c), List.mem_singleton] at hi; exact ⟨_, _, hi ▸ c.obj⟩
  · rw [idxs_of_none (cObj_arrI c), List.mem_singleton] at hi; exact ⟨_, _, hi ▸ c.obj⟩
  · rw [idxs_of_none (cClo_arrI c), List.mem_singleton] at hi; exact ⟨_, _, hi ▸ c.obj⟩
  · obtain ⟨j, b, s, d, l, hw, -, hoj, -⟩ := c.arr
    rw [idxs_num hw] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨_, _, c.obj⟩
    · exact ⟨_, _, hoj⟩

/-- The heap objects of a counted object lie apart from every other entry. -/
theorem idx_sep [NumM] [LiveB] {X : List Nat} {U G : List CEnt} {m : MemoryState} {Tk : List Nat}
    (hh : Free.CHeapX X U m G Tk) {e g : CEnt} (he : e ∈ G) (hg : g ∈ U) (hne : e.a ≠ g.a) {i : Nat}
    (hi : i ∈ idxs e) {o : MemoryObject} (ho : m.objects[i]? = some o) :
    o.base.toNat + o.size ≤ g.a ∨ g.a + g.s ≤ o.base.toNat := by
  have hs := hh.udisj.disj e (hh.sub e he) g hg hne
  have h0 : i = e.i → o.base.toNat + o.size ≤ g.a ∨ g.a + g.s ≤ o.base.toNat := by
    rintro rfl
    obtain ⟨o', ho', hb, hos⟩ := hh.uobj e (hh.sub e he)
    rw [ho] at ho'; cases ho'
    rw [hb, hos]; exact hs.2
  rcases hh.obj e he with c | c | ⟨k, c, -⟩ | ⟨-, c⟩
  rotate_left 3
  · rw [idxs_of_none (cSeq_arrI c), List.mem_singleton] at hi; exact h0 hi
  · rw [idxs_of_none (cObj_arrI c), List.mem_singleton] at hi; exact h0 hi
  · rw [idxs_of_none (cClo_arrI c), List.mem_singleton] at hi; exact h0 hi
  · obtain ⟨j, b, s, d, l, hw, -, ⟨o', ho', -, -, hb, hos, -⟩, -, -, -, hx⟩ := c.arr
    have hjm : j ∈ idxs e := by rw [idxs_num hw]; simp
    rw [idxs_num hw] at hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with hi | rfl
    · exact h0 hi
    · rw [ho] at ho'; cases ho'
      obtain ⟨og, hog, hgb, hgs⟩ := hh.uobj g hg
      have := hh.udisj.size g hg
      have := hx g.i og hog (fun h => hs.1 _ hjm (h ▸ self_mem_idxs g)) (by omega)
      omega

section
variable {G₀ G G' U : List CEnt} {T₀ T Tk D : List Nat} {M m m₀ m₀' : MemoryState}

theorem Keep.refl (G : List CEnt) (T : List Nat) (m : MemoryState) : Keep G T m G m :=
  ⟨fun _ _ h _ => h, fun _ _ h => h, rfl, fun _ h _ => h, fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

/-- What was held is held, from any references `T` that contain `T₀`. -/
theorem _root_.PureVeir.Proof.RcMain.Live.Reu.Held.curF (hk : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₀, a ∈ T)
    {a : Nat} (h : Held G₀ T₀ a) : Held G T a := by
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he hh hw ih => exact .field e w (hk.cell e he hh) ih hw

theorem Keep.trans (h₁ : Keep G₀ T₀ M G m₀) (h₂ : Keep G T m₀ G' m₀') (hT : ∀ a ∈ T₀, a ∈ T) :
    Keep G₀ T₀ M G' m₀' :=
  ⟨fun i o h hf => h₂.objects i o (h₁.objects i o h hf) hf, fun p s h => h₂.globalAt p s (h₁.globalAt p s h),
    h₂.globals.trans h₁.globals, fun e he hh => h₂.cell e (h₁.cell e he hh) (hh.curF h₁ hT),
    fun e he hh i hi o ho hf b h1 h2 =>
      (h₂.bytes e (h₁.cell e he hh) (hh.curF h₁ hT) i hi o (h₁.objects i o ho hf) hf b h1 h2).trans
        (h₁.bytes e he hh i hi o ho hf b h1 h2)⟩

/-- A longer list of live objects. -/
theorem Keep.mono (h : Keep G₀ T₀ M G m₀) (hG : ∀ e ∈ G, e ∈ G') : Keep G₀ T₀ M G' m₀ :=
  ⟨h.objects, h.globalAt, h.globals, fun e he hh => hG e (h.cell e he hh), h.bytes⟩

/-- Fewer references. -/
theorem Keep.mono_T {T₁ : List Nat} (h : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₁, a ∈ T₀) : Keep G₀ T₁ M G m₀ :=
  ⟨h.objects, h.globalAt, h.globals, fun e he hh => h.cell e he (hh.mono_T hT),
    fun e he hh => h.bytes e he (hh.mono_T hT)⟩

/-- An extension of the view. -/
theorem Keep.ext [NumM] (h : Keep G₀ T₀ M G m₀) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hobj : ∀ e ∈ G, ∃ n, CAny m e n) (he : Extends m₀ m₀') : Keep G₀ T₀ M G m₀' := by
  refine ⟨fun i o hi hf => he.objects i o (h.objects i o hi hf) hf, fun p s hp => he.globalAt p s (h.globalAt p s hp),
    he.globals.trans h.globals, h.cell, fun e he₀ hh i hi o ho hf b h1 h2 => ?_⟩
  rw [← h.bytes e he₀ hh i hi o ho hf b h1 h2]
  obtain ⟨n, hc⟩ := hobj e (h.cell e he₀ hh)
  obtain ⟨a, s, hoa⟩ := CAny.idx_obj hc i hi
  obtain ⟨o', hoi, hl, hf', hb, hs, hlt⟩ := Live.Bor.objAt_view hv hoa
  rw [h.objects i o ho hf] at hoi; cases hoi
  exact he.bytes b ⟨o, Array.mem_of_getElem? (h.objects i o ho hf), hl, hf, by omega, by omega, by omega⟩

theorem GlobalsOK.keep (hg : GlobalsOK M) (h : Keep G₀ T₀ M G m₀) : GlobalsOK m₀ :=
  hg.of_objects h.objects h.globals

/-- **A decrement keeps what is held**: the remaining objects `G'` with references `Tk` that contain
    `T₀`. -/
theorem Keep.sub (h : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₀, a ∈ Tk) (hsub : ∀ e ∈ G', e ∈ G)
    (hnd : (G.map CEnt.a).Nodup) (hev : ∀ e ∈ G, e.a % 2 = 0) (hcl : CClosed G' Tk) :
    Keep G₀ T₀ M G' m₀ := by
  have uniq : ∀ e ∈ G, e.a ∈ G'.map CEnt.a → e ∈ G' := fun e he hm => by
    obtain ⟨e', he', hea⟩ := List.mem_map.mp hm
    exact (eq_of_nodup_a hnd (hsub e' he') he hea) ▸ he'
  have key : ∀ {a}, Held G₀ T₀ a → a % 2 = 1 ∨ a ∈ G'.map CEnt.a := by
    intro a ha
    induction ha with
    | odd a h => exact .inl h
    | root a ha => exact hcl a (List.mem_append_left _ (hT a ha))
    | field e w he hh hw ih =>
      have heG := h.cell e he hh
      have := hev e heG
      exact hcl w (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, uniq e heG (ih.resolve_left (by omega)), hw⟩))
  refine ⟨h.objects, h.globalAt, h.globals, fun e he hh => ?_, h.bytes⟩
  have heG := h.cell e he hh
  have := hev e heG
  exact uniq e heG ((key hh).resolve_left (by omega))

/-- **A write into an object `g` that is not held**: the view changes only inside `g`, and every other
    live object stays. -/
theorem Keep.write [NumM] [LiveB] {X : List Nat} (h : Keep G₀ T₀ M G m₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Free.CHeapX X U m G Tk) {g : CEnt} (hg : g ∈ U)
    (hne : ¬ Held G₀ T₀ g.a) (hG : ∀ e ∈ G, e.a ≠ g.a → e ∈ G') (hobj : m₀'.objects = m₀.objects)
    (hglob : m₀'.globals = m₀.globals)
    (hbytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) : Keep G₀ T₀ M G' m₀' := by
  have hea : ∀ e ∈ G₀, Held G₀ T₀ e.a → e.a ≠ g.a := fun e _ hh he => hne (he ▸ hh)
  refine ⟨fun i o hi hf => by rw [hobj]; exact h.objects i o hi hf,
    fun p s hp => by rw [globalAt_of_objects hobj hglob]; exact h.globalAt p s hp, hglob.trans h.globals,
    fun e he hh => hG e (h.cell e he hh) (hea e he hh), fun e he hhe i hi o ho hf b h1 h2 => ?_⟩
  have heG := h.cell e he hhe
  obtain ⟨a, s, hoa⟩ := CAny.idx_obj (hh.obj e heG) i hi
  have hoa' := hoa
  obtain ⟨o', hoi, -, -, hb, hs, hlt⟩ := Live.Bor.objAt_view hv hoa
  rw [h.objects i o ho hf] at hoi; cases hoi
  obtain ⟨o', hoi, -, -, hb', hs', -⟩ := hoa'
  have hd := idx_sep hh heG hg (hea e he hhe) hi hoi
  rw [hbytes b (by omega) (by omega)]
  exact h.bytes e he hhe i hi o ho hf b h1 h2

/-- **A field of a held object is held.** -/
theorem _root_.PureVeir.Proof.RcMain.Live.Reu.Held.projR (hE : EntryOK G₀ T₀) (hk : Keep G₀ T₀ M G m₀)
    (hnd : (G.map CEnt.a).Nodup) {g : CEnt}
    (hg : g ∈ G) (hev : g.a % 2 = 0) (h : Held G₀ T₀ g.a) {w : Nat} (hw : w ∈ g.ws) : Held G₀ T₀ w := by
  obtain ⟨T, hcl, hT⟩ := hE
  obtain ⟨e, he, hea⟩ := List.mem_map.mp ((h.valid hcl hT).resolve_left (by omega))
  have := eq_of_nodup_a hnd (hk.cell e he (hea ▸ h)) hg hea
  subst this
  exact .field e w he h hw
end

/-! ## The values at held addresses -/

section
variable {U G G' : List CEnt} {m m₀ m₀' : MemoryState} {T Tk D : List Nat}

theorem Keep.heapHolds {G₀ : List CEnt} {T₀ : List Nat} (H : Keep G₀ T₀ m₀ G' m₀') {a n : Nat}
    (h : HeapHolds m₀ a n) : HeapHolds m₀' a n := by
  obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := h
  obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho
  exact ⟨o, Array.mem_of_getElem? (H.objects i o hi hf), hl, hf, h1, h2, h3⟩

theorem Keep.scalarAt {G₀ : List CEnt} {T₀ : List Nat} (H : Keep G₀ T₀ m₀ G' m₀') {a k w : Nat}
    (h : ScalarAt m₀ a k w)
    (hb : ∀ j, j < k → m₀'.byte (UInt64.ofNat (a + j)) = m₀.byte (UInt64.ofNat (a + j))) :
    ScalarAt m₀' a k w :=
  ⟨h.1, H.heapHolds h.2.1, fun i hi => by rw [hb i (by simpa using hi)]; exact h.2.2 i hi⟩

theorem Keep.headerAt {G₀ : List CEnt} {T₀ : List Nat} (H : Keep G₀ T₀ m₀ G' m₀') {p t o : Nat}
    (h : HeaderAt m₀ p t o)
    (hb : ∀ j, j < 8 → m₀'.byte (UInt64.ofNat (p + j)) = m₀.byte (UInt64.ofNat (p + j))) :
    HeaderAt m₀' p t o :=
  ⟨h.1, h.2.1, H.scalarAt h.2.2.1 hb, h.2.2.2⟩

variable {R : RtCtx} [NoKinds R] [CntR R] [NumM] [LiveB] {X : List Nat}

omit [NoKinds R] [CntR R] in
/-- The bytes of a held object. -/
theorem Keep.bytesE (H : Keep G T m₀ G' m₀') (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hh : Free.CHeapX X U m G Tk) {e : CEnt} (he : e ∈ G) (hP : Held G T e.a) :
    ∀ b, e.a ≤ b → b < e.a + e.s → m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b) := by
  intro b h1 h2
  obtain ⟨o, ho, -, hf, hb, hs, -⟩ := Live.Bor.objAt_view hv (hh.obj e he).obj
  exact H.bytes e he hP e.i (self_mem_idxs e) o ho hf b (by omega) (by omega)

omit [NoKinds R] [CntR R] in
/-- **A number object at a held address stays the same number.** -/
theorem cntRep_keep (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Free.CHeapX X U m G Tk)
    (H : Keep G T m₀ G' m₀') {e : CEnt} (he : e ∈ G) (hP : Held G T e.a) {n : Nat}
    (hn : cntRep.At m₀ e.a n) : cntRep.At m₀' e.a n := by
  obtain ⟨_, hc, -⟩ := hh.cNum_of_at hv he hn
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := hn
  have hs := hc.size
  have hb := H.bytesE hv hh he hP
  have hgU := hh.sub e he
  obtain ⟨j, b, s, d', l, hw, hji, hoj, h16, h24, ⟨-, hb1, hb2⟩, hx⟩ := hc.arr
  have hsc : ∀ {b k v}, ScalarAt m₀ b k v → e.a + 6 ≤ b → b + k ≤ e.a + e.s → ScalarAt m b k v :=
    fun h' h1 h2 => hv.scalarAt h' (hh.udisj.rcAvoid hgU h1 h2) (hc.obj.holds (by omega) h2)
  have e1 : l = ls.length := Mpn.scalarAt_unique (h16.scalar (hc.obj.holds (by omega) (by omega)))
    (hsc ho.size (by omega) (by omega))
  have e2 : d' = d := Mpn.scalarAt_unique (h24.scalar (hc.obj.holds (by omega) (by omega)))
    (hsc ho.digits (by omega) (by omega))
  subst e1 e2
  obtain ⟨oj, hoj', -, hjf, hjb, hjs, -⟩ := Live.Bor.objAt_view hv hoj
  have hbj := H.bytes e he hP j (by rw [idxs_num hw]; simp) oj hoj' hjf
  refine ⟨h63, d', ls, ⟨ho.even, H.heapHolds ho.holds, H.scalarAt ho.tag fun j hj => hb _ (by omega) (by omega),
    H.scalarAt ho.sign fun j hj => hb _ (by omega) (by omega),
    H.scalarAt ho.size fun j hj => hb _ (by omega) (by omega),
    H.scalarAt ho.digits fun j hj => hb _ (by omega) (by omega),
    ⟨H.heapHolds ho.limbs.1, ho.limbs.2.1, fun k hk i hi => ?_⟩, ho.low⟩, hN, hl⟩
  rw [hbj _ (by omega) (by omega)]
  exact ho.limbs.2.2 k hk i hi

mutual
/-- **A value of the fragment at a held address stays related.** -/
theorem RObj_keep (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Free.CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀') :
    ∀ (v : IVal) (a : Nat), SVal v → Held G T a → RObj R m₀ v a → RObj R m₀' v a
  | .erased, _, _, _, h => h
  | .num n, a, hr, hP, h => by
    rw [RObj, CntR.nat] at h ⊢
    refine h.imp id fun ⟨h1, h2⟩ => ⟨h1, ?_⟩
    have heven := (cntRep.tag h2).2.1
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
    exact cntRep_keep hv hh H he hP h2
  | .str _, _, hr, _, _ => by simp [SVal] at hr
  | .ctor i os sc, a, hr, hP, h => by
    simp only [SVal] at hr
    obtain ⟨hcidx, hu, hs, hsc, hos⟩ := hr
    rw [RObj_ctorN] at h ⊢
    rcases h with h | ⟨hhd, hhh, hlen, hrf, hsa, hfd⟩
    · exact .inl h
    · right
      have heven := hhd.2.2.2
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
      have heU := hh.sub e he
      have hc : CObj m e (refs G Tk e.a) := (hh.obj e he).cObj_of_header hv hh.udisj heU hhd hcidx
      have hwl : e.ws.length = i.size := hc.len_eq hv hh.udisj.toOld heU hhd
      have hes := hc.size
      have hb := H.bytesE hv hh he hP
      refine ⟨H.headerAt hhd fun j hj => hb _ (by omega) (by omega), H.heapHolds hhh, hlen,
        RFields_keep hv hh hcl hT H os _ hos (fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by omega) ?_⟩) hrf, ?_, hfd⟩
      · unfold ctorObjOff at hq
        rw [show e.a + (8 + 8 * 0) + 8 * j = e.a + 8 + 8 * j by omega] at hq
        have hj' : j < e.ws.length := by omega
        rw [hc.field_view hv hh.udisj.toOld heU hj' hq]
        exact .field e _ he hP (List.getElem_mem hj')
      · unfold ctorObjOff; omega
      · intro key v' hk; rw [hsc] at hk; simp at hk
  | .pap f us, a, hr, hP, h => by
    simp only [SVal] at hr
    rw [RObj] at h ⊢
    obtain ⟨⟨hhd, ⟨fp, hfp, hgl⟩, har, hnf, hhh⟩, hrf, hlt⟩ := h
    have heven := hhd.2.2.2
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
    have heU := hh.sub e he
    have hc : CClo m e (refs G Tk e.a) :=
      (hh.obj e he).cClo_of_tag ((hh.obj e he).tag_of_header hv hh.udisj heU hhd)
    have hnfe : us.length = e.ws.length := hc.nfix_view hv hh.udisj.toOld heU hnf
    have hes := hc.size
    have hb := H.bytesE hv hh he hP
    have e8 : cloFunOff = 8 := rfl
    have e16 : cloArityOff = 16 := rfl
    have e18 : cloNumFixedOff = 18 := rfl
    refine ⟨⟨H.headerAt hhd fun j hj => hb _ (by omega) (by omega),
      ⟨fp, H.scalarAt hfp fun j hj => hb _ (by omega) (by omega), H.globalAt _ _ hgl⟩,
      H.scalarAt har (fun j hj => hb _ (by omega) (by omega)),
      H.scalarAt hnf (fun j hj => hb _ (by omega) (by omega)), H.heapHolds hhh⟩,
      RFields_keep hv hh hcl hT H us _ hr (fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by omega) ?_⟩) hrf, hlt⟩
    · unfold cloObjOff at hq
      rw [show e.a + (24 + 8 * 0) + 8 * j = e.a + 24 + 8 * j by omega] at hq
      have hj' : j < e.ws.length := by omega
      rw [hc.field_view hv hh.udisj.toOld heU hj' hq]
      exact .field e _ he hP (List.getElem_mem hj')
    · unfold cloObjOff; omega
  | .jp .., _, hr, _, _ => by simp [SVal] at hr

theorem RFields_keep (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : Free.CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀') :
    ∀ (vs : List IVal) (a : Nat), SVals vs →
      (∀ j q, j < vs.length → PtrAt m₀ (a + 8 * j) q → Held G T q ∧
        ∀ i, i < 8 → m₀'.byte (UInt64.ofNat (a + 8 * j + i)) =
          m₀.byte (UInt64.ofNat (a + 8 * j + i))) →
      RFields R m₀ vs a → RFields R m₀' vs a
  | [], _, _, _, h => h
  | v :: vs, a, hr, hw, h => by
    simp only [SVals] at hr
    rw [RFields] at h ⊢
    obtain ⟨⟨q, hq, hrq⟩, hs⟩ := h
    obtain ⟨hPq, hbq⟩ := hw 0 q (by simp) (by simpa using hq)
    refine ⟨⟨q, H.scalarAt hq fun j hj => by simpa using hbq j hj,
      RObj_keep hv hh hcl hT H v q hr.1 hPq hrq⟩,
      RFields_keep hv hh hcl hT H vs (a + 8) hr.2 (fun j q' hj hq' => ?_) hs⟩
    have := hw (j + 1) q' (by simp; omega)
      (by rw [show a + 8 * (j + 1) = a + 8 + 8 * j by omega]; exact hq')
    rw [show a + 8 * (j + 1) = a + 8 + 8 * j by omega] at this
    exact this
end
end

/-- **What the simulation needs of the further kinds of objects**: a held value of the fragment stays related. For a
    context without further kinds this is `RObj_keep`; the context with arrays has it by `Arr.robj_keepA`. The rules
    on constructor objects take in addition that the constructor belongs to no further kind (`CtorPlain`). -/
class KindsK (R : RtCtx) : Prop where
  keep : ∀ [NumM] [LiveB] {X : List Nat} {G G' U : List CEnt} {T Tk D : List Nat} {m m₀ m₀' : MemoryState},
    R.nat = cntRep → CountViewD (U.map CEnt.a) D m₀ m → Free.CHeapX X U m G Tk → CClosed G Tk →
    (∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) → Keep G T m₀ G' m₀' →
    ∀ (v : IVal) (a : Nat), SVal v → Held G T a → RObj R m₀ v a → RObj R m₀' v a

instance {R : RtCtx} [NoKinds R] : KindsK R :=
  ⟨fun hR hv hh hcl hT H => letI : CntR R := ⟨hR⟩; RObj_keep hv hh hcl hT H⟩

/-- `KindsK.keep` for a context with counted numbers. -/
theorem RObj_keepK {R : RtCtx} [KindsK R] [CntR R] [NumM] [LiveB] {X : List Nat} {G G' U : List CEnt}
    {T Tk D : List Nat} {m m₀ m₀' : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hh : Free.CHeapX X U m G Tk) (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a)
    (H : Keep G T m₀ G' m₀') (v : IVal) (a : Nat) (hr : SVal v) (hP : Held G T a) (h : RObj R m₀ v a) :
    RObj R m₀' v a :=
  KindsK.keep CntR.nat hv hh hcl hT H v a hr hP h

end PureVeir.Proof.RcMain.Free.Reu
