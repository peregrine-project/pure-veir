module

public import PureVeir.Proof.ArrMain.Heap
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# Values with arrays and numbers of any size at held addresses

* `encL`, `RtCtx.arrs`: the encoding of arrays by the λpure builtins (`arrI xs`), and the context in which these
  values are array objects. The numbers of the context are those of the main route (`cntRep`);
* `cArr_ws_view`: the elements of an array object of the view are the words of its entry;
* **`robj_keepA`**: a value with arrays, closures and numbers of any size at a held address stays related. For the
  context without arrays this is `Reu.RObj_keep`, which assumes `NoKinds R`; `R.arrs` does not satisfy it.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR cntRep_keep)

attribute [local instance] rankAny

/-! ## The encoding -/

/-- The encoding of arrays and byte arrays by the builtins; no integers. -/
def encL : REnc := { arr := arrOfI?, int := fun _ => none, byt := bytesOfI? }

/-- No integer objects. -/
def noInt : IntRep := ⟨fun _ _ _ => False, fun _ h => h⟩

theorem noInt_up : noInt.Up := fun _ h => h

/-- The context `R` with arrays. -/
abbrev _root_.PureVeir.Proof.RtCtx.arrs (R : RtCtx) : RtCtx := R.withArr encL noInt noInt_up

theorem encL_onCtor : encL.OnCtor := by
  intro v hv
  cases v with
  | ctor i os sc => exact absurd rfl (hv i os sc)
  | _ => exact ⟨rfl, rfl, rfl⟩

theorem listOfI?_listI : ∀ xs : List IVal, listOfI? (listI xs) = some xs
  | [] => by simp [listI, listOfI?, nilInfo]
  | x :: xs => by simp [listI, listOfI?, consInfo, listOfI?_listI xs]

theorem arrOfI?_arrI (xs : List IVal) : arrOfI? (Impure.arrI xs) = some xs := by
  simp [Impure.arrI, arrOfI?, arrInfo, listOfI?_listI]

theorem sVals_listOfI? : ∀ (v : IVal) (xs : List IVal), listOfI? v = some xs → SVal v → SVals xs
  | .ctor i [] sc, xs, h, _ => by
    simp only [listOfI?] at h
    split at h
    · cases h; trivial
    · cases h
  | .ctor i [x, l] sc, xs, h, hr => by
    simp only [listOfI?] at h
    split at h
    · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [SVal, SVals] at hr
      exact ⟨hr.2.2.2.2.1, sVals_listOfI? l ys hy hr.2.2.2.2.2.1⟩
    · cases h
  | .ctor i [x] sc, xs, h, _ => by simp [listOfI?] at h
  | .ctor i (x :: y :: z :: l) sc, xs, h, _ => by simp [listOfI?] at h
  | .erased, _, h, _ => by simp [listOfI?] at h
  | .num _, _, h, _ => by simp [listOfI?] at h
  | .str _, _, h, _ => by simp [listOfI?] at h
  | .pap .., _, h, _ => by simp [listOfI?] at h
  | .jp .., _, h, _ => by simp [listOfI?] at h

/-- The elements of an array value of the fragment are values of the fragment. -/
theorem sVals_arr {v : IVal} {xs : List IVal} (h : arrOfI? v = some xs) (hr : SVal v) : SVals xs := by
  unfold arrOfI? at h
  split at h
  · split at h
    · simp only [SVal, SVals] at hr
      exact sVals_listOfI? _ _ h hr.2.2.2.2.1
    · cases h
  · cases h

theorem arrs_iff {R : RtCtx} {m : MemoryState} {v : IVal} {a : Nat} :
    RObj R.arrs m v a ↔ RX R encL noInt m v a := robj_withArr encL_onCtor v a

/-! ## Reads of the view -/

variable [NumM]

section
variable {U : List CEnt} {D : List Nat} {m₀ m : MemoryState} {e : CEnt} {n : Nat}

theorem view_bytes (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (heU : e ∈ U)
    (hc : CAny m e n) {b : Nat} (h1 : e.a + 6 ≤ b) (h2 : b < e.a + e.s) :
    m₀.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) :=
  hv.bytes b (by have := hc.lt; omega) fun c hcU => by
    have := hU.rcAvoid heU (b := b) (k := 1) h1 (by omega) c hcU; omega

theorem view_scalar (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (heU : e ∈ U)
    (hc : CAny m e n) {b k w : Nat} (h : ScalarAt m₀ b k w) (h1 : e.a + 6 ≤ b) (h2 : b + k ≤ e.a + e.s) :
    ScalarAt m b k w :=
  hc.obj.scalarAt (by omega) h2 ((BytesVal.of_scalarAt h).congr fun j hj =>
    (view_bytes hv hU heU hc (by omega) (by omega)).symm)

/-- The tag of a header of the view. -/
theorem view_tag (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (heU : e ∈ U)
    (hc : CAny m e n) {t o : Nat} (h : HeaderAt m₀ e.a t o) : BytesVal m (e.a + 7) 1 t :=
  h.tag_bytesVal.congr fun j hj => (view_bytes hv hU heU hc (by omega) (by have := hc.size; omega)).symm

/-- **The array object of the view at an entry**: the entry is an array with these elements. -/
theorem cArr_ws_view (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (heU : e ∈ U)
    (hc : CAny m e n) {ps : List Nat} (h : ArrObjAt m₀ e.a ps) : CArr m e n ∧ e.ws = ps := by
  have h8 := hc.size
  obtain ⟨-, htag, -, hsz, cap, hcap, hcw, -, hel⟩ := h
  have hA : CArr m e n := (hc.cArr_of_tag (BytesVal.of_scalarAt
    (view_scalar hv hU heU hc htag (by omega) (by omega)))).2
  obtain ⟨cap', -, hcap', hin, hlt⟩ := cArr_bounds hA
  obtain ⟨-, -, -, hsz', -, -, -, -, hel'⟩ := hA.arr
  unfold arrDataOff at hin hel hel'
  have hl : e.ws.length = ps.length :=
    PtrAt.unique hsz' (view_scalar hv hU heU hc hsz (by omega) (by omega))
  refine ⟨hA, List.ext_getElem hl fun k h1 h2 => ?_⟩
  exact PtrAt.unique (hel' k h1) (view_scalar hv hU heU hc (hel k h2) (by omega) (by omega))

/-- **The byte array of the view at an entry**: the entry is a byte array with these bytes. -/
theorem cByt_view (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (heU : e ∈ U)
    (hc : CAny m e n) {bs : List Nat} (h : ByteObjAt m₀ e.a bs) : CByt m e n ∧ ByteObjAt m e.a bs := by
  have h8 := hc.size
  obtain ⟨hev, htag, hoth, hsz, cap, hcap, hcw, -, hel⟩ := h
  have ht := view_scalar hv hU heU hc htag (by omega) (by omega)
  have hA : CByt m e n := (hc.cByt_of_tag (BytesVal.of_scalarAt ht)).2
  have h24 := hA.size
  have hcw' := view_scalar hv hU heU hc hcw (by omega) (by omega)
  have hin := hA.inside cap hcw'
  exact ⟨hA, hev, ht, view_scalar hv hU heU hc hoth (by omega) (by omega),
    view_scalar hv hU heU hc hsz (by omega) (by omega), cap, hcap, hcw', hA.obj.heapHolds (Nat.le_refl _) (by omega),
    fun k hk => view_scalar hv hU heU hc (hel k hk) (by omega) (by omega)⟩
end

/-! ## A held value stays related -/

variable [LiveB] {X : List Nat} {U G G' : List CEnt} {m m₀ m₀' : MemoryState} {T Tk D : List Nat} {R : RtCtx}

/-- **A value of the fragment, with arrays and numbers of any size, at a held address stays related.** -/
theorem rx_keep [CntR R] (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀')
    {v : IVal} {a : Nat} (h : RX R encL noInt m₀ v a) :
    SVal v → Held G T a → RX R encL noInt m₀' v a := by
  have entry : ∀ {a}, Held G T a → a % 2 = 0 → ∃ e ∈ G, e.a = a := fun hP hev =>
    List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
  induction h using RX.rec
    (motive_2 := fun vs a _ => SVals vs →
      (∀ j q, j < vs.length → PtrAt m₀ (a + 8 * j) q → Held G T q ∧
        ∀ i, i < 8 → m₀'.byte (UInt64.ofNat (a + 8 * j + i)) = m₀.byte (UInt64.ofNat (a + 8 * j + i))) →
      RXF R encL noInt m₀' vs a)
    (motive_3 := fun vs ps _ => SVals vs → (∀ p ∈ ps, Held G T p) → RXL R encL noInt m₀' vs ps) with
  | arr hxs ha _ ih =>
    intro hr hP
    obtain ⟨e, he, rfl⟩ := entry hP ha.1
    have heU := hh.sub e he
    obtain ⟨hA, hws⟩ := cArr_ws_view hv hh.udisj heU (hh.obj e he) ha
    obtain ⟨cap', hcw', hcap', hin, hlt⟩ := cArr_bounds hA
    have hb := H.bytesE hv hh he hP
    obtain ⟨hev, htag, hoth, hsz, cap, hcap, hcw, hhh, hel⟩ := ha
    have hcc : cap' = cap := by
      have h8 := (hh.obj e he).size
      unfold arrDataOff at hin
      exact PtrAt.unique hcw' (view_scalar hv hh.udisj heU (hh.obj e he) hcw (by omega) (by omega))
    subst hcc
    unfold arrDataOff at hin hel
    refine .arr hxs ⟨hev, H.scalarAt htag fun j hj => hb _ (by omega) (by omega),
      H.scalarAt hoth fun j hj => hb _ (by omega) (by omega),
      H.scalarAt hsz fun j hj => hb _ (by omega) (by omega), cap', hcap,
      H.scalarAt hcw fun j hj => hb _ (by omega) (by omega), H.heapHolds hhh, fun k hk => ?_⟩
      (ih (sVals_arr hxs hr) fun p hp => .field e p he hP (hws ▸ hp))
    unfold arrDataOff
    exact H.scalarAt (hel k hk) fun j hj => hb _ (by omega) (by omega)
  | int _ h => cases h
  | byt h1 h2 h3 ha =>
    intro _ hP
    obtain ⟨e, he, rfl⟩ := entry hP ha.1
    have heU := hh.sub e he
    obtain ⟨hA, -⟩ := cByt_view hv hh.udisj heU (hh.obj e he) ha
    have h24 := hA.size
    have hb := H.bytesE hv hh he hP
    obtain ⟨hev, htag, hoth, hsz, cap, hcap, hcw, hhh, hel⟩ := ha
    have hin := hA.inside cap (view_scalar hv hh.udisj heU (hh.obj e he) hcw (by omega) (by omega))
    exact .byt h1 h2 h3 ⟨hev, H.scalarAt htag fun j hj => hb _ (by omega) (by omega),
      H.scalarAt hoth fun j hj => hb _ (by omega) (by omega),
      H.scalarAt hsz fun j hj => hb _ (by omega) (by omega), cap, hcap,
      H.scalarAt hcw fun j hj => hb _ (by omega) (by omega), H.heapHolds hhh,
      fun k hk => H.scalarAt (hel k hk) fun j hj => hb _ (by omega) (by omega)⟩
  | erased h1 h2 => exact fun _ _ => .erased h1 h2
  | num h1 h2 =>
    intro _ hP
    rcases h2 with h2 | ⟨h2, h3⟩
    · exact .num h1 (.inl h2)
    · rw [CntR.nat] at h3
      obtain ⟨e, he, rfl⟩ := entry hP (cntRep.tag h3).2.1
      exact .num h1 (.inr ⟨h2, by rw [CntR.nat]; exact cntRep_keep hv hh H he hP h3⟩)
  | ctorBox h1 h2 h3 h4 h5 h6 => exact fun _ _ => .ctorBox h1 h2 h3 h4 h5 h6
  | ctor h1 hhd hhh hlen _ hsa hfd ih =>
    intro hr hP
    simp only [SVal] at hr
    obtain ⟨hcidx, hu, hs, hsc, hos⟩ := hr
    obtain ⟨e, he, rfl⟩ := entry hP hhd.2.2.2
    have heU := hh.sub e he
    have ht := view_tag hv hh.udisj heU (hh.obj e he) hhd
    have hc : CObj m e _ := (hh.obj e he).cObj_of_tag ht hcidx
    have hwl := hc.len_eq hv hh.udisj.toOld heU hhd
    have hes := hc.size
    have hb := H.bytesE hv hh he hP
    refine .ctor h1 (H.headerAt hhd fun j hj => hb _ (by omega) (by omega)) (H.heapHolds hhh) hlen
      (ih hos fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by unfold ctorObjOff; omega) ?_⟩) ?_ hfd
    · unfold ctorObjOff at hq
      rw [show e.a + (8 + 8 * 0) + 8 * j = e.a + 8 + 8 * j by omega] at hq
      have hj' : j < e.ws.length := by omega
      rw [hc.field_view hv hh.udisj.toOld heU hj' hq]
      exact .field e _ he hP (List.getElem_mem hj')
    · unfold ctorObjOff; omega
    · intro key v' hk; rw [hsc] at hk; simp at hk
  | pap h1 hcl' _ hlt ih =>
    intro hr hP
    simp only [SVal] at hr
    obtain ⟨hhd, ⟨fp, hfp, hgl⟩, har, hnf, hhh⟩ := hcl'
    obtain ⟨e, he, rfl⟩ := entry hP hhd.2.2.2
    have heU := hh.sub e he
    have ht := view_tag hv hh.udisj heU (hh.obj e he) hhd
    have hc : CClo m e _ := (hh.obj e he).cClo_of_tag ht
    have hnfe := hc.nfix_view hv hh.udisj.toOld heU hnf
    have hes := hc.size
    have hb := H.bytesE hv hh he hP
    have e8 : cloFunOff = 8 := rfl
    have e16 : cloArityOff = 16 := rfl
    have e18 : cloNumFixedOff = 18 := rfl
    refine .pap h1 ⟨H.headerAt hhd fun j hj => hb _ (by omega) (by omega),
      ⟨fp, H.scalarAt hfp fun j hj => hb _ (by omega) (by omega), H.globalAt _ _ hgl⟩,
      H.scalarAt har (fun j hj => hb _ (by omega) (by omega)),
      H.scalarAt hnf (fun j hj => hb _ (by omega) (by omega)), H.heapHolds hhh⟩
      (ih hr fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by unfold cloObjOff; omega) ?_⟩) hlt
    · unfold cloObjOff at hq
      rw [show e.a + (24 + 8 * 0) + 8 * j = e.a + 24 + 8 * j by omega] at hq
      have hj' : j < e.ws.length := by omega
      rw [hc.field_view hv hh.udisj.toOld heU hj' hq]
      exact .field e _ he hP (List.getElem_mem hj')
    · unfold cloObjOff; omega
  | fnil => exact .fnil
  | fcons hq _ _ ih1 ih2 =>
    rename_i hr hw
    simp only [SVals] at hr
    obtain ⟨hPq, hbq⟩ := hw 0 _ (by simp) (by simpa using hq)
    refine .fcons (H.scalarAt hq fun j hj => by simpa using hbq j hj) (ih1 hr.1 hPq) (ih2 hr.2 fun j q' hj hq' => ?_)
    have := hw (j + 1) q' (by simp; omega) (by rw [show ∀ a, a + 8 * (j + 1) = a + 8 + 8 * j by omega]; exact hq')
    rw [show ∀ a, a + 8 * (j + 1) = a + 8 + 8 * j by omega] at this
    exact this
  | lnil => exact .lnil
  | lcons _ _ ih1 ih2 =>
    rename_i hr hw
    simp only [SVals] at hr
    exact .lcons (ih1 hr.1 (hw _ List.mem_cons_self)) (ih2 hr.2 fun p hp => hw p (List.mem_cons_of_mem _ hp))

/-- **The same for the relation of the context with arrays.** -/
theorem robj_keepA [CntR R] (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeapX X U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀')
    {v : IVal} {a : Nat} (hr : SVal v) (hP : Held G T a) (h : RObj R.arrs m₀ v a) : RObj R.arrs m₀' v a :=
  arrs_iff.mpr (rx_keep hv hh hcl hT H (arrs_iff.mp h) hr hP)

omit [LiveB] in
/-- **The simulation of code applies to the context with arrays.** -/
instance : Reu.KindsK R.arrs :=
  ⟨fun hR hv hh hcl hT H _ _ hr hP h =>
    letI : CntR R := ⟨hR⟩
    robj_keepA hv hh hcl hT H hr hP h⟩

omit [LiveB] in
/-- In the context with arrays every constructor but `Array.mk` and `ByteArray.mk` belongs to no further kind. -/
theorem plain_arrs {i : CtorInfo} (h : seqCtor i.name = false) : CtorPlain R.arrs i := by
  intro os sc
  simp only [seqCtor, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
  refine arrKinds_is_false.mpr ⟨?_, rfl, ?_⟩ <;> simp only [encL]
  · unfold arrOfI?
    split
    · rename_i i' l sc' he
      cases he
      simp [h.1]
    · rfl
  · simp [bytesOfI?, h.2]

end PureVeir.Proof.RcMain.Free.Arr
