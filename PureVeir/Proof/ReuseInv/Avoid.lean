module

public import PureVeir.Proof.ReuseInv.View
public import PureVeir.Proof.RCApplyCnt
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# Updates in place of an object held only by the running code

The counting argument behind the generalised post-condition (`ExtendsV`):

* `CReach G T`: the addresses reachable from the references `T` through the object fields of
  the counted heap `G`; `CReach.valid`: on a closed heap they are boxes or live counted objects.
* `CReach.ne_unique`: an object with one reference, held by the running code (`L` in
  `L ++ T`), is not reachable from the callers' references `T`.
* `RObj_frameP`: a value of the fragments related on a view at a reachable address stays related
  when the view changes only outside the reachable counted objects (the relation reads the
  header and the field words of the counted objects it passes, which are those of the counted
  heap).
* `extendsV_update`: **an update in place of an object held only by the running code keeps
  the generalised view relation** of the start view `M`: a view that differs from one extending
  `M` only inside the object `g` (one reference, held by the running code) is related to `M` by
  `ExtendsV R T M`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Reachability through the counted heap -/

/-- The addresses reachable from `T` through the object fields of the counted objects `G`. -/
inductive CReach (G : List CEnt) (T : List Nat) : Nat → Prop
  | root {a : Nat} : a ∈ T → CReach G T a
  | field {e : CEnt} {a : Nat} : e ∈ G → CReach G T e.a → a ∈ e.ws → CReach G T a

theorem CReach.valid {G : List CEnt} {T Tk : List Nat} (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a ∈ Tk)
    {a : Nat} (h : CReach G T a) : a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
  cases h with
  | root ha => exact hcl a (List.mem_append_left _ (hT a ha))
  | field he _ hq => exact hcl a (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, he, hq⟩))

/-- **An object held only by the running code is not reachable from the callers' references**:
    one reference in all (`refs = 1`), held in `L`, so none from `T` and none from a field. -/
theorem CReach.ne_unique {G : List CEnt} {L T : List Nat} {g : CEnt}
    (h1 : refs G (L ++ T) g.a = 1) (hL : g.a ∈ L) {a : Nat} (h : CReach G T a) : a ≠ g.a := by
  intro heq
  have hLc := List.count_pos_iff.mpr hL
  unfold refs at h1
  rw [List.count_append] at h1
  cases h with
  | root ha =>
    rw [heq] at ha
    have := List.count_pos_iff.mpr ha
    omega
  | field he _ hq =>
    rw [heq] at hq
    have h2 := List.count_pos_iff.mpr hq
    have := nat_le_sum_of_mem
      (List.mem_map.mpr ⟨_, he, rfl⟩ : _ ∈ G.map fun e => e.ws.count g.a)
    omega

/-! ## Reads that a view change outside the reached objects keeps -/

theorem HeapHolds.of_objects {m m' : MemoryState} (h : m'.objects = m.objects) {a n : Nat}
    (hh : HeapHolds m a n) : HeapHolds m' a n := by
  unfold HeapHolds at hh ⊢; rw [h]; exact hh

theorem ScalarAt.of_bytes {m m' : MemoryState} (hobj : m'.objects = m.objects) {a k w : Nat}
    (h : ScalarAt m a k w)
    (hb : ∀ j, j < k → m'.byte (UInt64.ofNat (a + j)) = m.byte (UInt64.ofNat (a + j))) :
    ScalarAt m' a k w :=
  ⟨h.1, HeapHolds.of_objects hobj h.2.1, fun i hi => by
    rw [hb i (by simpa using hi)]; exact h.2.2 i hi⟩

theorem HeaderAt.of_bytes {m m' : MemoryState} (hobj : m'.objects = m.objects) {p t o : Nat}
    (h : HeaderAt m p t o)
    (hb : ∀ j, j < 8 → m'.byte (UInt64.ofNat (p + j)) = m.byte (UInt64.ofNat (p + j))) :
    HeaderAt m' p t o :=
  ⟨h.1, h.2.1, ScalarAt.of_bytes hobj h.2.2.1 hb, h.2.2.2⟩

theorem globalAt_of_objects {m m' : MemoryState} (hobj : m'.objects = m.objects)
    (hg : m'.globals = m.globals) (p : Pointer) : m'.globalAt? p = m.globalAt? p := by
  unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [hobj, hg]

/-- The word of a field of a counted constructor object, read on the view, is the field of the
    counted heap. -/
theorem CObj.field_view {U : List CEnt} {D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) {e : CEnt} (heU : e ∈ U) {n : Nat}
    (hc : CObj m e n) {j q : Nat} (hj : j < e.ws.length) (hq : PtrAt m₀ (e.a + 8 + 8 * j) q) :
    q = e.ws[j] := by
  have hs := hc.size
  have hlt := hc.lt
  have hf := hc.fields j hj
  have hS : ScalarAt m (e.a + 8 + 8 * j) 8 e.ws[j] :=
    hc.obj.scalarAt (b := e.a + 8 + 8 * j) (by omega) (by omega) hf
  have hq' : PtrAt m (e.a + 8 + 8 * j) q :=
    hv.ptrAt hq (hU.rcAvoid heU (by omega) (by omega)) hS.2.1
  exact PtrAt.unique hq' hS

/-- The same for a captured value of a counted closure. -/
theorem CClo.field_view {U : List CEnt} {D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) {e : CEnt} (heU : e ∈ U) {n : Nat}
    (hc : CClo m e n) {j q : Nat} (hj : j < e.ws.length) (hq : PtrAt m₀ (e.a + 24 + 8 * j) q) :
    q = e.ws[j] := by
  have hs := hc.size
  have hlt := hc.lt
  have hf := hc.fields j hj
  unfold cloObjOff at hf
  rw [show e.a + (24 + 8 * j) = e.a + 24 + 8 * j by omega] at hf
  have hS : ScalarAt m (e.a + 24 + 8 * j) 8 e.ws[j] :=
    hc.obj.scalarAt (b := e.a + 24 + 8 * j) (by omega) (by omega) hf
  have hq' : PtrAt m (e.a + 24 + 8 * j) q :=
    hv.ptrAt hq (hU.rcAvoid heU (by omega) (by omega)) hS.2.1
  exact PtrAt.unique hq' hS

/-- The number of captured values of a counted closure, read on the view. -/
theorem CClo.nfix_view {U : List CEnt} {D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) {e : CEnt} (heU : e ∈ U) {n : Nat}
    (hc : CClo m e n) {k : Nat} (hk : HalfAt m₀ (e.a + cloNumFixedOff) k) : k = e.ws.length := by
  have hs := hc.size
  have hlt := hc.lt
  unfold cloNumFixedOff at hk
  have hS : ScalarAt m (e.a + 18) 2 e.ws.length := by
    have := hc.nfix
    unfold cloNumFixedOff at this
    exact hc.obj.scalarAt (b := e.a + 18) (by omega) (by omega) this
  have hk' : ScalarAt m (e.a + 18) 2 k :=
    hv.scalarAt hk (hU.rcAvoid heU (by omega) (by omega)) hS.2.1
  exact BytesVal.unique2 (BytesVal.of_scalarAt hk') (BytesVal.of_scalarAt hS)

section Frame

/-- The hypotheses of the frame lemma: a view `m₀` of the counted heap `G`, a set `P` of
    addresses (boxes or live counted objects, closed under object fields), and a view `m₀'` with
    the objects and global symbols of `m₀` whose bytes agree with `m₀` inside the counted
    objects of `P`. -/
structure FrameP (U G : List CEnt) (m m₀ m₀' : MemoryState) (Tk D : List Nat) (P : Nat → Prop) :
    Prop where
  view : CountViewD (U.map CEnt.a) D m₀ m
  heap : CHeap U m G Tk
  valid : ∀ a, P a → a % 2 = 1 ∨ a ∈ G.map CEnt.a
  ws : ∀ e ∈ G, P e.a → ∀ q ∈ e.ws, P q
  objects : m₀'.objects = m₀.objects
  globals : m₀'.globals = m₀.globals
  bytes : ∀ e ∈ G, P e.a → ∀ b, e.a ≤ b → b < e.a + e.s →
    m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)

variable {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ m₀' : MemoryState} {Tk D : List Nat}
  {P : Nat → Prop}

mutual
/-- **The frame lemma of the relation over the reached counted objects**: a value of the
    fragments related on `m₀` at an address of `P` is related on `m₀'`. -/
theorem RObj_frameP (H : FrameP U G m m₀ m₀' Tk D P) :
    ∀ (v : IVal) (a : Nat), RCVal v → P a → RObj R m₀ v a → RObj R m₀' v a
  | .erased, _, _, _, h => h
  | .num n, a, hr, _, h => by
    rw [RObj] at h ⊢
    rcases h with h | h
    · exact .inl h
    · exact absurd h.1 (by simp only [RCVal] at hr; omega)
  | .str _, _, hr, _, _ => by simp [RCVal] at hr
  | .ctor i os sc, a, hr, hP, h => by
    simp only [RCVal] at hr
    obtain ⟨hcidx, hu, hs, hsc, hos⟩ := hr
    rw [RObj_ctorN] at h ⊢
    rcases h with h | ⟨hhd, hhh, hlen, hrf, hsa, hfd⟩
    · exact .inl h
    · right
      have heven := hhd.2.2.2
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((H.valid _ hP).resolve_left (by omega))
      have heU := H.heap.sub e he
      have hc : CObj m e (refs G Tk e.a) :=
        (H.heap.obj e he).cObj_of_header H.view H.heap.udisj heU hhd hcidx
      have hwl : e.ws.length = i.size := hc.len_eq H.view H.heap.udisj heU hhd
      have hes := hc.size
      have hb := H.bytes e he hP
      refine ⟨hhd.of_bytes H.objects fun j hj => hb _ (by omega) (by omega),
        hhh.of_objects H.objects, hlen,
        RFields_frameP H os _ hos (fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by omega) ?_⟩) hrf, ?_, hfd⟩
      · unfold ctorObjOff at hq
        rw [show e.a + (8 + 8 * 0) + 8 * j = e.a + 8 + 8 * j by omega] at hq
        have hj' : j < e.ws.length := by omega
        rw [hc.field_view H.view H.heap.udisj heU hj' hq]
        exact H.ws e he hP _ (List.getElem_mem hj')
      · unfold ctorObjOff; omega
      · intro key v' hk; rw [hsc] at hk; simp at hk
  | .pap f us, a, hr, hP, h => by
    simp only [RCVal] at hr
    rw [RObj] at h ⊢
    obtain ⟨⟨hhd, ⟨fp, hfp, hgl⟩, har, hnf, hhh⟩, hrf, hlt⟩ := h
    have heven := hhd.2.2.2
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((H.valid _ hP).resolve_left (by omega))
    have heU := H.heap.sub e he
    have hc : CClo m e (refs G Tk e.a) :=
      (H.heap.obj e he).cClo_of_tag ((H.heap.obj e he).tag_of_header H.view H.heap.udisj heU hhd)
    have hnfe : us.length = e.ws.length := hc.nfix_view H.view H.heap.udisj heU hnf
    have hes := hc.size
    have hb := H.bytes e he hP
    have e8 : cloFunOff = 8 := rfl
    have e16 : cloArityOff = 16 := rfl
    have e18 : cloNumFixedOff = 18 := rfl
    refine ⟨⟨hhd.of_bytes H.objects fun j hj => hb _ (by omega) (by omega),
      ⟨fp, ScalarAt.of_bytes H.objects hfp fun j hj => hb _ (by omega) (by omega),
        by rw [globalAt_of_objects H.objects H.globals]; exact hgl⟩,
      ScalarAt.of_bytes H.objects har (fun j hj => hb _ (by omega) (by omega)),
      ScalarAt.of_bytes H.objects hnf (fun j hj => hb _ (by omega) (by omega)),
      hhh.of_objects H.objects⟩,
      RFields_frameP H us _ hr (fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by omega) ?_⟩) hrf, hlt⟩
    · unfold cloObjOff at hq
      rw [show e.a + (24 + 8 * 0) + 8 * j = e.a + 24 + 8 * j by omega] at hq
      have hj' : j < e.ws.length := by omega
      rw [hc.field_view H.view H.heap.udisj heU hj' hq]
      exact H.ws e he hP _ (List.getElem_mem hj')
    · unfold cloObjOff; omega
  | .jp .., _, hr, _, _ => by simp [RCVal] at hr

/-- The fields: given that every field word read is in `P` and its bytes agree. -/
theorem RFields_frameP (H : FrameP U G m m₀ m₀' Tk D P) :
    ∀ (vs : List IVal) (a : Nat), RCVals vs →
      (∀ j q, j < vs.length → PtrAt m₀ (a + 8 * j) q → P q ∧
        ∀ i, i < 8 → m₀'.byte (UInt64.ofNat (a + 8 * j + i)) =
          m₀.byte (UInt64.ofNat (a + 8 * j + i))) →
      RFields R m₀ vs a → RFields R m₀' vs a
  | [], _, _, _, h => h
  | v :: vs, a, hr, hw, h => by
    simp only [RCVals] at hr
    rw [RFields] at h ⊢
    obtain ⟨⟨q, hq, hrq⟩, hs⟩ := h
    obtain ⟨hPq, hbq⟩ := hw 0 q (by simp) (by simpa using hq)
    refine ⟨⟨q, ScalarAt.of_bytes H.objects hq fun j hj => by simpa using hbq j hj,
      RObj_frameP H v q hr.1 hPq hrq⟩, RFields_frameP H vs (a + 8) hr.2 (fun j q' hj hq' => ?_) hs⟩
    have := hw (j + 1) q' (by simp; omega)
      (by rw [show a + 8 * (j + 1) = a + 8 + 8 * j by omega]; exact hq')
    rw [show a + 8 * (j + 1) = a + 8 + 8 * j by omega] at this
    exact this
end

end Frame

/-! ## The update in place -/

/-- **An update in place of an object held only by the running code keeps the generalised view
    relation.** On the counted heap `G` with the references `L ++ T` (`L`: held by the running
    code, `T`: by the callers) and a view `m₀` extending the start view `M`, let `g` have one
    reference, held in `L`. A view `m₀'` with the objects and global symbols of `m₀` whose bytes
    differ from `m₀` only inside `g` is related to `M` by `ExtendsV R T M`: every value at a
    caller's reference stays related. -/
theorem extendsV_update {R : RtCtx} [NoKinds R] {U G : List CEnt} {m M m₀ m₀' : MemoryState} {L T D : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeap U m G (L ++ T)) (hcl : CClosed G (L ++ T))
    (hext : Extends M m₀) {g : CEnt} (hgU : g ∈ U) (h1 : refs G (L ++ T) g.a = 1) (hL : g.a ∈ L)
    (hobj : m₀'.objects = m₀.objects) (hglob : m₀'.globals = m₀.globals)
    (hbytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) :
    ExtendsV R T M m₀' := by
  refine ⟨fun i o hi hf => by rw [hobj]; exact hext.objects i o hi hf,
    fun p s h => by rw [globalAt_of_objects hobj hglob]; exact hext.globalAt p s h,
    hglob.trans hext.globals, fun v a ha hr hrel => ?_⟩
  refine RObj_frameP (P := CReach G T) ⟨hv, hh,
    fun a ha => CReach.valid hcl (fun a ha => List.mem_append_right _ ha) ha,
    fun e he hP q hq => .field he hP hq, hobj, hglob, fun e he hP b hb1 hb2 => hbytes b ?_ ?_⟩
    v a hr (.root ha) (RObj_mono_ext hext v a hrel)
  · obtain ⟨o, -, -, -, -, -, hlt⟩ := (hh.obj e he).obj
    omega
  · have hne : e.a ≠ g.a := CReach.ne_unique h1 hL hP
    have := (hh.udisj.disj e (hh.sub e he) g hgU hne).2
    omega

end PureVeir.Proof
