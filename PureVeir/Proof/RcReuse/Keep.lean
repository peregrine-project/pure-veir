module

public import PureVeir.Proof.RcReuse.Heap
public import PureVeir.Proof.RcBorrow.Held
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# What a run keeps when cells are written again

The leak-freedom development and the borrow-check development promise that the view of the memory after a run extends the one before
(`Extends`). That is false when a cell is used again (`reuse_not_extends`). `Keep G₀ T₀ M G m₀` promises
it for the objects that the references `T₀` reach (`Held`): from the view `M` with the live objects `G₀`
to the view `m₀` with the live objects `G`, each such object is still live, and its bytes are the same.

* `Held.cur`: what was held is held;
* `Held.proj`: a field of a held object is held;
* `Keep.trans`, `Keep.ext`, `Keep.sub`, `Keep.write`: composition, an allocation, a decrement, a write
  into an object that is not held;
* `RObj_keep`: a value at a held address stays related.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The address `a` is a box, or is reached from the references `T` through fields of `G`. -/
inductive Held (G : List CEnt) (T : List Nat) : Nat → Prop
  | odd (a : Nat) : a % 2 = 1 → Held G T a
  | root (a : Nat) : a ∈ T → Held G T a
  | field (e : CEnt) (w : Nat) : e ∈ G → Held G T e.a → w ∈ e.ws → Held G T w

theorem Held.mono_T {G : List CEnt} {T T' : List Nat} (hT : ∀ a ∈ T, a ∈ T') {a : Nat}
    (h : Held G T a) : Held G T' a := by
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he _ hw ih => exact .field e w he ih hw

/-- A held address is a reference of the counted heap. -/
theorem Held.ref {G : List CEnt} {T : List Nat} {a : Nat} (h : Held G T a) :
    a % 2 = 1 ∨ a ∈ T ++ G.flatMap CEnt.ws := by
  cases h with
  | odd _ h => exact .inl h
  | root _ h => exact .inr (List.mem_append_left _ h)
  | field e _ he _ hw => exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, hw⟩))

theorem Held.valid {G : List CEnt} {T Tk : List Nat} (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a ∈ Tk)
    {a : Nat} (h : Held G T a) : a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
  rcases (h.mono_T hT).ref with h | h
  · exact .inl h
  · exact hcl a h

/-- A held address is valid when the references are. -/
theorem Held.valid' {G : List CEnt} {T Tk : List Nat} (hcl : CClosed G Tk)
    (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) {a : Nat} (h : Held G T a) :
    a % 2 = 1 ∨ a ∈ G.map CEnt.a := by
  rcases h.ref with h | h
  · exact .inl h
  · rcases List.mem_append.mp h with h | h
    · exact hT a h
    · exact hcl a (List.mem_append_right _ h)

/-- **An object with one reference, which the running code holds, is not held by the callers.** -/
theorem Held.ne_unique {G : List CEnt} {T : List Nat} {g : CEnt} (he : g.a % 2 = 0)
    (h1 : refs G (g.a :: T) g.a = 1) : ¬ Held G T g.a := by
  intro h
  rw [refs_cons_self] at h1
  have h0 : refs G T g.a = 0 := by omega
  unfold refs at h0
  rcases h.ref with h | h
  · omega
  · rcases List.mem_append.mp h with h | h
    · have := List.count_pos_iff.mpr h; omega
    · obtain ⟨e, he', hw⟩ := List.mem_flatMap.mp h
      have := nat_le_sum_of_mem (List.mem_map.mpr ⟨e, he', rfl⟩ : e.ws.count g.a ∈ G.map fun e => e.ws.count g.a)
      have := List.count_pos_iff.mpr hw; omega

/-- **What is kept**, for the objects that `T₀` holds. -/
structure Keep (G₀ : List CEnt) (T₀ : List Nat) (M : MemoryState) (G : List CEnt) (m₀ : MemoryState) :
    Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), M.objects[i]? = some o → o.frame = none → m₀.objects[i]? = some o
  globalAt : ∀ (p : Pointer) (s : ByteArray), M.globalAt? p = some s → m₀.globalAt? p = some s
  globals : m₀.globals = M.globals
  cell : ∀ e ∈ G₀, Held G₀ T₀ e.a → e ∈ G
  bytes : ∀ e ∈ G₀, Held G₀ T₀ e.a → ∀ b, e.a ≤ b → b < e.a + e.s →
    m₀.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b)

/-- `M` is the view of a state with the objects `G₀` in which `T₀` is part of the references. -/
def EntryOK (G₀ : List CEnt) (T₀ : List Nat) : Prop := ∃ T, CClosed G₀ T ∧ ∀ a ∈ T₀, a ∈ T

section
variable {G₀ G G' U : List CEnt} {T₀ T Tk D : List Nat} {M m m₀ m₀' : MemoryState}

theorem Keep.refl (G : List CEnt) (T : List Nat) (m : MemoryState) : Keep G T m G m :=
  ⟨fun _ _ h _ => h, fun _ _ h => h, rfl, fun _ h _ => h, fun _ _ _ _ _ _ => rfl⟩

/-- What was held is held, from any references `T` that contain `T₀`. -/
theorem Held.cur (hk : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₀, a ∈ T) {a : Nat} (h : Held G₀ T₀ a) :
    Held G T a := by
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he hh hw ih => exact .field e w (hk.cell e he hh) ih hw

theorem Keep.trans (h₁ : Keep G₀ T₀ M G m₀) (h₂ : Keep G T m₀ G' m₀') (hT : ∀ a ∈ T₀, a ∈ T) :
    Keep G₀ T₀ M G' m₀' :=
  ⟨fun i o h hf => h₂.objects i o (h₁.objects i o h hf) hf, fun p s h => h₂.globalAt p s (h₁.globalAt p s h),
    h₂.globals.trans h₁.globals, fun e he hh => h₂.cell e (h₁.cell e he hh) (hh.cur h₁ hT),
    fun e he hh b h1 h2 => (h₂.bytes e (h₁.cell e he hh) (hh.cur h₁ hT) b h1 h2).trans (h₁.bytes e he hh b h1 h2)⟩

/-- A longer list of live objects. -/
theorem Keep.mono (h : Keep G₀ T₀ M G m₀) (hG : ∀ e ∈ G, e ∈ G') : Keep G₀ T₀ M G' m₀ :=
  ⟨h.objects, h.globalAt, h.globals, fun e he hh => hG e (h.cell e he hh), h.bytes⟩

/-- Fewer references. -/
theorem Keep.mono_T {T₁ : List Nat} (h : Keep G₀ T₀ M G m₀) (hT : ∀ a ∈ T₁, a ∈ T₀) : Keep G₀ T₁ M G m₀ :=
  ⟨h.objects, h.globalAt, h.globals, fun e he hh => h.cell e he (hh.mono_T hT),
    fun e he hh => h.bytes e he (hh.mono_T hT)⟩

/-- An extension of the view. -/
theorem Keep.ext (h : Keep G₀ T₀ M G m₀) (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hobj : ∀ e ∈ G, ∃ n, CAny m e n) (he : Extends m₀ m₀') : Keep G₀ T₀ M G m₀' := by
  refine ⟨fun i o hi hf => he.objects i o (h.objects i o hi hf) hf, fun p s hp => he.globalAt p s (h.globalAt p s hp),
    he.globals.trans h.globals, h.cell, fun e he₀ hh b h1 h2 => ?_⟩
  rw [← h.bytes e he₀ hh b h1 h2]
  obtain ⟨n, hc⟩ := hobj e (h.cell e he₀ hh)
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := Bor.objAt_view hv hc.obj
  exact he.bytes b ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

theorem GlobalsOK.keep (hg : GlobalsOK M) (h : Keep G₀ T₀ M G m₀) : GlobalsOK m₀ :=
  hg.of_objects h.objects h.globals

/-- Two live objects with the same address are equal. -/
theorem eq_of_nodup_a : ∀ {G : List CEnt}, (G.map CEnt.a).Nodup → ∀ {e e' : CEnt}, e ∈ G → e' ∈ G →
    e.a = e'.a → e = e'
  | [], _, _, _, he, _, _ => by cases he
  | x :: G, hn, e, e', he, he', ha => by
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.mem_cons] at he he'
    rcases he with h1 | h1 <;> rcases he' with h2 | h2
    · rw [h1, h2]
    · exfalso; apply hn.1; rw [← h1, ha]; exact List.mem_map.mpr ⟨_, h2, rfl⟩
    · exfalso; apply hn.1; rw [← h2, ← ha]; exact List.mem_map.mpr ⟨_, h1, rfl⟩
    · exact eq_of_nodup_a hn.2 h1 h2 ha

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
theorem Keep.write (h : Keep G₀ T₀ M G m₀) (hU : UDisj U) (hGU : ∀ e ∈ G, e ∈ U) {g : CEnt} (hg : g ∈ U)
    (hne : ¬ Held G₀ T₀ g.a) (hG : ∀ e ∈ G, e.a ≠ g.a → e ∈ G') (hobj : m₀'.objects = m₀.objects)
    (hglob : m₀'.globals = m₀.globals) (hlt : ∀ e ∈ G, e.a + e.s < 2 ^ 64)
    (hbytes : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) : Keep G₀ T₀ M G' m₀' := by
  have hea : ∀ e ∈ G₀, Held G₀ T₀ e.a → e.a ≠ g.a := fun e _ hh he => hne (he ▸ hh)
  refine ⟨fun i o hi hf => by rw [hobj]; exact h.objects i o hi hf,
    fun p s hp => by rw [globalAt_of_objects hobj hglob]; exact h.globalAt p s hp, hglob.trans h.globals,
    fun e he hh => hG e (h.cell e he hh) (hea e he hh), fun e he hh b h1 h2 => ?_⟩
  have heG := h.cell e he hh
  have hd := (hU.disj e (hGU e heG) g hg (hea e he hh)).2
  have := hlt e heG
  rw [hbytes b (by omega) (by omega)]
  exact h.bytes e he hh b h1 h2

/-- **A field of a held object is held.** -/
theorem Held.proj (hE : EntryOK G₀ T₀) (hk : Keep G₀ T₀ M G m₀) (hnd : (G.map CEnt.a).Nodup) {g : CEnt}
    (hg : g ∈ G) (hev : g.a % 2 = 0) (h : Held G₀ T₀ g.a) {w : Nat} (hw : w ∈ g.ws) : Held G₀ T₀ w := by
  obtain ⟨T, hcl, hT⟩ := hE
  obtain ⟨e, he, hea⟩ := List.mem_map.mp ((h.valid hcl hT).resolve_left (by omega))
  have := eq_of_nodup_a hnd (hk.cell e he (hea ▸ h)) hg hea
  subst this
  exact .field e w he h hw
end

/-! ## The values at held addresses -/

section
variable {R : RtCtx} [NoKinds R] {U G G' : List CEnt} {m m₀ m₀' : MemoryState} {T Tk D : List Nat}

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

mutual
/-- **A value of the fragment at a held address stays related.** -/
theorem RObj_keep (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : PureVeir.Proof.CHeap U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀') :
    ∀ (v : IVal) (a : Nat), RCVal v → Held G T a → RObj R m₀ v a → RObj R m₀' v a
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
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
      have heU := hh.sub e he
      have hc : CObj m e (refs G Tk e.a) := (hh.obj e he).cObj_of_header hv hh.udisj heU hhd hcidx
      have hwl : e.ws.length = i.size := hc.len_eq hv hh.udisj heU hhd
      have hes := hc.size
      have hb := H.bytes e he hP
      refine ⟨H.headerAt hhd fun j hj => hb _ (by omega) (by omega), H.heapHolds hhh, hlen,
        RFields_keep hv hh hcl hT H os _ hos (fun j q hj hq => ⟨?_, fun i' hi' => hb _ (by omega) ?_⟩) hrf, ?_, hfd⟩
      · unfold ctorObjOff at hq
        rw [show e.a + (8 + 8 * 0) + 8 * j = e.a + 8 + 8 * j by omega] at hq
        have hj' : j < e.ws.length := by omega
        rw [hc.field_view hv hh.udisj heU hj' hq]
        exact .field e _ he hP (List.getElem_mem hj')
      · unfold ctorObjOff; omega
      · intro key v' hk; rw [hsc] at hk; simp at hk
  | .pap f us, a, hr, hP, h => by
    simp only [RCVal] at hr
    rw [RObj] at h ⊢
    obtain ⟨⟨hhd, ⟨fp, hfp, hgl⟩, har, hnf, hhh⟩, hrf, hlt⟩ := h
    have heven := hhd.2.2.2
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hP.valid' hcl hT).resolve_left (by omega))
    have heU := hh.sub e he
    have hc : CClo m e (refs G Tk e.a) :=
      (hh.obj e he).cClo_of_tag ((hh.obj e he).tag_of_header hv hh.udisj heU hhd)
    have hnfe : us.length = e.ws.length := hc.nfix_view hv hh.udisj heU hnf
    have hes := hc.size
    have hb := H.bytes e he hP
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
      rw [hc.field_view hv hh.udisj heU hj' hq]
      exact .field e _ he hP (List.getElem_mem hj')
    · unfold cloObjOff; omega
  | .jp .., _, hr, _, _ => by simp [RCVal] at hr

theorem RFields_keep (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : PureVeir.Proof.CHeap U m G Tk)
    (hcl : CClosed G Tk) (hT : ∀ a ∈ T, a % 2 = 1 ∨ a ∈ G.map CEnt.a) (H : Keep G T m₀ G' m₀') :
    ∀ (vs : List IVal) (a : Nat), RCVals vs →
      (∀ j q, j < vs.length → PtrAt m₀ (a + 8 * j) q → Held G T q ∧
        ∀ i, i < 8 → m₀'.byte (UInt64.ofNat (a + 8 * j + i)) =
          m₀.byte (UInt64.ofNat (a + 8 * j + i))) →
      RFields R m₀ vs a → RFields R m₀' vs a
  | [], _, _, _, h => h
  | v :: vs, a, hr, hw, h => by
    simp only [RCVals] at hr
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

end PureVeir.Proof.RcMain.Live.Reu
