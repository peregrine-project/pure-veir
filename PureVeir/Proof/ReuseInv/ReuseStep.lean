module

public import PureVeir.Proof.ReuseInv.FragV
public import PureVeir.Proof.ReuseInv.Tokens
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The reuse in place as a step of the invariant

The token of a unique reset is a counted object with no fields (`m_other = 0`) and count `1`,
the reference held by the running code. A reuse in place writes the header and the fields of a
constructor into it. This file proves that the writes, done on the memory (as the emitted
`_rcb_reuse.t.n` does them, `reuseLit_inplace`) and on the view (with the persistent header),
keep the memory part of the owned-only invariant with the generalised view relation:

* `reuse_inplace0`: the first `reuse_inplace` for the token kept in the counted heap with no
  fields (the new fields fit in its memory);
* `reuse_view`: the view after the same writes (the header `headerWord t n` instead of the
  counted one), with `CountViewD` against the memory after the writes, unchanged outside the
  token;
* `reuse_step`: **the update in place**: the counted heap with the new object, its value related
  on the new view, and `ExtendsV R T M` of the new view from the start view `M` (the references
  `T` of the callers and of the other variables).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **Reuse in place of a token kept with no fields**: as `reuse_inplace`, the new fields fitting
    in the memory of the token. -/
theorem reuse_inplace0 {U G : List CEnt} {m m' : MemoryState} {T : List Nat} {g : CEnt}
    {ys : List Nat} (h : CHeap U m G (ys ++ T)) (hgU : g ∈ U) (htok : Token m g)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) (hT0 : T.count g.a = 0) (hws : ∀ e ∈ G, g.a ∉ e.ws)
    (hys : g.a ∉ ys) (hlt : g.a + 8 + 8 * ys.length < 2 ^ 64) (hlen : ys.length < 256)
    (hsz : 8 + 8 * ys.length ≤ g.s) (hst : ReuseStores m m' g ys) :
    CHeap (reuseU U g ys) m' ({ g with ws := ys } :: G) (g.a :: T) := by
  have h8 := h.udisj.size g hgU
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
      exact ⟨htok.even, htok.ne0, hlt, hlen, hsz,
        ⟨o, by rw [hst.same.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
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

theorem reuseU_map_a (U : List CEnt) (g : CEnt) (ys : List Nat) :
    (reuseU U g ys).map CEnt.a = U.map CEnt.a := by
  simp only [reuseU, List.map_map]
  apply List.map_congr_left
  intro e _; simp only [Function.comp]; split <;> rfl

/-! ## The view after the writes -/

/-- **The view after a reuse in place**: the writes of the header and of the fields into the
    live counted object `g`, done on the view with the persistent header `headerWord t n`, give a
    view of the memory after the counted writes; the view is unchanged outside `g`, holds the
    header and the field words. -/
theorem reuse_view {U : List CEnt} {D : List Nat} {m m₁ m₂ m₀ : MemoryState} {g : CEnt} {t sz : Nat}
    {ys : List Pointer} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hgU : g ∈ U)
    (hobj : ObjAt m g.i g.a g.s) (heven : g.a % 2 = 0) (hne0 : g.a ≠ 0)
    (hsz : 8 + 8 * ys.length ≤ g.s) (ht : t < 245) (hn : ys.length < 256)
    (h1 : m.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t ys.length sz)))) = .ok m₁)
    (h2 : storeWords m₁ (g.a + 8) ys = .ok m₂) :
    ∃ m₀', CountViewD (U.map CEnt.a) D m₀' m₂ ∧ m₀'.objects = m₀.objects ∧
      m₀'.globals = m₀.globals ∧
      (∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
        m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b)) ∧
      HeaderAt m₀' g.a t ys.length ∧
      (∀ k (hk : k < ys.length), PtrAt m₀' (g.a + 8 + 8 * k) ys[k].address.toNat) := by
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hobj
  have hgi : g.i < m₀.objects.size := by
    have := hv.size; have := (Array.getElem?_eq_some_iff.mp hoi).1; omega
  have hvo := hv.objects g.i hgi
  rw [hoi] at hvo
  -- the view's object of `g` is the memory's (live)
  have hko : m₀.objects[g.i] = o := by
    have h' := Option.some.inj hvo
    unfold killIf at h'
    split at h'
    · rw [h'] at hl; simp at hl
    · exact h'.symm
  have hlive0 : ∀ b k, g.a ≤ b → b + k ≤ g.a + g.s → LiveHolds m₀ b k := fun b k h1' h2' =>
    ⟨o, by rw [← hko]; exact Array.getElem_mem hgi, hl, by omega, by omega, by omega⟩
  obtain ⟨m₀₁, hs1⟩ := llvmStore_int_ok (w := 64) (.inr (.inr (.inr rfl)))
    (hlive0 g.a 8 (Nat.le_refl _) (by omega)) hne0
    (BitVec.ofNat 64 (headerWord t ys.length))
  obtain ⟨ho1', hg1', -, -⟩ := MemoryState.llvmStore_objects hs1
  have hlv1 : LiveHolds m₀₁ (g.a + 8) (8 * ys.length) := by
    obtain ⟨o', ho', hl', hb1, hb2, hb3⟩ := hlive0 (g.a + 8) (8 * ys.length) (by omega) (by omega)
    exact ⟨o', by rw [ho1']; exact ho', hl', hb1, hb2, hb3⟩
  obtain ⟨m₀', hs2⟩ := storeWords_ok ys m₀₁ (g.a + 8) hlv1 (by omega)
  obtain ⟨ho2', hg2', hout2', hfld'⟩ := storeWords_spec ys hs2 (by omega)
  obtain ⟨ho1, hg1, -, -⟩ := MemoryState.llvmStore_objects h1
  obtain ⟨ho2, hg2, hout2, hfld⟩ := storeWords_spec ys h2 (by omega)
  have hW : headerWord t ys.length < 2 ^ 64 := by unfold headerWord; omega
  have hWi := initWord_lt (s := sz) (by omega : t < 256) (by omega : ys.length < 256)
  have hpa : (ptrAt g.a).address.toNat = g.a := ptrAt_address (by omega)
  -- the bytes of the view after its writes
  have hv0 : ∀ b, b < 2 ^ 64 → (b < g.a ∨ g.a + g.s ≤ b) →
      m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b) := fun b hb hd => by
    rw [hout2' b hb (by omega), llvmStore_byte_other hs1 hb (by rw [hpa]; simp [storeBytes]; omega)
      (by rw [hpa]; simp [storeBytes]; omega)]
  have hhd : ∀ j, j < 8 → m₀'.byte (UInt64.ofNat (g.a + j)) =
      ⟨UInt8.ofNat (headerWord t ys.length / 2 ^ (8 * j)), 0⟩ := fun j hj => by
    rw [hout2' (g.a + j) (by omega) (by omega)]
    exact llvmStore_int_bytes' (w := 64) (by simp) hW (by omega) hs1 (by omega)
  refine ⟨m₀', ⟨by rw [ho2, ho1, ho2', ho1', hv.size], fun i hi => ?_, ?_, fun b hb hC => ?_⟩,
    by rw [ho2', ho1'], by rw [hg2', hg1'], hv0, ?_, fun k hk => ?_⟩
  · have e₀ : m₀'.objects = m₀.objects := by rw [ho2', ho1']
    have key : ∀ (A : Array MemoryObject) (hA : A = m₀.objects) (hi : i < A.size),
        m.objects[i]? = some (killIf D i A[i]) := by
      intro A hA hi; subst hA; exact hv.objects i hi
    rw [ho2, ho1]
    exact key _ e₀ hi
  · rw [hg2', hg1', hg2, hg1, hv.globals]
  · -- the bytes: the header bytes outside the six RC bytes, the fields, the rest
    have hgC := hC g.a (List.mem_map.mpr ⟨g, hgU, rfl⟩)
    by_cases hr1 : g.a ≤ b ∧ b < g.a + 8
    · have hj6 : 6 ≤ b - g.a := by omega
      have e1 := hhd (b - g.a) (by omega)
      have e2 := llvmStore_int_bytes' (j := b - g.a) (w := 64) (by simp) hWi (by omega) h1 (by omega)
      rw [show g.a + (b - g.a) = b by omega] at e1 e2
      rw [e1, hout2 b hb (by omega), e2,
        (initWord_byte (s := sz) (by omega : t < 256) (by omega : ys.length < 256)
          (by omega : b - g.a < 8)).2.1 hj6]
    · by_cases hr2 : g.a + 8 ≤ b ∧ b < g.a + 8 + 8 * ys.length
      · obtain ⟨k, j, hk, hj, rfl⟩ : ∃ k j, k < ys.length ∧ j < 8 ∧ b = g.a + 8 + 8 * k + j :=
          ⟨(b - (g.a + 8)) / 8, (b - (g.a + 8)) % 8, by omega, by omega, by omega⟩
        rw [hfld k hk j hj, hfld' k hk j hj]
      · rw [hout2' b hb (by omega), hout2 b hb (by omega),
          llvmStore_byte_other hs1 hb (by rw [hpa]; simp [storeBytes]; omega)
            (by rw [hpa]; simp [storeBytes]; omega),
          llvmStore_byte_other h1 hb (by rw [hpa]; simp [storeBytes]; omega)
            (by rw [hpa]; simp [storeBytes]; omega), hv.bytes b hb hC]
  · refine ⟨by omega, by omega, ⟨hW, ⟨o, by rw [ho2', ho1', ← hko]; exact Array.getElem_mem hgi, hl, hf,
      by omega, by simp; omega, by omega⟩, fun i hi => ?_⟩, heven⟩
    simp only [leBytes_length] at hi
    rw [hhd i hi, leBytes_getElem]
  · refine ⟨by have := ys[k].address.toNat_lt; simpa using this,
      ⟨o, by rw [ho2', ho1', ← hko]; exact Array.getElem_mem hgi, hl, hf, by omega, by simp; omega,
        by omega⟩, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    rw [leBytes_getElem, show g.a + 8 + 8 * k + j = g.a + 8 + 8 * k + j from rfl, hfld' k hk j hj]

/-! ## The update in place in the invariant -/

/-- **The reuse in place as a step of the owned-only invariant with the generalised view relation.**
    On the counted heap `G` with the references `g.a :: Lf ++ L ++ T` (`g.a`: the token, a
    counted constructor object with no fields and one reference; `Lf`: the references of the new
    fields, to values `vs` related on the view `m₀`; `L`: the other references of the running
    code; `T`: the callers'), with the view extending the start view `M`, the writes of the
    emitted reuse in place (`reuseLit_inplace`: the counted header, then the fields) give: a view
    `m₀'` of the memory after the writes, on which the new constructor value is related at `g.a`;
    the counted heap with the object `{g with ws := Lf}` holding the field references, closed;
    and `ExtendsV R (L ++ T) M m₀'`: every value at a remaining reference of the running code or
    of the callers stays related. -/
theorem reuse_step {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₁ m₂ M m₀ : MemoryState} {D : List Nat}
    {L T : List Nat} {g : CEnt} {ci : CtorInfo} {vs : List IVal} {ys : List Pointer} {tg : Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))))
    (hcl : CClosed G (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))))
    (hgG : g ∈ G) (hgw : g.ws = [])
    (h1 : refs G (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))) g.a = 1)
    (htg : BytesVal m (g.a + 7) 1 tg) (h245 : tg ≠ 245)
    (hsz : 8 + 8 * ys.length ≤ g.s) (hci : ci.cidx < 245) (hn : ys.length = ci.size)
    (hn256 : ci.size < 256) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hs1 : m.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) =
        .ok m₁)
    (hs2 : storeWords m₁ (g.a + 8) ys = .ok m₂) (hpos : 0 < ci.size) :
    ∃ (m₀' : MemoryState) (s t : List CEnt), G = s ++ g :: t ∧
      CountViewD ((reuseU U g (ys.map (·.address.toNat))).map CEnt.a) D m₀' m₂ ∧ HeapInv m₀' ∧
      CHeap (reuseU U g (ys.map (·.address.toNat))) m₂
        ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)) (g.a :: (L ++ T)) ∧
      CClosed ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)) (g.a :: (L ++ T)) ∧
      RObj R m₀' (.ctor ci vs []) g.a ∧ ExtendsV R (L ++ T) M m₀' := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hgU := hh.sub g hgG
  have hc := hh.obj g hgG
  have hobj := hc.obj
  have heven := hc.even
  have hne0 := hc.ne0
  -- the token leaves the heap (no write) and is written in place
  obtain ⟨hh', htok, hT0, -, hws, hne⟩ := reset_unique hh h1 htg h245 ⟨rfl, rfl, fun _ _ _ => rfl⟩
  rw [hgw, List.nil_append] at hh'
  have hlt : g.a + 8 + 8 * ys.length < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hobj; omega
  have hst := reuseStores_gen ys hci (by omega) hlt hs1 hs2
  have hys : g.a ∉ ys.map (·.address.toNat) := fun hm =>
    by rw [List.count_append] at hT0; have := List.count_pos_iff.mpr hm; omega
  have hT0' : (L ++ T).count g.a = 0 := by simp only [List.count_append] at hT0 ⊢; omega
  have hch := reuse_inplace0 hh' hgU htok hne hT0' hws hys (by rw [List.length_map]; exact hlt)
    (by rw [List.length_map]; omega) (by rw [List.length_map]; exact hsz) hst
  -- the view after the same writes
  obtain ⟨m₀', hv', ho', hg', hout', hhd, hfl⟩ :=
    reuse_view hv hgU hobj heven hne0 hsz hci (by omega) hs1 hs2
  have hcr : CClosed (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))) := hcl
  refine ⟨m₀', s, t, rfl, by rw [reuseU_map_a]; exact hv', ?_, hch, ?_, ?_, ?_⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hg']; exact hinv
  · -- closedness: the same references, the token's address kept
    intro p hp
    have hmapa : ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)).map CEnt.a =
        g.a :: (s ++ t).map CEnt.a := by simp
    rw [hmapa]
    have hold : p ∈ (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))) ++ (s ++ g :: t).flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact List.mem_append_left _ List.mem_cons_self
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_right _ hp))
      · rw [List.flatMap_cons] at hp
        rcases List.mem_append.mp hp with hp | hp
        · exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
        · apply List.mem_append_right
          rw [List.flatMap_append] at hp ⊢
          rw [List.flatMap_cons]
          rcases List.mem_append.mp hp with hp | hp
          · exact List.mem_append_left _ hp
          · exact List.mem_append_right _ (List.mem_append_right _ hp)
    rcases hcl p hold with h | h
    · exact .inl h
    · right
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at h ⊢
      rcases h with h | h | h
      · exact .inr (.inl h)
      · exact .inl h
      · exact .inr (.inr h)
  · -- the new value on the new view
    rw [RObj_ctorN]
    refine .inr ⟨by rw [← hn]; exact hhd, ?_, by rw [hvl, hn], ?_, fun key v hk => by simp at hk,
      ctorHasFields_of_pos hpos⟩
    · obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hobj
      have hgi : g.i < m₀.objects.size := by
        have := hv.size; have := (Array.getElem?_eq_some_iff.mp hoi).1; omega
      have hvo := hv.objects g.i hgi
      rw [hoi] at hvo
      have hko : m₀.objects[g.i] = o := by
        have h' := Option.some.inj hvo
        unfold killIf at h'
        split at h'
        · rw [h'] at hl; simp at hl
        · exact h'.symm
      have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ys.length := by
        simp only [ctorBytes, hus, hss, hn]; omega
      refine ⟨o, ?_, hl, hf, by omega, ?_, by omega⟩
      · rw [ho', ← hko]; exact Array.getElem_mem hgi
      · rw [hcb]; omega
    · rw [RFields_iff]
      intro k hk
      have hk' : k < ys.length := by omega
      have hpk : PtrAt m₀' (g.a + ctorObjOff 0 + 8 * k) ys[k].address.toNat := by
        unfold ctorObjOff
        rw [show g.a + (8 + 8 * 0) + 8 * k = g.a + 8 + 8 * k by omega]
        exact hfl k hk'
      refine ⟨ys[k].address.toNat, hpk, ?_⟩
      -- the field's value: on a view that changed only inside the token
      have hcl' : CClosed (s ++ g :: t) (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))) := hcl
      refine RObj_frameP (P := CReach (s ++ g :: t) (ys.map (·.address.toNat) ++ (L ++ T)))
        ⟨hv, hh, fun a ha => CReach.valid hcl' (fun a ha => List.mem_cons_of_mem _ ha) ha,
          fun e he hP q hq => .field he hP hq, ho', hg', fun e he hP b hb1 hb2 => hout' b ?_ ?_⟩
        vs[k] _ ((RCVals_iff vs).mp hrc _ (List.getElem_mem hk))
        (.root (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.getElem_mem hk', rfl⟩)))
        (hrel k hk hk')
      · obtain ⟨o, -, -, -, -, -, hlt'⟩ := (hh.obj e he).obj
        omega
      · have hne' : e.a ≠ g.a := CReach.ne_unique (L := [g.a]) h1 (List.mem_singleton_self _) hP
        have := (hh.udisj.disj e (hh.sub e he) g hgU hne').2
        omega
  · -- the remaining references: `extendsV_update` with the token's reference and the fields
    have hh2 : CHeap U m (s ++ g :: t) ((g.a :: ys.map (·.address.toNat)) ++ (L ++ T)) := hh
    have hcl2 : CClosed (s ++ g :: t) ((g.a :: ys.map (·.address.toNat)) ++ (L ++ T)) := hcl
    exact extendsV_update hv hh2 hcl2 hext hgU h1 List.mem_cons_self ho' hg' hout'

end PureVeir.Proof
