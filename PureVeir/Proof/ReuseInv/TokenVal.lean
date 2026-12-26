module

public import PureVeir.Proof.ReuseInv.ResetStep
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# A token that the owned-only invariant keeps

Between a reset and its reuse, the owned-only invariant (`CntPre`: the counted heap and the view hidden
behind existentials) forgets every fact about the token except what the variable relation
records. A token whose memory is related to a fixed λpure value keeps its shape through every
rule of the owned-only development, the borrowing development and the closure-counting development and through callees of the generalised specification
(`varState_keep`), since these keep the variable relation:

* `tokVal n`: the value `ctor ⟨0, n⟩ [◾, …, ◾]` (tag `0`, `n` erased fields), of the fragments
  (`RCVal_tokVal`);
* `token_shape`: **a counted reference related to `tokVal n` is a counted constructor object
  with tag `0` and `n` box fields, of at least `8 + 8 n` bytes**, whose count word is its number
  of references. A reuse in place of `n` fields needs nothing else but a count of `1`, which the
  count word shows at run time.

This is the shape of a reset that writes tag `0` and boxes into the fields (keeping `m_other = n`,
so that a `pg_dec` of the token frees it), and of a reuse that checks the count; it is not the
emitted code of `_rcb_resetm`/`_rcb_reuse`, which set `m_other := 0` and do not check the count.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The constructor of a token with `n` fields. -/
def tokCI (n : Nat) : CtorInfo := { name := `_rcb_token, cidx := 0, size := n, usize := 0, ssize := 0 }

/-- **The λpure value of a token**: tag `0`, `n` erased fields. -/
def tokVal (n : Nat) : IVal := .ctor (tokCI n) (List.replicate n .erased) []

theorem RCVals_replicate_erased : ∀ n, RCVals (List.replicate n IVal.erased)
  | 0 => trivial
  | n + 1 => ⟨trivial, RCVals_replicate_erased n⟩

theorem RCVal_tokVal (n : Nat) : RCVal (tokVal n) :=
  ⟨by simp [tokCI], rfl, rfl, rfl, RCVals_replicate_erased n⟩

/-- **The shape of a token from the variable relation.** On a view of the counted heap, a
    reference held outside the heap and related to `tokVal n` (`n > 0`) is a live counted
    constructor object with tag `0` and `n` box fields, of at least `8 + 8 n` bytes; its count
    word holds its number of references (`CObj`). -/
theorem token_shape {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₀ : MemoryState} {D Tk : List Nat}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hh : CHeap U m G Tk) (hcl : CClosed G Tk)
    {a n : Nat} (hn : 0 < n) (ha : a ∈ Tk) (hr : RObj R m₀ (tokVal n) a) :
    ∃ e ∈ G, e.a = a ∧ CObj m e (refs G Tk a) ∧ e.ws = List.replicate n (boxWord 0) ∧
      8 + 8 * n ≤ e.s ∧ BytesVal m (a + 7) 1 0 := by
  unfold tokVal at hr
  rw [RObj_ctorN] at hr
  rcases hr with ⟨h0, -⟩ | ⟨hhd, -, hlen, hrf, -⟩
  · simp [tokCI] at h0; omega
  have heven := hhd.2.2.2
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp ((hcl _ (List.mem_append_left _ ha)).resolve_left (by omega))
  have heU := hh.sub e he
  have hc : CObj m e (refs G Tk e.a) :=
    (hh.obj e he).cObj_of_header hv hh.udisj heU hhd (by simp [tokCI])
  have hwl : e.ws.length = n := by
    have := hc.len_eq hv hh.udisj heU hhd; simpa [tokCI] using this
  have hws : e.ws = List.replicate n (boxWord 0) := by
    apply List.ext_getElem (by simp [hwl])
    intro k hk1 hk2
    rw [RFields_iff] at hrf
    obtain ⟨q, hq, hrq⟩ := hrf k (by simp; omega)
    unfold ctorObjOff at hq
    rw [show e.a + (8 + 8 * 0) + 8 * k = e.a + 8 + 8 * k by omega] at hq
    have hqe := hc.field_view hv hh.udisj heU hk1 hq
    simp only [List.getElem_replicate] at hrq ⊢
    rw [RObj] at hrq
    rw [← hqe, hrq]
  refine ⟨e, he, rfl, hc, hws, ?_, ?_⟩
  · have := hc.size; rw [hwl] at this; exact this
  · have := (hh.obj e he).tag_of_header hv hh.udisj heU hhd
    simpa [tokCI] using this

/-- References to boxes held outside the heap can be dropped. -/
theorem CHeap.drop_odd {U G : List CEnt} {m : MemoryState} {T : List Nat} :
    ∀ (L : List Nat), (∀ p ∈ L, p % 2 = 1) → CHeap U m G (L ++ T) → CHeap U m G T
  | [], _, h => h
  | p :: L, hL, h => by
    have hp := hL p List.mem_cons_self
    refine CHeap.drop_odd L (fun q hq => hL q (List.mem_cons_of_mem _ hq)) ?_
    refine ⟨h.udisj, h.sub, h.nodup, fun e he => ?_, fun q hq => ?_, h.uobj⟩
    · have := h.obj e he
      have hne : e.a ≠ p := fun h' => by have := (h.obj e he).even; omega
      rwa [List.cons_append, refs_cons_ne hne] at this
    · rcases List.mem_append.mp hq with hq | hq
      · exact h.valid q (List.mem_append_left _ (List.mem_cons_of_mem _ hq))
      · exact h.valid q (List.mem_append_right _ hq)

theorem CClosed.drop {G : List CEnt} {L T : List Nat} (h : CClosed G (L ++ T)) : CClosed G T :=
  fun q hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact h q (List.mem_append_left _ (List.mem_append_right _ hq))
    · exact h q (List.mem_append_right _ hq)

/-- **The reuse in place of a token, from the owned-only invariant and a count of `1`.** On the counted
    heap with the references `a :: Lf ++ L ++ T` (`a`: the token, held by the running code;
    `Lf`: the new fields'), with the view extending the start view `M`, let `a` be related on
    the view to `tokVal n` (as the variable relation keeps it) and its count be `1` (the check
    of the reuse at run time). The writes of the emitted reuse in place (`reuseLit_inplace`) give
    a view of the memory after them on which the new constructor value is related at `a`, the
    counted heap with the new object, and `ExtendsV R (L ++ T) M` of the new view. -/
theorem reuse_token_step {R : RtCtx} [NoKinds R] {U G : List CEnt} {m m₁ m₂ M m₀ : MemoryState}
    {D : List Nat} {L T : List Nat} {a n : Nat} {ci : CtorInfo} {vs : List IVal}
    {ys : List Pointer}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hext : Extends M m₀)
    (hh : CHeap U m G (a :: (ys.map (·.address.toNat) ++ (L ++ T))))
    (hcl : CClosed G (a :: (ys.map (·.address.toNat) ++ (L ++ T))))
    (hn : 0 < n) (htok : RObj R m₀ (tokVal n) a)
    (h1 : refs G (a :: (ys.map (·.address.toNat) ++ (L ++ T))) a = 1)
    (hci : ci.cidx < 245) (hyn : ys.length = n) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hvl : vs.length = ys.length) (hrc : RCVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hs1 : m.llvmStore (ptrAt a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) =
        .ok m₁)
    (hs2 : storeWords m₁ (a + 8) ys = .ok m₂) :
    ∃ (m₀' : MemoryState) (U' G' : List CEnt),
      CountViewD (U'.map CEnt.a) D m₀' m₂ ∧ HeapInv m₀' ∧ CHeap U' m₂ G' (a :: (L ++ T)) ∧
      CClosed G' (a :: (L ++ T)) ∧ RObj R m₀' (.ctor ci vs []) a ∧ ExtendsV R (L ++ T) M m₀' ∧
      total G' (a :: (L ++ T)) ≤ total G (a :: (ys.map (·.address.toNat) ++ (L ++ T))) := by
  obtain ⟨g, hgG, rfl, hc, hws, hsz, htg⟩ :=
    token_shape hv hh hcl hn List.mem_cons_self htok
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hgG
  have hgU := hh.sub g hgG
  have hobj := hc.obj
  have heven := hc.even
  have hne0 := hc.ne0
  have hboxes : ∀ p ∈ g.ws, p % 2 = 1 := by
    intro p hp; rw [hws] at hp; obtain ⟨-, rfl⟩ := List.mem_replicate.mp hp; rfl
  -- the token leaves the heap (no write); its box fields are held outside
  obtain ⟨hh', htok', hT0, hgws, hwsG, hne⟩ :=
    reset_unique hh h1 htg (by decide) ⟨rfl, rfl, fun _ _ _ => rfl⟩
  have hlt : g.a + 8 + 8 * ys.length < 2 ^ 64 := by
    obtain ⟨o, -, -, -, hb, hs', hlt'⟩ := hobj; omega
  have hl256 : n < 256 := by have := hc.len; rw [hws, List.length_replicate] at this; exact this
  have hst := reuseStores_gen ys hci (by omega) hlt hs1 hs2
  have hT0' : (g.ws ++ (L ++ T)).count g.a = 0 := by
    simp only [List.count_append] at hT0 ⊢
    rw [List.count_eq_zero.mpr hgws]; omega
  have hys : g.a ∉ ys.map (·.address.toNat) := fun hm => by
    simp only [List.count_append] at hT0; have := List.count_pos_iff.mpr hm; omega
  have hperm : (g.ws ++ (ys.map (·.address.toNat) ++ (L ++ T))).Perm
      (ys.map (·.address.toNat) ++ (g.ws ++ (L ++ T))) := by
    have := (List.perm_append_comm (l₁ := g.ws) (l₂ := ys.map (·.address.toNat))).append_right
      (L ++ T)
    simpa only [List.append_assoc] using this
  have hch := reuse_inplace (hh'.perm hperm) hgU htok' hne hT0' hwsG hys
    (by rw [List.length_map, hws, List.length_replicate]; omega) hst
  have hch' : CHeap (reuseU U g (ys.map (·.address.toNat))) m₂
      ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)) (g.a :: (L ++ T)) := by
    have h2 : CHeap (reuseU U g (ys.map (·.address.toNat))) m₂
        ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)) (g.ws ++ (g.a :: (L ++ T))) :=
      hch.perm List.perm_middle.symm
    exact CHeap.drop_odd g.ws hboxes h2
  -- the view after the same writes
  obtain ⟨m₀', hv', ho', hg', hout', hhd, hfl⟩ :=
    reuse_view hv hgU hobj heven hne0 (by omega) hci (by omega) hs1 hs2
  refine ⟨m₀', reuseU U g (ys.map (·.address.toNat)),
    { g with ws := ys.map (·.address.toNat) } :: (s ++ t), by rw [reuseU_map_a]; exact hv', ?_, hch',
    ?_, ?_, ?_, ?_⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hg']; exact hinv
  · -- closedness
    intro p hp
    have hmapa : ({ g with ws := ys.map (·.address.toNat) } :: (s ++ t)).map CEnt.a =
        g.a :: (s ++ t).map CEnt.a := by simp
    rw [hmapa]
    have hold : p ∈ (g.a :: (ys.map (·.address.toNat) ++ (L ++ T))) ++
        (s ++ g :: t).flatMap CEnt.ws := by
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
    refine .inr ⟨by rw [hyn, ← hcn] at hhd; exact hhd, ?_, by rw [hvl, hyn, hcn], ?_,
      fun key v hk => by simp at hk, ctorHasFields_of_pos (by omega)⟩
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
        simp only [ctorBytes, hus, hss, hcn, hyn]; omega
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
  · have hh2 : CHeap U m (s ++ g :: t) ((g.a :: ys.map (·.address.toNat)) ++ (L ++ T)) := hh
    have hcl2 : CClosed (s ++ g :: t) ((g.a :: ys.map (·.address.toNat)) ++ (L ++ T)) := hcl
    exact extendsV_update hv hh2 hcl2 hext hgU h1 List.mem_cons_self ho' hg' hout'
  · -- the references: the `n` fields of the token are replaced by the `n` new fields
    simp only [total, List.length_cons, List.length_append, List.length_map, List.map_cons,
      List.map_append, List.sum_cons, List.sum_append, hws, List.length_replicate, hyn]
    omega

end PureVeir.Proof
