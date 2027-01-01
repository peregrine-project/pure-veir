module

public import PureVeir.Proof.RcFrontR.TokOps
public import PureVeir.Proof.ReuseInv.ReuseD
public import PureVeir.Proof.ReuseInv.Tokens
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The two writes with number objects: the end of a reset, and a reuse

`reset_mark`, `fill_step`, `fresh_step` and `NewRes` of `RcReuse/Fill.lean` over the heap of
`RcFrontR/Heap.lean`, and the passage to the memory of a world (`newResPad`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Arena (W padMem padO padMem_get_of extendsPad)

attribute [local instance] rankAny

/-- The lemmas about `Held` carry an argument that they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable [NumM] [LiveB] {K : List CEnt} {X : List Nat} {U G G' : List CEnt} {m m' m₀ : MemoryState}
  {T Tk D : List Nat} {g : CEnt}

/-- Such a cell is not held, whatever live objects one starts from. -/
theorem CHeapX.out_held (h : CHeapX K X U m G T) (hgU : g ∈ U) (hev : g.a % 2 = 0)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) : ¬ Held G (T ++ G.map CEnt.a) g.a := by
  intro hh
  rcases hh.ref with h1 | h1
  · omega
  · rcases List.mem_append.mp h1 with h1 | h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact h.out_ref hgU hev hgG (List.mem_append_left _ h1)
      · obtain ⟨e, he, hea⟩ := List.mem_map.mp h1
        exact hgG e he hea
    · exact h.out_ref hgU hev hgG (List.mem_append_right _ h1)

/-- **The end of a reset**: `m_other := 0` in a cell with one reference that left the heap. -/
theorem reset_mark {m₁ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (h : CHeapX K [g.i] U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hgK : ∀ k ∈ K, k.a ≠ g.a)
    (hc : CObj m g 1) (hs : m.llvmStore (ptrAt (g.a + 6)) (.int 8 (.val 0#8)) = .ok m₁) :
    ∃ m₀', CountViewD ((reuseU U g []).map CEnt.a) D m₀' m₁ ∧ HeapInv m₀' ∧
      CHeap ({ g with ws := [] } :: K) (reuseU U g []) m₁ G T ∧
      Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := hc.lt
  have hsz := hc.size
  have hso := sameOutside_llvmStore hs (by omega) (by omega)
  have hg' : ({ g with ws := [] } : CEnt) ∈ reuseU U g [] := by
    have := mem_reuseU [] hgU (g := g); simpa using this
  obtain ⟨m₀', hv', ho', hgl', hout⟩ := view_store8 hv hc.obj (by omega) (by omega) (by omega) hs
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hz : BytesVal m₁ (g.a + 6) 1 0 := by
    refine ⟨by omega, fun j hj => ?_⟩
    simp only [leBytes_length] at hj
    have := llvmStore_int_bytes' (j := j) (n := 0) (w := 8) (by simp) (by decide) (by omega) hs (by omega)
    rw [this, leBytes_getElem]
  obtain ⟨t, ht, htv⟩ := hc.tag
  have hct : BytesVal m₁ g.a 4 1 := hc.count.of_sameOutside hso (by omega) (by omega)
  have htg : BytesVal m₁ (g.a + 7) 1 t := htv.of_sameOutside hso (by omega) (by omega)
  have hc' : CObj m₁ { g with ws := [] } 1 :=
    ⟨hc.even, hc.ne0, by simp only [List.length_nil]; omega, by simp, by simp only [List.length_nil]; omega,
      ⟨o, by rw [hso.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
      fun j o' hj => hc.uniq j o' (by rw [← hso.objects]; exact hj),
      hct, ⟨t, ht, htg⟩, hz, fun k hk => absurd hk (by simp),
      fun j o' hj => hc.excl j o' (by rw [← hso.objects]; exact hj)⟩
  have h1 := (h.reU (ys := []) hgU (cObj_arrI hc) hgG hgK (by simp)).frameIn (g := { g with ws := [] }) hg' hgG hgK
    hso (show g.a ≤ _ by omega) (show _ ≤ g.a + g.s by omega)
  refine ⟨m₀', by rw [reuseU_map_a]; exact hv', ?_,
    CHeapX.toTok (X := []) h1 hg' hgG hgK (by simp) rfl hc', ?_⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hgl']; exact hinv
  · exact (Keep.refl G _ m₀).write hv h.toCHeapX hgU (h.out_held hgU hc.even hgG) (fun e he _ => he) ho' hgl' hout

/-- **The result of a reuse** with the new value `w` at `p`: the fields `Lf` are consumed; every live object
    of `G` is kept. -/
def NewRes (R : RtCtx) (K G : List CEnt) (Lf Tk : List Nat) (m₀ : MemoryState) (w : IVal) (p : Nat)
    (m' : MemoryState) : Prop :=
  p < 2 ^ 64 ∧ ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (e : CEnt),
    CountViewD (U'.map CEnt.a) D' m₀' m' ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧ CHeap K U' m' (e :: G) (p :: Tk) ∧
    CClosed (e :: G) (p :: Tk) ∧ total (e :: G) (p :: Tk) = total G (Lf ++ Tk) + 1 ∧
    Keep G (Lf ++ Tk ++ G.map CEnt.a) m₀ (e :: G) m₀' ∧ ∀ b ∈ Lf, b ∈ e.ws

theorem NewRes.popFrame {R : RtCtx} {Lf : List Nat} {w : IVal} {p : Nat}
    (h : NewRes R K G Lf Tk m₀ w p m') (d : Nat) : NewRes R K G Lf Tk m₀ w p (m'.popFrame d) := by
  obtain ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hp, U', m₀'.popFrame d, D', e, h1.popFrame d, heapInv_popFrame h2 _,
    RObj_mono_ext (extends_popFrame _ _) _ _ h3, h4.frame (DFrame.popFrame [] _ _) (by simp) (by simp), h5, h6,
    h7.ext h1 (fun e he => ⟨_, h4.obj e he⟩) (extends_popFrame _ _), h8⟩

variable {R : RtCtx} [KindsK R] [CntR R] {ci : CtorInfo} {vs : List IVal} {ys : List Pointer}
  {m₁ m₂ : MemoryState}

/-- **The stores of a reuse in place.** -/
theorem fill_step (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (h : CHeapX K [g.i] U m G (ys.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk))
    (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hgK : ∀ k ∈ K, k.a ≠ g.a) (hc : CObj m g 1)
    (hsz : 8 + 8 * ys.length ≤ g.s) (hci : ci.cidx < 245) (hn : ys.length = ci.size)
    (hn256 : ci.size < 256) (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hvl : vs.length = ys.length) (hrc : SVals vs)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (hs1 : m.llvmStore (ptrAt g.a)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) = .ok m₁)
    (hs2 : storeWords m₁ (g.a + 8) ys = .ok m₂) (hpos : 0 < ci.size)
    (hpl : CtorPlain R ci := by exact NoKinds.plain _) :
    NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) g.a m₂ := by
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hlt : g.a + 8 + 8 * ys.length < 2 ^ 64 := by omega
  have hst := reuseStores_gen ys hci (by omega) hlt hs1 hs2
  have hyl : (ys.map (·.address.toNat)).length = ys.length := List.length_map _
  have hg' : ({ g with ws := ys.map (·.address.toNat) } : CEnt) ∈ reuseU U g (ys.map (·.address.toNat)) := by
    have := mem_reuseU (ys.map (·.address.toNat)) hgU (g := g); simpa using this
  have hc' : CObj m₂ { g with ws := ys.map (·.address.toNat) } 1 :=
    ⟨hc.even, hc.ne0, by simp only [hyl]; omega, by simp only [hyl]; omega, by simp only [hyl]; omega,
      ⟨o, by rw [hst.same.objects]; exact hoi, hl, hf, hob, hos, holt⟩,
      fun j o' hj => hc.uniq j o' (by rw [← hst.same.objects]; exact hj), hst.count, hst.tag,
      hst.other, fun k hk => hst.fields k hk,
      fun j o' hj => hc.excl j o' (by rw [← hst.same.objects]; exact hj)⟩
  have h1 := (h.reU (ys := ys.map (·.address.toNat)) hgU (cObj_arrI hc) hgG hgK (fun y hy => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy; exact p.address.toNat_lt)).frameIn
    (g := { g with ws := ys.map (·.address.toNat) }) hg' hgG hgK hst.same (Nat.le_refl _)
    (show g.a + (8 + 8 * (ys.map (·.address.toNat)).length) ≤ g.a + g.s by rw [hyl]; omega)
  obtain ⟨hch, hcl', htot⟩ := CHeapX.enter (X := []) (g := { g with ws := ys.map (·.address.toNat) })
    h1 hcl hg' hgG hgK hc'
  obtain ⟨m₀', hv', ho', hgl', hout', hhd, hfl⟩ :=
    reuse_view hv hgU hc.obj hc.even hc.ne0 hsz hci (by omega) hs1 hs2
  have hkeep : Keep G (ys.map (·.address.toNat) ++ Tk ++ G.map CEnt.a) m₀
      ({ g with ws := ys.map (·.address.toNat) } :: G) m₀' :=
    (Keep.refl G _ m₀).write hv h.toCHeapX hgU (h.out_held hgU hc.even hgG)
      (fun e he _ => List.mem_cons_of_mem _ he) ho' hgl' hout'
  refine ⟨by omega, _, m₀', D, _, by rw [reuseU_map_a]; exact hv', ?_, ?_, hch, hcl', htot, hkeep, fun _ h => h⟩
  · unfold HeapInv GlobalsInRange at hinv ⊢; rw [ho', hgl']; exact hinv
  · rw [RObj_ctor (hpl _ _)]
    refine .inr ⟨by rw [← hn]; exact hhd, ?_, by rw [hvl, hn], ?_, fun key v hk => by simp at hk,
      ctorHasFields_of_pos hpos⟩
    · obtain ⟨o', hoi', hl', hf', hob', hos', holt'⟩ := Live.Bor.objAt_view hv hc.obj
      have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ys.length := by
        simp only [ctorBytes, hus, hss, hn]; omega
      exact ⟨o', by rw [ho']; exact Array.mem_of_getElem? hoi', hl', hf', by omega, by rw [hcb]; omega,
        by omega⟩
    · rw [RFields_iff]
      intro k hk
      have hk' : k < ys.length := by omega
      have hpk : PtrAt m₀' (g.a + ctorObjOff 0 + 8 * k) ys[k].address.toNat := by
        unfold ctorObjOff
        rw [show g.a + (8 + 8 * 0) + 8 * k = g.a + 8 + 8 * k by omega]
        exact hfl k hk'
      refine ⟨ys[k].address.toNat, hpk, ?_⟩
      refine RObj_keepK hv h.toCHeapX hcl (fun a ha => ?_) hkeep vs[k] _
        ((SVals_iff vs).mp hrc _ (List.getElem_mem hk))
        (.root _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
          ⟨_, List.getElem_mem hk', rfl⟩)))) (hrel k hk hk')
      rcases List.mem_append.mp ha with ha | ha
      · exact hcl a (List.mem_append_left _ ha)
      · exact .inr ha

omit [KindsK R] [CntR R] in
/-- **A new object** with the fields `ys`. -/
theorem fresh_step {P : Pointer} {m₃ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hinv : HeapInv m₀) (h : CHeap K U m G (ys.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (ys.map (·.address.toNat) ++ Tk)) (hci : ci.cidx < 245) (hn : ys.length = ci.size)
    (hn256 : ci.size < 256) (hus : ci.usize = 0) (hss : ci.ssize = 0) (hvl : vs.length = ys.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < ys.length), RObj R m₀ vs[k] ys[k].address.toNat)
    (ha : m.alloc (UInt64.ofNat (ctorBytes ys.length 0 0)) none = .ok (m₁, P))
    (h1 : m₁.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ys.length (ctorBytes ys.length 0 0))))) = .ok m₂)
    (h2 : storeWords m₂ (P.address.toNat + 8) ys = .ok m₃) (hpos : 0 < ci.size)
    (hpl : CtorPlain R ci := by exact NoKinds.plain _) :
    NewRes R K G (ys.map (·.address.toNat)) Tk m₀ (.ctor ci vs []) P.address.toNat m₃ := by
  obtain ⟨hN, hc'⟩ := freshInit_facts ha hci (by omega) h1 h2
  obtain ⟨hch, hcl', htot⟩ := h.alloc hcl hN rfl hc' fun _ => (alloc_ok ha).2.2.2.1
  obtain ⟨m₀', hv', hext', hinv', hrv⟩ := fresh_view hv hinv hci (by omega) (by omega) hus hss
    (by omega) hrel ha h1 h2 hpos hpl
  exact ⟨P.address.toNat_lt, _, m₀', D.filter (· < m₀.objects.size), _, by simpa using hv', hinv', hrv, hch,
    hcl', htot, ((Keep.refl G _ m₀).ext hv (fun e he => ⟨_, h.obj e he⟩) hext').mono
      fun e he => List.mem_cons_of_mem _ he, fun _ h => h⟩

/-! ## The memory of a world -/

omit [NumM] [LiveB] in
theorem keepPad {w : W} {G : List CEnt} {T : List Nat} (h : HeapInv m₀) : Keep G T m₀ G (padO w m₀) := by
  cases w with
  | none => exact Keep.refl G T m₀
  | some c =>
    exact ⟨fun _ _ h1 _ => padMem_get_of h1, (extendsPad h).globalAt, rfl, fun _ h _ => h,
      fun _ _ _ _ _ _ _ _ _ _ _ => rfl⟩

omit [KindsK R] [CntR R] in
/-- The result of a reuse in the memory of a world is one for the memory before the gap. -/
theorem newResPad {w' : W} {Lf : List Nat} {w : IVal} {p : Nat}
    (hi : HeapInv m₀) (h : NewRes R K G Lf Tk (padO w' m₀) w p m') : NewRes R K G Lf Tk m₀ w p m' := by
  obtain ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, (keepPad hi).trans h7 (fun _ h => h), h8⟩

end PureVeir.Proof.RcMain.Free.Reu
