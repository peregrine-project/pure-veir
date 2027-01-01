module

public import PureVeir.Proof.RcFront.Pad
public import PureVeir.Proof.RcReuse.Keep
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The counted heap with number objects and tokens

`CHeapX K X U m G T` is the heap of `RcFree/Heap.lean` with

* any rank in place of the order by age (`rankAny`), which a reuse in place keeps;
* the **tokens** `K` of `RcReuse/Heap.lean`: the cells between a reset and its reuse. A token is live, counted
  once, has no fields and is no number object. Its index is an exception of the heap below.

So each lemma is the one of `RcFree/Heap.lean` for the exceptions `X ++ K.map CEnt.i`, with the clause for the
tokens added; `decCall_spec` and `incCall_spec` need no new proof about the code.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Bor (cHeapPadF)
open PureVeir.Proof.Arena (W padMem padO objAtPad objUniqPad exclPad)

/-- The heap with any rank. -/
@[reducible] def rankAny : RankM := ⟨True⟩

attribute [local instance] rankAny

variable [NumM]

/-- The clause for one token `g`. -/
structure TokOK (X : List Nat) (U G : List CEnt) (m : MemoryState) (g : CEnt) : Prop where
  mem : g ∈ U
  ws : g.ws = []
  notG : ∀ e ∈ G, e.a ≠ g.a
  notX : g.i ∉ X
  obj : CObj m g 1

variable [LiveB]

/-- **The counted heap with number objects, with the tokens `K`**, without leaks but for the heap objects `X`. -/
structure CHeapX (K : List CEnt) (X : List Nat) (U : List CEnt) (m : MemoryState) (G : List CEnt)
    (T : List Nat) : Prop extends Free.CHeapX (X ++ K.map CEnt.i) U m G T where
  toks : ∀ g ∈ K, TokOK X U G m g
  tnd : (K.map CEnt.a).Nodup

abbrev CHeap (K : List CEnt) (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop :=
  CHeapX K [] U m G T

theorem cHeap_init (m : MemoryState) (hb : NumM.tidy → m.objects.size ≤ LiveB.b) : CHeap [] [] m [] [] :=
  ⟨Free.cHeap_init m hb, (fun _ h => nomatch h), by simp⟩

variable {K : List CEnt} {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {T Tk : List Nat}

/-- Without tokens it is the heap below. -/
theorem CHeapX.noTok (h : CHeapX [] X U m G T) : Free.CHeapX X U m G T := by
  have := h.toCHeapX
  rwa [List.map_nil, List.append_nil] at this

/-- Nothing refers to an entry of the universe that is not counted. -/
theorem CHeapX.out_ref {g : CEnt} (h : CHeapX K X U m G T) (hgU : g ∈ U) (hev : g.a % 2 = 0)
    (hgG : ∀ e ∈ G, e.a ≠ g.a) : g.a ∉ T ++ G.flatMap CEnt.ws := by
  intro hm
  have h8 := h.udisj.size g hgU
  rcases h.valid _ hm with h1 | h1 | ⟨-, -, -, j, b, s, -, -, -, hU⟩
  · omega
  · obtain ⟨e, he, hea⟩ := List.mem_map.mp h1
    exact hgG e he hea
  · have := (hU g hgU).2; omega

/-- **Nothing refers to a token.** -/
theorem CHeapX.tok_ref (h : CHeapX K X U m G T) {g : CEnt} (hg : g ∈ K) :
    g.a ∉ T ++ G.flatMap CEnt.ws :=
  h.out_ref (h.toks g hg).mem (h.toks g hg).obj.even (h.toks g hg).notG

/-- A token keeps its facts across a frame that avoids it. -/
theorem TokOK.dframe {g : CEnt} (h : TokOK X U G m g) (hU : UDisj U) {F : List CEnt}
    (hf : DFrame F m m') (hFU : ∀ f ∈ F, f ∈ U) (hne : ∀ f ∈ F, f.a ≠ g.a) : TokOK X U G m' g :=
  ⟨h.mem, h.ws, h.notG, h.notX, hf.cObj h.obj (fun f hF => hU.disj g h.mem f (hFU f hF) (Ne.symm (hne f hF)))
    fun f hF => by have := hU.size f (hFU f hF); omega⟩

theorem CHeapX.frame {F : List CEnt} (h : CHeapX K X U m G T) (hf : DFrame F m m')
    (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a)
    (hFK : ∀ g ∈ K, ∀ f ∈ F, f.a ≠ g.a := by simp) : CHeapX K X U m' G T :=
  ⟨h.toCHeapX.frame hf hFU hFG, fun g hg => (h.toks g hg).dframe h.udisj hf hFU (hFK g hg), h.tnd⟩

theorem cObj_grow (hg : Grow m m') {e : CEnt} {n : Nat} (hc : CObj m e n) : CObj m' e n := by
  obtain ⟨t, ht, htv⟩ := hc.tag
  have hs := hc.size
  exact (CAny.grow hg (.inl hc)).cObj_of_tag (hg.byteVal hc.obj htv (by omega) (by omega)) ht

/-- The heap after a call that leaves only dead objects. -/
theorem CHeapX.quiet (h : CHeapX K X U m G T) (hq : Quiet m m') : CHeapX K X U m' G T :=
  ⟨h.toCHeapX.quiet hq, fun g hg =>
    have ht := h.toks g hg
    ⟨ht.mem, ht.ws, ht.notG, ht.notX, cObj_grow hq.grow ht.obj⟩, h.tnd⟩

/-- **The end of the free path**: `pg_free` kills `g`, which is no longer an exception. -/
theorem CHeapX.kill {g : CEnt} (h : CHeapX K (g.i :: X) U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a) :
    CHeapX K X U ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) G T := by
  have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne) fun k hk f hf => by
    obtain rfl := List.mem_singleton.mp hf
    intro he
    have := h.udisj.eq_of_a hgU (h.toks k hk).mem he
    exact (h.toks k hk).notX (this ▸ List.mem_cons_self)
  refine ⟨Free.CHeapX.kill h.toCHeapX hgU hne, fun k hk => ?_, h'.tnd⟩
  have := h'.toks k hk
  exact ⟨this.mem, this.ws, this.notG, fun hm => this.notX (List.mem_cons_of_mem _ hm), this.obj⟩

/-- The tokens across a store into the count word of an object of `G`. -/
theorem CHeapX.toks_store (h : CHeapX K X U m G T) {g : CEnt} (hg : g ∈ G) (hs : SameOutside m m' g.a 4) :
    ∀ k ∈ K, TokOK X U G m' k := fun k hk =>
  (h.toks k hk).dframe h.udisj (DFrame.ofSameOutside hs) (by simpa using h.sub g hg)
    (by simpa using (h.toks k hk).notG g hg)

theorem CHeapX.decr {g : CEnt} (h : CHeapX K X U m G (g.a :: T)) (hg : g ∈ G) (htg : Tight g)
    (hs : SameOutside m m' g.a 4)
    {k : Nat} (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) :
    CHeapX K X U m' G T :=
  ⟨h.toCHeapX.decr hg htg hs hk hn, h.toks_store hg hs, h.tnd⟩

theorem CHeapX.incr {g : CEnt} (h : CHeapX K X U m G Tk) (hg : g ∈ G) (htg : Tight g)
    (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeapX K X U m' G (g.a :: Tk) :=
  ⟨h.toCHeapX.incr hg htg hs hk hn, h.toks_store hg hs, h.tnd⟩

/-- Detaching the object `g` of count 1, which is no number object: it becomes an exception. -/
theorem CHeapX.detach {s t : List CEnt} {g : CEnt} (h : CHeapX K X U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) (hn : arrI g = none) :
    CHeapX K (g.i :: X) U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧
      (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  obtain ⟨hch, h2, h3, h4⟩ := h.toCHeapX.detach h1 hn
  have hsub : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he =>
    (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
  have hgG : g ∈ s ++ g :: t := by simp
  refine ⟨⟨hch, fun k hk => ?_, h.tnd⟩, h2, h3, h4⟩
  have hk := h.toks k hk
  refine ⟨hk.mem, hk.ws, fun e he => hk.notG e (hsub e he), fun hm => ?_, hk.obj⟩
  rcases List.mem_cons.mp hm with hm | hm
  · exact (h.udisj.disj g (h.sub g hgG) k hk.mem (hk.notG g hgG)).1 g.i (self_mem_idxs g)
      (hm ▸ self_mem_idxs k)
  · exact hk.notX hm

theorem CHeapX.drop {a : Nat} (h : CHeapX K X U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeapX K X U m G T :=
  ⟨h.toCHeapX.drop ha, h.toks, h.tnd⟩

theorem CHeapX.not_mem_of_odd {a : Nat} (h : CHeapX K X U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a :=
  h.toCHeapX.not_mem_of_odd ha

theorem CHeapX.not_mem_of_pers {a : Nat} (h : CHeapX K X U m G T) (ha : PersOut U m a) :
    a ∉ G.map CEnt.a := h.toCHeapX.not_mem_of_pers ha

theorem CHeapX.cons_odd {p : Nat} (h : CHeapX K X U m G Tk) (hp : p % 2 = 1) : CHeapX K X U m G (p :: Tk) :=
  ⟨h.toCHeapX.cons_odd hp, h.toks, h.tnd⟩

theorem CHeapX.perm {Tk' : List Nat} (h : CHeapX K X U m G Tk) (hp : Tk.Perm Tk') : CHeapX K X U m G Tk' :=
  ⟨h.toCHeapX.perm hp, h.toks, h.tnd⟩

/-- Other exceptions that cover the old ones. -/
theorem weakenX {X' : List Nat} (h : Free.CHeapX X U m G T) (hX : ∀ i ∈ X, i ∈ X') : Free.CHeapX X' U m G T :=
  ⟨h.udisj, h.sub, h.nodup, h.obj, h.valid, h.uobj, h.uidx, fun hon => (h.live hon).weaken hX⟩

/-- The order of the tokens does not matter. -/
theorem CHeapX.permK {K' : List CEnt} (h : CHeapX K X U m G T) (hp : K.Perm K') : CHeapX K' X U m G T :=
  ⟨weakenX h.toCHeapX fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ ((hp.map CEnt.i).mem_iff.mp hi),
    fun g hg => h.toks g (hp.mem_iff.mpr hg), (hp.map CEnt.a).nodup_iff.mp h.tnd⟩

/-! ## New objects -/

/-- The tokens beside a new entry `e` that lies above the universe. -/
theorem TokOK.newU {g e : CEnt} (h : TokOK X U G m g) (hlt : g.a + g.s < e.a) (hc : CObj m' g 1) :
    TokOK X (e :: U) (e :: G) m' g :=
  ⟨List.mem_cons_of_mem _ h.mem, h.ws, fun f hf => by
    rcases List.mem_cons.mp hf with rfl | hf
    · omega
    · exact h.notG f hf, h.notX, hc⟩

theorem CHeapX.allocAny {Lf : List Nat} {e : CEnt} (h : CHeapX K X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CAny m' e 1)
    (hn : arrI e = none) (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX K X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h.toCHeapX.allocAny hcl hN hws hc hn h16
  refine ⟨⟨h1, fun k hk => ?_, h.tnd⟩, h2, h3⟩
  have hk := h.toks k hk
  exact hk.newU (h.below hN.past k hk.mem).1 (hk.obj.newObj hN)

theorem CHeapX.alloc {Lf : List Nat} {e : CEnt} (h : CHeapX K X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CObj m' e 1)
    (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX K X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 :=
  h.allocAny hcl hN hws (Or.inl hc) (cObj_arrI hc) h16

theorem CHeapX.allocClo {m'' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer} {P : Pointer}
    (h : CHeapX K X U m G (qs.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (qs.map (·.address.toNat) ++ Tk))
    (hal : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    CHeapX K X (cloEnt m qs P :: U) m'' (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      CClosed (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      total (cloEnt m qs P :: G) (P.address.toNat :: Tk) =
        total G (qs.map (·.address.toNat) ++ Tk) + 1 := by
  obtain ⟨hN, hc, -⟩ := cloInit_facts hal hlen hs
  exact h.allocAny hcl hN rfl (Or.inr (Or.inl hc)) (cClo_arrI hc) fun _ => (allocPap_facts hal hlen).2.2.2.1

theorem cObj_fresh {A : Nat} (hF : FreshAbove m m' A) {e : CEnt} {n : Nat} (hc : CObj m e n)
    (hA : e.a + e.s < A) : CObj m' e n := by
  obtain ⟨t, ht, htv⟩ := hc.tag
  have hs := hc.size
  exact (CAny.fresh hF (.inl hc)).cObj_of_tag (hF.byteVal htv (by omega)) ht

/-- The heap beyond a fresh region: the live heap objects of the region become exceptions. -/
theorem CHeapX.freshX {X' : List Nat} (h : CHeapX K X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hX : ∀ i ∈ X, i ∈ X') (hX' : ∀ i ∈ X', i ∈ X ∨ m.objects.size ≤ i)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o →
      m.objects.size ≤ j → o.frame = none → o.live = true → j ∈ X') : CHeapX K X' U m' G T := by
  refine ⟨h.toCHeapX.freshX hF (fun i hi => ?_) fun j o hj hs hf hl =>
    List.mem_append_left _ (hnew j o hj hs hf hl), fun k hk => ?_, h.tnd⟩
  · rcases List.mem_append.mp hi with hi | hi
    · exact List.mem_append_left _ (hX i hi)
    · exact List.mem_append_right _ hi
  · have hk := h.toks k hk
    refine ⟨hk.mem, hk.ws, hk.notG, fun hm => ?_, cObj_fresh hF hk.obj (h.below hF.past k hk.mem).1⟩
    rcases hX' _ hm with hm | hm
    · exact hk.notX hm
    · have := h.uidx k hk.mem _ (self_mem_idxs k); omega

/-- The heap beyond a fresh region of stack objects. -/
theorem CHeapX.fresh (h : CHeapX K X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
      o.frame ≠ none) : CHeapX K X U m' G T :=
  h.freshX hF (fun _ h => h) (fun _ h => .inl h) fun j o hj hs hf _ => absurd hf (hnew j o hj hs)

/-- An object built outside the counted heap (an exception) enters it. -/
theorem CHeapX.addAny {Lf : List Nat} {e : CEnt} (h : CHeapX K (e.i :: X) U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ ∀ i ∈ idxs g, i < e.i) (hn : arrI e = none)
    (h16 : NumM.al → e.a % 16 = 0) :
    CHeapX K X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := Free.CHeapX.addAny h.toCHeapX hcl hws hc hU hn h16
  refine ⟨⟨h1, fun k hk => ?_, h.tnd⟩, h2, h3⟩
  have hk := h.toks k hk
  exact TokOK.newU ⟨hk.mem, hk.ws, hk.notG, fun hm => hk.notX (List.mem_cons_of_mem _ hm), hk.obj⟩
    (hU k hk.mem).1 hk.obj

/-- Closedness after `pg_dec`. -/
theorem CClosed.after {G' : List CEnt} {p : Nat} (hcl : CClosed G (p :: Tk)) (hsub : G'.Sublist G)
    (h' : CHeapX K X U m' G' Tk) (hGU : ∀ e ∈ G, e ∈ U) : CClosed G' Tk :=
  Free.CClosed.after hcl hsub h'.toCHeapX hGU

theorem CHeapX.scalarAt {D : List Nat} {m₀ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeapX K X U m G Tk) {g : CEnt} (hg : g ∈ G) {b k v : Nat} (h : ScalarAt m₀ b k v)
    (h1 : g.a + 8 ≤ b) (h2 : b + k ≤ g.a + g.s) : ScalarAt m b k v :=
  Free.CHeapX.scalarAt hv hch.toCHeapX hg h h1 h2

/-! ## `pg_dec` and `pg_inc` -/

/-- The tokens after a call that changed only counted objects. -/
theorem CHeapX.ofFrame {G' : List CEnt} (h : CHeapX K X U m G T) (hf : DFrame G m m')
    (hsub : ∀ e ∈ G', e ∈ G) (h' : Free.CHeapX (X ++ K.map CEnt.i) U m' G' Tk) : CHeapX K X U m' G' Tk :=
  ⟨h', fun k hk =>
    have ht := (h.toks k hk).dframe h.udisj hf h.sub (h.toks k hk).notG
    ⟨ht.mem, ht.ws, fun e he => ht.notG e (hsub e he), ht.notX, ht.obj⟩, h.tnd⟩

variable {Ty : MTy → TypeAttr} {call : CallOracle}

/-- **`pg_dec` releases one reference and frees at zero**, beside the tokens. -/
theorem decCall_spec {sg8 sg : IntegerType.Signedness} (hT8 : (Ty (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (Ty (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (Ty (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (Ty .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG Ty call (fi + 6) decM args m)
    (hfree : FreeOK call) {a : Nat} (h : CHeapX K X U m G (a :: Tk)) (ha : a < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeapX K X U r.1 G' Tk ∧ DFrame G m r.1) := by
  refine (Free.decCall_spec hT8 hT hT16 hTp fi hdec hfree h.toCHeapX ha).mono ?_
  rintro r ⟨hr, G', hs, hch, hf⟩
  exact ⟨hr, G', hs, h.ofFrame hf (fun e he => hs.subset he) hch, hf⟩

/-- **One emitted `pg_inc`**, beside the tokens; it fails when `p` has `2^32 - 1` references already. -/
theorem incCall_spec {sg : IntegerType.Signedness} (hT : (Ty (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG Ty call (fi + 4) incFnLit args m)
    {p : Nat} (h : CHeapX K X U m G Tk)
    (hcl : CClosed G Tk) (hp : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CHeapX K X U r.1 G (p :: Tk) ∧ DFrame G m r.1) := by
  refine (Free.incCall_chk hT hmx fi hinc h.toCHeapX hcl hp hlt).mono ?_
  rintro r ⟨hr, hch, hf⟩
  exact ⟨hr, h.ofFrame hf (fun _ he => he) hch, hf⟩

/-! ## The memory of a world -/

theorem cObjPad {c Q : Nat} {e : CEnt} {n : Nat} (h : CObj m e n) : CObj (padMem c Q m) e n :=
  ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.other,
    h.fields, exclPad h.obj h.excl⟩

theorem cHeapPadO {w : W} (h : CHeapX K X U m G T) : CHeapX K X U (padO w m) G T := by
  cases w with
  | none => exact h
  | some c =>
    exact ⟨cHeapPadF h.toCHeapX, fun g hg =>
      have ht := h.toks g hg
      ⟨ht.mem, ht.ws, ht.notG, ht.notX, cObjPad ht.obj⟩, h.tnd⟩

end PureVeir.Proof.RcMain.Free.Reu
