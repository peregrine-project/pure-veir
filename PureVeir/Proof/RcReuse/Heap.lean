module

public import PureVeir.Proof.RcLive.Reuse
public import PureVeir.Proof.ReuseInv.ReuseStep
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The counted heap without leaks, for programs that write cells again

`CHeapX K X U m G T` is the leak-freedom heap (`RcLive/Heap.lean`) with two changes:

* the clause that references go to older objects (`ord`) is replaced by the rank `Acyc`
  (`RcLive/Reuse.lean`), which a reuse in place keeps;
* the **tokens** `K`: the cells between a reset and its reuse. A token is live, counted once and has
  no fields; it is an object of the universe `U` and not of `G`. Nothing points to it: this follows
  from the validity of the references (`CHeapX.tok_ref`), so it is no clause.

Each lemma is the leak-freedom lemma with the clause for the tokens added.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The clauses on live objects: every live heap object from `b` on, but for the indices `X`, is in
    `G`; every object of `G` is referenced; the references have a rank. -/
structure CLiveX (b : Nat) (X : List Nat) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  all : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none →
    o.live = true → i ∉ X → ∃ e ∈ G, e.i = i
  pos : ∀ e ∈ G, 0 < refs G T e.a
  rank : Acyc G

/-! ## The clauses under changes -/

section
variable {b : Nat} {X : List Nat} {m m' : MemoryState} {G : List CEnt} {T : List Nat}

theorem CLiveX.dframe (h : CLiveX b X m G T) {F : List CEnt} (hf : DFrame F m m') :
    CLiveX b X m' G T := by
  refine ⟨fun i o' hi hb hfr hl hX => ?_, h.pos, h.rank⟩
  have hlt : i < m.objects.size := by rw [← hf.size]; exact (Array.getElem?_eq_some_iff.mp hi).1
  obtain ⟨o'', h1, -, -, f1, l1⟩ := hf.kill i m.objects[i] (Array.getElem?_eq_getElem hlt)
  rw [hi] at h1; cases h1
  exact h.all i _ (Array.getElem?_eq_getElem hlt) hb (by rw [← f1]; exact hfr) (l1 hl) hX

theorem CLiveX.setT (h : CLiveX b X m G T) {T' : List Nat} (hT : ∀ e ∈ G, 0 < refs G T' e.a) :
    CLiveX b X m G T' := ⟨h.all, hT, h.rank⟩

theorem CLiveX.uncover {i : Nat} (h : CLiveX b (i :: X) m G T)
    (hi : ∀ o : MemoryObject, m.objects[i]? = some o → o.live = false) : CLiveX b X m G T := by
  refine ⟨fun j o hj hb hf hl hX => h.all j o hj hb hf hl fun hm => ?_, h.pos, h.rank⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [hi o hj] at hl; cases hl
  · exact hX hm

theorem CLiveX.weaken {X' : List Nat} (h : CLiveX b X m G T) (hX : ∀ i ∈ X, i ∈ X') :
    CLiveX b X' m G T :=
  ⟨fun j o hj hb hf hl hn => h.all j o hj hb hf hl fun hm => hn (hX j hm), h.pos, h.rank⟩

/-- Stores change no object. -/
theorem CLiveX.store (h : CLiveX b X m G T) (ho : m'.objects = m.objects) : CLiveX b X m' G T :=
  ⟨fun i o hi => h.all i o (by rw [← ho]; exact hi), h.pos, h.rank⟩
end

/-! ## The counted heap with tokens -/

variable [LiveB]

/-- The clause for one token `g`. -/
structure TokOK (X : List Nat) (U G : List CEnt) (m : MemoryState) (g : CEnt) : Prop where
  mem : g ∈ U
  ws : g.ws = []
  notG : ∀ e ∈ G, e.a ≠ g.a
  notX : g.i ∉ X
  obj : CObj m g 1

/-- **The counted heap without leaks, with the tokens `K`**, but for the objects `X` that are being
    freed or built. -/
structure CHeapX (K : List CEnt) (X : List Nat) (U : List CEnt) (m : MemoryState) (G : List CEnt)
    (T : List Nat) : Prop extends PureVeir.Proof.CHeap U m G T where
  toks : ∀ g ∈ K, TokOK X U G m g
  tnd : (K.map CEnt.a).Nodup
  live : LiveB.on → CLiveX LiveB.b (X ++ K.map CEnt.i) m G T

abbrev CHeap (K : List CEnt) (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop :=
  CHeapX K [] U m G T

theorem cHeap_init (m : MemoryState) (hb : LiveB.on → m.objects.size ≤ LiveB.b) : CHeap [] [] m [] [] :=
  ⟨PureVeir.Proof.cHeap_init m, (fun _ h => nomatch h), by simp, fun hon =>
    ⟨fun i o hi hbi _ _ _ => by
      have := (Array.getElem?_eq_some_iff.mp hi).1; have := hb hon; omega,
      (fun _ h => nomatch h), ⟨fun _ => 0, fun _ h => nomatch h⟩⟩⟩

variable {K : List CEnt} {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {T Tk : List Nat}

/-- **Nothing refers to a token.** -/
theorem CHeapX.tok_ref (h : CHeapX K X U m G T) {g : CEnt} (hg : g ∈ K) :
    g.a ∉ T ++ G.flatMap CEnt.ws := by
  intro hm
  have ht := h.toks g hg
  have he := ht.obj.even
  have h8 := h.udisj.size g ht.mem
  rcases h.valid _ hm with h1 | h1 | ⟨-, -, -, j, b, s, -, -, -, hU⟩
  · omega
  · obtain ⟨e, he, hea⟩ := List.mem_map.mp h1
    exact ht.notG e he hea
  · have := (hU g ht.mem).2; omega

/-- A token keeps its facts across a frame that avoids it. -/
theorem TokOK.dframe {g : CEnt} (h : TokOK X U G m g) (hU : UDisj U) {F : List CEnt}
    (hf : DFrame F m m') (hFU : ∀ f ∈ F, f ∈ U) (hne : ∀ f ∈ F, f.a ≠ g.a) : TokOK X U G m' g :=
  ⟨h.mem, h.ws, h.notG, h.notX, hf.cObj h.obj (fun f hF => hU.disj g h.mem f (hFU f hF) (Ne.symm (hne f hF)))
    fun f hF => by have := hU.size f (hFU f hF); omega⟩

theorem CHeapX.frame {F : List CEnt} (h : CHeapX K X U m G T) (hf : DFrame F m m')
    (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a)
    (hFK : ∀ g ∈ K, ∀ f ∈ F, f.a ≠ g.a := by simp) : CHeapX K X U m' G T :=
  ⟨h.toCHeap.frame hf hFU hFG, fun g hg => (h.toks g hg).dframe h.udisj hf hFU (hFK g hg), h.tnd,
    fun hon => (h.live hon).dframe hf⟩

/-- The heap after a call that leaves only dead objects. -/
theorem CHeapX.primFrame (h : CHeapX K X U m G T) (hq : DeadOnly (enterM m) m') (d : Nat) :
    CHeapX K X U (m'.popFrame d) G T := by
  refine ⟨h.toCHeap.primFrame hq d, fun g hg => ?_, h.tnd, fun hon => ⟨fun i o hi hb hf hl hX =>
      (h.live hon).all i o (hq.live_old hi hf hl) hb hf hl hX, (h.live hon).pos, (h.live hon).rank⟩⟩
  have ht := h.toks g hg
  have h1 : CObj (enterM m) g 1 := (DFrame.depth [] m _).cObj ht.obj (by simp) (by simp)
  exact ⟨ht.mem, ht.ws, ht.notG, ht.notX, (DFrame.popFrame [] m' d).cObj (hq.grow.cObj h1) (by simp) (by simp)⟩

/-- **The end of the free path**: `pg_free` kills `g`, which is no longer an exception. -/
theorem CHeapX.kill {g : CEnt} (h : CHeapX K (g.i :: X) U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a) :
    CHeapX K X U ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) G T := by
  have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne) fun k hk f hf => by
    obtain rfl := List.mem_singleton.mp hf
    intro he
    have := h.udisj.eq_of_a hgU (h.toks k hk).mem he
    exact (h.toks k hk).notX (this ▸ List.mem_cons_self)
  refine ⟨h'.toCHeap, fun k hk => ?_, h'.tnd, fun hon => (h'.live hon).uncover fun o ho => ?_⟩
  · have := h'.toks k hk
    exact ⟨this.mem, this.ws, this.notG, fun hm => this.notX (List.mem_cons_of_mem _ hm), this.obj⟩
  · simp only [Array.getElem?_modify, ite_true] at ho
    obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp ho
    rfl

/-- The tokens across a store into the count word of an object of `G`. -/
theorem CHeapX.toks_store (h : CHeapX K X U m G T) {g : CEnt} (hg : g ∈ G) (hs : SameOutside m m' g.a 4) :
    ∀ k ∈ K, TokOK X U G m' k := fun k hk =>
  (h.toks k hk).dframe h.udisj (DFrame.ofSameOutside hs) (by simpa using h.sub g hg)
    (by simpa using (h.toks k hk).notG g hg)

theorem CHeapX.decr {g : CEnt} (h : CHeapX K X U m G (g.a :: T)) (hg : g ∈ G) (hs : SameOutside m m' g.a 4)
    {k : Nat} (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) :
    CHeapX K X U m' G T := by
  refine ⟨h.toCHeap.decr hg hs hk hn, h.toks_store hg hs, h.tnd,
    fun hon => ((h.live hon).dframe (DFrame.ofSameOutside hs)).setT fun e he => ?_⟩
  by_cases hea : e.a = g.a
  · rw [refs_cons_self] at hk; rw [hea]; omega
  · rw [← refs_cons_ne (a := g.a) hea]; exact (h.live hon).pos e he

/-- Detaching the object `g` of count 1: it becomes an exception. -/
theorem CHeapX.detach {s t : List CEnt} {g : CEnt} (h : CHeapX K X U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) :
    CHeapX K (g.i :: X) U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧
      (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  obtain ⟨hch, h2, h3, h4⟩ := h.toCHeap.detach h1
  have hsub : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he =>
    (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
  have hgG : g ∈ s ++ g :: t := by simp
  refine ⟨⟨hch, fun k hk => ?_, h.tnd, fun hon => ⟨fun i o hi hb hf hl hX => ?_, fun e he => ?_,
    (h.live hon).rank.sub hsub⟩⟩, h2, h3, h4⟩
  · have hk := h.toks k hk
    refine ⟨hk.mem, hk.ws, fun e he => hk.notG e (hsub e he), fun hm => ?_, hk.obj⟩
    rcases List.mem_cons.mp hm with hm | hm
    · exact (h.udisj.disj g (h.sub g hgG) k hk.mem (hk.notG g hgG)).1 hm.symm
    · exact hk.notX hm
  · simp only [List.cons_append, List.mem_cons, not_or] at hX
    obtain ⟨e, he, hei⟩ := (h.live hon).all i o hi hb hf hl hX.2
    refine ⟨e, ?_, hei⟩
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd hei.symm hX.1
      · exact List.mem_append_right _ he
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (h4 e he)]
    exact (h.live hon).pos e (hsub e he)

theorem CHeapX.drop {a : Nat} (h : CHeapX K X U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeapX K X U m G T :=
  ⟨h.toCHeap.drop ha, h.toks, h.tnd, fun hon => (h.live hon).setT fun e he => by
    rw [← refs_cons_ne (a := a) (fun he' => ha (he' ▸ List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact (h.live hon).pos e he⟩

theorem CHeapX.not_mem_of_odd {a : Nat} (h : CHeapX K X U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a :=
  h.toCHeap.not_mem_of_odd ha

theorem CHeapX.not_mem_of_pers {a : Nat} (h : CHeapX K X U m G T) (ha : PersOut U m a) :
    a ∉ G.map CEnt.a := h.toCHeap.not_mem_of_pers ha

theorem CHeapX.cons_odd {p : Nat} (h : CHeapX K X U m G Tk) (hp : p % 2 = 1) : CHeapX K X U m G (p :: Tk) :=
  ⟨h.toCHeap.cons_odd hp, h.toks, h.tnd, fun hon => (h.live hon).setT fun e he =>
    Nat.lt_of_lt_of_le ((h.live hon).pos e he) (refs_le_cons _ _ _ _)⟩

theorem CHeapX.incr {g : CEnt} (h : CHeapX K X U m G Tk) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeapX K X U m' G (g.a :: Tk) :=
  ⟨h.toCHeap.incr hg hs hk hn, h.toks_store hg hs, h.tnd,
    fun hon => ((h.live hon).dframe (DFrame.ofSameOutside hs)).setT fun e he =>
      Nat.lt_of_lt_of_le ((h.live hon).pos e he) (refs_le_cons _ _ _ _)⟩

theorem CHeapX.perm {Tk' : List Nat} (h : CHeapX K X U m G Tk) (hp : Tk.Perm Tk') : CHeapX K X U m G Tk' :=
  ⟨h.toCHeap.perm hp, h.toks, h.tnd, fun hon => (h.live hon).setT fun e he => by
    have := (h.live hon).pos e he
    simpa [refs, hp.count_eq] using this⟩

/-- The order of the tokens does not matter. -/
theorem CHeapX.permK {K' : List CEnt} (h : CHeapX K X U m G T) (hp : K.Perm K') : CHeapX K' X U m G T :=
  ⟨h.toCHeap, fun g hg => h.toks g (hp.mem_iff.mpr hg), (hp.map CEnt.a).nodup_iff.mp h.tnd,
    fun hon => (h.live hon).weaken fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · exact List.mem_append_left _ hi
      · exact List.mem_append_right _ ((hp.map CEnt.i).mem_iff.mp hi)⟩

/-! ## New objects -/

/-- The clauses with a new object `e`. -/
theorem CLiveX.new {b : Nat} {Lf : List Nat} {e : CEnt} (h : CLiveX b (e.i :: X) m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (he2 : e.a % 2 = 0) (heG : e.a ∉ G.map CEnt.a) :
    CLiveX b X m (e :: G) (e.a :: Tk) := by
  have hno : e.a ∉ (Lf ++ Tk) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl e.a hm with h1 | h1
    · omega
    · exact heG h1
  refine ⟨fun i o hi hbi hf hl hX => ?_, fun g hg => ?_, h.rank.enter
    (fun g hg hm => hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hm⟩)))
    fun hm => hno (List.mem_append_left _ (List.mem_append_left _ (hws ▸ hm)))⟩
  · by_cases hie : i = e.i
    · exact ⟨e, List.mem_cons_self, hie.symm⟩
    · obtain ⟨g, hg, hgi⟩ := h.all i o hi hbi hf hl (by simp [hie, hX])
      exact ⟨g, List.mem_cons_of_mem _ hg, hgi⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [refs_cons_self]; omega
    · exact Nat.lt_of_lt_of_le (h.pos g hg) (refs_new G Lf Tk e hws g.a)

theorem CHeapX.allocAny {Lf : List Nat} {e : CEnt} (h : CHeapX K X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CAny m' e 1) :
    CHeapX K X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h.toCHeap.allocAny hcl hN hws hc
  refine ⟨⟨h1, fun k hk => ?_, h.tnd, fun hon => ?_⟩, h2, h3⟩
  · have hk := h.toks k hk
    refine ⟨List.mem_cons_of_mem _ hk.mem, hk.ws, fun g hg => ?_, hk.notX, hk.obj.newObj hN⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨o, ho, hob, hos⟩ := h.uobj k hk.mem
      have := hN.past o (Array.mem_of_getElem? ho)
      omega
    · exact hk.notG g hg
  · obtain ⟨on, hpush, -⟩ := hN.objects
    have hl := h.live hon
    refine CLiveX.new (Lf := Lf) ⟨fun i o hi hb hf hlv hX => ?_, hl.pos, hl.rank⟩ hcl hws hc.even
      (fun hm => ?_)
    · simp only [List.mem_cons, not_or] at hX
      rw [hpush, Array.getElem?_push, if_neg (by rw [← hN.idx]; exact hX.1)] at hi
      exact hl.all i o hi hb hf hlv hX.2
    · have hn := h1.nodup
      rw [List.map_cons, List.nodup_cons] at hn
      exact hn.1 hm

theorem CHeapX.alloc {Lf : List Nat} {e : CEnt} (h : CHeapX K X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CObj m' e 1) :
    CHeapX K X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 :=
  h.allocAny hcl hN hws (Or.inl hc)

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
  exact h.allocAny hcl hN rfl (Or.inr hc)

/-- The heap beyond a fresh region: the live heap objects of the region become exceptions. -/
theorem CHeapX.freshX {X' : List Nat} (h : CHeapX K X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hX : ∀ i ∈ X, i ∈ X') (hX' : ∀ i ∈ X', i ∈ X ∨ m.objects.size ≤ i)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o →
      m.objects.size ≤ j → o.frame = none → j ∈ X') : CHeapX K X' U m' G T := by
  refine ⟨h.toCHeap.fresh hF, fun k hk => ?_, h.tnd, fun hon => ?_⟩
  · have hk := h.toks k hk
    refine ⟨hk.mem, hk.ws, hk.notG, fun hm => ?_, ?_⟩
    · rcases hX' _ hm with hm | hm
      · exact hk.notX hm
      · obtain ⟨o, ho, -⟩ := h.uobj k hk.mem
        have := (Array.getElem?_eq_some_iff.mp ho).1
        omega
    · rcases CAny.fresh hF (.inl hk.obj) with c | c
      · exact c
      · obtain ⟨t, ht, htv⟩ := hk.obj.tag
        have h1 := hk.obj.size
        obtain ⟨o, ho, hob, hos⟩ := h.uobj k hk.mem
        have := hF.past o (Array.mem_of_getElem? ho)
        have := (hF.byteVal htv (by omega)).byte_unique c.tag
        omega
  · have hl := h.live hon
    refine ⟨fun i o hi hb hf hlv hn => ?_, hl.pos, hl.rank⟩
    by_cases his : i < m.objects.size
    · have hi' : m.objects[i]? = some m.objects[i] := Array.getElem?_eq_getElem his
      have := hF.objs i _ hi'
      rw [hi] at this; cases this
      exact hl.all i _ hi' hb hf hlv fun hm => hn (by
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ (hX i hm)
        · exact List.mem_append_right _ hm)
    · exact absurd (List.mem_append_left _ (hnew i o hi (by omega) hf)) hn

/-- The heap beyond a fresh region of stack objects. -/
theorem CHeapX.fresh (h : CHeapX K X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
      o.frame ≠ none) : CHeapX K X U m' G T :=
  h.freshX hF (fun _ h => h) (fun _ h => .inl h) fun j o hj hs hf => absurd hf (hnew j o hj hs)

/-- An object built outside the counted heap (an exception) enters it. -/
theorem CHeapX.addAny {Lf : List Nat} {e : CEnt} (h : CHeapX K (e.i :: X) U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ g.i < e.i)
    (huo : ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s) :
    CHeapX K X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h.toCHeap.addAny hcl hws hc
    (fun g hg => ⟨(hU g hg).1, Nat.ne_of_lt (hU g hg).2⟩) huo
  refine ⟨⟨h1, fun k hk => ?_, h.tnd, fun hon => (h.live hon).new hcl hws hc.even fun hm => ?_⟩, h2, h3⟩
  · have hk := h.toks k hk
    refine ⟨List.mem_cons_of_mem _ hk.mem, hk.ws, fun g hg => ?_,
      fun hm => hk.notX (List.mem_cons_of_mem _ hm), hk.obj⟩
    rcases List.mem_cons.mp hg with rfl | hg
    · have := (hU k hk.mem).1; omega
    · exact hk.notG g hg
  · have hn := h1.nodup
    rw [List.map_cons, List.nodup_cons] at hn
    exact hn.1 hm

/-- Closedness after `pg_dec`. -/
theorem CClosed.after {G' : List CEnt} {p : Nat} (hcl : CClosed G (p :: Tk)) (hsub : G'.Sublist G)
    (h' : CHeapX K X U m' G' Tk) (hGU : ∀ e ∈ G, e ∈ U) : CClosed G' Tk :=
  PureVeir.Proof.CClosed.after hcl hsub h'.toCHeap hGU

theorem CHeapX.scalarAt {D : List Nat} {m₀ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeapX K X U m G Tk) {g : CEnt} (hg : g ∈ G) {b k v : Nat} (h : ScalarAt m₀ b k v)
    (h1 : g.a + 8 ≤ b) (h2 : b + k ≤ g.a + g.s) : ScalarAt m b k v :=
  PureVeir.Proof.CHeap.scalarAt hv hch.toCHeap hg h h1 h2

end PureVeir.Proof.RcMain.Live.Reu
