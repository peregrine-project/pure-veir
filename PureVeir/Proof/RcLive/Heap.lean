module

public import PureVeir.Proof.RCApplyCnt
public import PureVeir.Proof.RcMain.LeakP
public import PureVeir.Proof.RcMul.View
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The counted heap without leaks

`CHeapX X U m G T` is the counted heap `CHeap U m G T` of `RCCount` with the clauses of `CLive`
(`RcMain/LeakP.lean`): every live heap object from index `b` on is in `G`, every object of `G` has a
reference, references go to older objects. While `pg_dec` frees an object, the object is live and
not in `G` (`not_all_of_detached`), so the first clause has exceptions: the indices `X`. The rules
use `CHeap := CHeapX []`.

The start index `b` and a switch `on` are an instance argument (`LiveB`), so that the statements of
the rules are those of the old development. With `on := False` the invariant is the old one
(`cHeap_off`).

The namespace `RcMain.Live` holds the versions of the old definitions and rules over this heap;
in it the names `CHeap`, `CMem`, `CallSpecC`, … are the strong ones. Each lemma here is the old one with
the clauses of `CLive` added; the old proofs are used, not repeated.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The parameters of the memory statement: `b`, the number of objects at the start of the run, and
    a switch. -/
class LiveB where
  on : Prop
  b : Nat

/-- `CLive` with exceptions: the live heap objects with an index in `X` may be missing from `G`. -/
structure CLiveX (b : Nat) (X : List Nat) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  all : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → b ≤ i → o.frame = none →
    o.live = true → i ∉ X → ∃ e ∈ G, e.i = i
  pos : ∀ e ∈ G, 0 < refs G T e.a
  ord : ∀ e ∈ G, ∀ e' ∈ G, e'.a ∈ e.ws → e'.i < e.i
  bound : ∀ e ∈ G, e.i < m.objects.size

theorem CLiveX.toCLive {b : Nat} {m : MemoryState} {G : List CEnt} {T : List Nat}
    (h : CLiveX b [] m G T) : CLive b m G T :=
  ⟨fun i o h1 h2 h3 h4 => h.all i o h1 h2 h3 h4 (by simp), h.pos, h.ord, h.bound⟩

/-- **The clause `all` of `CLive` is false while `pg_dec` runs**: a live object `g` from `b` on that
    has left the counted heap is a counterexample. -/
theorem not_all_of_detached {b : Nat} {U s t : List CEnt} {m : MemoryState} {T T' : List Nat} {g : CEnt}
    (h : PureVeir.Proof.CHeap U m (s ++ g :: t) (g.a :: T)) (hb : b ≤ g.i) :
    ¬ CLive b m (s ++ t) T' := by
  intro hl
  obtain ⟨o, ho, hol, hof, -⟩ := (h.obj g (by simp)).obj
  obtain ⟨e, he, hei⟩ := hl.all g.i o ho hb hof hol
  have hmem : e ∈ s ++ g :: t := by
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  by_cases hea : e.a = g.a
  · have hn := h.nodup
    rw [List.map_append, List.map_cons, List.nodup_append] at hn
    obtain ⟨-, hn2, hn3⟩ := hn
    rw [List.nodup_cons] at hn2
    rcases List.mem_append.mp he with he | he
    · exact hn3 e.a (List.mem_map.mpr ⟨e, he, rfl⟩) g.a List.mem_cons_self hea
    · exact hn2.1 (hea ▸ List.mem_map.mpr ⟨e, he, rfl⟩)
  · exact (h.udisj.disj e (h.sub e hmem) g (h.sub g (by simp)) hea).1 hei

/-! ## The clauses under changes -/

section
variable {b : Nat} {X : List Nat} {m m' : MemoryState} {G : List CEnt} {T : List Nat}

/-- Changes of count words and of liveness (objects are only killed) keep the clauses. -/
theorem CLiveX.dframe (h : CLiveX b X m G T) {F : List CEnt} (hf : DFrame F m m') :
    CLiveX b X m' G T := by
  refine ⟨fun i o' hi hb hfr hl hX => ?_, h.pos, h.ord, fun e he => by rw [hf.size]; exact h.bound e he⟩
  have hlt : i < m.objects.size := by rw [← hf.size]; exact (Array.getElem?_eq_some_iff.mp hi).1
  obtain ⟨o'', h1, -, -, f1, l1⟩ := hf.kill i m.objects[i] (Array.getElem?_eq_getElem hlt)
  rw [hi] at h1; cases h1
  exact h.all i _ (Array.getElem?_eq_getElem hlt) hb (by rw [← f1]; exact hfr) (l1 hl) hX

/-- A change of the references that leaves every counted object one. -/
theorem CLiveX.setT (h : CLiveX b X m G T) {T' : List Nat} (hT : ∀ e ∈ G, 0 < refs G T' e.a) :
    CLiveX b X m G T' := ⟨h.all, hT, h.ord, h.bound⟩

/-- An exception that is no live heap object is dropped. -/
theorem CLiveX.uncover {i : Nat} (h : CLiveX b (i :: X) m G T)
    (hi : ∀ o : MemoryObject, m.objects[i]? = some o → o.live = false) : CLiveX b X m G T := by
  refine ⟨fun j o hj hb hf hl hX => h.all j o hj hb hf hl fun hm => ?_, h.pos, h.ord, h.bound⟩
  rcases List.mem_cons.mp hm with rfl | hm
  · rw [hi o hj] at hl; cases hl
  · exact hX hm

/-- A larger list of exceptions. -/
theorem CLiveX.weaken {X' : List Nat} (h : CLiveX b X m G T) (hX : ∀ i ∈ X, i ∈ X') :
    CLiveX b X' m G T :=
  ⟨fun j o hj hb hf hl hn => h.all j o hj hb hf hl fun hm => hn (hX j hm), h.pos, h.ord, h.bound⟩
end

theorem refs_le_cons (G : List CEnt) (T : List Nat) (a c : Nat) : refs G T c ≤ refs G (a :: T) c := by
  have := List.count_le_count_cons (a := c) (b := a) (l := T)
  unfold refs; omega

theorem refs_new (G : List CEnt) (Lf Tk : List Nat) (e : CEnt) (hws : e.ws = Lf) (c : Nat) :
    refs G (Lf ++ Tk) c ≤ refs (e :: G) (e.a :: Tk) c := by
  refine Nat.le_trans ?_ (refs_le_cons _ _ _ _)
  simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
  omega

/-! ## The counted heap with `CLive` -/

variable [LiveB]

/-- **The counted heap without leaks**, but for the objects `X` that are being freed or built. -/
structure CHeapX (X : List Nat) (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop
    extends PureVeir.Proof.CHeap U m G T where
  live : LiveB.on → CLiveX LiveB.b X m G T

/-- **The counted heap without leaks.** -/
abbrev CHeap (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop := CHeapX [] U m G T

/-- With the switch off the invariant is the old one. -/
theorem cHeap_off (hoff : ¬ LiveB.on) {U G : List CEnt} {m : MemoryState} {T : List Nat} :
    CHeap U m G T ↔ PureVeir.Proof.CHeap U m G T :=
  ⟨fun h => h.toCHeap, fun h => ⟨h, fun hon => absurd hon hoff⟩⟩

theorem cHeap_init (m : MemoryState) (hb : LiveB.on → m.objects.size ≤ LiveB.b) : CHeap [] m [] [] :=
  ⟨PureVeir.Proof.cHeap_init m, fun hon =>
    ⟨fun i o hi hbi _ _ _ => by
      have := (Array.getElem?_eq_some_iff.mp hi).1; have := hb hon; omega,
      (fun _ h => nomatch h), (fun _ h => nomatch h), (fun _ h => nomatch h)⟩⟩

variable {X : List Nat} {U G : List CEnt} {m m' : MemoryState} {T Tk : List Nat}

theorem CHeapX.frame {F : List CEnt} (h : CHeapX X U m G T) (hf : DFrame F m m')
    (hFU : ∀ f ∈ F, f ∈ U) (hFG : ∀ e ∈ G, ∀ f ∈ F, e.a ≠ f.a) : CHeapX X U m' G T :=
  ⟨h.toCHeap.frame hf hFU hFG, fun hon => (h.live hon).dframe hf⟩

/-- The heap after a call that leaves only dead objects. -/
theorem CHeapX.primFrame (h : CHeapX X U m G T) (hq : DeadOnly (enterM m) m') (d : Nat) :
    CHeapX X U (m'.popFrame d) G T :=
  ⟨h.toCHeap.primFrame hq d, fun hon => ⟨fun i o hi hb hf hl hX =>
      (h.live hon).all i o (hq.live_old hi hf hl) hb hf hl hX, (h.live hon).pos, (h.live hon).ord,
    fun e he => Nat.lt_of_lt_of_le ((h.live hon).bound e he) (hq.size_le d)⟩⟩

/-- **The end of the free path**: `pg_free` kills `g`, which is no longer an exception. -/
theorem CHeapX.kill {g : CEnt} (h : CHeapX (g.i :: X) U m G T) (hgU : g ∈ U) (hne : ∀ e ∈ G, e.a ≠ g.a) :
    CHeapX X U ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) G T := by
  have h' := h.frame (DFrame.kill_at g) (by simpa using hgU) (by simpa using hne)
  refine ⟨h'.toCHeap, fun hon => (h'.live hon).uncover fun o ho => ?_⟩
  simp only [Array.getElem?_modify, ite_true] at ho
  obtain ⟨o', -, rfl⟩ := Option.map_eq_some_iff.mp ho
  rfl

theorem CHeapX.decr {g : CEnt} (h : CHeapX X U m G (g.a :: T)) (hg : g ∈ G) (hs : SameOutside m m' g.a 4)
    {k : Nat} (hk : refs G (g.a :: T) g.a = k + 2) (hn : BytesVal m' g.a 4 (k + 1)) :
    CHeapX X U m' G T := by
  refine ⟨h.toCHeap.decr hg hs hk hn, fun hon => ((h.live hon).dframe (DFrame.ofSameOutside hs)).setT
    fun e he => ?_⟩
  by_cases hea : e.a = g.a
  · rw [refs_cons_self] at hk; rw [hea]; omega
  · rw [← refs_cons_ne (a := g.a) hea]; exact (h.live hon).pos e he

/-- Detaching the object `g` of count 1: it becomes an exception. -/
theorem CHeapX.detach {s t : List CEnt} {g : CEnt} (h : CHeapX X U m (s ++ g :: t) (g.a :: T))
    (h1 : refs (s ++ g :: t) (g.a :: T) g.a = 1) :
    CHeapX (g.i :: X) U m (s ++ t) (g.ws ++ T) ∧ T.count g.a = 0 ∧
      (∀ e ∈ s ++ g :: t, g.a ∉ e.ws) ∧ ∀ e ∈ s ++ t, e.a ≠ g.a := by
  obtain ⟨hch, h2, h3, h4⟩ := h.toCHeap.detach h1
  have hsub : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he =>
    (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
  refine ⟨⟨hch, fun hon => ⟨fun i o hi hb hf hl hX => ?_, fun e he => ?_,
    fun e he e' he' => (h.live hon).ord e (hsub e he) e' (hsub e' he'),
    fun e he => (h.live hon).bound e (hsub e he)⟩⟩, h2, h3, h4⟩
  · simp only [List.mem_cons, not_or] at hX
    obtain ⟨e, he, hei⟩ := (h.live hon).all i o hi hb hf hl hX.2
    refine ⟨e, ?_, hei⟩
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd hei.symm hX.1
      · exact List.mem_append_right _ he
  · rw [refs_detach, ← refs_cons_ne (a := g.a) (h4 e he)]
    exact (h.live hon).pos e (hsub e he)

theorem CHeapX.drop {a : Nat} (h : CHeapX X U m G (a :: T)) (ha : a ∉ G.map CEnt.a) : CHeapX X U m G T :=
  ⟨h.toCHeap.drop ha, fun hon => (h.live hon).setT fun e he => by
    rw [← refs_cons_ne (a := a) (fun he' => ha (he' ▸ List.mem_map.mpr ⟨e, he, rfl⟩))]
    exact (h.live hon).pos e he⟩

theorem CHeapX.not_mem_of_odd {a : Nat} (h : CHeapX X U m G T) (ha : a % 2 = 1) : a ∉ G.map CEnt.a :=
  h.toCHeap.not_mem_of_odd ha

theorem CHeapX.not_mem_of_pers {a : Nat} (h : CHeapX X U m G T) (ha : PersOut U m a) :
    a ∉ G.map CEnt.a := h.toCHeap.not_mem_of_pers ha

theorem CHeapX.cons_odd {p : Nat} (h : CHeapX X U m G Tk) (hp : p % 2 = 1) : CHeapX X U m G (p :: Tk) :=
  ⟨h.toCHeap.cons_odd hp, fun hon => (h.live hon).setT fun e he =>
    Nat.lt_of_lt_of_le ((h.live hon).pos e he) (refs_le_cons _ _ _ _)⟩

theorem CHeapX.incr {g : CEnt} (h : CHeapX X U m G Tk) (hg : g ∈ G) (hs : SameOutside m m' g.a 4) {k : Nat}
    (hk : refs G Tk g.a = k + 1) (hn : BytesVal m' g.a 4 (k + 2)) : CHeapX X U m' G (g.a :: Tk) :=
  ⟨h.toCHeap.incr hg hs hk hn, fun hon => ((h.live hon).dframe (DFrame.ofSameOutside hs)).setT fun e he =>
    Nat.lt_of_lt_of_le ((h.live hon).pos e he) (refs_le_cons _ _ _ _)⟩

theorem CHeapX.perm {Tk' : List Nat} (h : CHeapX X U m G Tk) (hp : Tk.Perm Tk') : CHeapX X U m G Tk' :=
  ⟨h.toCHeap.perm hp, fun hon => (h.live hon).setT fun e he => by
    have := (h.live hon).pos e he
    simpa [refs, hp.count_eq] using this⟩

/-! ## New objects -/

/-- The clauses with a new object `e` older than none of `G`. -/
theorem CLiveX.new {b : Nat} {Lf : List Nat} {e : CEnt} (h : CLiveX b (e.i :: X) m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (he2 : e.a % 2 = 0) (heG : e.a ∉ G.map CEnt.a)
    (hlt : ∀ g ∈ G, g.i < e.i) (hb : e.i < m.objects.size) : CLiveX b X m (e :: G) (e.a :: Tk) := by
  have hno : e.a ∉ (Lf ++ Tk) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl e.a hm with h1 | h1
    · omega
    · exact heG h1
  refine ⟨fun i o hi hbi hf hl hX => ?_, fun g hg => ?_, fun g hg g' hg' hm => ?_, fun g hg => ?_⟩
  · by_cases hie : i = e.i
    · exact ⟨e, List.mem_cons_self, hie.symm⟩
    · obtain ⟨g, hg, hgi⟩ := h.all i o hi hbi hf hl (by simp [hie, hX])
      exact ⟨g, List.mem_cons_of_mem _ hg, hgi⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [refs_cons_self]; omega
    · exact Nat.lt_of_lt_of_le (h.pos g hg) (refs_new G Lf Tk e hws g.a)
  · rcases List.mem_cons.mp hg' with rfl | hgG'
    · exfalso
      rcases List.mem_cons.mp hg with rfl | hg
      · rw [hws] at hm; exact hno (List.mem_append_left _ (List.mem_append_left _ hm))
      · exact hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, hm⟩))
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact hlt g' hgG'
      · exact h.ord g hg g' hgG' hm
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact hb
    · exact h.bound g hg

theorem CHeapX.allocAny {Lf : List Nat} {e : CEnt} (h : CHeapX X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CAny m' e 1) :
    CHeapX X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h.toCHeap.allocAny hcl hN hws hc
  refine ⟨⟨h1, fun hon => ?_⟩, h2, h3⟩
  obtain ⟨on, hpush, -⟩ := hN.objects
  have hl := h.live hon
  have hsz : m'.objects.size = m.objects.size + 1 := by rw [hpush]; simp
  refine CLiveX.new (Lf := Lf) ⟨fun i o hi hb hf hlv hX => ?_, hl.pos, hl.ord, fun g hg => ?_⟩ hcl hws hc.even
    (fun hm => ?_) (fun g hg => by rw [hN.idx]; exact hl.bound g hg) (by rw [hsz, hN.idx]; omega)
  · simp only [List.mem_cons, not_or] at hX
    rw [hpush, Array.getElem?_push, if_neg (by rw [← hN.idx]; exact hX.1)] at hi
    exact hl.all i o hi hb hf hlv hX.2
  · have := hl.bound g hg; omega
  · have hn := h1.nodup
    rw [List.map_cons, List.nodup_cons] at hn
    exact hn.1 hm

theorem CHeapX.alloc {Lf : List Nat} {e : CEnt} (h : CHeapX X U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e) (hws : e.ws = Lf) (hc : CObj m' e 1) :
    CHeapX X (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 :=
  h.allocAny hcl hN hws (Or.inl hc)

theorem CHeapX.allocClo {m'' : MemoryState} {sym : ByteArray} {ar : Nat} {qs : List Pointer} {P : Pointer}
    (h : CHeapX X U m G (qs.map (·.address.toNat) ++ Tk))
    (hcl : CClosed G (qs.map (·.address.toNat) ++ Tk))
    (hal : allocPap m sym ar qs = .ok (m', P)) (hlen : qs.length < 65536)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord cloTag 0 (cloObjOff qs.length))))) = .ok m'') :
    CHeapX X (cloEnt m qs P :: U) m'' (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      CClosed (cloEnt m qs P :: G) (P.address.toNat :: Tk) ∧
      total (cloEnt m qs P :: G) (P.address.toNat :: Tk) =
        total G (qs.map (·.address.toNat) ++ Tk) + 1 := by
  obtain ⟨hN, hc, -⟩ := cloInit_facts hal hlen hs
  exact h.allocAny hcl hN rfl (Or.inr hc)

/-- The heap beyond a fresh region: the live heap objects of the region become exceptions. -/
theorem CHeapX.freshX {X' : List Nat} (h : CHeapX X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hX : ∀ i ∈ X, i ∈ X') (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o →
      m.objects.size ≤ j → o.frame = none → j ∈ X') : CHeapX X' U m' G T := by
  refine ⟨h.toCHeap.fresh hF, fun hon => ?_⟩
  have hl := h.live hon
  refine ⟨fun i o hi hb hf hlv hn => ?_, hl.pos, hl.ord, fun e he => ?_⟩
  · by_cases his : i < m.objects.size
    · have hi' : m.objects[i]? = some m.objects[i] := Array.getElem?_eq_getElem his
      have := hF.objs i _ hi'
      rw [hi] at this; cases this
      exact hl.all i _ hi' hb hf hlv fun hm => hn (hX i hm)
    · exact absurd (hnew i o hi (by omega) hf) hn
  · have := hF.objs e.i _ (Array.getElem?_eq_getElem (hl.bound e he))
    exact (Array.getElem?_eq_some_iff.mp this).1

/-- The heap beyond a fresh region of stack objects. -/
theorem CHeapX.fresh (h : CHeapX X U m G T) {A : Nat} (hF : FreshAbove m m' A)
    (hnew : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
      o.frame ≠ none) : CHeapX X U m' G T :=
  h.freshX hF (fun _ h => h) fun j o hj hs hf => absurd hf (hnew j o hj hs)

/-- An object built outside the counted heap (an exception) enters it. -/
theorem CHeapX.addAny {Lf : List Nat} {e : CEnt} (h : CHeapX (e.i :: X) U m G (Lf ++ Tk))
    (hcl : CClosed G (Lf ++ Tk)) (hws : e.ws = Lf) (hc : CAny m e 1)
    (hU : ∀ g ∈ U, g.a + g.s < e.a ∧ g.i < e.i)
    (huo : ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s) :
    CHeapX X (e :: U) m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  obtain ⟨h1, h2, h3⟩ := h.toCHeap.addAny hcl hws hc
    (fun g hg => ⟨(hU g hg).1, Nat.ne_of_lt (hU g hg).2⟩) huo
  refine ⟨⟨h1, fun hon => (h.live hon).new hcl hws hc.even (fun hm => ?_)
    (fun g hg => (hU g (h.sub g hg)).2) ?_⟩, h2, h3⟩
  · have hn := h1.nodup
    rw [List.map_cons, List.nodup_cons] at hn
    exact hn.1 hm
  · obtain ⟨o, ho, -⟩ := huo
    exact (Array.getElem?_eq_some_iff.mp ho).1

/-- Closedness after `pg_dec`. -/
theorem CClosed.after {G' : List CEnt} {p : Nat} (hcl : CClosed G (p :: Tk)) (hsub : G'.Sublist G)
    (h' : CHeapX X U m' G' Tk) (hGU : ∀ e ∈ G, e ∈ U) : CClosed G' Tk :=
  PureVeir.Proof.CClosed.after hcl hsub h'.toCHeap hGU

theorem CHeapX.scalarAt {D : List Nat} {m₀ : MemoryState} (hv : CountViewD (U.map CEnt.a) D m₀ m)
    (hch : CHeapX X U m G Tk) {g : CEnt} (hg : g ∈ G) {b k v : Nat} (h : ScalarAt m₀ b k v)
    (h1 : g.a + 8 ≤ b) (h2 : b + k ≤ g.a + g.s) : ScalarAt m b k v :=
  PureVeir.Proof.CHeap.scalarAt hv hch.toCHeap hg h h1 h2

end PureVeir.Proof.RcMain.Live
