module

public import PureVeir.Proof.RcReuse.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# How a cell leaves and enters the counted heap with tokens

A cell `g` of the universe that is outside the counted heap is either an exception (`g.i` in `X`, while
a function works on it) or a token (`g` in `K`, between a reset and its reuse).

* `CHeapX.reU`: the entry of such a cell in the universe gets other fields;
* `CHeapX.frameIn`: a store inside such a cell;
* `CHeapX.enter`: an exception enters the heap with its fields;
* `CHeapX.toTok`, `CHeapX.fromTok`: an exception becomes a token, and back;
* `CHeapX.tokObj`: a token enters the heap as an object without fields, so that `pg_dec` frees it;
* (in `Fill.lean`) `reset_mark`: the store `m_other := 0` at the end of a reset: the cell becomes a token;
* (in `Fill.lean`) `fill_step`: the stores of a header and fields: the cell enters the heap as the new object, its value
  is related on a view, and every object of the heap is kept.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable [LiveB] {K : List CEnt} {X : List Nat} {U G G' : List CEnt} {m m' : MemoryState} {T Tk : List Nat}
  {g : CEnt}

theorem CHeapX.frameIn (h : CHeapX K X U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hgK : ∀ k ∈ K, k.a ≠ g.a) {q len : Nat} (hs : SameOutside m m' q len) (hq : g.a ≤ q)
    (hql : q + len ≤ g.a + g.s) : CHeapX K X U m' G T :=
  ⟨h.toCHeap.frameIn hgU hgG hs hq hql, fun k hk =>
    have hk' := h.toks k hk
    have hd := (h.udisj.disj k hk'.mem g hgU (hgK k hk)).2
    ⟨hk'.mem, hk'.ws, hk'.notG, hk'.notX, hk'.obj.of_sameOutside hs (by omega)⟩, h.tnd,
    fun hon => (h.live hon).store hs.objects⟩

theorem CHeapX.reU (h : CHeapX K X U m G T) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hgK : ∀ k ∈ K, k.a ≠ g.a)
    (ys : List Nat) : CHeapX K X (reuseU U g ys) m G T := by
  have hmem : ∀ e ∈ U, e.a ≠ g.a → e ∈ reuseU U g ys := fun e he hne => by
    have := mem_reuseU ys he (g := g); simpa [hne] using this
  refine ⟨⟨h.udisj.of_reuseU g ys, fun e he => hmem e (h.sub e he) (hgG e he), h.nodup, h.obj,
    fun p hp => ?_, fun e he => ?_⟩, fun k hk => ?_, h.tnd, h.live⟩
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (h1.of_reuseU g ys))
  · obtain ⟨e0, he0, ha, hi, hs⟩ := reuseU_mem he
    obtain ⟨o, ho, hb, hos⟩ := h.uobj e0 he0
    exact ⟨o, by rw [hi]; exact ho, by rw [ha]; exact hb, by rw [hs]; exact hos⟩
  · have hk' := h.toks k hk
    exact ⟨hmem k hk'.mem (hgK k hk), hk'.ws, hk'.notG, hk'.notX, hk'.obj⟩

/-- An exception enters the heap with its fields. -/
theorem CHeapX.enter (h : CHeapX K (g.i :: X) U m G (g.ws ++ Tk)) (hcl : CClosed G (g.ws ++ Tk))
    (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a) (hgK : ∀ k ∈ K, k.a ≠ g.a) (hc : CAny m g 1) :
    CHeapX K X U m (g :: G) (g.a :: Tk) ∧ CClosed (g :: G) (g.a :: Tk) ∧
      total (g :: G) (g.a :: Tk) = total G (g.ws ++ Tk) + 1 := by
  have hgG' : g.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨e, he, hea⟩ := List.mem_map.mp hm; exact hgG e he hea
  have heven := hc.even
  have hno : g.a ∉ (g.ws ++ Tk) ++ G.flatMap CEnt.ws := fun hm => by
    rcases hcl g.a hm with h1 | h1
    · omega
    · exact hgG' h1
  have hcount : refs (g :: G) (g.a :: Tk) g.a = 1 := by
    simp only [refs, List.count_cons_self, List.map_cons, List.sum_cons]
    have h1 : g.ws.count g.a = 0 := List.count_eq_zero.mpr fun h =>
      hno (List.mem_append_left _ (List.mem_append_left _ h))
    have h2 : (G.map fun e => e.ws.count g.a).sum = 0 :=
      sum_map_zero fun e he => List.count_eq_zero.mpr fun h =>
        hno (List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, he, h⟩))
    have h3 : Tk.count g.a = 0 := List.count_eq_zero.mpr fun h =>
      hno (List.mem_append_left _ (List.mem_append_right _ h))
    simp only [h1, h2, h3]
  have hcl' : CClosed (g :: G) (g.a :: Tk) := by
    intro p hp
    have hold : p = g.a ∨ p ∈ (g.ws ++ Tk) ++ G.flatMap CEnt.ws := by
      simp only [List.flatMap_cons, List.mem_append, List.mem_cons] at hp ⊢
      rcases hp with (hp | hp) | hp | hp
      · exact .inl hp
      · exact .inr (.inl (.inr hp))
      · exact .inr (.inl (.inl hp))
      · exact .inr (.inr hp)
    rcases hold with rfl | hp
    · exact .inr List.mem_cons_self
    · exact (hcl p hp).imp id (List.mem_cons_of_mem _)
  refine ⟨⟨⟨h.udisj, fun e he => ?_, ?_, fun e he => ?_, fun p hp => ?_, h.uobj⟩, fun k hk => ?_, h.tnd,
    fun hon => (h.live hon).new hcl rfl heven hgG'⟩, hcl', ?_⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact hgU
    · exact h.sub e he
  · rw [List.map_cons, List.nodup_cons]; exact ⟨hgG', h.nodup⟩
  · rcases List.mem_cons.mp he with rfl | he
    · rw [hcount]; exact hc
    · have := refs_reuse G g g.ws Tk (hgG e he)
      rw [show ({ g with ws := g.ws } : CEnt) = g from rfl] at this
      rw [this]; exact h.obj e he
  · exact (hcl' p hp).imp id .inl
  · have hk' := h.toks k hk
    refine ⟨hk'.mem, hk'.ws, fun e he => ?_, fun hm => hk'.notX (List.mem_cons_of_mem _ hm), hk'.obj⟩
    rcases List.mem_cons.mp he with rfl | he
    · exact Ne.symm (hgK k hk)
    · exact hk'.notG e he
  · simp only [total, List.length_cons, List.map_cons, List.sum_cons, List.length_append]; omega

/-- An exception without fields becomes a token. -/
theorem CHeapX.toTok (h : CHeapX K (g.i :: X) U m G T) (hgU : g ∈ U) (hgG : ∀ e ∈ G, e.a ≠ g.a)
    (hgK : ∀ k ∈ K, k.a ≠ g.a) (hX : g.i ∉ X) (hws : g.ws = []) (hc : CObj m g 1) :
    CHeapX (g :: K) X U m G T := by
  refine ⟨h.toCHeap, fun k hk => ?_, ?_, fun hon => (h.live hon).weaken fun i hi => ?_⟩
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨hgU, hws, hgG, hX, hc⟩
    · have hk' := h.toks k hk
      exact ⟨hk'.mem, hk'.ws, hk'.notG, fun hm => hk'.notX (List.mem_cons_of_mem _ hm), hk'.obj⟩
  · rw [List.map_cons, List.nodup_cons]
    exact ⟨fun hm => by obtain ⟨k, hk, hka⟩ := List.mem_map.mp hm; exact hgK k hk hka, h.tnd⟩
  · simp only [List.cons_append, List.map_cons, List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

/-- A token becomes an exception. -/
theorem CHeapX.fromTok (h : CHeapX (g :: K) X U m G T) :
    CHeapX K (g.i :: X) U m G T ∧ ∀ k ∈ K, k.a ≠ g.a := by
  have hg := h.toks g List.mem_cons_self
  have hn := h.tnd
  rw [List.map_cons, List.nodup_cons] at hn
  have hne : ∀ k ∈ K, k.a ≠ g.a := fun k hk he => hn.1 (List.mem_map.mpr ⟨k, hk, he⟩)
  refine ⟨⟨h.toCHeap, fun k hk => ?_, hn.2, fun hon => (h.live hon).weaken fun i hi => ?_⟩, hne⟩
  · have hk' := h.toks k (List.mem_cons_of_mem _ hk)
    refine ⟨hk'.mem, hk'.ws, hk'.notG, fun hm => ?_, hk'.obj⟩
    rcases List.mem_cons.mp hm with hm | hm
    · exact (h.udisj.disj k hk'.mem g hg.mem (hne k hk)).1 hm
    · exact hk'.notX hm
  · simp only [List.cons_append, List.map_cons, List.mem_cons, List.mem_append] at hi ⊢
    rcases hi with h | h | h
    · exact .inr (.inl h)
    · exact .inl h
    · exact .inr (.inr h)

/-- **A token enters the heap as an object without fields**, with the reference of the variable that holds
    it. -/
theorem CHeapX.tokObj (h : CHeapX (g :: K) X U m G Tk) (hcl : CClosed G Tk) :
    CHeapX K X U m (g :: G) (g.a :: Tk) ∧ CClosed (g :: G) (g.a :: Tk) ∧
      total (g :: G) (g.a :: Tk) = total G Tk + 1 := by
  obtain ⟨h', hne⟩ := h.fromTok
  have hg := h.toks g List.mem_cons_self
  have := CHeapX.enter (g := g) (Tk := Tk) (by rw [hg.ws]; exact h') (by rw [hg.ws]; exact hcl) hg.mem
    hg.notG hne (.inl hg.obj)
  rwa [hg.ws, List.nil_append] at this

/-- Closedness of a part of the heap, from references of the whole. -/
theorem CClosed.part (hcl : CClosed G T) (hsub : ∀ e ∈ G', e ∈ G) (h' : CHeapX K X U m G' Tk)
    (hGU : ∀ e ∈ G, e ∈ U) (hT : ∀ p ∈ Tk, p ∈ T ++ G.flatMap CEnt.ws) : CClosed G' Tk := by
  intro q hq
  have hq' : q ∈ T ++ G.flatMap CEnt.ws := by
    rcases List.mem_append.mp hq with hq | hq
    · exact hT q hq
    · obtain ⟨e, he, hqe⟩ := List.mem_flatMap.mp hq
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨e, hsub e he, hqe⟩)
  rcases hcl q hq' with h1 | h1
  · exact .inl h1
  · rcases h'.valid q hq with h2 | h2 | ⟨-, -, -, j, b, s, -, -, -, hU⟩
    · exact .inl h2
    · exact .inr h2
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
      have := (hU e (hGU e he)).2
      have := h'.udisj.size e (hGU e he)
      omega

/-! ## The view across a store of one byte -/

/-- The store of one byte into a live object, done on the view too. -/
theorem view_store8 {C D : List Nat} {m₀ m₁ : MemoryState} {i a s q : Nat} {v : BitVec 8}
    (hv : CountViewD C D m₀ m) (ho : ObjAt m i a s) (hq : a ≤ q) (hqs : q + 1 ≤ a + s) (hq0 : q ≠ 0)
    (hs : m.llvmStore (ptrAt q) (.int 8 (.val v)) = .ok m₁) :
    ∃ m₀', CountViewD C D m₀' m₁ ∧ m₀'.objects = m₀.objects ∧ m₀'.globals = m₀.globals ∧
      ∀ b, b < 2 ^ 64 → (b < a ∨ a + s ≤ b) → m₀'.byte (UInt64.ofNat b) = m₀.byte (UInt64.ofNat b) := by
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := ho
  have hgi : i < m₀.objects.size := by
    have := hv.size; have := (Array.getElem?_eq_some_iff.mp hoi).1; omega
  have hvo := hv.objects i hgi
  rw [hoi] at hvo
  have hko : m₀.objects[i] = o := by
    have h' := Option.some.inj hvo
    unfold killIf at h'
    split at h'
    · rw [h'] at hl; simp at hl
    · exact h'.symm
  obtain ⟨m₀', hs0⟩ := llvmStore_int_ok (m := m₀) (w := 8) (.inl rfl)
    ⟨o, by rw [← hko]; exact Array.getElem_mem hgi, hl, by omega, by omega, by omega⟩ hq0 v
  have h1 := sameOutside_llvmStore hs (by omega) (by omega)
  have h0 := sameOutside_llvmStore hs0 (by omega) (by omega)
  refine ⟨m₀', ⟨by rw [h1.objects, h0.objects, hv.size], fun j hj => ?_, ?_, fun b hb hC => ?_⟩, h0.objects,
    h0.globals, fun b hb hd => h0.bytes b hb (by omega)⟩
  · have key : ∀ (A : Array MemoryObject) (_ : A = m₀.objects) (hj : j < A.size),
        m.objects[j]? = some (killIf D j A[j]) := by
      intro A hA hj; subst hA; exact hv.objects j hj
    rw [h1.objects]; exact key _ h0.objects hj
  · rw [h0.globals, h1.globals, hv.globals]
  · by_cases hbq : b = q
    · subst hbq
      have hvn : v = BitVec.ofNat 8 v.toNat := by simp
      rw [hvn] at hs hs0
      have e1 := llvmStore_int_bytes' (j := 0) (w := 8) (by simp) v.isLt (by omega) hs (by omega)
      have e0 := llvmStore_int_bytes' (j := 0) (w := 8) (by simp) v.isLt (by omega) hs0 (by omega)
      rw [Nat.add_zero] at e1 e0
      rw [e1, e0]
    · rw [h0.bytes b hb (by omega), h1.bytes b hb (by omega)]
      exact hv.bytes b hb hC

end PureVeir.Proof.RcMain.Live.Reu
