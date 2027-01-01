module

public import PureVeir.Proof.ArrMain.View
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The write in place, on the memory and on its view

`StA K U D m₀ m G T`: `m₀` is a view of the memory `m` with the main heap `Reu.CHeapX` (constructor objects, closures,
numbers of any size, arrays, tokens `K`) and the held references `T`.

* `StA.upd`: a change of the elements of an array of count 1 in place, on the memory and on its view;
* `StA.write`, `StA.push`, `StA.pop`: its three cases, for the stores of the interpreter;
* **`write_robj`, `push_robj`**: the array at the same address is related to `arrI (xs.set k vv)`, `arrI (xs ++ [vv])`;
  the old element is a held reference to the old value; every value at another held reference stays related, a number
  of any size included; the tokens and the number of references are kept.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR)

attribute [local instance] rankAny

variable [NumM] [LiveB]

structure StA (K U : List CEnt) (D : List Nat) (m₀ m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  view : CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  heap : Reu.CHeapX K [] U m G T
  closed : CClosed G T

variable {R : RtCtx} {K U G : List CEnt} {D Tk : List Nat} {m₀ m : MemoryState}

/-! ## Stores of words -/

def wptr (a : Nat) : RuntimeValue := .addr (.val (ptrAt a))
def w64 (n : Nat) : RuntimeValue := .int 64 (.val (BitVec.ofNat 64 n))

omit [NumM] [LiveB] in
theorem storep_val {m m' : MemoryState} {a n : Nat} (hn : n < 2 ^ 64) (ha : a + 8 ≤ 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (wptr n) = .ok m') : BytesVal m' a 8 n ∧
      (∀ b, b < 2 ^ 64 → (b < a ∨ a + 8 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      m'.objects = m.objects ∧ m'.globals = m.globals := by
  obtain ⟨h1, h2, -, -⟩ := MemoryState.llvmStore_objects hs
  have hpa : (ptrAt a).address.toNat = a := ptrAt_address (by omega)
  have hsb : storeBytes (wptr n) = 8 := rfl
  refine ⟨⟨by simpa using hn, fun j hj => ?_⟩, fun b hb hd => ?_, h1, h2⟩
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem, ← PureVeir.Proof.ptrAt_add (j := j) (by omega), llvmStore_ptr_bytes hs hj,
      ptrAt_address hn]
  · exact llvmStore_byte_other hs hb (by rw [hpa, hsb]; exact ha) (by rw [hpa, hsb]; exact hd)

omit [NumM] [LiveB] in
theorem store64_val {m m' : MemoryState} {a n : Nat} (hn : n < 2 ^ 64) (ha : a + 8 ≤ 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (w64 n) = .ok m') : BytesVal m' a 8 n ∧
      (∀ b, b < 2 ^ 64 → (b < a ∨ a + 8 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      m'.objects = m.objects ∧ m'.globals = m.globals := by
  obtain ⟨h1, h2, -, -⟩ := MemoryState.llvmStore_objects hs
  have hpa : (ptrAt a).address.toNat = a := ptrAt_address (by omega)
  have hsb : storeBytes (w64 n) = 8 := rfl
  refine ⟨⟨by simpa using hn, fun j hj => ?_⟩, fun b hb hd => ?_, h1, h2⟩
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem]
    exact llvmStore_int_bytes' (w := 64) (by simp) hn (by omega) hs (by omega)
  · exact llvmStore_byte_other hs hb (by rw [hpa, hsb]; exact ha) (by rw [hpa, hsb]; exact hd)

/-! ## The change in place -/

omit [LiveB] in
/-- The capacity word of an array entry, on the view. -/
theorem view_cap {g : CEnt} {n cap : Nat} {ps : List Nat} (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U)
    (hgU : g ∈ U) (hc : CAny m g n) (hobj : ArrObjAt m₀ g.a ps) (hcw : WordAt m (g.a + 16) cap) :
    WordAt m₀ (g.a + 16) cap := by
  have hA := (cArr_ws_view hv hU hgU hc hobj).1
  obtain ⟨cap', -, -, hin, -⟩ := cArr_bounds hA
  unfold arrDataOff at hin
  obtain ⟨-, -, -, -, cap₀, -, hcw₀, -, -⟩ := hobj
  have := PtrAt.unique (view_scalar hv hU hgU hc hcw₀ (by omega) (by omega)) hcw
  subst this; exact hcw₀

/-- The bytes of an array entry are live, on the memory and on the view. -/
theorem StA.live2 (h : StA K U D m₀ m G Tk) {g : CEnt} {n b k : Nat} (hA : CArr m g n) (h1 : g.a ≤ b)
    (h2 : b + k ≤ g.a + g.s) : LiveHolds m b k ∧ LiveHolds m₀ b k := by
  constructor
  · obtain ⟨o, hoi, hl, -, hb, hs, hlt⟩ := hA.obj
    exact ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  · obtain ⟨o, hoi, hl, -, hb, hs, hlt⟩ := Live.Bor.objAt_view h.view hA.obj
    exact ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩

omit [NumM] [LiveB] in
/-- An array object after a change of its elements in place. -/
theorem arrObjAt_upd {m m' : MemoryState} {a cap : Nat} {ps ps' : List Nat} (h : ArrObjAt m a ps)
    (hcw : WordAt m (a + 16) cap) (hle : ps'.length ≤ cap) (ho : m'.objects = m.objects)
    (hb : ∀ b, a ≤ b → b < a + 8 ∨ (a + 16 ≤ b ∧ b < a + 24) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b))
    (hsz : BytesVal m' (a + 8) 8 ps'.length)
    (hel : ∀ k (hk : k < ps'.length), BytesVal m' (a + arrDataOff k) 8 ps'[k]) : ArrObjAt m' a ps' := by
  obtain ⟨hev, h7, h6, -, cap', -, hcw', hhh, -⟩ := h
  have := PtrAt.unique hcw' hcw
  subst this
  have hlt := hhh.lt
  have hh' : HeapHolds m' a (arrDataOff cap') := HeapHolds.of_objects ho hhh
  have hh'' := hh'
  unfold arrDataOff at hlt hh'
  have mv : ∀ {b n w : Nat}, ScalarAt m b n w → a ≤ b → (b + n ≤ a + 8 ∨ (a + 16 ≤ b ∧ b + n ≤ a + 24)) →
      ScalarAt m' b n w :=
    fun h h1 h2 => ScalarAt.of_bytes ho h fun j hj => hb _ (by omega) (by omega)
  refine ⟨hev, mv h7 (by omega) (by omega), mv h6 (by omega) (by omega), ?_, cap', hle,
    mv hcw (by omega) (by omega), hh'', fun k hk => ?_⟩
  · exact ⟨hsz.1, hh'.sub (by omega) (by simp only [leBytes_length]; omega), hsz.2⟩
  · have := hel k hk
    unfold arrDataOff at this ⊢
    exact ⟨this.1, hh'.sub (by omega) (by simp only [leBytes_length]; omega), this.2⟩

/-- **A change of an array of count 1 in place, on the memory and on its view.** -/
theorem StA.upd [HasArr] [CntR R] {g : CEnt} {cap : Nat} {T₁ T₂ ws' : List Nat} {m' m₀' : MemoryState}
    (h : StA K U D m₀ m G (g.a :: T₁)) (hg : g ∈ G) (h1 : refs G (g.a :: T₁) g.a = 1) (hA : CArr m g 1)
    (hcw : WordAt m (g.a + 16) cap) (hle : ws'.length ≤ cap) (hperm : (g.ws ++ T₁).Perm (ws' ++ T₂))
    (hv' : CountViewD (U.map CEnt.a) D m₀' m') (hinv : HeapInv m₀') (hio : InObj g m m') (hio₀ : InObj g m₀ m₀')
    (hb : ∀ b, g.a ≤ b → b < g.a + 8 ∨ (g.a + 16 ≤ b ∧ b < g.a + 24) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b))
    (hsz : BytesVal m' (g.a + 8) 8 ws'.length)
    (hel : ∀ k (hk : k < ws'.length), BytesVal m' (g.a + arrDataOff k) 8 ws'[k]) :
    ∃ (U' G' : List CEnt) (e : CEnt), e ∈ G' ∧ e.a = g.a ∧ e.ws = ws' ∧
      StA K U' D m₀' m' G' (g.a :: T₂) ∧ Keep G T₁ m₀ G' m₀' ∧
      total G' (g.a :: T₂) = total G (g.a :: T₁) ∧
      ∀ (w : IVal) (q : Nat), SVal w → q ∈ g.ws ++ T₁ → RObj R.arrs m₀ w q → RObj R.arrs m₀' w q := by
  have hgU := h.heap.sub g hg
  have hA' : CArr m' { g with ws := ws' } 1 := by
    obtain ⟨cap₁, hcw₁, -, hin, hlt⟩ := cArr_bounds hA
    unfold arrDataOff at hin
    have ha' := arrObjAt_upd hA.arr hcw hle hio.objects hb hsz hel
    refine ⟨hA.ne0, hio.objAt hA.obj, fun j o hj => hA.uniq j o (by rw [← hio.objects]; exact hj),
      hA.count.congr fun j hj => hb _ (by omega) (.inl (by omega)), ha', fun cap' h' => ?_,
      fun j o hj => hA.excl j o (by rw [← hio.objects]; exact hj)⟩
    exact hA.inside cap' (ScalarAt.of_bytes hio.objects.symm h' fun j hj =>
      (hb _ (by omega) (.inr (by omega))).symm)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hg
  obtain ⟨U', hU', hch, hcl, htot⟩ := h.heap.upd1 h.closed h1 hperm hio hA hA'
  obtain ⟨hdet, hT0, hws, hne⟩ := h.heap.toCHeapX.detach h1 (cArr_arrI hA)
  have hsub : ∀ e ∈ s ++ t, e ∈ s ++ g :: t := fun e he =>
    (List.Sublist.append_left (List.sublist_cons_self g t) s).subset he
  have heven := hA.even
  refine ⟨U', _, { g with ws := ws' }, List.mem_cons_self, rfl, rfl, ⟨hU' ▸ hv', hinv, hch, hcl⟩, ?_, htot,
    fun w q hw hq hr => ?_⟩
  · refine (Keep.refl _ T₁ m₀).write h.view h.heap.toCHeapX hgU (Live.Reu.Held.ne_unique heven h1)
      (fun e he hea => List.mem_cons_of_mem _ ?_) hio₀.objects hio₀.globals hio₀.bytes
    rcases List.mem_append.mp he with he | he
    · exact List.mem_append_left _ he
    · rcases List.mem_cons.mp he with rfl | he
      · exact absurd rfl hea
      · exact List.mem_append_right _ he
  · -- a value that another reference holds: the heap without the array
    have hnh : ¬ Held (s ++ t) (g.ws ++ T₁) g.a := fun hh => by
      rcases hh.ref with h2 | h2
      · omega
      · rcases List.mem_append.mp h2 with h2 | h2
        · rcases List.mem_append.mp h2 with h2 | h2
          · exact hws g hg h2
          · exact List.count_eq_zero.mp hT0 h2
        · obtain ⟨e, he, h2⟩ := List.mem_flatMap.mp h2
          exact hws e (hsub e he) h2
    have hcl' := closed_detach h.closed h1
    have hK : Keep (s ++ t) (g.ws ++ T₁) m₀ (s ++ t) m₀' :=
      (Keep.refl _ _ m₀).write h.view hdet hgU hnh (fun e he _ => he) hio₀.objects hio₀.globals hio₀.bytes
    exact robj_keepA h.view hdet hcl' (fun a ha => hcl' a (List.mem_append_left _ ha)) hK hw (.root q hq) hr

/-- The result of a change in place of the array `a` of count 1 with the elements `ws` and the held references `T₁`:
    the array has the elements `ws'`, and `T₂` is held. -/
def UpdR (R : RtCtx) (K G : List CEnt) (m₀ : MemoryState) (D : List Nat) (a : Nat) (ws T₁ ws' T₂ : List Nat)
    (m' : MemoryState) : Prop :=
  ∃ (m₀' : MemoryState) (U' G' : List CEnt) (e : CEnt), e ∈ G' ∧ e.a = a ∧ e.ws = ws' ∧
    StA K U' D m₀' m' G' (a :: T₂) ∧ Keep G T₁ m₀ G' m₀' ∧ ArrObjAt m₀' a ws' ∧
    total G' (a :: T₂) = total G (a :: T₁) ∧
    ∀ (w : IVal) (q : Nat), SVal w → q ∈ ws ++ T₁ → RObj R.arrs m₀ w q → RObj R.arrs m₀' w q

/-- **The store of an element into an array of count 1.** -/
theorem StA.write [HasArr] [CntR R] {g : CEnt} {v k : Nat} (h : StA K U D m₀ m G (g.a :: v :: Tk))
    (hg : g ∈ G) (h1 : refs G (g.a :: v :: Tk) g.a = 1) (hobj : ArrObjAt m₀ g.a g.ws) (hk : k < g.ws.length)
    (hvlt : v < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (g.a + arrDataOff k)) (wptr v) = .ok m' ∧
      UpdR R K G m₀ D g.a g.ws (v :: Tk) (g.ws.set k v) (g.ws[k] :: Tk) m' := by
  have hgU := h.heap.sub g hg
  have hA : CArr m g 1 := h1 ▸ (cArr_ws_view h.view h.heap.udisj hgU (h.heap.obj g hg) hobj).1
  obtain ⟨cap, hcw, hcap, hin, hlt⟩ := cArr_bounds hA
  have hcw₀ := view_cap h.view h.heap.udisj hgU (h.heap.obj g hg) hobj hcw
  unfold arrDataOff at hin
  have h0 := hA.ne0
  have hoff : g.a + arrDataOff k + 8 ≤ g.a + g.s := by unfold arrDataOff; omega
  obtain ⟨hlive, hlive₀⟩ := h.live2 hA (b := g.a + arrDataOff k) (k := 8) (by omega) hoff
  obtain ⟨m', hs⟩ := llvmStore_ptr_ok hlive (by omega) (PureVeir.Proof.ptrAt v)
  obtain ⟨m₀', hs₀⟩ := llvmStore_ptr_ok hlive₀ (by omega) (PureVeir.Proof.ptrAt v)
  have hv' := h.view.store_ptr (by omega) (by omega) hs hs₀
  -- the bytes after the store, on both memories
  have key : ∀ {n n' : MemoryState}, ArrObjAt n g.a g.ws →
      n.llvmStore (ptrAt (g.a + arrDataOff k)) (wptr v) = .ok n' →
      InObj g n n' ∧ (∀ b, g.a ≤ b → b < g.a + 8 ∨ (g.a + 16 ≤ b ∧ b < g.a + 24) →
        n'.byte (UInt64.ofNat b) = n.byte (UInt64.ofNat b)) ∧ BytesVal n' (g.a + 8) 8 (g.ws.set k v).length ∧
      ∀ j (hj : j < (g.ws.set k v).length), BytesVal n' (g.a + arrDataOff j) 8 (g.ws.set k v)[j] := by
    intro n n' ha hs
    obtain ⟨b1, o1, e1, g1⟩ := storep_val hvlt (by omega) hs
    unfold arrDataOff at o1 hoff
    obtain ⟨-, -, -, hsz, -, -, -, -, hel⟩ := ha
    refine ⟨⟨e1, g1, fun b hb hd => o1 b hb (by omega)⟩, fun b hb hd => o1 b (by omega) (by omega), ?_, fun j hj => ?_⟩
    · rw [List.length_set]; exact (BytesVal.of_scalarAt hsz).congr fun j hj => o1 _ (by omega) (by omega)
    · simp only [List.length_set] at hj
      by_cases hjk : j = k
      · subst hjk; simp only [List.getElem_set_self]; exact b1
      · rw [List.getElem_set_ne (Ne.symm hjk)]
        have := hel j hj
        unfold arrDataOff at this ⊢
        exact (BytesVal.of_scalarAt this).congr fun i hi => o1 _ (by omega) (by omega)
  obtain ⟨i1, b1, z1, l1⟩ := key hA.arr hs
  obtain ⟨i2, b2, z2, l2⟩ := key hobj hs₀
  have hle : (g.ws.set k v).length ≤ cap := by simpa using hcap
  obtain ⟨U', G', e, he, hea, hews, h', hK, htot, hvals⟩ := h.upd (R := R) hg h1 hA hcw hle (set_perm hk Tk) hv'
    (HeapInv.of_llvmStore hs₀ h.inv) i1 i2 b1 z1 l1
  exact ⟨m', hs, m₀', U', G', e, he, hea, hews, h', hK, arrObjAt_upd hobj hcw₀ hle i2.objects b2 z2 l2, htot, hvals⟩

/-- **A push in place** into an array of count 1 with room: the new element moves into the array. -/
theorem StA.push [HasArr] [CntR R] {g : CEnt} {v cap : Nat} (h : StA K U D m₀ m G (g.a :: v :: Tk))
    (hg : g ∈ G) (h1 : refs G (g.a :: v :: Tk) g.a = 1) (hobj : ArrObjAt m₀ g.a g.ws)
    (hcw : WordAt m (g.a + 16) cap) (hk : g.ws.length < cap) (hvlt : v < 2 ^ 64) :
    ∃ m1 m', m.llvmStore (ptrAt (g.a + arrDataOff g.ws.length)) (wptr v) = .ok m1 ∧
      m1.llvmStore (ptrAt (g.a + 8)) (w64 (g.ws.length + 1)) = .ok m' ∧
      UpdR R K G m₀ D g.a g.ws (v :: Tk) (g.ws ++ [v]) Tk m' := by
  have hgU := h.heap.sub g hg
  have hA : CArr m g 1 := h1 ▸ (cArr_ws_view h.view h.heap.udisj hgU (h.heap.obj g hg) hobj).1
  obtain ⟨cap', hcw', -, hin, hlt⟩ := cArr_bounds hA
  have := PtrAt.unique hcw' hcw
  subst this
  have hcw₀ := view_cap h.view h.heap.udisj hgU (h.heap.obj g hg) hobj hcw
  unfold arrDataOff at hin
  have h0 := hA.ne0
  have hoff : g.a + arrDataOff g.ws.length + 8 ≤ g.a + g.s := by unfold arrDataOff; omega
  have hoff' : g.a + arrDataOff g.ws.length = g.a + (24 + 8 * g.ws.length) := rfl
  obtain ⟨hlive, hlive₀⟩ := h.live2 hA (b := g.a + arrDataOff g.ws.length) (k := 8) (by omega) hoff
  obtain ⟨hlz, hlz₀⟩ := h.live2 hA (b := g.a + 8) (k := 8) (by omega) (by omega)
  obtain ⟨m1, hs⟩ := llvmStore_ptr_ok hlive (by omega) (PureVeir.Proof.ptrAt v)
  obtain ⟨n1, hs₀⟩ := llvmStore_ptr_ok hlive₀ (by omega) (PureVeir.Proof.ptrAt v)
  obtain ⟨m', ht⟩ := llvmStore_i64_ok (hlz.congr (MemoryState.llvmStore_objects hs).1) (by omega)
    (BitVec.ofNat 64 (g.ws.length + 1))
  obtain ⟨m₀', ht₀⟩ := llvmStore_i64_ok (hlz₀.congr (MemoryState.llvmStore_objects hs₀).1) (by omega)
    (BitVec.ofNat 64 (g.ws.length + 1))
  have hv' := (h.view.store_ptr (by omega) (by omega) hs hs₀).store_int (w := 64) (by simp) (by omega) (by omega)
    ht ht₀
  have key : ∀ {n n' n'' : MemoryState}, ArrObjAt n g.a g.ws →
      n.llvmStore (ptrAt (g.a + arrDataOff g.ws.length)) (wptr v) = .ok n' →
      n'.llvmStore (ptrAt (g.a + 8)) (w64 (g.ws.length + 1)) = .ok n'' →
      InObj g n n'' ∧ (∀ b, g.a ≤ b → b < g.a + 8 ∨ (g.a + 16 ≤ b ∧ b < g.a + 24) →
        n''.byte (UInt64.ofNat b) = n.byte (UInt64.ofNat b)) ∧ BytesVal n'' (g.a + 8) 8 (g.ws ++ [v]).length ∧
      ∀ j (hj : j < (g.ws ++ [v]).length), BytesVal n'' (g.a + arrDataOff j) 8 (g.ws ++ [v])[j] := by
    intro n n' n'' ha hs ht
    obtain ⟨b1, o1, e1, g1⟩ := storep_val hvlt (by omega) hs
    obtain ⟨b2, o2, e2, g2⟩ := store64_val (by omega) (by omega) ht
    obtain ⟨-, -, -, -, -, -, -, -, hel⟩ := ha
    have ho : ∀ b, b < 2 ^ 64 → (b < g.a + 8 ∨ g.a + 16 ≤ b) →
        (b < g.a + (24 + 8 * g.ws.length) ∨ g.a + (24 + 8 * g.ws.length) + 8 ≤ b) →
        n''.byte (UInt64.ofNat b) = n.byte (UInt64.ofNat b) := fun b hb h2 h3 =>
      (o2 b hb (by omega)).trans (o1 b hb h3)
    refine ⟨⟨e2.trans e1, g2.trans g1, fun b hb hd => ho b hb (by omega) (by omega)⟩,
      fun b hb hd => ho b (by omega) (by omega) (by omega), by simpa using b2, fun j hj => ?_⟩
    simp only [List.length_append, List.length_singleton] at hj
    by_cases hjk : j < g.ws.length
    · rw [List.getElem_append_left hjk]
      have := hel j hjk
      unfold arrDataOff at this ⊢
      exact (BytesVal.of_scalarAt this).congr fun i hi => ho _ (by omega) (by omega) (by omega)
    · obtain rfl : j = g.ws.length := by omega
      simp only [List.getElem_concat_length]
      exact b1.congr fun i hi => o2 _ (by omega) (by omega)
  obtain ⟨i1, b1, z1, l1⟩ := key hA.arr hs ht
  obtain ⟨i2, b2, z2, l2⟩ := key hobj hs₀ ht₀
  have hle : (g.ws ++ [v]).length ≤ cap' := by simp only [List.length_append, List.length_singleton]; omega
  obtain ⟨U', G', e, he, hea, hews, h', hK, htot, hvals⟩ := h.upd (R := R) (T₂ := Tk) hg h1 hA hcw hle (by simp) hv'
    (HeapInv.of_llvmStore ht₀ (HeapInv.of_llvmStore hs₀ h.inv)) i1 i2 b1 z1 l1
  exact ⟨m1, m', hs, ht, m₀', U', G', e, he, hea, hews, h', hK,
    arrObjAt_upd hobj hcw₀ hle i2.objects b2 z2 l2, htot, hvals⟩

/-- **The removal of the last element** of an array of count 1: the element becomes a held reference. -/
theorem StA.pop [HasArr] [CntR R] {g : CEnt} (h : StA K U D m₀ m G (g.a :: Tk))
    (hg : g ∈ G) (h1 : refs G (g.a :: Tk) g.a = 1) (hobj : ArrObjAt m₀ g.a g.ws) (hk : g.ws ≠ []) :
    ∃ m', m.llvmStore (ptrAt (g.a + 8)) (w64 (g.ws.length - 1)) = .ok m' ∧
      UpdR R K G m₀ D g.a g.ws Tk g.ws.dropLast (g.ws.getLast hk :: Tk) m' := by
  have hgU := h.heap.sub g hg
  have hA : CArr m g 1 := h1 ▸ (cArr_ws_view h.view h.heap.udisj hgU (h.heap.obj g hg) hobj).1
  obtain ⟨cap, hcw, hcap, hin, hlt⟩ := cArr_bounds hA
  have hcw₀ := view_cap h.view h.heap.udisj hgU (h.heap.obj g hg) hobj hcw
  unfold arrDataOff at hin
  have h0 := hA.ne0
  obtain ⟨hlz, hlz₀⟩ := h.live2 hA (b := g.a + 8) (k := 8) (by omega) (by omega)
  obtain ⟨m', ht⟩ := llvmStore_i64_ok hlz (by omega) (BitVec.ofNat 64 (g.ws.length - 1))
  obtain ⟨m₀', ht₀⟩ := llvmStore_i64_ok hlz₀ (by omega) (BitVec.ofNat 64 (g.ws.length - 1))
  have hv' := h.view.store_int (w := 64) (by simp) (by omega) (by omega) ht ht₀
  have key : ∀ {n n' : MemoryState}, ArrObjAt n g.a g.ws →
      n.llvmStore (ptrAt (g.a + 8)) (w64 (g.ws.length - 1)) = .ok n' →
      InObj g n n' ∧ (∀ b, g.a ≤ b → b < g.a + 8 ∨ (g.a + 16 ≤ b ∧ b < g.a + 24) →
        n'.byte (UInt64.ofNat b) = n.byte (UInt64.ofNat b)) ∧ BytesVal n' (g.a + 8) 8 g.ws.dropLast.length ∧
      ∀ j (hj : j < g.ws.dropLast.length), BytesVal n' (g.a + arrDataOff j) 8 g.ws.dropLast[j] := by
    intro n n' ha ht
    obtain ⟨b2, o2, e2, g2⟩ := store64_val (by omega) (by omega) ht
    obtain ⟨-, -, -, -, -, -, -, -, hel⟩ := ha
    refine ⟨⟨e2, g2, fun b hb hd => o2 b hb (by omega)⟩, fun b hb hd => o2 b (by omega) (by omega),
      by simpa using b2, fun j hj => ?_⟩
    simp only [List.length_dropLast] at hj
    rw [List.getElem_dropLast]
    have := hel j (by omega)
    unfold arrDataOff at this ⊢
    exact (BytesVal.of_scalarAt this).congr fun i hi => o2 _ (by omega) (by omega)
  obtain ⟨i1, b1, z1, l1⟩ := key hA.arr ht
  obtain ⟨i2, b2, z2, l2⟩ := key hobj ht₀
  have hle : g.ws.dropLast.length ≤ cap := by simp only [List.length_dropLast]; omega
  have hp : (g.ws ++ Tk).Perm (g.ws.dropLast ++ g.ws.getLast hk :: Tk) := by
    have e : (g.ws.dropLast ++ [g.ws.getLast hk]) ++ Tk = g.ws ++ Tk := by rw [List.dropLast_concat_getLast hk]
    rw [← e]; simp
  obtain ⟨U', G', e, he, hea, hews, h', hK, htot, hvals⟩ := h.upd (R := R) hg h1 hA hcw hle hp hv'
    (HeapInv.of_llvmStore ht₀ h.inv) i1 i2 b1 z1 l1
  exact ⟨m', ht, m₀', U', G', e, he, hea, hews, h', hK, arrObjAt_upd hobj hcw₀ hle i2.objects b2 z2 l2, htot, hvals⟩

/-! ## The statements on values -/

/-- **An array value at a reference**: its object is an array entry of the heap. -/
theorem StA.arr (h : StA K U D m₀ m G Tk) {va : IVal} {xs : List IVal} {a : Nat} (hx : arrOfI? va = some xs)
    (hr : RObj R.arrs m₀ va a) (hp : a % 2 = 1 ∨ a ∈ Tk ++ G.flatMap CEnt.ws) :
    ∃ g ∈ G, g.a = a ∧ ArrObjAt m₀ g.a g.ws ∧ RXL R encL noInt m₀ xs g.ws ∧ CArr m g (refs G Tk g.a) := by
  obtain ⟨ps, ho, hl⟩ := rx_arr_inv (E := encL) hx (arrs_iff.mp hr)
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ((h.closed a (hp.resolve_left (by have := ho.1; omega))).resolve_left
    (by have := ho.1; omega))
  obtain ⟨hA, rfl⟩ := cArr_ws_view h.view h.heap.udisj (h.heap.sub g hg) (h.heap.obj g hg) ho
  exact ⟨g, hg, rfl, ho, hl, hA⟩

/-- **The trial lemma: `Array.set` in place on the main heap.** The array `xs` at `a` and the value `vv` at `v` are
    owned, the count word of the array is 1, and the index is in bounds. The store succeeds; the array at the same
    address is `xs.set k vv`; the old element is an owned reference to the old value; what the callers hold (`Tk`) is
    kept with its values; the tokens `K` and the number of references are kept. The heap has constructor objects,
    closures, numbers of any size and arrays, in any nesting. -/
theorem write_robj [HasArr] [CntR R] {va vv : IVal} {xs : List IVal} {a v k : Nat}
    (h : StA K U D m₀ m G (a :: v :: Tk)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a)
    (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (hvlt : v < 2 ^ 64) (hk : k < xs.length)
    (hc : BytesVal m a 4 1) :
    ∃ m', m.llvmStore (ptrAt (a + arrDataOff k)) (wptr v) = .ok m' ∧
      ∃ (m₀' : MemoryState) (U' G' : List CEnt) (old : Nat),
        PtrAt m (a + arrDataOff k) old ∧ StA K U' D m₀' m' G' (a :: old :: Tk) ∧ Keep G Tk m₀ G' m₀' ∧
        RObj R.arrs m₀' (Impure.arrI (xs.set k vv)) a ∧ RObj R.arrs m₀' xs[k] old ∧
        total G' (a :: old :: Tk) = total G (a :: v :: Tk) ∧
        ∀ w q, SVal w → q ∈ Tk → RObj R.arrs m₀ w q → RObj R.arrs m₀' w q := by
  obtain ⟨g, hg, rfl, hobj, hxs, hA⟩ := h.arr hx ha (.inr (by simp))
  have h1 : refs G (g.a :: v :: Tk) g.a = 1 := BytesVal.unique_le4 (by omega) hA.count hc
  have hl := hxs.length
  have hkw : k < g.ws.length := hl ▸ hk
  have hrx := (SVals_iff xs).mp (sVals_arr hx hsa)
  obtain ⟨m', hs, m₀', U', G', e, -, -, -, h', hK, hobj', htot, hvals⟩ := h.write (R := R) hg h1 hobj hkw hvlt
  have hel : ∀ j (h2 : j < xs.length) (h3 : j < g.ws.length), RObj R.arrs m₀' xs[j] g.ws[j] := fun j h2 h3 =>
    hvals _ _ (hrx _ (List.getElem_mem h2)) (List.mem_append_left _ (List.getElem_mem h3))
      (arrs_iff.mpr ((rxl_iff.mp hxs).2 j h2 h3))
  refine ⟨m', hs, m₀', U', G', g.ws[k], hA.arr.2.2.2.2.elim fun _ h => h.2.2.2 k hkw, h',
    hK.mono_T fun a ha => List.mem_cons_of_mem _ ha, ?_, hel k hk hkw, htot, fun w q hw hq =>
      hvals w q hw (List.mem_append_right _ (List.mem_cons_of_mem _ hq))⟩
  exact arrs_iff.mpr (.arr (arrOfI?_arrI _) hobj' (rxl_set (rxl_iff.mpr ⟨hl, fun j h2 h3 =>
    arrs_iff.mp (hel j h2 h3)⟩) k (arrs_iff.mp (hvals _ _ hsv (List.mem_append_right _ List.mem_cons_self) hv))))

/-- **`Array.push` in place on the main heap**, for an array of count 1 with room. -/
theorem push_robj [HasArr] [CntR R] {va vv : IVal} {xs : List IVal} {a v cap : Nat}
    (h : StA K U D m₀ m G (a :: v :: Tk)) (hx : arrOfI? va = some xs) (ha : RObj R.arrs m₀ va a)
    (hv : RObj R.arrs m₀ vv v) (hsa : SVal va) (hsv : SVal vv) (hvlt : v < 2 ^ 64)
    (hcw : WordAt m (a + 16) cap) (hroom : xs.length < cap) (hc : BytesVal m a 4 1) :
    ∃ m1 m', m.llvmStore (ptrAt (a + arrDataOff xs.length)) (wptr v) = .ok m1 ∧
      m1.llvmStore (ptrAt (a + 8)) (w64 (xs.length + 1)) = .ok m' ∧
      ∃ (m₀' : MemoryState) (U' G' : List CEnt), StA K U' D m₀' m' G' (a :: Tk) ∧ Keep G Tk m₀ G' m₀' ∧
        RObj R.arrs m₀' (Impure.arrI (xs ++ [vv])) a ∧ total G' (a :: Tk) = total G (a :: v :: Tk) := by
  obtain ⟨g, hg, rfl, hobj, hxs, hA⟩ := h.arr hx ha (.inr (by simp))
  have h1 : refs G (g.a :: v :: Tk) g.a = 1 := BytesVal.unique_le4 (by omega) hA.count hc
  have hl := hxs.length
  have hrx := (SVals_iff xs).mp (sVals_arr hx hsa)
  rw [hl] at hroom ⊢
  obtain ⟨m1, m', hs1, hs2, m₀', U', G', e, -, -, -, h', hK, hobj', htot, hvals⟩ :=
    h.push (R := R) hg h1 hobj hcw hroom hvlt
  refine ⟨m1, m', hs1, hs2, m₀', U', G', h', hK.mono_T fun a ha => List.mem_cons_of_mem _ ha, ?_, htot⟩
  refine arrs_iff.mpr (.arr (arrOfI?_arrI _) hobj' (rxl_iff.mpr ⟨by simp [hl], fun j h2 h3 => ?_⟩))
  simp only [List.length_append, List.length_singleton] at h2 h3
  by_cases hj : j < xs.length
  · rw [List.getElem_append_left hj, List.getElem_append_left (by omega)]
    exact arrs_iff.mp (hvals _ _ (hrx _ (List.getElem_mem hj))
      (List.mem_append_left _ (List.getElem_mem (by omega))) (arrs_iff.mpr ((rxl_iff.mp hxs).2 j hj (by omega))))
  · obtain rfl : j = xs.length := by omega
    rw [List.getElem_concat_length rfl, List.getElem_concat_length hl]
    exact arrs_iff.mp (hvals _ _ hsv (List.mem_append_right _ List.mem_cons_self) hv)

end PureVeir.Proof.RcMain.Free.Arr
