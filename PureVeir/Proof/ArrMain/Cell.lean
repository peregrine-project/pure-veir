module

public import PureVeir.Proof.ArrMain.DecLoop
public import PureVeir.Proof.RcFrontR.Fill
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# A new array until its last slot is written

A new array is live, but it is no object of the heap while a slot is not written. It is a cell: an entry `e` of the
universe that is an exception, as an object between a reset and a reuse. Its field `ws` has the elements that it will get.

* `Cell K X U D m₀ m G T e`: the state, on the memory `m` and its view `m₀`;
* `cell_new`: the allocation; `Cell.store`: the store of a word in the cell; `Cell.frame`: a call that changes counts and
  liveness of other objects (`pg_inc`, `pg_dec`, `pg_free`);
* `Hdr`, `Slots`: the header and the first elements;
* **`Cell.enter`**: with all its elements the cell is an array of the heap with count 1.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR)

attribute [local instance] rankAny

/-! ## Words -/

/-- The value `v` is stored as the word `n`. -/
structure IsWord (v : RuntimeValue) (n : Nat) : Prop where
  bytes : storeBytes v = 8
  ok : ∀ {m : MemoryState} {b : Nat}, LiveHolds m b 8 → b ≠ 0 → ∃ m', m.llvmStore (ptrAt b) v = .ok m'
  val : ∀ {m m' : MemoryState} {b : Nat}, b + 8 ≤ 2 ^ 64 → m.llvmStore (ptrAt b) v = .ok m' →
    BytesVal m' b 8 n ∧ SameOutside m m' b 8

theorem isWord_ptr {p : Nat} (h : p < 2 ^ 64) : IsWord (wptr p) p :=
  ⟨rfl, fun hl h0 => llvmStore_ptr_ok hl h0 _, fun ha hs =>
    have ⟨h1, h2, h3, h4⟩ := storep_val h ha hs; ⟨h1, h3, h4, h2⟩⟩

theorem isWord_64 {n : Nat} (h : n < 2 ^ 64) : IsWord (w64 n) n :=
  ⟨rfl, fun hl h0 => llvmStore_i64_ok hl h0 _, fun ha hs =>
    have ⟨h1, h2, h3, h4⟩ := store64_val h ha hs; ⟨h1, h3, h4, h2⟩⟩

/-! ## The state -/

variable [NumM] [LiveB]

/-- **The cell `e` beside the heap**: a live heap object of its own, in the universe and not in the heap. -/
structure Cell (K : List CEnt) (X : List Nat) (U : List CEnt) (D : List Nat) (m₀ m : MemoryState) (G : List CEnt)
    (T : List Nat) (e : CEnt) : Prop where
  view : CountViewD (U.map CEnt.a) D m₀ m
  inv : HeapInv m₀
  heap : Reu.CHeapX K (e.i :: X) U m G T
  closed : CClosed G T
  mem : e ∈ U
  out : ∀ g ∈ G, g.a ≠ e.a
  even : e.a % 2 = 0
  ne0 : e.a ≠ 0
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat

variable {K U G : List CEnt} {X D T : List Nat} {m₀ m m' : MemoryState} {e : CEnt}

theorem Cell.lt (h : Cell K X U D m₀ m G T e) : e.a + e.s < 2 ^ 64 := objAt_lt h.obj

/-- The tokens are other cells. -/
theorem Cell.outK (h : Cell K X U D m₀ m G T e) : ∀ k ∈ K, k.a ≠ e.a := fun k hk he => by
  have ht := h.heap.toks k hk
  have := h.heap.udisj.eq_of_a ht.mem h.mem he
  exact ht.notX (this ▸ List.mem_cons_self)

/-- **A store of a word in the cell.** -/
theorem Cell.store (h : Cell K X U D m₀ m G T e) {v : RuntimeValue} {n d : Nat} (hw : IsWord v n) (hd : d + 8 ≤ e.s) :
    ∃ m', m.llvmStore (ptrAt (e.a + d)) v = .ok m' ∧ BytesVal m' (e.a + d) 8 n ∧ SameOutside m m' (e.a + d) 8 ∧
      ∃ m₀', Cell K X U D m₀' m' G T e ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := h.lt
  have h0 := h.ne0
  have hlive : ∀ {n : MemoryState}, ObjAt n e.i e.a e.s → LiveHolds n (e.a + d) 8 := fun ⟨o, hoi, hl, _, hb, hs, _⟩ =>
    ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  obtain ⟨m', hs⟩ := hw.ok (hlive h.obj) (by omega)
  obtain ⟨m₀', hs₀⟩ := hw.ok (hlive (Live.Bor.objAt_view h.view h.obj)) (by omega)
  obtain ⟨hb, hso⟩ := hw.val (by omega) hs
  obtain ⟨hb₀, hso₀⟩ := hw.val (by omega) hs₀
  have hv' := h.view.store (by omega) (by rw [hw.bytes]; omega) hs hs₀ fun i hi => by
    rw [hw.bytes] at hi
    rw [hb.2 i (by simpa using hi), hb₀.2 i (by simpa using hi)]
  obtain ⟨o, hoi, ho⟩ := h.obj
  refine ⟨m', hs, hb, hso, m₀', ⟨hv', HeapInv.of_llvmStore hs₀ h.inv,
    h.heap.frameIn h.mem h.out h.outK hso (Nat.le_add_right _ _) (by omega), h.closed, h.mem, h.out, h.even, h.ne0,
    ⟨o, by rw [hso.objects]; exact hoi, ho⟩, fun j o hj => h.uniq j o (by rw [← hso.objects]; exact hj),
    fun j o hj => h.excl j o (by rw [← hso.objects]; exact hj)⟩, ?_⟩
  exact (Keep.refl G _ m₀).write h.view h.heap.toCHeapX h.mem (h.heap.out_held h.mem h.even h.out) (fun _ he _ => he)
    hso₀.objects hso₀.globals fun b hb hd => hso₀.bytes b hb (by omega)

/-- **A call beside the cell** that changes counts and liveness of other objects `F` of the universe. -/
theorem Cell.frame (h : Cell K X U D m₀ m G T e) {F G' : List CEnt} {T' : List Nat} (hf : DFrame F m m')
    (hF : ∀ f ∈ F, f ∈ U ∧ f.a ≠ e.a) (hsub : ∀ g ∈ G', g ∈ G) (hh : Reu.CHeapX K (e.i :: X) U m' G' T')
    (hcl : CClosed G' T') :
    (∃ D', Cell K X U D' m₀ m' G' T' e) ∧
      ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v := by
  have hlt := h.lt
  have hsep : ∀ f ∈ F, Sep e f := fun f hfF => h.heap.udisj.disj e h.mem f (hF f hfF).1 (Ne.symm (hF f hfF).2)
  obtain ⟨D', hv⟩ := hf.view h.view fun f hfF => (hF f hfF).1
  refine ⟨⟨D', hv, h.inv, hh, hcl, h.mem, fun g hg => h.out g (hsub g hg), h.even, h.ne0,
    hf.objAt h.obj fun f hfF => (hsep f hfF).1 _ (self_mem_idxs e), PureVeir.Proof.DFrame.objUniq hf h.uniq,
    PureVeir.Proof.DFrame.excl hf h.excl⟩, fun b k v h1 h2 hb => hf.byteVal hb (by omega) fun f hfF => ?_⟩
  have := (hsep f hfF).2
  have := h.heap.udisj.size f (hF f hfF).1
  omega

/-- The bytes of the cell past the count are the same on the view. -/
theorem Cell.viewVal (h : Cell K X U D m₀ m G T e) {b k v : Nat} (h1 : e.a + 6 ≤ b) (h2 : b + k ≤ e.a + e.s)
    (hb : BytesVal m b k v) : ScalarAt m₀ b k v := by
  have hlt := h.lt
  refine (Live.Bor.objAt_view h.view h.obj).scalarAt (by omega) h2 (hb.congr fun j hj => ?_)
  exact h.view.bytes _ (by omega) fun c hc => by have := h.heap.udisj.rcAvoid h.mem h1 h2 c hc; omega

/-! ## The allocation -/

/-- **The allocation of a cell**, whose elements will be `ws`. -/
theorem cell_new (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hh : Reu.CHeapX K X U m G T)
    (hcl : CClosed G T) {s : Nat} {P : Pointer} (hs : s < 2 ^ 64) (h24 : 24 ≤ s) {ws : List Nat}
    (hws : ∀ w ∈ ws, w < 2 ^ 64) (ha : m.alloc (UInt64.ofNat s) none = .ok (m', P)) :
    ∃ D' m₀', Cell K X (⟨P.address.toNat, ws, m.objects.size, s⟩ :: U) D' m₀' m' G T
        ⟨P.address.toNat, ws, m.objects.size, s⟩ ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  obtain ⟨hm, hlt, hpast, h16, h64k⟩ := alloc_ok ha
  rw [UInt64.toNat_ofNat_of_lt' hs] at hm hlt
  generalize hoe : (⟨P.address, s, true, none⟩ : MemoryObject) = o at hm
  have hob : o.base.toNat = P.address.toNat := by rw [← hoe]
  have hos : o.size = s := by rw [← hoe]
  have hol : o.live = true := by rw [← hoe]
  have hof : o.frame = none := by rw [← hoe]
  let e : CEnt := ⟨P.address.toNat, ws, m.objects.size, s⟩
  have hn : arrI e = none := arrI_none hws
  have hmo : m'.objects = m.objects.push o := by rw [hm]
  have hnew : m'.objects[m.objects.size]? = some o := by rw [hmo]; exact Array.getElem?_push_size
  have hold : ∀ (j : Nat) (o' : MemoryObject), m'.objects[j]? = some o' → j ≠ m.objects.size →
      m.objects[j]? = some o' := fun j o' hj hne => by
    rwa [hmo, Array.getElem?_push, ite_eq_right hne] at hj
  have hF : FreshAbove m m' P.address.toNat := by
    refine ⟨hpast, fun j o' hj => ?_, fun j o' hj hjs => ?_, fun b _ => by rw [hm]; rfl⟩
    · have hjl := (Array.getElem?_eq_some_iff.mp hj).1
      rw [hmo, Array.getElem?_push, ite_eq_right (by omega)]; exact hj
    · by_cases hje : j = m.objects.size
      · subst hje; rw [hnew] at hj; cases hj; omega
      · have := (Array.getElem?_eq_some_iff.mp (hold j o' hj hje)).1; omega
  have hbel := hh.toCHeapX.below hpast
  have hne : ∀ g ∈ U, g.a ≠ e.a := fun g hg => by
    have := (hbel g hg).1; show g.a ≠ P.address.toNat; omega
  have h1 := hh.freshX (X' := e.i :: X) hF (fun i hi => List.mem_cons_of_mem _ hi)
    (fun i hi => (List.mem_cons.mp hi).elim (fun h => .inr (Nat.le_of_eq h.symm)) .inl) fun j o' hj hjs _ _ => by
      have := (Array.getElem?_eq_some_iff.mp hj).1
      rw [hmo, Array.size_push] at this
      exact List.mem_cons.mpr (.inl (show j = m.objects.size by omega))
  -- the universe with the cell
  have hud : UDisj (e :: U) := by
    refine ⟨?_, fun g hg => ?_, fun g hg g' hg' hne' => ?_, fun hal g hg hgn => ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact hne g hg hga, hh.udisj.nodup⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · show 8 ≤ s; omega
      · exact hh.udisj.size g hg
    · have key : ∀ g ∈ U, Sep g e := fun g hg => by
        have := hbel g hg
        refine ⟨fun i hi hi' => ?_, .inl (show g.a + g.s ≤ P.address.toNat by omega)⟩
        rw [idxs_of_none hn, List.mem_singleton] at hi'
        have h3 := this.2 i hi
        have h4 : i = m.objects.size := hi'
        omega
      rcases List.mem_cons.mp hg with hge | hgU <;> rcases List.mem_cons.mp hg' with hge' | hgU'
      · exact absurd (by rw [hge, hge']) hne'
      · rw [hge]; have := key g' hgU'
        exact ⟨fun i hi hi' => this.1 i hi' hi, this.2.symm⟩
      · rw [hge']; exact key g hgU
      · exact hh.udisj.disj g hgU g' hgU' hne'
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact h16
      · exact hh.udisj.al hal g hg hgn
  have hch : Reu.CHeapX K (e.i :: X) (e :: U) m' G T := by
    refine ⟨⟨hud, fun g hg => List.mem_cons_of_mem _ (h1.sub g hg), h1.nodup, h1.obj, fun p hp => ?_, fun g hg => ?_,
      fun g hg => ?_, h1.live⟩, fun k hk => ?_, h1.tnd⟩
    · exact (hcl p hp).elim .inl fun h => .inr (.inl h)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨o, hnew, hob, hos⟩
      · exact h1.uobj g hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · intro i hi
        rw [idxs_of_none hn, List.mem_singleton] at hi
        rw [hi, hmo, Array.size_push]; exact Nat.lt_succ_self _
      · exact h1.uidx g hg
    · have hk := h1.toks k hk
      exact ⟨List.mem_cons_of_mem _ hk.mem, hk.ws, hk.notG, hk.notX, hk.obj⟩
  -- the view with the new object
  have hv1 := hv.push o
  have hal₀ : AllocAt m₀ s { m₀ with objects := m₀.objects.push o } P := by
    refine ⟨by rw [← hoe], hlt, fun o' ho' _ => .inl ?_, by omega, h64k⟩
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp ho'
    have h2 := hpast _ (Array.mem_of_getElem? (hv.objects i hi))
    unfold killIf at h2
    split at h2 <;> exact Nat.le_of_lt h2
  obtain ⟨hext, hinv'⟩ := extends_allocAt hinv hal₀
  rw [← hm] at hv1
  refine ⟨_, _, ⟨⟨hv1.size, hv1.objects, hv1.globals, fun b hb hC =>
      hv1.bytes b hb fun c hc => hC c (List.mem_cons_of_mem _ hc)⟩, hinv', hch, hcl,
    List.mem_cons_self, fun g hg => hne g (hh.sub g hg), ?_, ?_, ⟨o, hnew, hol, hof, hob, hos, hlt⟩,
    fun j o' hj hb hf hl hs' => ?_, fun j o' hj hji _ => .inl ?_⟩,
    (Keep.refl G _ m₀).ext hv (fun g hg => ⟨_, hh.obj g hg⟩) hext⟩
  · show P.address.toNat % 2 = 0; omega
  · show P.address.toNat ≠ 0; omega
  · by_cases hje : j = m.objects.size
    · exact hje
    · have h2 := hpast o' (Array.mem_of_getElem? (hold j o' hj hje))
      have h3 : o'.base.toNat = P.address.toNat := hb
      omega
  · exact Nat.le_of_lt (hpast o' (Array.mem_of_getElem? (hold j o' hj hji)))

/-! ## The contents -/

/-- The header of the cell: count 1, tag 246, the size `n` and the capacity `cap`. -/
structure Hdr (m : MemoryState) (e : CEnt) (n cap : Nat) : Prop where
  count : BytesVal m e.a 4 1
  other : BytesVal m (e.a + 6) 1 0
  tag : BytesVal m (e.a + 7) 1 246
  size : BytesVal m (e.a + 8) 8 n
  capa : BytesVal m (e.a + 16) 8 cap
  len : e.s = arrDataOff cap

/-- The first `j` elements are written. -/
def Slots (m : MemoryState) (e : CEnt) (j : Nat) : Prop :=
  ∀ k (hk : k < e.ws.length), k < j → BytesVal m (e.a + arrDataOff k) 8 e.ws[k]

omit [NumM] [LiveB] in
/-- The bytes of the header word of a new array. -/
theorem hdr_bytes {a : Nat} (h : BytesVal m a 8 arrHdr1) :
    BytesVal m a 4 1 ∧ BytesVal m (a + 6) 1 0 ∧ BytesVal m (a + 7) 1 246 := by
  have hb : ∀ j, j < 8 → m.byte (UInt64.ofNat (a + j)) = ⟨UInt8.ofNat (arrHdr1 / 2 ^ (8 * j)), 0⟩ := fun j hj => by
    have := h.2 j (by simpa using hj)
    rwa [leBytes_getElem] at this
  refine ⟨⟨by decide, fun j hj => ?_⟩, ⟨by decide, fun j hj => ?_⟩, ⟨by decide, fun j hj => ?_⟩⟩ <;>
    simp only [leBytes_length] at hj <;> rw [leBytes_getElem]
  · rw [hb j (by omega)]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  · obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hb 6 (by omega)]; rfl
  · obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hb 7 (by omega)]; rfl

/-- **The three stores of the header.** -/
theorem Cell.header (h : Cell K X U D m₀ m G T e) {n cap : Nat} (hn : n < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hs : e.s = arrDataOff cap) :
    ∃ m1 m2 m3, m.llvmStore (ptrAt e.a) (w64 arrHdr1) = .ok m1 ∧ m1.llvmStore (ptrAt (e.a + 8)) (w64 n) = .ok m2 ∧
      m2.llvmStore (ptrAt (e.a + 16)) (w64 cap) = .ok m3 ∧ Hdr m3 e n cap ∧ InObj e m m3 ∧
      ∃ m₀', Cell K X U D m₀' m3 G T e ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := h.lt
  have hs' : e.s = 24 + 8 * cap := hs
  obtain ⟨m1, e1, b1, s1, n1, c1, k1⟩ := h.store (d := 0) (isWord_64 (n := arrHdr1) (by decide)) (by omega)
  obtain ⟨m2, e2, b2, s2, n2, c2, k2⟩ := c1.store (d := 8) (isWord_64 hn) (by omega)
  obtain ⟨m3, e3, b3, s3, n3, c3, k3⟩ := c2.store (d := 16) (isWord_64 hcap) (by omega)
  have b1' := (b1.of_sameOutside s2 (by omega) (by omega)).of_sameOutside s3 (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := hdr_bytes b1'
  exact ⟨m1, m2, m3, e1, e2, e3, ⟨h1, h2, h3, b2.of_sameOutside s3 (by omega) (by omega), b3, hs⟩,
    ⟨s3.objects.trans (s2.objects.trans s1.objects), s3.globals.trans (s2.globals.trans s1.globals), fun b hb hd =>
      (s3.bytes b hb (by omega)).trans ((s2.bytes b hb (by omega)).trans (s1.bytes b hb (by omega)))⟩, n3, c3,
    (k1.trans k2 fun _ h => h).trans k3 fun _ h => h⟩

omit [NumM] [LiveB] in
/-- The header and the elements across a change that keeps the bytes of the cell. -/
theorem Hdr.move {n cap j : Nat} (hh : Hdr m e n cap) (hl : e.ws.length ≤ cap) (hs : Slots m e j)
    (hb : ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v) :
    Hdr m' e n cap ∧ Slots m' e j := by
  have hlen : e.s = 24 + 8 * cap := hh.len
  refine ⟨⟨hb _ _ _ (by omega) (by omega) hh.count, hb _ _ _ (by omega) (by omega) hh.other,
    hb _ _ _ (by omega) (by omega) hh.tag, hb _ _ _ (by omega) (by omega) hh.size,
    hb _ _ _ (by omega) (by omega) hh.capa, hh.len⟩, fun k hk hj => hb _ _ _ ?_ ?_ (hs k hk hj)⟩ <;>
    unfold arrDataOff <;> omega

/-- **The store of the next element.** -/
theorem Cell.slot (h : Cell K X U D m₀ m G T e) {n cap j : Nat} (hh : Hdr m e n cap) (hl : e.ws.length ≤ cap)
    (hs : Slots m e j) (hj : j < e.ws.length) (hw : e.ws[j] < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt (e.a + arrDataOff j)) (wptr e.ws[j]) = .ok m' ∧ Hdr m' e n cap ∧ Slots m' e (j + 1) ∧
      InObj e m m' ∧ ∃ m₀', Cell K X U D m₀' m' G T e ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := h.lt
  have hlen : e.s = 24 + 8 * cap := hh.len
  have hoff : ∀ k, arrDataOff k = 24 + 8 * k := fun _ => rfl
  obtain ⟨m', e1, b1, s1, n1, c1, k1⟩ := h.store (d := arrDataOff j) (isWord_ptr hw) (by rw [hoff]; omega)
  rw [hoff] at s1
  refine ⟨m', e1, ⟨hh.count.of_sameOutside s1 (by omega) (by omega), hh.other.of_sameOutside s1 (by omega) (by omega),
    hh.tag.of_sameOutside s1 (by omega) (by omega), hh.size.of_sameOutside s1 (by omega) (by omega),
    hh.capa.of_sameOutside s1 (by omega) (by omega), hh.len⟩, fun k hk hkj => ?_,
    ⟨s1.objects, s1.globals, fun b hb hd => s1.bytes b hb (by omega)⟩, n1, c1, k1⟩
  by_cases hkj' : k = j
  · subst hkj'; exact b1
  · exact (hs k hk (by omega)).of_sameOutside s1 (by rw [hoff]; omega) (by rw [hoff]; omega)

/-- **The cell with all its elements enters the heap**: its elements were held references, and now the array is one. -/
theorem Cell.enter [HasArr] {Tk : List Nat} {cap : Nat} (h : Cell K X U D m₀ m G (e.ws ++ Tk) e)
    (hh : Hdr m e e.ws.length cap) (hl : e.ws.length ≤ cap) (hs : Slots m e e.ws.length) :
    Reu.CHeapX K X U m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧ CArr m e 1 ∧ ArrObjAt m₀ e.a e.ws ∧
      total (e :: G) (e.a :: Tk) = total G (e.ws ++ Tk) + 1 := by
  have hlt := h.lt
  have hlen : e.s = 24 + 8 * cap := hh.len
  have hoff : ∀ k, arrDataOff k = 24 + 8 * k := fun _ => rfl
  have mk : ∀ {n : MemoryState}, ObjAt n e.i e.a e.s → (∀ b k v, e.a + 6 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v →
      ScalarAt n b k v) → ArrObjAt n e.a e.ws := fun ho hv =>
    ⟨h.even, hv _ _ _ (by omega) (by omega) hh.tag, hv _ _ _ (by omega) (by omega) hh.other,
      hv _ _ _ (by omega) (by omega) hh.size, cap, hl, hv _ _ _ (by omega) (by omega) hh.capa,
      ho.heapHolds (Nat.le_refl _) (by rw [hoff]; omega),
      fun k hk => hv _ _ _ (by rw [hoff]; omega) (by rw [hoff]; omega) (hs k hk hk)⟩
  have ha := mk h.obj fun b k v h1 h2 hb => h.obj.scalarAt (by omega) h2 hb
  have ha₀ := mk (Live.Bor.objAt_view h.view h.obj) fun b k v h1 h2 hb => h.viewVal h1 h2 hb
  have hc : CArr m e 1 := ⟨h.ne0, h.obj, h.uniq, hh.count, ha, fun cap' h' => by
    have := PtrAt.unique h' (h.obj.scalarAt (by omega) (by omega) hh.capa)
    subst this; rw [hlen, hoff]; exact Nat.le_refl _, h.excl⟩
  obtain ⟨h1, h2⟩ := CHeapX.enterA (e := e) (U' := U) (m' := m) h.heap.toCHeapX h.closed rfl (cArr_any hc) h.heap.udisj
    h.mem h.heap.sub (fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact h.out g hg hga)
    (fun _ _ _ c => c) h.heap.uobj h.heap.uidx (fun _ _ hi _ => hi)
  refine ⟨⟨h1, fun k hk => ?_, h.heap.tnd⟩, h2, hc, ha₀, total_new G e.ws Tk e rfl (cArr_arrI hc)⟩
  have ht := h.heap.toks k hk
  refine ⟨ht.mem, ht.ws, fun g hg => ?_, fun hm => ht.notX (List.mem_cons_of_mem _ hm), ht.obj⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact (h.outK k hk).symm
  · exact ht.notG g hg

end PureVeir.Proof.RcMain.Free.Arr
