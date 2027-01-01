module

public import PureVeir.Proof.EmitReal.Models
public import PureVeir.Proof.ReuseInv.Avoid

/-!
# `Unreached` from the reference counts

The models of the array updates (`ArrUpdX`, `Models.lean`) give the frame `ExtendsX T` of an
update in place under `Unreached R E I T M a`: no value related at a held reference of `T`
depends on the bytes of the array object at `a`. This file derives it from the reference counts,
following the allocation fast-path argument (`ReuseInv/Avoid.lean`: `CReach`, `CReach.ne_unique`,
`RObj_frameP`) and F-ARRAY's `StoreRC.lean` (`unique_unreached`, `updRt_frame`), at the layout of
`RX` (constructor objects, closures, array objects, number and integer objects):

* `CoverX R I M G P`: the counted objects `G` (the allocation fast-path entries `CEnt`: address, index of
  the memory object, size, the words of its object fields) cover the addresses `P`: an address of
  `P` is a box or the base of an entry; `P` is closed under the entries' field words; the object
  of an entry has the entry's base and size and every other memory object is disjoint from it
  (the owned-only `excl`); the field words that `RX` reads in a constructor object, a closure or an array
  object at an entry are among the entry's words; the number and integer objects of the
  representations are local to their entries.
* `rx_frame_cover`: a value with its scalar fields inside its objects (`XVal`) related at an
  address of `P` stays related in every memory that differs from `M` only inside an object based
  at an address that no entry of `P` has (`InPlaceAt`), for encodings whose decoded elements of an
  `XVal` value are `XVal`.
* `unreached_of_counts`: **with `P` the addresses reachable from `T` (`CReach G T`), an object
  with one reference, held by the running code, is `Unreached`** (`CReach.ne_unique`).

The cover is a hypothesis: the owned-only counted heap `CHeap` has constructor objects and closures, not
array objects, so the link from `CHeap` to `CoverX` for arrays (an array entry `CArr` of the
counted heap) is open. `coverX_boxes` shows it satisfiable (the empty cover of boxes).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The counted objects `G` cover the addresses `P`** (for the relation `RX` at the value
    context `R` and the integer representation `I`, in the memory `M`). -/
structure CoverX (R : RtCtx) (I : IntRep) (M : MemoryState) (G : List CEnt) (P : Nat → Prop) :
    Prop where
  valid : ∀ a, P a → a % 2 = 1 ∨ a ∈ G.map CEnt.a
  ws : ∀ e ∈ G, P e.a → ∀ q ∈ e.ws, P q
  obj : ∀ e ∈ G, 0 < e.s ∧
    ∃ o : MemoryObject, M.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s
  excl : ∀ e ∈ G, ∀ (j : Nat) (o : MemoryObject), M.objects[j]? = some o → j ≠ e.i →
    0 < o.size → o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat
  ctorWs : ∀ e ∈ G, ∀ (c n j q : Nat), HeaderAt M e.a c n → j < n →
    PtrAt M (e.a + 8 + 8 * j) q → q ∈ e.ws
  cloWs : ∀ e ∈ G, ∀ (nf j q : Nat), HeaderAt M e.a cloTag 0 → HalfAt M (e.a + cloNumFixedOff) nf →
    j < nf → PtrAt M (e.a + 24 + 8 * j) q → q ∈ e.ws
  arrWs : ∀ e ∈ G, ∀ ps, ArrObjAt M e.a ps → ∀ p ∈ ps, p ∈ e.ws
  natLocal : ∀ e ∈ G, ∀ (n : Nat) (m : MemoryState), m.objects = M.objects →
    m.globals = M.globals →
    (∀ b, e.a ≤ b → b < e.a + e.s → m.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b)) →
    R.nat.At M e.a n → R.nat.At m e.a n
  intLocal : ∀ (a : Nat) (z : Int), P a → I.At M a z → ∃ e ∈ G, e.a = a ∧
    ∀ m : MemoryState, m.objects = M.objects → m.globals = M.globals →
    (∀ b, e.a ≤ b → b < e.a + e.s → m.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b)) →
    I.At m a z

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {M m : MemoryState} {G : List CEnt}
  {P : Nat → Prop}

theorem array_mem_getElem? {α : Type} {xs : Array α} {x : α} (h : x ∈ xs) :
    ∃ j : Nat, xs[j]? = some x := by
  obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp h
  exact ⟨j, by simp [hj]⟩

/-- A read that starts inside an entry's object ends inside it. -/
theorem CoverX.read_in (H : CoverX R I M G P) {e : CEnt} (he : e ∈ G) {y k : Nat}
    (hy2 : y < e.a + e.s) (hh : HeapHolds M y k) : y + k ≤ e.a + e.s := by
  obtain ⟨o, ho, -, -, hb, hk, -⟩ := hh
  obtain ⟨j, hj⟩ := array_mem_getElem? ho
  obtain ⟨-, oe, hoe, hbe, hse⟩ := H.obj e he
  by_cases hji : j = e.i
  · subst hji
    rw [hoe] at hj
    cases hj
    omega
  · rcases Nat.eq_zero_or_pos k with hk0 | hk0
    · omega
    · have := H.excl e he j o hj hji (by omega)
      omega

/-- The bytes of an entry's object are kept by a change inside an object based elsewhere. -/
theorem CoverX.keep_byte (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat} (hs : InPlaceAt M m g)
    {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {b : Nat} (hb1 : e.a ≤ b) (hb2 : b < e.a + e.s) :
    m.byte (UInt64.ofNat b) = M.byte (UInt64.ofNat b) := by
  obtain ⟨-, oe, hoe, hbe, hse⟩ := H.obj e he
  have hlt : oe.base.toNat + oe.size < 2 ^ 64 :=
    (hinv.2 oe (Array.mem_of_getElem? hoe)).1
  have hb64 : (UInt64.ofNat b).toNat = b := UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 2 ^ 64 := rfl; omega)
  apply Classical.byContradiction
  intro hc
  obtain ⟨o, ho, hog, h1, h2⟩ := hs.bytes (UInt64.ofNat b) hc
  rw [hb64] at h1 h2
  obtain ⟨j, hj⟩ := array_mem_getElem? ho
  by_cases hji : j = e.i
  · subst hji
    rw [hoe] at hj
    cases hj
    omega
  · have := H.excl e he j o hj hji (by omega)
    omega

/-- A scalar read inside an entry's object is kept. -/
theorem CoverX.scalar_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {y k w : Nat}
    (hy1 : e.a ≤ y) (hy2 : y < e.a + e.s) (h : ScalarAt M y k w) : ScalarAt m y k w := by
  have hin := H.read_in he hy2 h.2.1
  rw [leBytes_length] at hin
  exact ScalarAt.of_bytes hs.objects h fun j hj => H.keep_byte hinv hs he hne (by omega) (by omega)

/-- A scalar read that ends inside an entry's object is kept (a read of no byte included). -/
theorem CoverX.scalar_keep_le (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {y k w : Nat}
    (hy1 : e.a ≤ y) (hy2 : y + k ≤ e.a + e.s) (h : ScalarAt M y k w) : ScalarAt m y k w := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ScalarAt.of_bytes hs.objects h fun j hj => absurd hj (by omega)
  · exact H.scalar_keep hinv hs he hne hy1 (by omega) h

theorem CoverX.header_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {t o : Nat}
    (h : HeaderAt M e.a t o) : HeaderAt m e.a t o :=
  ⟨h.1, h.2.1, H.scalar_keep hinv hs he hne (Nat.le_refl _) (by have := (H.obj e he).1; omega)
    h.2.2.1, h.2.2.2⟩

/-- The address of an object that `P` reaches and that is not a box is an entry's. -/
theorem CoverX.entry (H : CoverX R I M G P) {a : Nat} (hP : P a) (hev : a % 2 = 0) :
    ∃ e ∈ G, e.a = a := by
  rcases H.valid a hP with h | h
  · omega
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
    exact ⟨e, he, rfl⟩

theorem CoverX.nat_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) (hg : ∀ e ∈ G, P e.a → e.a ≠ g) {a n : Nat} (hP : P a)
    (h : NatObj R.nat M a n) : NatObj R.nat m a n := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · obtain ⟨e, he, rfl⟩ := H.entry hP (R.nat.tag h2).2.1
    exact .inr ⟨h1, H.natLocal e he n m hs.objects hs.globals
      (fun b hb1 hb2 => H.keep_byte hinv hs he (hg e he hP) hb1 hb2) h2⟩

theorem CoverX.int_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) (hg : ∀ e ∈ G, P e.a → e.a ≠ g) {a : Nat} {z : Int} (hP : P a)
    (h : IntObj I M a z) : IntObj I m a z := by
  rcases h with h | ⟨h1, h2⟩
  · exact .inl h
  · obtain ⟨e, he, rfl, hl⟩ := H.intLocal a z hP h2
    exact .inr ⟨h1, hl m hs.objects hs.globals
      (fun b hb1 hb2 => H.keep_byte hinv hs he (hg e he hP) hb1 hb2)⟩

theorem CoverX.arr_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {ps : List Nat}
    (h : ArrObjAt M e.a ps) : ArrObjAt m e.a ps := by
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hc, hhh, hel⟩ := h
  have hpos := (H.obj e he).1
  have hin := H.read_in he (by omega) hhh
  unfold arrDataOff at hin
  refine ⟨hev, H.scalar_keep hinv hs he hne (by omega) (by omega) h7,
    H.scalar_keep hinv hs he hne (by omega) (by omega) h6,
    H.scalar_keep hinv hs he hne (by omega) (by omega) hsz, cap, hcap,
    H.scalar_keep hinv hs he hne (by omega) (by omega) hc, hhh.of_objects hs.objects,
    fun k hk => H.scalar_keep hinv hs he hne (by unfold arrDataOff; omega)
      (by unfold arrDataOff; omega) (hel k hk)⟩

theorem CoverX.byt_keep (H : CoverX R I M G P) (hinv : HeapInv M) {g : Nat}
    (hs : InPlaceAt M m g) {e : CEnt} (he : e ∈ G) (hne : e.a ≠ g) {bs : List Nat}
    (h : ByteObjAt M e.a bs) : ByteObjAt m e.a bs := by
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hc, hhh, hel⟩ := h
  have hpos := (H.obj e he).1
  have hin := H.read_in he (by omega) hhh
  exact ⟨hev, H.scalar_keep hinv hs he hne (by omega) (by omega) h7,
    H.scalar_keep hinv hs he hne (by omega) (by omega) h6,
    H.scalar_keep hinv hs he hne (by omega) (by omega) hsz, cap, hcap,
    H.scalar_keep hinv hs he hne (by omega) (by omega) hc, hhh.of_objects hs.objects,
    fun k hk => H.scalar_keep hinv hs he hne (by omega) (by omega) (hel k hk)⟩

/-- **The frame lemma of `RX` over a cover**: a value related at an address of `P` stays related
    in a memory that differs from `M` only inside an object based at `g`, when no entry of `P`
    is based at `g`. -/
theorem rx_frame_cover (H : CoverX R I M G P) (hinv : HeapInv M)
    (hE : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs) {g : Nat} (hs : InPlaceAt M m g)
    (hg : ∀ e ∈ G, P e.a → e.a ≠ g) :
    ∀ (v : IVal) (a : Nat), RX R E I M v a → P a → XVal R v → RX R E I m v a := by
  intro v a h
  induction h using RX.rec
      (motive_2 := fun vs y _ => (∀ j q, j < vs.length → PtrAt M (y + 8 * j) q →
        P q ∧ PtrAt m (y + 8 * j) q) → XVals R vs → RXF R E I m vs y)
      (motive_3 := fun vs ps _ => (∀ p ∈ ps, P p) → XVals R vs → RXL R E I m vs ps) with
  | arr hv hobj _ ih =>
    intro hP hX
    obtain ⟨e, he, rfl⟩ := H.entry hP hobj.1
    exact .arr hv (H.arr_keep hinv hs he (hg e he hP) hobj)
      (ih (fun p hp => H.ws e he hP p (H.arrWs e he _ hobj p hp)) (hE _ _ hv hX))
  | int h1 h2 h3 => exact fun hP _ => .int h1 h2 (H.int_keep hinv hs hg hP h3)
  | byt h1 h2 h3 h4 =>
    intro hP _
    obtain ⟨e, he, rfl⟩ := H.entry hP h4.1
    exact .byt h1 h2 h3 (H.byt_keep hinv hs he (hg e he hP) h4)
  | erased h1 h2 => exact fun _ _ => .erased h1 h2
  | num h1 h2 => exact fun hP _ => .num h1 (H.nat_keep hinv hs hg hP h2)
  | ctorBox h1 h2 h3 h4 h5 h6 => exact fun _ _ => .ctorBox h1 h2 h3 h4 h5 h6
  | @ctor i os sc a h1 hhd hhh hlen _ hsc hfd ih =>
    intro hP hX
    obtain ⟨hscin, hXos⟩ := hX
    obtain ⟨e, he, rfl⟩ := H.entry hP hhd.2.2.2
    have hne := hg e he hP
    have hpos := (H.obj e he).1
    have hin := H.read_in he (by omega) hhh
    unfold ctorBytes at hin
    refine .ctor h1 (H.header_keep hinv hs he hne hhd) (hhh.of_objects hs.objects) hlen
      (ih (fun j q hj hq => ?_) hXos) (fun key v hk => ?_) hfd
    · unfold ctorObjOff at hq ⊢
      rw [show e.a + (8 + 8 * 0) + 8 * j = e.a + 8 + 8 * j by omega] at hq ⊢
      exact ⟨H.ws e he hP q (H.ctorWs e he _ _ j q hhd (by omega) hq),
        H.scalar_keep hinv hs he hne (by omega) (by omega) hq⟩
    · have hlt := hscin key v hk
      unfold ctorBytes at hlt
      exact H.scalar_keep_le hinv hs he hne (by unfold scalarOff ctorScalarOff; split <;> omega)
        (by omega) (hsc key v hk)
  | @pap f us a h1 hcl _ hlt ih =>
    intro hP hX
    obtain ⟨hhd, ⟨fp, hfp, hgl⟩, har, hnf, hhh⟩ := hcl
    obtain ⟨e, he, rfl⟩ := H.entry hP hhd.2.2.2
    have hne := hg e he hP
    have hpos := (H.obj e he).1
    have hin := H.read_in he (by omega) hhh
    have e8 : cloFunOff = 8 := rfl
    have e16 : cloArityOff = 16 := rfl
    have e18 : cloNumFixedOff = 18 := rfl
    unfold cloObjOff at hin
    refine .pap h1 ⟨H.header_keep hinv hs he hne hhd,
      ⟨fp, H.scalar_keep hinv hs he hne (by omega) (by omega) hfp,
        by rw [globalAt_of_objects hs.objects hs.globals]; exact hgl⟩,
      H.scalar_keep hinv hs he hne (by omega) (by omega) har,
      H.scalar_keep hinv hs he hne (by omega) (by omega) hnf, hhh.of_objects hs.objects⟩
      (ih (fun j q hj hq => ?_) hX) hlt
    unfold cloObjOff at hq ⊢
    rw [show e.a + (24 + 8 * 0) + 8 * j = e.a + 24 + 8 * j by omega] at hq ⊢
    exact ⟨H.ws e he hP q (H.cloWs e he _ j q hhd hnf (by omega) hq),
      H.scalar_keep hinv hs he hne (by omega) (by omega) hq⟩
  | fnil => exact .fnil
  | @fcons v vs y q hp _ _ ih1 ih2 =>
    rename_i hw hX
    obtain ⟨hPq, hp'⟩ := hw 0 q (by simp) (by simpa using hp)
    refine .fcons (by simpa using hp') (ih1 hPq hX.1) (ih2 (fun j q' hj hq' => ?_) hX.2)
    have := hw (j + 1) q' (by simp; omega)
      (by rw [show y + 8 * (j + 1) = y + 8 + 8 * j by omega]; exact hq')
    rw [show y + 8 * (j + 1) = y + 8 + 8 * j by omega] at this
    exact this
  | lnil => exact .lnil
  | lcons _ _ ih1 ih2 =>
    rename_i hw hX
    exact .lcons (ih1 (hw _ (by simp)) hX.1) (ih2 (fun p hp => hw p (by simp [hp])) hX.2)

/-- **`Unreached` from the reference counts**: on a cover of the addresses reachable from the
    callers' references `T`, an object `g` with one reference (`refs G (L ++ T) g.a = 1`), held by
    the running code (`g.a ∈ L`), is unreached from `T`: no value related at a reference of `T`
    depends on its bytes. -/
theorem unreached_of_counts {T L : List Nat} {g : CEnt} (H : CoverX R I M G (CReach G T))
    (hinv : HeapInv M) (hE : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs)
    (h1 : refs G (L ++ T) g.a = 1) (hL : g.a ∈ L) :
    Unreached R E I T M g.a := by
  intro m hs v b hb hx hv
  exact rx_frame_cover H hinv hE hs (fun e _ hP => CReach.ne_unique h1 hL hP) v b hv (.root hb) hx

/-- **The cover is satisfiable**: the empty cover of the boxes, for an integer representation
    whose objects have even addresses (as Lean's runtime objects). -/
theorem coverX_boxes (R : RtCtx) (I : IntRep) (M : MemoryState)
    (hI : ∀ (m : MemoryState) (a : Nat) (z : Int), I.At m a z → a % 2 = 0) :
    CoverX R I M [] fun a => a % 2 = 1 where
  valid _ h := .inl h
  ws _ h := absurd h List.not_mem_nil
  obj _ h := absurd h List.not_mem_nil
  excl _ h := absurd h List.not_mem_nil
  ctorWs _ h := absurd h List.not_mem_nil
  cloWs _ h := absurd h List.not_mem_nil
  arrWs _ h := absurd h List.not_mem_nil
  natLocal _ h := absurd h List.not_mem_nil
  intLocal a z hP h := absurd (hI M a z h) (by omega)

end

end PureVeir.Proof
