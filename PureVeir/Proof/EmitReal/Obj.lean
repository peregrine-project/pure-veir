module

public import PureVeir.Proof.ArrayIntRt

/-!
# The runtime's array and integer objects in the value relation

Pass B (lean-to-lambdabox, the realised-operation development) calls a realised `Array` or `Int` operation as
`fap name xs` on its own λpure encodings: an array is a constructor value `Array.mk □ l` of a list
spine, an integer a constructor value `Int.ofNat n` or `Int.negSucc n`. The emitted program calls
Lean's runtime (`lean.h`) for these operations, so at run time an array is a `lean_array_object`
and an integer an `Int` word. This file states that correspondence.

* `ArrObjAt m a ps`: the object at `a` is an array object (`lean.h`, `lean_array_object`): header
  with `m_tag = 246` (`LeanArray`) and `m_other = 0` (`lean_set_st_header`; the count `m_rc` is
  not fixed), `m_size = ps.length` at offset 8, `m_capacity ≥ m_size` at offset 16, the element
  words `ps` from offset 24, and the object holds `24 + 8·m_capacity` bytes.
* `IntObj I m a z`: the word `a` is Lean's representation of the integer `z` (64-bit `lean.h`):
  for `-2^31 ≤ z < 2^31` the box `lean_box((unsigned) z)`, `2·(z mod 2^32) + 1`; otherwise an
  object of the abstract representation `I` (an `mpz` object, as `NatRep` for numbers).
* `REnc`: the encodings, a parameter, because they are pass B's (lean-to-lambdabox): `arr v` the
  elements of `v` when `v` encodes an array, `int v` the integer when `v` encodes one.
* `RX R E I m v a` (with `RXF` for the fields of an object and `RXL` for the elements of an array):
  `RObj` extended by the two cases; a value that the encodings decode is related only through its
  case (`REnc.Plain` in the other cases).

`RX.mono`: the relation survives an extension of the memory. `rx_none_iff`: with the empty
encodings `REnc.none` the relation is `RObj`, so `RX` is a conservative extension of the relation
without encodings.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-! ## The array object -/

/-- `LeanArray` (`lean.h`). -/
def arrTag : Nat := 246

/-- The byte offset of the element `k` of an array object (`m_data`). -/
def arrDataOff (k : Nat) : Nat := 24 + 8 * k

/-- The object at `a` is an array object whose element words are `ps`. -/
def ArrObjAt (m : MemoryState) (a : Nat) (ps : List Nat) : Prop :=
  a % 2 = 0 ∧ ScalarAt m (a + 7) 1 arrTag ∧ ScalarAt m (a + 6) 1 0 ∧
    WordAt m (a + 8) ps.length ∧
    ∃ cap, ps.length ≤ cap ∧ WordAt m (a + 16) cap ∧ HeapHolds m a (arrDataOff cap) ∧
      ∀ k (h : k < ps.length), PtrAt m (a + arrDataOff k) ps[k]

theorem ArrObjAt.mono {m m' : MemoryState} (he : Extends m m') {a : Nat} {ps : List Nat}
    (h : ArrObjAt m a ps) : ArrObjAt m' a ps := by
  obtain ⟨h0, h1, h2, h3, cap, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1.mono he, h2.mono he, h3.mono he, cap, h4, h5.mono he, h6.mono he,
    fun k hk => (h7 k hk).mono he⟩

/-- The concrete layout is an `ArrRep` of the compiler front end's array models (`ArrayIntRt.lean`). -/
def arrRepC : ArrRep := ⟨ArrObjAt, fun he h => ArrObjAt.mono he h⟩

/-! ## The byte array object -/

/-- `LeanScalarArray` (`lean.h`). -/
def bytTag : Nat := 248

/-- The object at `a` is a byte array with the bytes `bs`: the header with the tag 248, the length at 8, the capacity in
    bytes at 16, the bytes from 24. A byte that is stored is below 256, so `bs` is too (`ByteObjAt.lt`). The functions of
    the module make no capacity above `2 ^ 32` (`arrMax` doubled), so a length and the sum of two lengths fit in a word. -/
def ByteObjAt (m : MemoryState) (a : Nat) (bs : List Nat) : Prop :=
  a % 2 = 0 ∧ ScalarAt m (a + 7) 1 bytTag ∧ ScalarAt m (a + 6) 1 0 ∧
    WordAt m (a + 8) bs.length ∧
    ∃ cap, (bs.length ≤ cap ∧ cap ≤ 2 ^ 32) ∧ WordAt m (a + 16) cap ∧ HeapHolds m a (24 + cap) ∧
      ∀ k (h : k < bs.length), ScalarAt m (a + 24 + k) 1 bs[k]

theorem ByteObjAt.mono {m m' : MemoryState} (he : Extends m m') {a : Nat} {bs : List Nat}
    (h : ByteObjAt m a bs) : ByteObjAt m' a bs := by
  obtain ⟨h0, h1, h2, h3, cap, h4, h5, h6, h7⟩ := h
  exact ⟨h0, h1.mono he, h2.mono he, h3.mono he, cap, h4, h5.mono he, h6.mono he,
    fun k hk => (h7 k hk).mono he⟩

theorem ByteObjAt.lt {m : MemoryState} {a : Nat} {bs : List Nat} (h : ByteObjAt m a bs) : ∀ b ∈ bs, b < 256 := by
  obtain ⟨-, -, -, -, -, -, -, -, h7⟩ := h
  intro b hb
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
  simpa using (h7 k hk).1

/-! ## The integer word -/

/-- The integers that Lean's 64-bit runtime keeps in a box (`LEAN_MIN_SMALL_INT`,
    `LEAN_MAX_SMALL_INT`). -/
def SmallInt (z : Int) : Prop := -2 ^ 31 ≤ z ∧ z < 2 ^ 31

instance (z : Int) : Decidable (SmallInt z) := inferInstanceAs (Decidable (_ ∧ _))

/-- The box of a small integer: `lean_box((unsigned) z)`. -/
def intBoxWord (z : Int) : Nat := 2 * (z % 2 ^ 32).toNat + 1

/-- The word `a` represents the integer `z`: a box for a small integer, else an object of `I`. -/
def IntObj (I : IntRep) (m : MemoryState) (a : Nat) (z : Int) : Prop :=
  (SmallInt z ∧ a = intBoxWord z) ∨ (¬ SmallInt z ∧ I.At m a z)

theorem IntObj.mono {I : IntRep} {m m' : MemoryState} (he : Extends m m') {a : Nat} {z : Int}
    (h : IntObj I m a z) : IntObj I m' a z :=
  h.imp id fun h => ⟨h.1, I.mono he h.2⟩

/-- The box of a small integer determines it. -/
theorem intBoxWord_inj {y z : Int} (hy : SmallInt y) (hz : SmallInt z)
    (h : intBoxWord y = intBoxWord z) : y = z := by
  unfold intBoxWord at h
  unfold SmallInt at hy hz
  omega

/-! ## The encodings and the relation -/

/-- The encodings of arrays and integers among λpure values (pass B's, a parameter). -/
structure REnc where
  /-- The elements of a value that encodes an array. -/
  arr : IVal → Option (List IVal)
  /-- The integer of a value that encodes one. -/
  int : IVal → Option Int
  /-- The bytes of a value that encodes a byte array. -/
  byt : IVal → Option (List Nat) := fun _ => Option.none

/-- No encoding: every value is plain. -/
def REnc.none : REnc := { arr := fun _ => Option.none, int := fun _ => Option.none }

/-- A value that encodes neither an array nor an integer nor a byte array. -/
def REnc.Plain (E : REnc) (v : IVal) : Prop :=
  E.arr v = Option.none ∧ E.int v = Option.none ∧ E.byt v = Option.none

theorem REnc.plain_none (v : IVal) : REnc.none.Plain v := ⟨rfl, rfl, rfl⟩

mutual
/-- The value `v` is realised by the object word `a`: `RObj` with the array and integer cases. -/
inductive RX (R : RtCtx) (E : REnc) (I : IntRep) (m : MemoryState) : IVal → Nat → Prop
  /-- An array: an array object whose elements realise the decoded elements. -/
  | arr {v : IVal} {xs : List IVal} {ps : List Nat} {a : Nat} :
      E.arr v = some xs → ArrObjAt m a ps → RXL R E I m xs ps → RX R E I m v a
  /-- An integer: its word. -/
  | int {v : IVal} {z : Int} {a : Nat} :
      E.arr v = Option.none → E.int v = some z → IntObj I m a z → RX R E I m v a
  /-- A byte array: a byte array object with the decoded bytes. -/
  | byt {v : IVal} {bs : List Nat} {a : Nat} :
      E.arr v = Option.none → E.int v = Option.none → E.byt v = some bs → ByteObjAt m a bs → RX R E I m v a
  | erased {a : Nat} : E.Plain .erased → a = boxWord 0 → RX R E I m .erased a
  | num {n a : Nat} : E.Plain (.num n) → NatObj R.nat m a n → RX R E I m (.num n) a
  /-- A constructor without fields: its box. -/
  | ctorBox {i : CtorInfo} {a : Nat} : E.Plain (.ctor i [] []) → i.size = 0 → i.usize = 0 →
      i.ssize = 0 → i.cidx < 2 ^ 63 → a = boxWord i.cidx → RX R E I m (.ctor i [] []) a
  /-- A constructor object. -/
  | ctor {i : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {a : Nat} :
      E.Plain (.ctor i os sc) → HeaderAt m a i.cidx i.size →
      HeapHolds m a (ctorBytes i.size i.usize i.ssize) → os.length = i.size →
      RXF R E I m os (a + ctorObjOff 0) → ScalarsAt R m a i sc → ctorHasFields i = true →
      RX R E I m (.ctor i os sc) a
  /-- A closure. -/
  | pap {f : Lean.Name} {us : List IVal} {a : Nat} : E.Plain (.pap f us) →
      ClosureAt m a (R.cloSym f) (R.arity f) us.length → RXF R E I m us (a + cloObjOff 0) →
      us.length < R.arity f → RX R E I m (.pap f us) a

/-- The values are realised by the words stored in consecutive words from an address. -/
inductive RXF (R : RtCtx) (E : REnc) (I : IntRep) (m : MemoryState) : List IVal → Nat → Prop
  | fnil {a : Nat} : RXF R E I m [] a
  | fcons {v : IVal} {vs : List IVal} {a q : Nat} : PtrAt m a q → RX R E I m v q →
      RXF R E I m vs (a + 8) → RXF R E I m (v :: vs) a

/-- The values are realised by the words of a list (the elements of an array object). -/
inductive RXL (R : RtCtx) (E : REnc) (I : IntRep) (m : MemoryState) : List IVal → List Nat → Prop
  | lnil : RXL R E I m [] []
  | lcons {v : IVal} {vs : List IVal} {p : Nat} {ps : List Nat} : RX R E I m v p →
      RXL R E I m vs ps → RXL R E I m (v :: vs) (p :: ps)
end

/-! ## Monotonicity under extension -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {m m' : MemoryState}

theorem RX.mono_all (he : Extends m m') :
    (∀ v a, RX R E I m v a → RX R E I m' v a) ∧
    (∀ vs a, RXF R E I m vs a → RXF R E I m' vs a) ∧
    (∀ vs ps, RXL R E I m vs ps → RXL R E I m' vs ps) := by
  refine ⟨fun v a h => ?_, fun vs a h => ?_, fun vs ps h => ?_⟩
  · induction h using RX.rec (motive_2 := fun vs a _ => RXF R E I m' vs a)
      (motive_3 := fun vs ps _ => RXL R E I m' vs ps) with
    | arr hv ha _ ih => exact .arr hv (ha.mono he) ih
    | int h1 h2 h3 => exact .int h1 h2 (h3.mono he)
    | byt h1 h2 h3 h4 => exact .byt h1 h2 h3 (h4.mono he)
    | erased h1 h2 => exact .erased h1 h2
    | num h1 h2 => exact .num h1 (h2.mono he)
    | ctorBox h1 h2 h3 h4 h5 h6 => exact .ctorBox h1 h2 h3 h4 h5 h6
    | ctor h1 h2 h3 h4 _ h6 h7 ih => exact .ctor h1 (h2.mono he) (h3.mono he) h4 ih (h6.mono he) h7
    | pap h1 h2 _ h4 ih => exact .pap h1 (h2.mono he) ih h4
    | fnil => exact .fnil
    | fcons hp _ _ ih1 ih2 => exact .fcons (hp.mono he) ih1 ih2
    | lnil => exact .lnil
    | lcons _ _ ih1 ih2 => exact .lcons ih1 ih2
  · induction h using RXF.rec (motive_1 := fun v a _ => RX R E I m' v a)
      (motive_3 := fun vs ps _ => RXL R E I m' vs ps) with
    | arr hv ha _ ih => exact .arr hv (ha.mono he) ih
    | int h1 h2 h3 => exact .int h1 h2 (h3.mono he)
    | byt h1 h2 h3 h4 => exact .byt h1 h2 h3 (h4.mono he)
    | erased h1 h2 => exact .erased h1 h2
    | num h1 h2 => exact .num h1 (h2.mono he)
    | ctorBox h1 h2 h3 h4 h5 h6 => exact .ctorBox h1 h2 h3 h4 h5 h6
    | ctor h1 h2 h3 h4 _ h6 h7 ih => exact .ctor h1 (h2.mono he) (h3.mono he) h4 ih (h6.mono he) h7
    | pap h1 h2 _ h4 ih => exact .pap h1 (h2.mono he) ih h4
    | fnil => exact .fnil
    | fcons hp _ _ ih1 ih2 => exact .fcons (hp.mono he) ih1 ih2
    | lnil => exact .lnil
    | lcons _ _ ih1 ih2 => exact .lcons ih1 ih2
  · induction h using RXL.rec (motive_1 := fun v a _ => RX R E I m' v a)
      (motive_2 := fun vs a _ => RXF R E I m' vs a) with
    | arr hv ha _ ih => exact .arr hv (ha.mono he) ih
    | int h1 h2 h3 => exact .int h1 h2 (h3.mono he)
    | byt h1 h2 h3 h4 => exact .byt h1 h2 h3 (h4.mono he)
    | erased h1 h2 => exact .erased h1 h2
    | num h1 h2 => exact .num h1 (h2.mono he)
    | ctorBox h1 h2 h3 h4 h5 h6 => exact .ctorBox h1 h2 h3 h4 h5 h6
    | ctor h1 h2 h3 h4 _ h6 h7 ih => exact .ctor h1 (h2.mono he) (h3.mono he) h4 ih (h6.mono he) h7
    | pap h1 h2 _ h4 ih => exact .pap h1 (h2.mono he) ih h4
    | fnil => exact .fnil
    | fcons hp _ _ ih1 ih2 => exact .fcons (hp.mono he) ih1 ih2
    | lnil => exact .lnil
    | lcons _ _ ih1 ih2 => exact .lcons ih1 ih2

/-- Kripke monotonicity of `RX`. -/
theorem RX.mono (he : Extends m m') {v : IVal} {a : Nat} (h : RX R E I m v a) : RX R E I m' v a :=
  (RX.mono_all he).1 v a h

theorem RXL.mono (he : Extends m m') {vs : List IVal} {ps : List Nat} (h : RXL R E I m vs ps) :
    RXL R E I m' vs ps :=
  (RX.mono_all he).2.2 vs ps h

theorem RXL.length : ∀ {vs : List IVal} {ps : List Nat}, RXL R E I m vs ps →
    vs.length = ps.length
  | [], [], _ => rfl
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | lcons _ h2 => simp [RXL.length h2]

end

/-! ## The empty encodings give `RObj` -/

section
variable {R : RtCtx} [NoKinds R] {I : IntRep} {m : MemoryState}

mutual
theorem rx_of_robj : ∀ (v : IVal) (a : Nat), RObj R m v a → RX R REnc.none I m v a
  | .erased, _, h => .erased (REnc.plain_none _) h
  | .num _, _, h => .num (REnc.plain_none _) h
  | .str _, _, h => h.elim
  | .ctor i os sc, a, h => by
    rw [RObj_ctorN] at h
    rcases h with ⟨h1, h2, h3, rfl, rfl, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact .ctorBox (REnc.plain_none _) h1 h2 h3 h6 h7
    · exact .ctor (REnc.plain_none _) h1 h2 h3 (rxf_of_rfields os _ h4) h5 h6
  | .pap f us, a, h => by
    rw [RObj] at h
    exact .pap (REnc.plain_none _) h.1 (rxf_of_rfields us _ h.2.1) h.2.2
  | .jp .., _, h => h.elim

theorem rxf_of_rfields : ∀ (vs : List IVal) (a : Nat), RFields R m vs a → RXF R REnc.none I m vs a
  | [], _, _ => .fnil
  | v :: vs, a, h => by
    rw [RFields] at h
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    exact .fcons hq (rx_of_robj v q hr) (rxf_of_rfields vs _ hs)
end

theorem robj_of_rx_all :
    (∀ v a, RX R REnc.none I m v a → RObj R m v a) ∧
    (∀ vs a, RXF R REnc.none I m vs a → RFields R m vs a) := by
  refine ⟨fun v a h => ?_, fun vs a h => ?_⟩
  · induction h using RX.rec (motive_2 := fun vs a _ => RFields R m vs a)
      (motive_3 := fun _ _ _ => True) with
    | arr hv => exact absurd hv (by simp [REnc.none])
    | int _ h2 => exact absurd h2 (by simp [REnc.none])
    | byt _ _ h3 => exact absurd h3 (by simp [REnc.none])
    | erased _ h2 => rw [RObj]; exact h2
    | num _ h2 => rw [RObj]; exact h2
    | ctorBox _ h2 h3 h4 h5 h6 => rw [RObj_ctorN]; exact .inl ⟨h2, h3, h4, rfl, rfl, h5, h6⟩
    | ctor _ h2 h3 h4 _ h6 h7 ih => rw [RObj_ctorN]; exact .inr ⟨h2, h3, h4, ih, h6, h7⟩
    | pap _ h2 _ h4 ih => rw [RObj]; exact ⟨h2, ih, h4⟩
    | fnil => rw [RFields]; trivial
    | fcons hp _ _ ih1 ih2 => rw [RFields]; exact ⟨⟨_, hp, ih1⟩, ih2⟩
    | lnil => trivial
    | lcons => trivial
  · induction h using RXF.rec (motive_1 := fun v a _ => RObj R m v a)
      (motive_3 := fun _ _ _ => True) with
    | arr hv => exact absurd hv (by simp [REnc.none])
    | int _ h2 => exact absurd h2 (by simp [REnc.none])
    | byt _ _ h3 => exact absurd h3 (by simp [REnc.none])
    | erased _ h2 => rw [RObj]; exact h2
    | num _ h2 => rw [RObj]; exact h2
    | ctorBox _ h2 h3 h4 h5 h6 => rw [RObj_ctorN]; exact .inl ⟨h2, h3, h4, rfl, rfl, h5, h6⟩
    | ctor _ h2 h3 h4 _ h6 h7 ih => rw [RObj_ctorN]; exact .inr ⟨h2, h3, h4, ih, h6, h7⟩
    | pap _ h2 _ h4 ih => rw [RObj]; exact ⟨h2, ih, h4⟩
    | fnil => rw [RFields]; trivial
    | fcons hp _ _ ih1 ih2 => rw [RFields]; exact ⟨⟨_, hp, ih1⟩, ih2⟩
    | lnil => trivial
    | lcons => trivial

/-- **With the empty encodings, `RX` is `RObj`.** -/
theorem rx_none_iff (v : IVal) (a : Nat) : RX R REnc.none I m v a ↔ RObj R m v a :=
  ⟨robj_of_rx_all.1 v a, rx_of_robj v a⟩

end

end PureVeir.Proof
