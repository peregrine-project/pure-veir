module

public import PureVeir.Proof.EmitReal.Obj

/-!
# Transport of the value relation for values without encodings

`RX R E I` at the encodings `E` of pass B relates a value that `E` decodes (an array or an
integer) to a runtime object of Lean's own layout, and every other value as `RObj` does. A value
none of whose subvalues is decoded (`DeepPlain E v`) is related by `RX` exactly when it is related
by `RObj` (`rx_iff_robj_of_deepPlain`), so every statement over `RObj` holds
over `RX` for such values; `rx_none_iff` is the case `E = REnc.none`, where every value is deeply
plain (`deepPlain_none`).

`DeepPlain` is a function by recursion on the value (`RObj`'s pattern), so that a decision
procedure for a concrete `E` evaluates it.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

mutual
/-- No subvalue of `v` (the value itself included) is decoded by `E`. -/
def DeepPlain (E : REnc) : IVal → Prop
  | .ctor i os sc => E.Plain (.ctor i os sc) ∧ DeepPlainL E os
  | .pap f us => E.Plain (.pap f us) ∧ DeepPlainL E us
  | v => E.Plain v

/-- Every value of the list is deeply plain. -/
def DeepPlainL (E : REnc) : List IVal → Prop
  | [] => True
  | v :: vs => DeepPlain E v ∧ DeepPlainL E vs
end

theorem DeepPlain.plain {E : REnc} : ∀ {v : IVal}, DeepPlain E v → E.Plain v
  | .erased, h => h
  | .num _, h => h
  | .str _, h => h
  | .ctor .., h => h.1
  | .pap .., h => h.1
  | .jp .., h => h

mutual
theorem deepPlain_none : ∀ v : IVal, DeepPlain REnc.none v
  | .erased => REnc.plain_none _
  | .num _ => REnc.plain_none _
  | .str _ => REnc.plain_none _
  | .ctor _ os _ => ⟨REnc.plain_none _, deepPlainL_none os⟩
  | .pap _ us => ⟨REnc.plain_none _, deepPlainL_none us⟩
  | .jp .. => REnc.plain_none _

theorem deepPlainL_none : ∀ vs : List IVal, DeepPlainL REnc.none vs
  | [] => trivial
  | v :: vs => ⟨deepPlain_none v, deepPlainL_none vs⟩
end

section
variable {R : RtCtx} [NoKinds R] {E : REnc} {I : IntRep} {m : MemoryState}

mutual
/-- `RObj` gives `RX` for a deeply plain value. -/
theorem rx_of_robj_plain : ∀ (v : IVal) (a : Nat), DeepPlain E v → RObj R m v a → RX R E I m v a
  | .erased, _, hp, h => .erased hp h
  | .num _, _, hp, h => .num hp h
  | .str _, _, _, h => h.elim
  | .ctor i os sc, a, hp, h => by
    rw [RObj_ctorN] at h
    rcases h with ⟨h1, h2, h3, rfl, rfl, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6⟩
    · exact .ctorBox hp.1 h1 h2 h3 h6 h7
    · exact .ctor hp.1 h1 h2 h3 (rxf_of_rfields_plain os _ hp.2 h4) h5 h6
  | .pap f us, a, hp, h => by
    rw [RObj] at h
    exact .pap hp.1 h.1 (rxf_of_rfields_plain us _ hp.2 h.2.1) h.2.2
  | .jp .., _, _, h => h.elim

theorem rxf_of_rfields_plain : ∀ (vs : List IVal) (a : Nat), DeepPlainL E vs →
    RFields R m vs a → RXF R E I m vs a
  | [], _, _, _ => .fnil
  | v :: vs, a, hp, h => by
    rw [RFields] at h
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    exact .fcons hq (rx_of_robj_plain v q hp.1 hr) (rxf_of_rfields_plain vs _ hp.2 hs)
end

theorem robj_of_rx_plain_all :
    (∀ v a, RX R E I m v a → DeepPlain E v → RObj R m v a) ∧
    (∀ vs a, RXF R E I m vs a → DeepPlainL E vs → RFields R m vs a) := by
  refine ⟨fun v a h => ?_, fun vs a h => ?_⟩
  · induction h using RX.rec (motive_2 := fun vs a _ => DeepPlainL E vs → RFields R m vs a)
      (motive_3 := fun _ _ _ => True) with
    | arr hv => exact fun hp => absurd hv (by rw [hp.plain.1]; simp)
    | int _ h2 => exact fun hp => absurd h2 (by rw [hp.plain.2.1]; simp)
    | byt _ _ h3 => exact fun hp => absurd h3 (by rw [hp.plain.2.2]; simp)
    | erased _ h2 => exact fun _ => by rw [RObj]; exact h2
    | num _ h2 => exact fun _ => by rw [RObj]; exact h2
    | ctorBox _ h2 h3 h4 h5 h6 => exact fun _ => by rw [RObj_ctorN]; exact .inl ⟨h2, h3, h4, rfl, rfl, h5, h6⟩
    | ctor _ h2 h3 h4 _ h6 h7 ih => exact fun hp => by rw [RObj_ctorN]; exact .inr ⟨h2, h3, h4, ih hp.2, h6, h7⟩
    | pap _ h2 _ h4 ih => exact fun hp => by rw [RObj]; exact ⟨h2, ih hp.2, h4⟩
    | fnil => rw [RFields]; trivial
    | fcons hp _ _ ih1 ih2 => rename_i hl; rw [RFields]; exact ⟨⟨_, hp, ih1 hl.1⟩, ih2 hl.2⟩
    | lnil => trivial
    | lcons => trivial
  · induction h using RXF.rec (motive_1 := fun v a _ => DeepPlain E v → RObj R m v a)
      (motive_3 := fun _ _ _ => True) with
    | arr hv => rename_i hp; exact absurd hv (by rw [hp.plain.1]; simp)
    | int _ h2 => rename_i hp; exact absurd h2 (by rw [hp.plain.2.1]; simp)
    | byt _ _ h3 => rename_i hp; exact absurd h3 (by rw [hp.plain.2.2]; simp)
    | erased _ h2 => rw [RObj]; exact h2
    | num _ h2 => rw [RObj]; exact h2
    | ctorBox _ h2 h3 h4 h5 h6 => rw [RObj_ctorN]; exact .inl ⟨h2, h3, h4, rfl, rfl, h5, h6⟩
    | ctor _ h2 h3 h4 _ h6 h7 ih => rename_i hp; rw [RObj_ctorN]; exact .inr ⟨h2, h3, h4, ih hp.2, h6, h7⟩
    | pap _ h2 _ h4 ih => rename_i hp; rw [RObj]; exact ⟨h2, ih hp.2, h4⟩
    | fnil => exact fun _ => by rw [RFields]; trivial
    | fcons hp _ _ ih1 ih2 => exact fun hl => by rw [RFields]; exact ⟨⟨_, hp, ih1 hl.1⟩, ih2 hl.2⟩
    | lnil => trivial
    | lcons => trivial

/-- **Transport for values without encodings**: for a value none of whose subvalues the
encodings decode, `RX` is `RObj`. -/
theorem rx_iff_robj_of_deepPlain {v : IVal} (hp : DeepPlain E v) (a : Nat) :
    RX R E I m v a ↔ RObj R m v a :=
  ⟨fun h => robj_of_rx_plain_all.1 v a h hp, rx_of_robj_plain v a hp⟩

/-- The fields version. -/
theorem rxf_iff_rfields_of_deepPlain {vs : List IVal} (hp : DeepPlainL E vs) (a : Nat) :
    RXF R E I m vs a ↔ RFields R m vs a :=
  ⟨fun h => robj_of_rx_plain_all.2 vs a h hp, rxf_of_rfields_plain vs a hp⟩

end

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {m : MemoryState}

/-! ## The cases of a plain constructor or closure over `RX`

The emitter's `cases`, `proj` and `ap` read the header, the scalar fields and the object fields
of a constructor object or closure; over `RX` these reads give `RX` of the fields, whatever the
fields are (arrays and integers included): the inversions below are the `RX` forms of the facts
`RObj` gives by unfolding. -/

/-- The inversion of `RX` at a constructor value that the encodings do not decode. -/
theorem rx_ctor_inv {i : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {a : Nat}
    (hp : E.Plain (.ctor i os sc)) (h : RX R E I m (.ctor i os sc) a) :
    (os = [] ∧ sc = [] ∧ i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ i.cidx < 2 ^ 63 ∧
        a = boxWord i.cidx) ∨
      (HeaderAt m a i.cidx i.size ∧ HeapHolds m a (ctorBytes i.size i.usize i.ssize) ∧
        os.length = i.size ∧ RXF R E I m os (a + ctorObjOff 0) ∧ ScalarsAt R m a i sc) := by
  cases h with
  | arr h1 => rw [hp.1] at h1; cases h1
  | int _ h2 => rw [hp.2.1] at h2; cases h2
  | byt _ _ h3 => rw [hp.2.2] at h3; cases h3
  | ctorBox _ h2 h3 h4 h5 h6 => exact .inl ⟨rfl, rfl, h2, h3, h4, h5, h6⟩
  | ctor _ h2 h3 h4 h5 h6 _ => exact .inr ⟨h2, h3, h4, h5, h6⟩

/-- The inversion of `RX` at a closure value that the encodings do not decode. -/
theorem rx_pap_inv {f : Lean.Name} {us : List IVal} {a : Nat} (hp : E.Plain (.pap f us))
    (h : RX R E I m (.pap f us) a) :
    ClosureAt m a (R.cloSym f) (R.arity f) us.length ∧ RXF R E I m us (a + cloObjOff 0) ∧
      us.length < R.arity f := by
  cases h with
  | arr h1 => rw [hp.1] at h1; cases h1
  | int _ h2 => rw [hp.2.1] at h2; cases h2
  | byt _ _ h3 => rw [hp.2.2] at h3; cases h3
  | pap _ h2 h3 h4 => exact ⟨h2, h3, h4⟩

/-- The word of an object field: `RXF` at the field's address gives the stored word and `RX` of
    the field. -/
theorem rxf_getElem : ∀ {vs : List IVal} {a k : Nat}, RXF R E I m vs a → (hk : k < vs.length) →
    ∃ q, PtrAt m (a + 8 * k) q ∧ RX R E I m vs[k] q
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, a, 0, h, _ => by
    cases h with
    | fcons hq hr _ => exact ⟨_, by simpa using hq, hr⟩
  | _ :: _, a, k + 1, h, hk => by
    cases h with
    | fcons _ _ hs =>
      obtain ⟨q, hq, hr⟩ := rxf_getElem hs (by simpa using hk)
      exact ⟨q, by rw [show a + 8 * (k + 1) = a + 8 + 8 * k by omega]; exact hq, hr⟩

end

end PureVeir.Proof
