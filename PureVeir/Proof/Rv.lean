module

public import PureVeir.Proof.Heap
public import Veir.Interpreter.Refinement.Lemmas

/-!
# The value relation

`Rv R m τ v rv`: the λpure value `v` is realised by the VeIR runtime value `rv` in the memory `m`
at the representation `τ` (`RTy` of the emitter: an object pointer or a `w`-bit scalar). The
relation is type-directed because `IVal.num` carries no type (design §3.5).

On objects (`RObj`, by recursion on the value, with `RFields` for the field lists):
* `erased` is `box 0`;
* `num n` is `box n` with `n < 2^63`, or for `n ≥ 2^63` a runtime number object
  of value `n` (`NatObj`, with the abstract representation `R.nat`);
* `ctor i os sc` is `box cidx` for a constructor without fields, or, for a constructor with fields
  (`ctorHasFields i`, the array-value development), an object with the header `(cidx, size)`, the object fields related at `obj`, and the scalar fields `sc` stored at their
  offsets (`usize` fields: 8 bytes at `8 + 8 key`; other scalar fields: `R.width` bytes at
  `8 + 8 (size + usize) + off`, where the key is `size + usize + off`);
* `pap f us` is a closure object with code pointer to `R.cloSym f` (the companion `f._clo`),
  arity `R.arity f`, `us.length` fixed arguments, the arguments related at `obj`;
* strings and join points are related to nothing.

A constructor value of a further kind (`R.kinds`, none by default) is related by
the relation of that kind instead (`RObj_kind`); the others as above (`RObj_ctor`).

`Rv_mono_ext`: the relation is preserved when the memory is extended (`Extends`: allocation,
initialisation of fresh objects, stores to stack objects, returns); `Rv_up`: it is preserved
along VeIR's memory refinement `MemoryState.isRefinedBy` (`⊒`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-- The representation of a runtime number object: `At m a n`, the object at
    address `a` of `m` is a runtime number (`lean.h`: the kind `LeanMPZ`, tag 250) of value `n`.
    `lean.h` fixes the header of the object, not its inner layout (the `mpz` of Lean's runtime
    built without GMP: sign, size, pointer to the digits); the representation is abstract, with
    the properties the value relation needs: it survives an extension of the memory (the objects
    and bytes of the heap unchanged) and VeIR's refinement of memories, and the object has the
    header tag 250 at an even address in the heap. -/
structure NatRep where
  At : MemoryState → Nat → Nat → Prop
  mono : ∀ {m m' : MemoryState} {a n : Nat}, Extends m m' → At m a n → At m' a n
  up : ∀ {m m' : MemoryState} {a n : Nat}, MemoryState.isRefinedBy m m' → At m a n → At m' a n
  tag : ∀ {m : MemoryState} {a n : Nat}, At m a n → HeapHolds m a 8 ∧ a % 2 = 0 ∧ ScalarAt m (a + 7) 1 250

/-- No runtime number object (the representation of the versions before the Lean-runtime development: every number is a
    box). -/
def NatRep.none : NatRep :=
  ⟨fun _ _ _ => False, fun _ h => h, fun _ h => h, fun h => h.elim⟩

/-- Further kinds of objects: constructor values that the runtime keeps in an
    object of another layout, for example an array. `is v`: the value `v` belongs to a further
    kind; `At m v a`: the word `a` realises it in `m`. The relation is abstract, with the two
    properties the value relation needs. Only constructor values are looked up. -/
structure ObjKinds where
  is : IVal → Bool
  At : MemoryState → IVal → Nat → Prop
  mono : ∀ {m m' : MemoryState} {v : IVal} {a : Nat}, Extends m m' → At m v a → At m' v a
  up : ∀ {m m' : MemoryState} {v : IVal} {a : Nat}, MemoryState.isRefinedBy m m' → At m v a →
    At m' v a

/-- No further kind: every constructor value is a box or a constructor object. -/
def ObjKinds.none : ObjKinds :=
  ⟨fun _ => false, fun _ _ _ => False, fun _ h => h, fun _ h => h⟩

/-- What the relation needs of the compiled program. -/
structure RtCtx where
  /-- The byte width of a scalar field (`sset`), by constructor name and key `n + off`. -/
  width : Lean.Name → Nat → Nat
  /-- The symbol of the companion `f._clo` of a name. -/
  cloSym : Lean.Name → ByteArray
  /-- The arity of a name used in a `pap`. -/
  arity : Lean.Name → Nat
  /-- The representation of runtime number objects. -/
  nat : NatRep := NatRep.none
  /-- The further kinds of objects. -/
  kinds : ObjKinds := ObjKinds.none
  /-- The flag `bitTag` with which the program is compiled. The
      relation does not read it; the simulation of code (`CfgSim`) and the condition on the source
      run (`SrcOK`) do. -/
  bitTag : Bool := false

/-- The context of the default: no further kinds of objects, and the flag `bitTag` off. -/
class NoKinds (R : RtCtx) : Prop where
  eq : R.kinds = ObjKinds.none
  bit : R.bitTag = false

/-- With the flag off, a condition for the flag on holds. -/
theorem NoKinds.noBit {R : RtCtx} [h : NoKinds R] {p : Prop} (hb : R.bitTag = true) : p := by
  rw [h.bit] at hb; cases hb

theorem NoKinds.is {R : RtCtx} [h : NoKinds R] (v : IVal) : R.kinds.is v = false := by
  rw [h.eq]; rfl

/-- The values of the constructor `i` belong to no further kind: they are boxes or constructor
    objects. -/
def CtorPlain (R : RtCtx) (i : CtorInfo) : Prop :=
  ∀ os sc, R.kinds.is (.ctor i os sc) = false

theorem NoKinds.plain {R : RtCtx} [NoKinds R] (i : CtorInfo) : CtorPlain R i :=
  fun _ _ => NoKinds.is _

/-- A context without further kinds, for the shape of the generated code. -/
def RtCtx.plain : RtCtx := ⟨fun _ _ => 0, fun _ => .empty, fun _ => 0, NatRep.none, ObjKinds.none, false⟩

instance : NoKinds RtCtx.plain := ⟨rfl, rfl⟩

/-- The number `n` at the object address `a`: a box `2n+1` for `n < 2^63`, a
    runtime number object for `n ≥ 2^63` (Lean's runtime boxes every number below `2^63`). -/
def NatObj (N : NatRep) (m : MemoryState) (a n : Nat) : Prop :=
  (n < 2 ^ 63 ∧ a = boxWord n) ∨ (2 ^ 63 ≤ n ∧ N.At m a n)

theorem NatObj.mono {N : NatRep} {m m' : MemoryState} (he : Extends m m') {a n : Nat}
    (h : NatObj N m a n) : NatObj N m' a n :=
  h.imp id fun h => ⟨h.1, N.mono he h.2⟩

theorem NatObj.up {N : NatRep} {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a n : Nat}
    (h : NatObj N m a n) : NatObj N m' a n :=
  h.imp id fun h => ⟨h.1, N.up hm h.2⟩

theorem NatObj.box {N : NatRep} {m : MemoryState} {n : Nat} (h : n < 2 ^ 63) :
    NatObj N m (boxWord n) n := .inl ⟨h, rfl⟩

/-- The number of words before the bytes of the other scalar fields: `size + usize`. -/
def ctorWords (i : CtorInfo) : Nat := i.size + i.usize

/-- A constructor that fails the emitter's test for a box has fields. -/
theorem ctorHasFields_of_ne {i : CtorInfo}
    (h : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) : ctorHasFields i = true := by
  simp only [ctorHasFields, h, Bool.not_false]

/-- A constructor with object fields has fields. -/
theorem ctorHasFields_of_pos {i : CtorInfo} (h : 0 < i.size) : ctorHasFields i = true := by
  have : (i.size == 0) = false := beq_false_of_ne (by omega)
  simp [ctorHasFields, this]

/-- The byte offset of a scalar field by its key (`uset`: key `< size + usize`; `sset`:
    key `size + usize + off`). -/
def scalarOff (i : CtorInfo) (key : Nat) : Nat :=
  if key < ctorWords i then ctorScalarOff key 0 else ctorScalarOff (ctorWords i) (key - ctorWords i)

/-- The byte width of a scalar field by its key. -/
def scalarWidth (R : RtCtx) (i : CtorInfo) (key : Nat) : Nat :=
  if key < ctorWords i then 8 else R.width i.name key

/-- The scalar fields `sc` (the first entry of a key is its value, as `scalarAt` reads it) are
    stored at their offsets. -/
def ScalarsAt (R : RtCtx) (m : MemoryState) (a : Nat) (i : CtorInfo) (sc : List (Nat × Nat)) :
    Prop :=
  ∀ key v, (sc.find? (·.1 == key)).map (·.2) = some v →
    ScalarAt m (a + scalarOff i key) (scalarWidth R i key) v

/-- A boxed `UInt64`/`USize` (`lean_box_uint64`): tag 0, no object field, 8 scalar bytes. -/
def BoxedU64At (m : MemoryState) (a n : Nat) : Prop :=
  HeaderAt m a 0 0 ∧ HeapHolds m a (ctorBytes 0 0 8) ∧ WordAt m (a + ctorScalarOff 0 0) n

mutual
/-- The value `v` is realised by the object pointer (address) `a`. -/
def RObj (R : RtCtx) (m : MemoryState) : IVal → Nat → Prop
  | .erased, a => a = boxWord 0
  | .num n, a => NatObj R.nat m a n
  | .str _, _ => False
  | .ctor i os sc, a =>
    (R.kinds.is (.ctor i os sc) = true ∧ R.kinds.At m (.ctor i os sc) a) ∨
    (R.kinds.is (.ctor i os sc) = false ∧
     ((i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ os = [] ∧ sc = [] ∧ i.cidx < 2 ^ 63 ∧
        a = boxWord i.cidx) ∨
      (HeaderAt m a i.cidx i.size ∧ HeapHolds m a (ctorBytes i.size i.usize i.ssize) ∧
        os.length = i.size ∧ RFields R m os (a + ctorObjOff 0) ∧ ScalarsAt R m a i sc ∧
        ctorHasFields i = true)))
  | .pap f us, a =>
    ClosureAt m a (R.cloSym f) (R.arity f) us.length ∧ RFields R m us (a + cloObjOff 0) ∧
      us.length < R.arity f
  | .jp .., _ => False

/-- The values `vs` are realised by the pointers stored in consecutive words from `a`. -/
def RFields (R : RtCtx) (m : MemoryState) : List IVal → Nat → Prop
  | [], _ => True
  | v :: vs, a => (∃ q, PtrAt m a q ∧ RObj R m v q) ∧ RFields R m vs (a + 8)
end

/-- A constructor value of no further kind: its box or its constructor object. -/
theorem RObj_ctor {R : RtCtx} {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {a : Nat} (hp : R.kinds.is (.ctor i os sc) = false) :
    RObj R m (.ctor i os sc) a ↔
      (i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ os = [] ∧ sc = [] ∧ i.cidx < 2 ^ 63 ∧
        a = boxWord i.cidx) ∨
      (HeaderAt m a i.cidx i.size ∧ HeapHolds m a (ctorBytes i.size i.usize i.ssize) ∧
        os.length = i.size ∧ RFields R m os (a + ctorObjOff 0) ∧ ScalarsAt R m a i sc ∧
        ctorHasFields i = true) := by
  rw [RObj]; simp [hp]

/-- A constructor value of a further kind. -/
theorem RObj_kind {R : RtCtx} {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {a : Nat} (hp : R.kinds.is (.ctor i os sc) = true) :
    RObj R m (.ctor i os sc) a ↔ R.kinds.At m (.ctor i os sc) a := by
  rw [RObj]; simp [hp]

/-- Without further kinds: the relation of the earlier rows. -/
theorem RObj_ctorN {R : RtCtx} [NoKinds R] {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {a : Nat} :
    RObj R m (.ctor i os sc) a ↔
      (i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0 ∧ os = [] ∧ sc = [] ∧ i.cidx < 2 ^ 63 ∧
        a = boxWord i.cidx) ∨
      (HeaderAt m a i.cidx i.size ∧ HeapHolds m a (ctorBytes i.size i.usize i.ssize) ∧
        os.length = i.size ∧ RFields R m os (a + ctorObjOff 0) ∧ ScalarsAt R m a i sc ∧
        ctorHasFields i = true) :=
  RObj_ctor (NoKinds.is _)

/-- The value relation: `v` is realised by the runtime value `rv` in `m` at representation `τ`. -/
def Rv (R : RtCtx) (m : MemoryState) : RTy → IVal → RuntimeValue → Prop
  | .obj, v, .addr (.val p) => RObj R m v p.address.toNat
  | .u w, .num n, .int w' (.val b) => w' = w ∧ b.toNat = n
  | .u w, .erased, .int w' (.val b) => w' = w ∧ b.toNat = 0
  | _, _, _ => False

/-- `RFields` as a statement per index. -/
theorem RFields_iff {R : RtCtx} {m : MemoryState} :
    ∀ (vs : List IVal) (a : Nat), RFields R m vs a ↔
      ∀ k (h : k < vs.length), ∃ q, PtrAt m (a + 8 * k) q ∧ RObj R m vs[k] q
  | [], a => by simp [RFields]
  | v :: vs, a => by
    rw [RFields, RFields_iff vs (a + 8)]
    constructor
    · rintro ⟨h0, hs⟩ k hk
      cases k with
      | zero => simpa using h0
      | succ k =>
        obtain ⟨q, hq, hr⟩ := hs k (by simpa using hk)
        exact ⟨q, by rw [show a + 8 * (k + 1) = a + 8 + 8 * k by omega]; exact hq, hr⟩
    · intro h
      refine ⟨?_, fun k hk => ?_⟩
      · obtain ⟨q, hq, hr⟩ := h 0 (by simp)
        exact ⟨q, by simpa using hq, hr⟩
      obtain ⟨q, hq, hr⟩ := h (k + 1) (by simpa using hk)
      exact ⟨q, by rw [show a + 8 + 8 * k = a + 8 * (k + 1) by omega]; exact hq, hr⟩

/-! ## Monotonicity under extension -/

theorem ScalarsAt.mono {R : RtCtx} {m m' : MemoryState} (he : Extends m m') {a : Nat}
    {i : CtorInfo} {sc : List (Nat × Nat)} (h : ScalarsAt R m a i sc) : ScalarsAt R m' a i sc :=
  fun key v hk => (h key v hk).mono he

theorem BoxedU64At.mono {m m' : MemoryState} (he : Extends m m') {a n : Nat}
    (h : BoxedU64At m a n) : BoxedU64At m' a n :=
  ⟨h.1.mono he, h.2.1.mono he, h.2.2.mono he⟩

mutual
theorem RObj_mono_ext {R : RtCtx} {m m' : MemoryState} (he : Extends m m') :
    ∀ (v : IVal) (a : Nat), RObj R m v a → RObj R m' v a
  | .erased, _, h => h
  | .num _, _, h => by rw [RObj] at h ⊢; exact h.mono he
  | .str _, _, h => h
  | .ctor _ os _, _, h => by
    rw [RObj] at h ⊢
    exact h.imp (.imp id (R.kinds.mono he)) <| .imp id <| .imp id fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1.mono he, h2.mono he, h3, RFields_mono_ext he os _ h4, h5.mono he, h6⟩
  | .pap _ us, _, h => by
    rw [RObj] at h ⊢
    exact ⟨h.1.mono he, RFields_mono_ext he us _ h.2.1, h.2.2⟩
  | .jp .., _, h => h

theorem RFields_mono_ext {R : RtCtx} {m m' : MemoryState} (he : Extends m m') :
    ∀ (vs : List IVal) (a : Nat), RFields R m vs a → RFields R m' vs a
  | [], _, h => h
  | v :: vs, a, h => by
    rw [RFields] at h ⊢
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    exact ⟨⟨q, hq.mono he, RObj_mono_ext he v q hr⟩, RFields_mono_ext he vs _ hs⟩
end

/-- Kripke monotonicity: the relation is preserved by an extension of the memory. -/
theorem Rv_mono_ext {R : RtCtx} {m m' : MemoryState} (he : Extends m m') {τ : RTy} {v : IVal}
    {rv : RuntimeValue} (h : Rv R m τ v rv) : Rv R m' τ v rv := by
  match τ, v, rv, h with
  | .obj, v, .addr (.val p), h => exact RObj_mono_ext he v _ h
  | .u _, .num _, .int _ (.val _), h => exact h
  | .u _, .erased, .int _ (.val _), h => exact h

/-! ## Upward closure under memory refinement -/

theorem ScalarsAt.up {R : RtCtx} {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m')
    {a : Nat} {i : CtorInfo} {sc : List (Nat × Nat)} (h : ScalarsAt R m a i sc) :
    ScalarsAt R m' a i sc :=
  fun key v hk => (h key v hk).up hm

theorem BoxedU64At.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a n : Nat}
    (h : BoxedU64At m a n) : BoxedU64At m' a n :=
  ⟨h.1.up hm, h.2.1.up hm, ScalarAt.up hm h.2.2⟩

mutual
theorem RObj_up {R : RtCtx} {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') :
    ∀ (v : IVal) (a : Nat), RObj R m v a → RObj R m' v a
  | .erased, _, h => h
  | .num _, _, h => by rw [RObj] at h ⊢; exact h.up hm
  | .str _, _, h => h
  | .ctor _ os _, _, h => by
    rw [RObj] at h ⊢
    exact h.imp (.imp id (R.kinds.up hm)) <| .imp id <| .imp id fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
      ⟨h1.up hm, h2.up hm, h3, RFields_up hm os _ h4, h5.up hm, h6⟩
  | .pap _ us, _, h => by
    rw [RObj] at h ⊢
    exact ⟨h.1.up hm, RFields_up hm us _ h.2.1, h.2.2⟩
  | .jp .., _, h => h

theorem RFields_up {R : RtCtx} {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') :
    ∀ (vs : List IVal) (a : Nat), RFields R m vs a → RFields R m' vs a
  | [], _, h => h
  | v :: vs, a, h => by
    rw [RFields] at h ⊢
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    exact ⟨⟨q, ScalarAt.up hm hq, RObj_up hm v q hr⟩, RFields_up hm vs _ hs⟩
end

/-- Upward closure: the relation is preserved along VeIR's memory refinement (the memory
    refinement of upstream #2028: same objects, globals, heap limit and depth, bytes refined). No
    use of `interpretOp'_monotone_assumed`. -/
theorem Rv_up {R : RtCtx} {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {τ : RTy}
    {v : IVal} {rv : RuntimeValue} (h : Rv R m τ v rv) : Rv R m' τ v rv := by
  match τ, v, rv, h with
  | .obj, v, .addr (.val p), h => exact RObj_up hm v _ h
  | .u _, .num _, .int _ (.val _), h => exact h
  | .u _, .erased, .int _ (.val _), h => exact h

/-- The relation is also preserved when the runtime value is refined: a value without poison
    is refined only by itself. -/
theorem Rv_up_value {R : RtCtx} {m : MemoryState} {τ : RTy} {v : IVal} {rv rv' : RuntimeValue}
    (h : Rv R m τ v rv) (hr : RuntimeValue.isRefinedBy rv rv') : Rv R m τ v rv' := by
  match τ, v, rv, h with
  | .obj, v, .addr (.val p), h =>
    rw [RuntimeValue.addr_val_isRefinedBy_iff.mp hr]; exact h
  | .u _, .num _, .int _ (.val b), h =>
    rw [RuntimeValue.int_val_isRefinedBy_iff.mp hr]; exact h
  | .u _, .erased, .int _ (.val b), h =>
    rw [RuntimeValue.int_val_isRefinedBy_iff.mp hr]; exact h

end PureVeir.Proof
