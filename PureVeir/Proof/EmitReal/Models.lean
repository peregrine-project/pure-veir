module

public import PureVeir.Proof.EmitReal.Obj
public import PureVeir.Proof.Gen
public import PureVeir.Proof.ReuseInv.View

/-!
# Models of the runtime's `Array` and `Int` entry points over `RX`

The compiler front end's array models (`ArrayIntRt.lean`) state the memory after an update of an array as an
extension of the memory before (`RtUpd`, `Extends`), which an update in place does not meet
(F-ARRAY A2). Here the frame of every `Array` entry point is the value frame `ExtendsX T`, the
`RX` form of the allocation fast-path `ExtendsV`: the objects outside frames and the globals are kept, and the
values related at the references `T` that the callers hold stay related, for the values whose
scalar fields lie inside their objects (`XVal`, the `RX` form of the allocation fast-path `RCVal`; the
relation of a value with a scalar key beyond its object reads bytes of another object, which an
update in place may change).

* The two paths of an update (`lean.h`: `lean_ensure_exclusive_array`): a copy extends the memory
  (`Extends.toX`); an update in place changes only the bytes of the array object
  (`InPlaceAt`), which keeps the values at `T` when no value at `T` depends on those bytes
  (`Unreached`): `inplace_extendsX`. `Unreached` is the condition the reference counts give for an
  array whose count is `1` (the owned-only `CHeap`, the allocation fast-path `CReach.ne_unique`); it is a hypothesis
  of the models, derived from the counts over a cover of the reached objects in `Frame.lean`.
  A shared array (`ArrShared`: its count word is not `1`) is copied by the runtime, which meets the
  frame without `Unreached`; the update models take either (`UpdOk`). The emitter of the route
  without reference counts increments the array before each update, which makes it shared
  (`Shared.lean`).
* The models (`ArrSizeX`, `ArrFGetX`, `ArrGetX`, `ArrPushX`, `ArrSetX`, `ArrFSetX`, `ArrFSwapX`,
  `ArrSwapX`, `ArrPopX`, `ArrEmptyX`, `ArrReplX`; `IntFn1X`, `IntFn2X`, `IntCmp1X`, `IntCmp2X`,
  `IntOfNatX`, `IntNatAbsX`) state, for arguments that represent values, the result's
  representation; every model allows failure (`OkOrFail`). `RtModelsX` collects them per entry point
  (`lean.h` names) and `RtModelsX.ofFail` shows them satisfiable.
* Per entry, at the level of values (`push_rx`, `set_rx`, `fset_rx`, `pop_rx`, `size_rx`,
  `fget_rx`): from `RX`-related arguments, the result is `RX`-related to the value of the
  operation on the decoded elements (the elements' words among the references `T` of the frame).
* `ExtendsX.toV`: with the empty encodings, `ExtendsX` gives the allocation fast-path `ExtendsV`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

/-! ## The values the frame keeps -/

mutual
/-- The scalar fields of every constructor node of `v` lie inside its object: the values whose
    relation `RX` reads only bytes of the objects it passes (`scalarOff` is not bounded by the
    object's size, so a value with a scalar key beyond its object is related through bytes of
    whatever object lies there). The `RX` form of the allocation fast-path `RCVal`, which admits no scalar
    field (`xval_of_rcval`). -/
def XVal (R : RtCtx) : IVal → Prop
  | .ctor i os sc => (∀ key v, (sc.find? (·.1 == key)).map (·.2) = some v →
      scalarOff i key + scalarWidth R i key ≤ ctorBytes i.size i.usize i.ssize) ∧ XVals R os
  | .pap _ us => XVals R us
  | _ => True

/-- `XVal` of every element. -/
def XVals (R : RtCtx) : List IVal → Prop
  | [] => True
  | v :: vs => XVal R v ∧ XVals R vs
end

theorem xvals_iff {R : RtCtx} : ∀ (vs : List IVal), XVals R vs ↔ ∀ v ∈ vs, XVal R v
  | [] => by simp [XVals]
  | v :: vs => by rw [XVals, xvals_iff vs]; simp

mutual
theorem xval_of_rcval {R : RtCtx} : ∀ (v : IVal), RCVal v → XVal R v
  | .erased, _ => trivial
  | .num _, _ => trivial
  | .str _, _ => trivial
  | .ctor _ os _, h => by
    simp only [RCVal] at h
    obtain ⟨-, -, -, rfl, hos⟩ := h
    exact ⟨fun _ _ hk => by simp at hk, xvals_of_rcvals os hos⟩
  | .pap _ us, h => xvals_of_rcvals us h
  | .jp .., _ => trivial

theorem xvals_of_rcvals {R : RtCtx} : ∀ (vs : List IVal), RCVals vs → XVals R vs
  | [], _ => trivial
  | v :: vs, h => ⟨xval_of_rcval v h.1, xvals_of_rcvals vs h.2⟩
end

/-! ## The value frame -/

/-- The memory `m` after a call from `M`: the objects outside frames and the globals are kept,
    and the values (with their scalar fields inside their objects, `XVal`) related at the
    references `T` stay related. -/
structure ExtendsX (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (M m : MemoryState) :
    Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), M.objects[i]? = some o → o.frame = none →
    m.objects[i]? = some o
  globalAt : ∀ (p : Pointer) (s : ByteArray), M.globalAt? p = some s → m.globalAt? p = some s
  globals : m.globals = M.globals
  vals : ∀ (v : IVal) (a : Nat), a ∈ T → XVal R v → RX R E I M v a → RX R E I m v a

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {T T' : List Nat} {M m m₁ m₂ : MemoryState}

/-- A copy (an extension of the memory) meets the frame for every `T`. -/
theorem Extends.toX (he : Extends M m) (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) :
    ExtendsX R E I T M m :=
  ⟨he.objects, he.globalAt, he.globals, fun _ _ _ _ h => h.mono he⟩

theorem ExtendsX.refl (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (m : MemoryState) :
    ExtendsX R E I T m m :=
  (Extends.refl m).toX R E I T

theorem ExtendsX.trans (h1 : ExtendsX R E I T M m₁) (h2 : ExtendsX R E I T m₁ m₂) :
    ExtendsX R E I T M m₂ :=
  ⟨fun i o hi hf => h2.objects i o (h1.objects i o hi hf) hf,
    fun p s h => h2.globalAt p s (h1.globalAt p s h), h2.globals.trans h1.globals,
    fun v a ha hx h => h2.vals v a ha hx (h1.vals v a ha hx h)⟩

theorem ExtendsX.sub (h : ExtendsX R E I T M m) (hs : ∀ a ∈ T', a ∈ T) :
    ExtendsX R E I T' M m :=
  ⟨h.objects, h.globalAt, h.globals, fun v a ha hx hv => h.vals v a (hs a ha) hx hv⟩

/-- **With the empty encodings the frame is the allocation fast-path `ExtendsV`.** -/
theorem ExtendsX.toV [NoKinds R] (h : ExtendsX R REnc.none I T M m) : ExtendsV R T M m :=
  ⟨h.objects, h.globalAt, h.globals, fun v a ha hrc hv =>
    (rx_none_iff v a).1 (h.vals v a ha (xval_of_rcval v hrc) ((rx_none_iff v a).2 hv))⟩

/-- `m` differs from `M` at most in the bytes of the heap object based at `a` (an update in
    place of the array object at `a`). -/
structure InPlaceAt (M m : MemoryState) (a : Nat) : Prop where
  objects : m.objects = M.objects
  globalAt : ∀ (p : Pointer) (s : ByteArray), M.globalAt? p = some s → m.globalAt? p = some s
  globals : m.globals = M.globals
  bytes : ∀ b : UInt64, m.byte b ≠ M.byte b →
    ∃ o ∈ M.objects, o.base.toNat = a ∧ o.base.toNat ≤ b.toNat ∧ b.toNat < o.base.toNat + o.size

/-- No value (with its scalar fields inside its objects) related at a reference of `T` depends on
    the bytes of the object at `a`: every memory that differs from `M` only there keeps those
    relations. -/
def Unreached (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (M : MemoryState) (a : Nat) :
    Prop :=
  ∀ m, InPlaceAt M m a → ∀ (v : IVal) (b : Nat), b ∈ T → XVal R v → RX R E I M v b →
    RX R E I m v b

theorem Unreached.nil (R : RtCtx) (E : REnc) (I : IntRep) (M : MemoryState) (a : Nat) :
    Unreached R E I [] M a := fun _ _ _ _ h => absurd h List.not_mem_nil

theorem Unreached.sub (h : Unreached R E I T M a) (hs : ∀ b ∈ T', b ∈ T) :
    Unreached R E I T' M a := fun m hm v b hb hx hv => h m hm v b (hs b hb) hx hv

/-- **An update in place meets the frame** when no held value depends on the updated object. -/
theorem inplace_extendsX {a : Nat} (hs : InPlaceAt M m a) (hu : Unreached R E I T M a) :
    ExtendsX R E I T M m :=
  ⟨fun i o hi _ => by rw [hs.objects]; exact hi, hs.globalAt, hs.globals,
    fun v b hb hx hv => hu m hs v b hb hx hv⟩

end

/-- The count word `m_rc` of the object at `a` (four bytes, `lean_object`) is not `1`: the object
    is not exclusive (`lean_is_exclusive`), so an update of the runtime copies it
    (`lean_ensure_exclusive_array`); a persistent object (`m_rc = 0`) is never exclusive. -/
def ArrShared (M : MemoryState) (a : Nat) : Prop := ∃ c, ScalarAt M a 4 c ∧ c ≠ 1

/-- The condition under which an update of the array at `a` keeps the values at `T`: no value
    at `T` depends on the array object (an update in place, `Unreached`), or the array is shared
    (the runtime copies it, `ArrShared`). -/
def UpdOk (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (M : MemoryState) (a : Nat) :
    Prop :=
  Unreached R E I T M a ∨ ArrShared M a

theorem UpdOk.sub {R : RtCtx} {E : REnc} {I : IntRep} {T T' : List Nat} {M : MemoryState}
    {a : Nat} (h : UpdOk R E I T M a) (hs : ∀ b ∈ T', b ∈ T) : UpdOk R E I T' M a :=
  h.imp (fun hu => hu.sub hs) id

/-! ## The elements of an array, by index -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {m m' : MemoryState}

theorem rxl_iff : ∀ {vs : List IVal} {ps : List Nat}, RXL R E I m vs ps ↔
    vs.length = ps.length ∧ ∀ k (h1 : k < vs.length) (h2 : k < ps.length), RX R E I m vs[k] ps[k]
  | [], [] => ⟨fun _ => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩, fun _ => .lnil⟩
  | [], _ :: _ => ⟨(fun h => by cases h), (fun h => absurd h.1 (by simp))⟩
  | _ :: _, [] => ⟨(fun h => by cases h), (fun h => absurd h.1 (by simp))⟩
  | v :: vs, p :: ps => by
    constructor
    · intro h
      cases h with
      | lcons h1 h2 =>
        obtain ⟨hl, hk⟩ := rxl_iff.1 h2
        refine ⟨by simp [hl], fun k hk1 hk2 => ?_⟩
        cases k with
        | zero => exact h1
        | succ k => exact hk k (by simpa using hk1) (by simpa using hk2)
    · rintro ⟨hl, hk⟩
      exact .lcons (hk 0 (by simp) (by simp))
        (rxl_iff.2 ⟨by simpa using hl, fun k h1 h2 => hk (k + 1) (by simpa using h1)
          (by simpa using h2)⟩)

theorem rxl_append {vs' : List IVal} {ps' : List Nat} (h' : RXL R E I m vs' ps') :
    ∀ {vs : List IVal} {ps : List Nat}, RXL R E I m vs ps → RXL R E I m (vs ++ vs') (ps ++ ps')
  | [], [], _ => h'
  | _ :: _, [], h => by cases h
  | [], _ :: _, h => by cases h
  | _ :: _, _ :: _, h => by
    cases h with
    | lcons h1 h2 => exact .lcons h1 (rxl_append h' h2)

theorem rxl_set {vs : List IVal} {ps : List Nat} (h : RXL R E I m vs ps) (k : Nat) {v : IVal}
    {p : Nat} (hv : RX R E I m v p) : RXL R E I m (vs.set k v) (ps.set k p) := by
  obtain ⟨hl, hk⟩ := rxl_iff.1 h
  refine rxl_iff.2 ⟨by simp [hl], fun j h1 h2 => ?_⟩
  simp only [List.getElem_set]
  split
  · exact hv
  · exact hk j (by simpa using h1) (by simpa using h2)

theorem rxl_dropLast {vs : List IVal} {ps : List Nat} (h : RXL R E I m vs ps) :
    RXL R E I m vs.dropLast ps.dropLast := by
  obtain ⟨hl, hk⟩ := rxl_iff.1 h
  refine rxl_iff.2 ⟨by simp [hl], fun j h1 h2 => ?_⟩
  simp only [List.getElem_dropLast]
  exact hk j (by simp at h1; omega) (by simp at h2; omega)

theorem rxl_getElem {vs : List IVal} {ps : List Nat} (h : RXL R E I m vs ps) {k : Nat}
    (hk : k < vs.length) : ∃ hp : k < ps.length, RX R E I m vs[k] ps[k] := by
  obtain ⟨hl, h2⟩ := rxl_iff.1 h
  exact ⟨hl ▸ hk, h2 k hk (hl ▸ hk)⟩

/-- The elements' relations survive a frame that keeps the values at their words. -/
theorem rxl_frame {T : List Nat} (hx : ExtendsX R E I T m m') :
    ∀ {vs : List IVal} {ps : List Nat}, (∀ p ∈ ps, p ∈ T) → XVals R vs → RXL R E I m vs ps →
      RXL R E I m' vs ps
  | [], [], _, _, _ => .lnil
  | _ :: _, [], _, _, h => by cases h
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, _ :: _, hT, hX, h => by
    cases h with
    | lcons h1 h2 =>
      exact .lcons (hx.vals _ _ (hT _ (by simp)) hX.1 h1)
        (rxl_frame hx (fun p hp => hT p (by simp [hp])) hX.2 h2)

/-- The inversion of `RX` at a value that encodes an array. -/
theorem rx_arr_inv {v : IVal} {xs : List IVal} {a : Nat} (hv : E.arr v = some xs)
    (h : RX R E I m v a) : ∃ ps, ArrObjAt m a ps ∧ RXL R E I m xs ps := by
  cases h with
  | arr h1 h2 h3 => rw [hv] at h1; cases h1; exact ⟨_, h2, h3⟩
  | int h1 => rw [hv] at h1; cases h1
  | byt h1 => rw [hv] at h1; cases h1
  | erased h1 => have h0 := h1.1; rw [hv] at h0; cases h0
  | num h1 => have h0 := h1.1; rw [hv] at h0; cases h0
  | ctorBox h1 => have h0 := h1.1; rw [hv] at h0; cases h0
  | ctor h1 => have h0 := h1.1; rw [hv] at h0; cases h0
  | pap h1 => have h0 := h1.1; rw [hv] at h0; cases h0

/-- The inversion of `RX` at a value that encodes an integer. -/
theorem rx_int_inv {v : IVal} {z : Int} {a : Nat} (hv : E.int v = some z)
    (h : RX R E I m v a) : E.arr v = Option.none → IntObj I m a z := by
  intro ha
  cases h with
  | arr h1 => rw [ha] at h1; cases h1
  | int _ h2 h3 => rw [hv] at h2; cases h2; exact h3
  | byt _ h2 => rw [hv] at h2; cases h2
  | erased h1 => have h0 := h1.2.1; rw [hv] at h0; cases h0
  | num h1 => have h0 := h1.2.1; rw [hv] at h0; cases h0
  | ctorBox h1 => have h0 := h1.2.1; rw [hv] at h0; cases h0
  | ctor h1 => have h0 := h1.2.1; rw [hv] at h0; cases h0
  | pap h1 => have h0 := h1.2.1; rw [hv] at h0; cases h0

/-- The inversion of `RX` at a value that encodes a byte array. -/
theorem rx_byt_inv {v : IVal} {bs : List Nat} {a : Nat} (hv : E.byt v = some bs)
    (h : RX R E I m v a) : E.arr v = Option.none → E.int v = Option.none → ByteObjAt m a bs := by
  intro ha hi
  cases h with
  | arr h1 => rw [ha] at h1; cases h1
  | int _ h2 => rw [hi] at h2; cases h2
  | byt _ _ h3 h4 => rw [hv] at h3; cases h3; exact h4
  | erased h1 => have h0 := h1.2.2; rw [hv] at h0; cases h0
  | num h1 => have h0 := h1.2.2; rw [hv] at h0; cases h0
  | ctorBox h1 => have h0 := h1.2.2; rw [hv] at h0; cases h0
  | ctor h1 => have h0 := h1.2.2; rw [hv] at h0; cases h0
  | pap h1 => have h0 := h1.2.2; rw [hv] at h0; cases h0

/-- The inversion of `RX` at a number that the encodings do not decode. -/
theorem rx_num_inv {n a : Nat} (h : RX R E I m (.num n) a) (hp : E.Plain (.num n)) :
    NatObj R.nat m a n := by
  cases h with
  | arr h1 => rw [hp.1] at h1; cases h1
  | int _ h2 => rw [hp.2.1] at h2; cases h2
  | byt _ _ h3 => rw [hp.2.2] at h3; cases h3
  | num _ h2 => exact h2

end

/-! ## The models -/

section
variable (R : RtCtx) (E : REnc) (I : IntRep)

/-- `lean_array_get_size (b a)`: the number of elements, a boxed number. -/
def ArrSizeX (f : RtFn) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (a : Pointer) (ps : List Nat), HeapInv m →
    ArrObjAt m (adr a) ps →
    OkOrFail (f #[ptrV a] m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ w : Pointer, r.2 = #[ptrV w] ∧ NatObj R.nat r.1 (adr w) ps.length

/-- `lean_array_fget (b a, b i)` (in bounds): the element word. -/
def ArrFGetX (f : RtFn) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (a i : Pointer) (ps : List Nat) (k : Nat), HeapInv m →
    ArrObjAt m (adr a) ps → NatObj R.nat m (adr i) k → k < ps.length →
    OkOrFail (f #[ptrV a, ptrV i] m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ x : Pointer, r.2 = #[ptrV x] ∧ ps[k]? = some (adr x)

/-- `lean_array_get (b d, b a, b i)`: the element word, or the default word out of bounds. -/
def ArrGetX (f : RtFn) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (d a i : Pointer) (ps : List Nat) (k : Nat), HeapInv m →
    ArrObjAt m (adr a) ps → NatObj R.nat m (adr i) k →
    OkOrFail (f #[ptrV d, ptrV a, ptrV i] m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ x : Pointer, r.2 = #[ptrV x] ∧ adr x = (ps[k]?).getD (adr d)

/-- An update of the owned array `a` by the list function `F` of its element words (the
    arguments `args` after the array): in place or by copy, the frame `ExtendsX T` when no value
    at `T` depends on the array object, or when the array is shared (`UpdOk`: the runtime then
    copies; its decrement of the old array's count and its increments of the elements' counts
    change count words only, which no value at `T` reads). -/
def ArrUpdX (f : RtFn) (args : List RuntimeValue) (F : List Nat → List Nat) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (a : Pointer) (ps : List Nat), HeapInv m →
    ArrObjAt m (adr a) ps → UpdOk R E I T m (adr a) →
    OkOrFail (f (#[ptrV a] ++ args.toArray) m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) (F ps)

/-- `lean_array_push (own a, own v)`. -/
def ArrPushX (f : RtFn) : Prop :=
  ∀ v : Pointer, ArrUpdX R E I f [ptrV v] fun ps => ps ++ [adr v]

/-- `lean_array_set (own a, b i, own v)`: `List.set` (out of bounds the array unchanged, as
    `lean_array_set_panic`). -/
def ArrSetX (f : RtFn) : Prop :=
  ∀ (i v : Pointer) (k : Nat) (m₀ : MemoryState), NatObj R.nat m₀ (adr i) k →
    ArrUpdX R E I f [ptrV i, ptrV v] fun ps => ps.set k (adr v)

/-- `lean_array_fset (own a, b i, own v)` (in bounds). -/
def ArrFSetX (f : RtFn) : Prop :=
  ∀ (i v : Pointer) (k : Nat) (m₀ : MemoryState), NatObj R.nat m₀ (adr i) k →
    ArrUpdX R E I f [ptrV i, ptrV v] fun ps => if k < ps.length then ps.set k (adr v) else ps

/-- The swap of the words at `k` and `l` (unchanged when one is out of bounds). -/
def swapW (k l : Nat) (ps : List Nat) : List Nat :=
  match ps[k]?, ps[l]? with
  | some x, some y => (ps.set k y).set l x
  | _, _ => ps

/-- `lean_array_fswap (own a, b i, b j)` (in bounds) and `lean_array_swap` (out of bounds the
    array unchanged). -/
def ArrSwapX (f : RtFn) : Prop :=
  ∀ (i j : Pointer) (k l : Nat) (m₀ : MemoryState), NatObj R.nat m₀ (adr i) k →
    NatObj R.nat m₀ (adr j) l → ArrUpdX R E I f [ptrV i, ptrV j] (swapW k l)

/-- `lean_array_pop (own a)`. -/
def ArrPopX (f : RtFn) : Prop := ArrUpdX R E I f [] List.dropLast

/-- `lean_mk_empty_array_with_capacity (b c)`: a new empty array. -/
def ArrEmptyX (f : RtFn) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (c : Pointer) (n : Nat), HeapInv m →
    NatObj R.nat m (adr c) n →
    OkOrFail (f #[ptrV c] m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) []

/-- `lean_mk_array (own n, own v)` (`Array.replicate`). -/
def ArrReplX (f : RtFn) : Prop :=
  ∀ (T : List Nat) (m : MemoryState) (c v : Pointer) (n : Nat), HeapInv m →
    NatObj R.nat m (adr c) n →
    OkOrFail (f #[ptrV c, ptrV v] m) fun r => ExtendsX R E I T m r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧ ArrObjAt r.1 (adr p) (List.replicate n (adr v))

/-- A unary `Int` entry point with an `Int` result (`lean_int_neg`). -/
def IntFn1X (f : RtFn) (op : Int → Int) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (z : Int), HeapInv m → IntObj I m (adr a) z →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ IntObj I r.1 (adr p) (op z)

/-- A binary `Int` entry point with an `Int` result. -/
def IntFn2X (f : RtFn) (op : Int → Int → Int) : Prop :=
  ∀ (m : MemoryState) (a b : Pointer) (y z : Int), HeapInv m → IntObj I m (adr a) y →
    IntObj I m (adr b) z →
    OkOrFail (f #[ptrV a, ptrV b] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ IntObj I r.1 (adr p) (op y z)

/-- A unary `Int` test with a C `bool` result (`lean_int_dec_nonneg`), in the same memory. -/
def IntCmp1X (f : RtFn) (rel : Int → Bool) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (z : Int), HeapInv m → IntObj I m (adr a) z →
    OkOrFail (f #[ptrV a] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel z then 1 else 0)))]

/-- A binary `Int` comparison with a C `bool` result, in the same memory. -/
def IntCmp2X (f : RtFn) (rel : Int → Int → Bool) : Prop :=
  ∀ (m : MemoryState) (a b : Pointer) (y z : Int), HeapInv m → IntObj I m (adr a) y →
    IntObj I m (adr b) z →
    OkOrFail (f #[ptrV a, ptrV b] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel y z then 1 else 0)))]

/-- `lean_nat_to_int`, `lean_int_neg_succ_of_nat`: an integer from a number. -/
def IntOfNatX (f : RtFn) (op : Nat → Int) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (n : Nat), HeapInv m → NatObj R.nat m (adr a) n →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ IntObj I r.1 (adr p) (op n)

/-- `lean_nat_abs`: the absolute value, a number. -/
def IntNatAbsX (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (z : Int), HeapInv m → IntObj I m (adr a) z →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ NatObj R.nat r.1 (adr p) z.natAbs

/-- **The `Array` and `Int` entry points of the table implement their models**, at the oracle
    `E'`, for the layout of `RX` (encodings `E`, integer objects `I`). -/
structure RtModelsX (E' : CallOracle) : Prop where
  arrSize : ArrSizeX R E I (E' (sym "lean_array_get_size"))
  arrFGet : ArrFGetX R E I (E' (sym "lean_array_fget"))
  arrGet : ArrGetX R E I (E' (sym "lean_array_get"))
  arrPush : ArrPushX R E I (E' (sym "lean_array_push"))
  arrSet : ArrSetX R E I (E' (sym "lean_array_set"))
  arrFSet : ArrFSetX R E I (E' (sym "lean_array_fset"))
  arrFSwap : ArrSwapX R E I (E' (sym "lean_array_fswap"))
  arrSwap : ArrSwapX R E I (E' (sym "lean_array_swap"))
  arrPop : ArrPopX R E I (E' (sym "lean_array_pop"))
  arrEmpty : ArrEmptyX R E I (E' (sym "lean_mk_empty_array_with_capacity"))
  arrRepl : ArrReplX R E I (E' (sym "lean_mk_array"))
  intOfNat : IntOfNatX R I (E' (sym "lean_nat_to_int")) Int.ofNat
  intNegSucc : IntOfNatX R I (E' (sym "lean_int_neg_succ_of_nat")) Int.negSucc
  intAdd : IntFn2X I (E' (sym "lean_int_add")) (· + ·)
  intSub : IntFn2X I (E' (sym "lean_int_sub")) (· - ·)
  intMul : IntFn2X I (E' (sym "lean_int_mul")) (· * ·)
  intNeg : IntFn1X I (E' (sym "lean_int_neg")) (- ·)
  intEDiv : IntFn2X I (E' (sym "lean_int_ediv")) (· / ·)
  intEMod : IntFn2X I (E' (sym "lean_int_emod")) (· % ·)
  intTDiv : IntFn2X I (E' (sym "lean_int_div")) Int.tdiv
  intTMod : IntFn2X I (E' (sym "lean_int_mod")) Int.tmod
  intDivExact : IntFn2X I (E' (sym "lean_int_div_exact")) (· / ·)
  intDecEq : IntCmp2X I (E' (sym "lean_int_dec_eq")) fun y z => decide (y = z)
  intDecLt : IntCmp2X I (E' (sym "lean_int_dec_lt")) fun y z => decide (y < z)
  intDecLe : IntCmp2X I (E' (sym "lean_int_dec_le")) fun y z => decide (y ≤ z)
  intDecNonneg : IntCmp1X I (E' (sym "lean_int_dec_nonneg")) fun z => decide (0 ≤ z)
  intNatAbs : IntNatAbsX R I (E' (sym "lean_nat_abs"))

/-- **An oracle that fails everywhere meets the models** (every model allows failure). -/
theorem RtModelsX.ofFail {E' : CallOracle} (h : ∀ s a m, ∃ e, E' s a m = .fail e) :
    RtModelsX R E I E' := by
  have hf : ∀ s a m (Q : MemoryState × Array RuntimeValue → Prop), OkOrFail (E' s a m) Q :=
    fun s a m _ => let ⟨e, he⟩ := h s a m; .inl ⟨e, he⟩
  constructor <;>
    simp only [ArrSizeX, ArrFGetX, ArrGetX, ArrPushX, ArrSetX, ArrFSetX, ArrSwapX, ArrPopX,
      ArrUpdX, ArrEmptyX, ArrReplX, IntOfNatX, IntFn1X, IntFn2X, IntCmp1X, IntCmp2X,
      IntNatAbsX] <;> intros <;> exact hf _ _ _ _

end

/-! ## Per entry, at the level of values -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep}

/-- **`push` on values**: for an array value `va` (elements `xs`) at `a` and a value `vv` at `v`,
    with no value at `T`, at an element word of `a` or at `v` depending on the array object, the
    result is related to every value that encodes `xs ++ [vv]`, and the values at `T` are kept. -/
theorem push_rx {f : RtFn} (hf : ArrPushX R E I f) {T : List Nat} {M : MemoryState}
    {a v : Pointer} {va vv : IVal} {xs : List IVal} (hinv : HeapInv M) (hva : E.arr va = some xs)
    (ha : RX R E I M va (adr a)) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (f #[ptrV a, ptrV v] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (xs ++ [vv]) → RX R E I r.1 w (adr p) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  have := hf v (T ++ adr v :: ps) M a ps hinv hobj (hu ps hobj)
  refine OkOrFail.mono this fun r ⟨hx, hi, p, hp, hobj'⟩ => ⟨hx.sub fun b hb => by simp [hb], hi,
    p, hp, fun w hw => .arr hw hobj' (rxl_append (.lcons (hx.vals _ _ (by simp) hXv hv) .lnil)
      (rxl_frame hx (fun q hq => by simp [hq]) hXs hxs))⟩

/-- **`set!` on values** (index `k`; out of bounds the elements unchanged). -/
theorem set_rx {f : RtFn} (hf : ArrSetX R E I f) {T : List Nat} {M : MemoryState}
    {a i v : Pointer} {va vv : IVal} {xs : List IVal} {k : Nat} {m₀ : MemoryState} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hi : NatObj R.nat m₀ (adr i) k)
    (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (f #[ptrV a, ptrV i, ptrV v] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (xs.set k vv) → RX R E I r.1 w (adr p) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  have := hf i v k m₀ hi (T ++ adr v :: ps) M a ps hinv hobj (hu ps hobj)
  refine OkOrFail.mono this fun r ⟨hx, hi', p, hp, hobj'⟩ => ⟨hx.sub fun b hb => by simp [hb],
    hi', p, hp, fun w hw => .arr hw hobj'
      (rxl_set (rxl_frame hx (fun q hq => by simp [hq]) hXs hxs) k (hx.vals _ _ (by simp) hXv hv))⟩

/-- **`set` on values** (index `k` in bounds). -/
theorem fset_rx {f : RtFn} (hf : ArrFSetX R E I f) {T : List Nat} {M : MemoryState}
    {a i v : Pointer} {va vv : IVal} {xs : List IVal} {k : Nat} {m₀ : MemoryState} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hi : NatObj R.nat m₀ (adr i) k)
    (hk : k < xs.length) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (f #[ptrV a, ptrV i, ptrV v] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (xs.set k vv) → RX R E I r.1 w (adr p) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  have hkp : k < ps.length := by rw [← hxs.length]; exact hk
  have := hf i v k m₀ hi (T ++ adr v :: ps) M a ps hinv hobj (hu ps hobj)
  refine OkOrFail.mono this fun r ⟨hx, hi', p, hp, hobj'⟩ => ⟨hx.sub fun b hb => by simp [hb],
    hi', p, hp, fun w hw => .arr hw (by simpa only [hkp, ite_true] using hobj')
      (rxl_set (rxl_frame hx (fun q hq => by simp [hq]) hXs hxs) k (hx.vals _ _ (by simp) hXv hv))⟩

/-- **`pop` on values.** -/
theorem pop_rx {f : RtFn} (hf : ArrPopX R E I f) {T : List Nat} {M : MemoryState}
    {a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M) (hva : E.arr va = some xs)
    (ha : RX R E I M va (adr a)) (hXs : XVals R xs)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ ps) M (adr a)) :
    OkOrFail (f #[ptrV a] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some xs.dropLast → RX R E I r.1 w (adr p) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  have := hf (T ++ ps) M a ps hinv hobj (hu ps hobj)
  refine OkOrFail.mono this fun r ⟨hx, hi', p, hp, hobj'⟩ => ⟨hx.sub fun b hb => by simp [hb],
    hi', p, hp, fun w hw => .arr hw hobj'
      (rxl_dropLast (rxl_frame hx (fun q hq => by simp [hq]) hXs hxs))⟩

/-- **`size` on values**: the result is the number of elements. -/
theorem size_rx {f : RtFn} (hf : ArrSizeX R E I f) {T : List Nat} {M : MemoryState}
    {a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M) (hva : E.arr va = some xs)
    (ha : RX R E I M va (adr a)) (hn : E.Plain (.num xs.length)) :
    OkOrFail (f #[ptrV a] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ w : Pointer, r.2 = #[ptrV w] ∧ RX R E I r.1 (.num xs.length) (adr w) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  refine OkOrFail.mono (hf T M a ps hinv hobj) fun r ⟨hx, hi, w, hw, hn'⟩ =>
    ⟨hx, hi, w, hw, .num hn (by rw [hxs.length]; exact hn')⟩

/-- **`getInternal` on values** (index in bounds): the result is the element, when the
    elements' words are among `T`. -/
theorem fget_rx {f : RtFn} (hf : ArrFGetX R E I f) {T : List Nat} {M : MemoryState}
    {a i : Pointer} {va : IVal} {xs : List IVal} {k : Nat} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hi : NatObj R.nat M (adr i) k)
    (hk : k < xs.length) (hXs : XVals R xs)
    (hT : ∀ ps, ArrObjAt M (adr a) ps → ∀ q ∈ ps, q ∈ T) :
    OkOrFail (f #[ptrV a, ptrV i] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ x : Pointer, r.2 = #[ptrV x] ∧ RX R E I r.1 xs[k] (adr x) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  obtain ⟨hkp, hrx⟩ := rxl_getElem hxs hk
  refine OkOrFail.mono (hf T M a i ps k hinv hobj hi hkp) fun r ⟨hx, hi', x, hx2, hxk⟩ =>
    ⟨hx, hi', x, hx2, ?_⟩
  have hq : ps[k] = adr x := by rw [List.getElem?_eq_getElem hkp] at hxk; exact Option.some.inj hxk
  rw [← hq]
  exact hx.vals _ _ (hT ps hobj _ (List.getElem_mem hkp)) ((xvals_iff xs).1 hXs _ (List.getElem_mem hk))
    hrx

end

end PureVeir.Proof
