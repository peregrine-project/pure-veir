module

public import PureVeir.Proof.PrimSpec

/-!
# The `Array` and `Int` entry points of Lean's runtime and their models

The `Array` and `Int` operations that the compiler front end's array development realises (lean-to-lambdabox
`proof/Middle/MachineFrag/ArrayInt.lean`, `aiOps`) are `@[extern]` functions of Lean's runtime
(`lean.h`); an emitted program calls them as external functions of the module. As for the `Nat`
entry points of the Lean-runtime development (`RtModels`, `PrimSpec.lean`), each entry point has a model: on
arguments that represent values, it fails (out of memory) or returns a word that represents the
result. The representations are the runtime's choice, as `NatRep` is:

* `ArrRep`: an array object at an address holds a list of element words (the boxed or object
  words of the elements);
* `IntRep`: a word represents an integer (a scalar box or an `mpz` object).

`RtModelsAI A I N E` has one field per entry point; `RtModelsAI.ofFail`: an oracle that fails
everywhere meets them (every model allows failure), so the assumption is satisfiable.
`aiRtSym` is the table from the Lean name of the operation to its entry point.

The argument conventions are `lean.h`'s: owned array arguments (`lean_obj_arg`) may be updated in
place, so the models of `push`, `set`, `swap` state only that the memory after the call extends
the memory before it outside the argument array (`RtUpd`), not `RtAlloc`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

/-- The representation of array objects: the object at address `a` is an array whose elements
    are the words `xs`. -/
structure ArrRep where
  At : MemoryState → Nat → List Nat → Prop
  mono : ∀ {m m' : MemoryState} {a : Nat} {xs : List Nat}, Extends m m' → At m a xs → At m' a xs

/-- The representation of integers: the word `a` represents `z` (a scalar box or an object). -/
structure IntRep where
  At : MemoryState → Nat → Int → Prop
  mono : ∀ {m m' : MemoryState} {a : Nat} {z : Int}, Extends m m' → At m a z → At m' a z

/-- The memory after a call that may update the array at `a` in place: VeIR's memory invariant
    holds, and the memory extends the memory before the call. -/
structure RtUpd (m m' : MemoryState) : Prop where
  ext : Extends m m'
  heap : HeapInv m'

/-- An external function of the runtime. -/
abbrev RtFn := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- A pointer argument or result. -/
def ptrV (p : Pointer) : RuntimeValue := .addr (.val p)

/-- The address of a pointer, as the representations read it. -/
abbrev adr (p : Pointer) : Nat := p.address.toNat

/-! ## The models -/

/-- `lean_mk_empty_array_with_capacity (cap)`: a new empty array. -/
def ArrEmpty (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (c : Pointer) (n : Nat), HeapInv m → NatObj N m (adr c) n →
    OkOrFail (f #[ptrV c] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ A.At r.1 (adr p) List.nil

/-- `lean_array_mk (l)` (`Array.mk`): the array of the elements of a list object; the list is read
    through the runtime's own representation of `List`, so the model only gives an array. -/
def ArrMk (A : ArrRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (l : Pointer), HeapInv m →
    OkOrFail (f #[ptrV l] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, ∃ xs : List Nat, r.2 = #[ptrV p] ∧ A.At r.1 (adr p) xs

/-- `lean_array_get_size (a)`: the number of elements, a boxed number. -/
def ArrSize (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (xs : List Nat), HeapInv m → A.At m (adr a) xs →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ w : Pointer, r.2 = #[ptrV w] ∧ NatObj N r.1 (adr w) xs.length

/-- `lean_array_push (a, v)`: the array with `v` appended. -/
def ArrPush (A : ArrRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a v : Pointer) (xs : List Nat), HeapInv m → A.At m (adr a) xs →
    OkOrFail (f #[ptrV a, ptrV v] m) fun r =>
      RtUpd m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ A.At r.1 (adr p) (xs ++ adr v :: List.nil)

/-- `lean_array_fget (a, i)` (`Array.getInternal`, in bounds): the element at `i`, in the same
    memory. -/
def ArrFGet (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a i : Pointer) (xs : List Nat) (k : Nat), HeapInv m → A.At m (adr a) xs →
    NatObj N m (adr i) k → k < xs.length →
    OkOrFail (f #[ptrV a, ptrV i] m) fun r =>
      r.1 = m ∧ ∃ x : Pointer, r.2 = #[ptrV x] ∧ xs[k]? = some (adr x)

/-- `lean_array_get (d, a, i)` (`Array.get!Internal`): the element at `i`, or the default `d`. -/
def ArrGet (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (d a i : Pointer) (xs : List Nat) (k : Nat), HeapInv m →
    A.At m (adr a) xs → NatObj N m (adr i) k →
    OkOrFail (f #[ptrV d, ptrV a, ptrV i] m) fun r =>
      RtAlloc m r.1 ∧ ∃ x : Pointer, r.2 = #[ptrV x] ∧ adr x = (xs[k]?).getD (adr d)

/-- `lean_array_set (a, i, v)` (`Array.set!`): `List.set` (no change out of bounds). -/
def ArrSet (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a i v : Pointer) (xs : List Nat) (k : Nat), HeapInv m →
    A.At m (adr a) xs → NatObj N m (adr i) k →
    OkOrFail (f #[ptrV a, ptrV i, ptrV v] m) fun r =>
      RtUpd m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ A.At r.1 (adr p) (xs.set k (adr v))

/-- `lean_array_fswap (a, i, j)` (`Array.swap`, in bounds). -/
def ArrSwap (A : ArrRep) (N : NatRep) (f : RtFn) : Prop :=
  ∀ (m : MemoryState) (a i j : Pointer) (xs : List Nat) (k l x y : Nat), HeapInv m →
    A.At m (adr a) xs → NatObj N m (adr i) k → NatObj N m (adr j) l → xs[k]? = some x →
    xs[l]? = some y →
    OkOrFail (f #[ptrV a, ptrV i, ptrV j] m) fun r =>
      RtUpd m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ A.At r.1 (adr p) ((xs.set k y).set l x)

/-- A unary `Int` entry point with an `Int` result. -/
def IntFn1 (I : IntRep) (f : RtFn) (op : Int → Int) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (z : Int), HeapInv m → I.At m (adr a) z →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ I.At r.1 (adr p) (op z)

/-- A binary `Int` entry point with an `Int` result (`lean_int_add`, `_mul`, `_ediv`, `_emod`). -/
def IntFn2 (I : IntRep) (f : RtFn) (op : Int → Int → Int) : Prop :=
  ∀ (m : MemoryState) (a b : Pointer) (y z : Int), HeapInv m → I.At m (adr a) y →
    I.At m (adr b) z →
    OkOrFail (f #[ptrV a, ptrV b] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ I.At r.1 (adr p) (op y z)

/-- `lean_int_dec_eq (a, b)`: a C `bool` (an `i8`), in the same memory. -/
def IntCmp2 (I : IntRep) (f : RtFn) (rel : Int → Int → Bool) : Prop :=
  ∀ (m : MemoryState) (a b : Pointer) (y z : Int), HeapInv m → I.At m (adr a) y →
    I.At m (adr b) z →
    OkOrFail (f #[ptrV a, ptrV b] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel y z then 1 else 0)))]

/-- `lean_nat_to_int (n)`, `lean_int_neg_succ_of_nat (n)`: an integer from a number. -/
def IntOfNat (I : IntRep) (N : NatRep) (f : RtFn) (op : Nat → Int) : Prop :=
  ∀ (m : MemoryState) (a : Pointer) (n : Nat), HeapInv m → NatObj N m (adr a) n →
    OkOrFail (f #[ptrV a] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ I.At r.1 (adr p) (op n)

/-- **The `Array` and `Int` entry points implement their models**, at the oracle `E`, for the
    representations `A`, `I` and the representation `N` of runtime numbers. -/
structure RtModelsAI (A : ArrRep) (I : IntRep) (N : NatRep) (E : CallOracle) : Prop where
  arrEmpty : ArrEmpty A N (E (sym "lean_mk_empty_array_with_capacity"))
  arrMk : ArrMk A (E (sym "lean_array_mk"))
  arrSize : ArrSize A N (E (sym "lean_array_get_size"))
  arrPush : ArrPush A (E (sym "lean_array_push"))
  arrFGet : ArrFGet A N (E (sym "lean_array_fget"))
  arrGet : ArrGet A N (E (sym "lean_array_get"))
  arrSet : ArrSet A N (E (sym "lean_array_set"))
  arrSwap : ArrSwap A N (E (sym "lean_array_fswap"))
  intOfNat : IntOfNat I N (E (sym "lean_nat_to_int")) Int.ofNat
  intNegSucc : IntOfNat I N (E (sym "lean_int_neg_succ_of_nat")) Int.negSucc
  intAdd : IntFn2 I (E (sym "lean_int_add")) (· + ·)
  intMul : IntFn2 I (E (sym "lean_int_mul")) (· * ·)
  intNeg : IntFn1 I (E (sym "lean_int_neg")) (- ·)
  intEDiv : IntFn2 I (E (sym "lean_int_ediv")) (· / ·)
  intEMod : IntFn2 I (E (sym "lean_int_emod")) (· % ·)
  intDecEq : IntCmp2 I (E (sym "lean_int_dec_eq")) fun y z => decide (y = z)

/-- **An oracle that fails everywhere meets the models** (every model allows failure). -/
theorem RtModelsAI.ofFail (A : ArrRep) (I : IntRep) (N : NatRep) {E : CallOracle}
    (h : ∀ s a m, ∃ e, E s a m = .fail e) : RtModelsAI A I N E := by
  have hf : ∀ s a m (Q : MemoryState × Array RuntimeValue → Prop), OkOrFail (E s a m) Q :=
    fun s a m _ => let ⟨e, he⟩ := h s a m; .inl ⟨e, he⟩
  constructor <;>
    simp only [ArrEmpty, ArrMk, ArrSize, ArrPush, ArrFGet, ArrGet, ArrSet, ArrSwap, IntOfNat, IntFn1,
      IntFn2, IntCmp2] <;> intros <;> exact hf _ _ _ _

/-! ## The entry point of each operation -/

/-- The runtime entry point of each realised `Array` and `Int` operation, by its Lean name. -/
def aiRtSym : Lean.Name → Option String
  | ``Array.emptyWithCapacity => some "lean_mk_empty_array_with_capacity"
  | ``Array.mk => some "lean_array_mk"
  | ``Array.size => some "lean_array_get_size"
  | ``Array.push => some "lean_array_push"
  | ``Array.getInternal => some "lean_array_fget"
  | ``Array.get!Internal => some "lean_array_get"
  | ``Array.set! => some "lean_array_set"
  | ``Array.swap => some "lean_array_fswap"
  | ``Int.ofNat => some "lean_nat_to_int"
  | ``Int.negSucc => some "lean_int_neg_succ_of_nat"
  | ``Int.add => some "lean_int_add"
  | ``Int.mul => some "lean_int_mul"
  | ``Int.neg => some "lean_int_neg"
  | ``Int.ediv => some "lean_int_ediv"
  | ``Int.emod => some "lean_int_emod"
  | ``Int.decEq => some "lean_int_dec_eq"
  | _ => none

/-- The entry points of the table. -/
def aiRtNames : List String :=
  "lean_mk_empty_array_with_capacity" :: "lean_array_mk" :: "lean_array_get_size" ::
    "lean_array_push" :: "lean_array_fget" :: "lean_array_get" :: "lean_array_set" ::
    "lean_array_fswap" :: "lean_nat_to_int" :: "lean_int_neg_succ_of_nat" :: "lean_int_add" ::
    "lean_int_mul" :: "lean_int_neg" :: "lean_int_ediv" :: "lean_int_emod" ::
    "lean_int_dec_eq" :: List.nil

theorem aiRtSym_mem {g : Lean.Name} {s : String} (h : aiRtSym g = some s) : s ∈ aiRtNames := by
  unfold aiRtSym at h
  split at h <;> (try cases h) <;> simp [aiRtNames]

end PureVeir.Proof
