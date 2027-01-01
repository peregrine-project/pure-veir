module

public import PureVeir.Proof.SimFapT
public import PureVeir.Semantics.Builtins
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Specifications of the builtins

The emitter compiles every builtin of `builtinSig` that a program calls to a function of the
module (`compileBuiltin`): the `Nat` builtins test that their arguments are boxed numbers (the
low bit of the pointer), compute on the unboxed numbers inline, and box the result; an argument
that is not a box, or a result of `2^63` or more, goes to the entry point of Lean's runtime
(`lean_nat_big_*`, `lean_big_usize_to_nat`, `lean_nat_overflow_mul`, …, the Lean-runtime development), an
external of the module. `PrimFnSpec R T g ps rt fn` says that the run of `fn` (by `runFuncCFG`,
with any oracle that fails at `pg_unsupported` and whose runtime entry points meet their models,
`RtModels`) on arguments related to `vs` fails or returns a value related to the result of the
λpure builtin, in an extension of the memory.

The functions are written out as literals (`cmpFn`, …); `compileBuiltin` emits them
(`emit_decEq`, …, by `decide +kernel` in `PureVeirTest/PrimNonVacuity.lean`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The specification of an emitted builtin -/

/-- The meaning of the builtin `g` in the λpure semantics (`impurePrims`), applied to `vs`. -/
def primRes (g : Name) (vs : List IVal) : Option IVal :=
  match impurePrims false g with
  | some (ar, f) => if ar = vs.length then f vs else none
  | none => none

/-! ## The runtime entry points and their models -/

/-- The memory `m'` after a call of a runtime entry point from `m`: the objects of `m` are objects
    of `m'` at the same index, the bytes of the live objects of `m` are unchanged, the symbols and
    the depth are those of `m`, and `m'` keeps the heap invariant; `m'` may have new objects (the
    result is allocated outside the existing objects). -/
structure RtAlloc (m m' : MemoryState) : Prop where
  ext : Extends m m'
  heap : HeapInv m'
  objects : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m'.objects[i]? = some o
  bytes : ∀ a : Nat, (∃ o ∈ m.objects, o.live = true ∧ o.base.toNat ≤ a ∧ a < o.base.toNat + o.size) →
    m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)
  depth : m'.depth = m.depth

/-- The model of a binary `Nat` entry point with a `Nat` result (`lean_nat_big_add`, …): on two
    objects that represent numbers `a`, `b`, not both boxes, it fails (out of memory) or returns
    an object that represents `op a b`, allocated outside the existing objects (`RtAlloc`). -/
def NatFn2 (N : NatRep) (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a b)

/-- The model of a `Nat` comparison entry point (`lean_nat_big_eq`, `_lt`, `_le`; a C `bool`, an
    `i8`): on two numbers, not both boxes, it returns `1` if `rel a b` and `0` otherwise, in the
    same memory. -/
def NatCmp2 (N : NatRep) (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (rel : Nat → Nat → Bool) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0)))]

/-- The model of `lean_big_usize_to_nat` and `lean_big_uint64_to_nat`: on a 64-bit word `x` of
    `2^63` or more, an object that represents `x`. -/
def NatOfWord (N : NatRep) (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) :
    Prop :=
  ∀ (m : MemoryState) (x : BitVec 64), HeapInv m → 2 ^ 63 ≤ x.toNat →
    OkOrFail (f #[.int 64 (.val x)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat x.toNat

/-- The model of `lean_nat_overflow_mul`: on two 64-bit words, an object that represents their
    product (in `ℕ`). -/
def NatOvfMul (N : NatRep) (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) :
    Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj N r.1 p'.address.toNat (x.toNat * y.toNat)

/-- The model of `lean_uintN_of_big_nat` (`lean_usize_of_big_nat`, `w = 64`): on a runtime number
    `n ≥ 2^63`, the `w`-bit word `n mod 2^w`, in the same memory. -/
def UOfBigNat (N : NatRep) (w : Nat)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (n : Nat), HeapInv m → 2 ^ 63 ≤ n → N.At m p.address.toNat n →
    OkOrFail (f #[.addr (.val p)] m) fun r => r.1 = m ∧ r.2 = #[.int w (.val (BitVec.ofNat w n))]

/-- The model of a binary `Nat` entry point that takes every pair of numbers, boxes or runtime
    number objects (`lean_nat_pow`, `lean_nat_shiftl` of `lean.h`, arguments borrowed): on two
    objects that represent numbers `a`, `b`, it fails or returns an object that represents
    `op a b`, allocated outside the existing objects (`RtAlloc`). Lean's runtime fails (an
    internal panic) where an operand is out of its range (the exponent of `lean_nat_pow`, the
    shift of `lean_nat_shiftl`, not a box); a model that allows failure covers those cases. -/
def NatFnAll (N : NatRep)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a b)

/-- The unary form of `NatFnAll` (`lean_nat_log2`, argument borrowed): on an object that represents
    `a`, box or number object, the entry point fails or returns an object that represents `op a`,
    allocated outside the existing objects. -/
def NatFnAll1 (N : NatRep)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (op : Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (a : Nat), HeapInv m → NatObj N m p.address.toNat a →
    OkOrFail (f #[.addr (.val p)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a)

/-- The pointers of a list of arguments, as values of VeIR. -/
abbrev linkArgs (xs : List (Pointer × Nat)) : List RuntimeValue := xs.map fun x => .addr (.val x.1)

/-- **The model of a linked primitive of any arity** (`natCalls`, arguments borrowed): on `ar` objects
    `x.1` that represent the numbers `x.2`, the entry point fails or returns an object that represents
    `op` of the numbers, allocated outside the existing objects (`RtAlloc`: the arguments are
    unchanged). `NatFnAll` and `NatFnAll1` are the cases of two and one arguments (`natFnN_two`,
    `natFnN_one`). -/
def NatFnN (N : NatRep)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (ar : Nat) (op : List Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → xs.length = ar →
    (∀ x ∈ xs, NatObj N m x.1.address.toNat x.2) →
    OkOrFail (f (linkArgs xs).toArray m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj N r.1 p'.address.toNat (op (xs.map (·.2)))

theorem natFnN_two {N : NatRep} {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {op : List Nat → Nat} : NatFnN N f 2 op ↔ NatFnAll N f fun a b => op [a, b] := by
  constructor
  · intro h m p q a b hm ha hb
    exact h m [(p, a), (q, b)] hm rfl (by simp [ha, hb])
  · intro h m xs hm hl hx
    match xs, hl with
    | [(p, a), (q, b)], _ => exact h m p q a b hm (hx (p, a) (by simp)) (hx (q, b) (by simp))

theorem natFnN_one {N : NatRep} {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    {op : List Nat → Nat} : NatFnN N f 1 op ↔ NatFnAll1 N f fun a => op [a] := by
  constructor
  · intro h m p a hm ha
    exact h m [(p, a)] hm rfl (by simp [ha])
  · intro h m xs hm hl hx
    match xs, hl with
    | [(p, a)], _ => exact h m p a hm (hx (p, a) (by simp))

/-- The model of `lean_nat_pow`. -/
abbrev NatPowFn (N : NatRep)
    (f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  NatFnAll N f (· ^ ·)

/-- The runtime entry points the emitted builtins call implement their models, at the oracle
    `E` (a symbol `@"lean_…"`), for the representation `N` of runtime numbers. One field per
    entry point. -/
structure RtModels (N : NatRep) (E : CallOracle) : Prop where
  add : NatFn2 N (E (sym "lean_nat_big_add")) (· + ·)
  sub : NatFn2 N (E (sym "lean_nat_big_sub")) (· - ·)
  mul : NatFn2 N (E (sym "lean_nat_big_mul")) (· * ·)
  div : NatFn2 N (E (sym "lean_nat_big_div")) (· / ·)
  mod : NatFn2 N (E (sym "lean_nat_big_mod")) (· % ·)
  land : NatFn2 N (E (sym "lean_nat_big_land")) (· &&& ·)
  lor : NatFn2 N (E (sym "lean_nat_big_lor")) (· ||| ·)
  xor : NatFn2 N (E (sym "lean_nat_big_xor")) (· ^^^ ·)
  shiftr : NatFn2 N (E (sym "lean_nat_big_shiftr")) (· >>> ·)
  eq : NatCmp2 N (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : NatCmp2 N (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : NatCmp2 N (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  overflowMul : NatOvfMul N (E (sym "lean_nat_overflow_mul"))
  usizeToNat : NatOfWord N (E (sym "lean_big_usize_to_nat"))
  uint64ToNat : NatOfWord N (E (sym "lean_big_uint64_to_nat"))
  uint8OfNat : UOfBigNat N 8 (E (sym "lean_uint8_of_big_nat"))
  uint16OfNat : UOfBigNat N 16 (E (sym "lean_uint16_of_big_nat"))
  uint32OfNat : UOfBigNat N 32 (E (sym "lean_uint32_of_big_nat"))
  uint64OfNat : UOfBigNat N 64 (E (sym "lean_uint64_of_big_nat"))
  usizeOfNat : UOfBigNat N 64 (E (sym "lean_usize_of_big_nat"))
  /-- The linked primitives, of any arity. -/
  calls : ∀ e ∈ natCalls, NatFnN N (E (sym e.sym)) e.ar e.f

/-- A property of the entries of `natCalls` from the four functions of Lean's runtime and the rest. -/
theorem natCalls_cases {P : NatCall → Prop}
    (pow : P ⟨``Nat.pow, 2, "lean_nat_pow", fun | [a, b] => a ^ b | _ => 0⟩)
    (shiftl : P ⟨``Nat.shiftLeft, 2, "lean_nat_shiftl", fun | [a, b] => a <<< b | _ => 0⟩)
    (gcd : P ⟨``Nat.gcd, 2, "lean_nat_gcd", fun | [a, b] => Nat.gcd a b | _ => 0⟩)
    (log2 : P ⟨``Nat.log2, 1, "lean_nat_log2", fun | [a] => Nat.log2 a | _ => 0⟩)
    (rest : ∀ e ∈ natKernels, P e) : ∀ e ∈ natCalls, P e := by
  intro e he
  rw [← List.take_append_drop 4 natCalls, List.mem_append] at he
  rcases he with he | he
  · simp only [natCalls, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  · exact rest e he

theorem RtModels.pow {N : NatRep} {E : CallOracle} (h : RtModels N E) :
    NatFnAll N (E (sym "lean_nat_pow")) (· ^ ·) := natFnN_two.mp (h.calls natCalls[0] (List.getElem_mem _))

theorem RtModels.shiftl {N : NatRep} {E : CallOracle} (h : RtModels N E) :
    NatFnAll N (E (sym "lean_nat_shiftl")) (· <<< ·) := natFnN_two.mp (h.calls natCalls[1] (List.getElem_mem _))

theorem RtModels.gcd {N : NatRep} {E : CallOracle} (h : RtModels N E) :
    NatFnAll N (E (sym "lean_nat_gcd")) Nat.gcd := natFnN_two.mp (h.calls natCalls[2] (List.getElem_mem _))

theorem RtModels.log2 {N : NatRep} {E : CallOracle} (h : RtModels N E) :
    NatFnAll1 N (E (sym "lean_nat_log2")) Nat.log2 := natFnN_one.mp (h.calls natCalls[3] (List.getElem_mem _))

/-- An oracle that fails everywhere meets the models (every model allows failure). -/
theorem RtModels.ofFail (N : NatRep) {E : CallOracle} (h : ∀ s a m, ∃ e, E s a m = .fail e) :
    RtModels N E := by
  have hf : ∀ s a m (Q : MemoryState × Array RuntimeValue → Prop), OkOrFail (E s a m) Q :=
    fun s a m _ => let ⟨e, he⟩ := h s a m; .inl ⟨e, he⟩
  exact ⟨fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ => hf _ _ _ _, fun _ _ _ _ => hf _ _ _ _, fun _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ => hf _ _ _ _, fun _ _ _ _ _ _ => hf _ _ _ _,
    fun _ _ _ _ _ _ _ => hf _ _ _ _⟩

/-- The emitted function `fn` of the builtin `g` with parameter representations `ps` and result
    representation `rt` meets the λpure meaning of `g`: for a type map `T` that gives the integer
    types, every oracle that fails at `pg_unsupported` and whose runtime entry points meet their
    models for `R.nat` (`RtModels`, the Lean-runtime development), every fuel, and arguments related to `vs` with
    `primRes g vs = some w`, the run fails or returns one value related to `w`, in a memory that
    extends `m`. -/
def PrimFnSpec (R : RtCtx) (T : MTy → TypeAttr) (g : Name) (ps : List RTy) (rt : RTy)
    (fn : MFunc) : Prop :=
  (∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩) →
  ∀ (call : CallOracle), (∀ a m, ∃ e, call (sym "pg_unsupported") a m = .fail e) →
  RtModels R.nat call →
  ∀ (k : Nat) (m : MemoryState) (vs : List IVal) (args : List RuntimeValue) (w : IVal),
    HeapInv m → RvListT R m ps vs args → primRes g vs = some w →
    OkOrFail (runFuncCFG T call k fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv

/-! ## Boxed numbers as integers -/

/-- A pointer related to the number `n` at the object representation represents `n` (`NatObj`:
    the box `2n+1`, or a runtime number object). -/
theorem rv_obj_num {R : RtCtx} {m : MemoryState} {n : Nat} {rv : RuntimeValue}
    (h : Rv R m .obj (.num n) rv) :
    ∃ p : Pointer, rv = .addr (.val p) ∧ NatObj R.nat m p.address.toNat n := by
  match rv, h with
  | .addr (.val p), h =>
    simp only [Rv, RObj] at h
    exact ⟨p, rfl, h⟩

theorem natObj_box_iff {N : NatRep} {m : MemoryState} {a n : Nat} (h : NatObj N m a n) :
    a % 2 = 1 ↔ n < 2 ^ 63 := by
  rcases h with ⟨hn, rfl⟩ | ⟨hn, hA⟩
  · simp only [boxWord, hn, iff_true]; omega
  · have := (N.tag hA).2.1; omega

theorem toBitVec_lshr_one {p : Pointer} {n : Nat} (h : p.address.toNat = 2 * n + 1) :
    p.address.toBitVec >>> (1#64) = BitVec.ofNat 64 n := by
  apply BitVec.eq_of_toNat_eq
  have h64 := p.address.toNat_lt
  rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
  simp only [UInt64.toNat_toBitVec, BitVec.toNat_ofNat] at *
  rw [h, Nat.shiftRight_eq_div_pow]
  simp only [show 1 % 2 ^ 64 = 1 from rfl, Nat.pow_one]
  omega

theorem toBitVec_lshr_one' {p : Pointer} {n : Nat} (h : p.address.toNat = 2 * n + 1) :
    p.address.toBitVec >>> 1 = BitVec.ofNat 64 n := by
  have := toBitVec_lshr_one h
  rw [BitVec.ushiftRight_eq'] at this
  exact this

theorem toBitVec_and_one {p q : Pointer} {a b : Nat} (ha : p.address.toNat = 2 * a + 1)
    (hb : q.address.toNat = 2 * b + 1) :
    p.address.toBitVec &&& q.address.toBitVec &&& 1#64 = 1#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, UInt64.toNat_toBitVec, ha, hb]
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
  have := Nat.and_mod_two_pow (a := 2 * a + 1) (b := 2 * b + 1) (n := 1)
  simp only [Nat.pow_one] at this
  rw [this, show (2 * a + 1) % 2 = 1 by omega, show (2 * b + 1) % 2 = 1 by omega]
  rfl


/-! ## Comparisons: `Nat.decEq`, `Nat.beq`, `Nat.decLt`, `Nat.blt`, `Nat.decLe`, `Nat.ble` -/

/-- The runs of a function of several blocks with fuel 0 fail. -/
theorem runFuncCFG_zero (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) :
    ∃ e, runFuncCFG T call 0 fn args m = .fail e := by
  unfold runFuncCFG
  split
  · split
    · exact ⟨none, by simp [runFrom]⟩
    · exact ⟨none, rfl⟩
  · exact ⟨none, rfl⟩

/-- The first block of an emitted binary `Nat` builtin: both arguments boxes? -/
def natEntry : MBlock :=
  { label := "entry", args := [("x0", .ptr), ("x1", .ptr)],
    ops := #[.cast "v2" "ptrtoint" .ptr (.i 64) "x0",
             .cast "v3" "ptrtoint" .ptr (.i 64) "x1",
             .const "c4" (.i 64) 1,
             .binop "v5" "and" (.i 64) "v2" "v3",
             .binop "v6" "and" (.i 64) "v5" "c4",
             .icmp "v7" 0 (.i 64) "v6" "c4"],
    term := .condBr "v7" "small" [] "big" [] }

/-- The slow path of an emitted binary `Nat` builtin: the runtime's entry point `g` on the two
    arguments. -/
def natBig (rty : MTy) (g : String) : MBlock :=
  { label := "big", args := [], ops := #[.call "v8" rty g [("x0", .ptr), ("x1", .ptr)]],
    term := .ret ("v8", rty) }

/-- The function the emitter emits for a `Nat` comparison with the `icmp` predicate `pred` and
    the runtime entry point `g` (`builtinBody`, `cmp`). -/
def cmpFn (name : String) (pred : Nat) (g : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .i 8,
    blocks := [natEntry, natBig (.i 8) g,
      { label := "small", args := [],
        ops := #[.binop "v9" "lshr" (.i 64) "v2" "c4",
                 .binop "v10" "lshr" (.i 64) "v3" "c4",
                 .const "c11" (.i 64) 0,
                 .icmp "v12" pred (.i 64) "v9" "v10",
                 .cast "v13" "zext" (.i 1) (.i 8) "v12"],
        term := .ret ("v13", .i 8) }] }

theorem toBitVec_and2_one_even {p q : Pointer}
    (h : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1)) :
    (p.address.toBitVec &&& q.address.toBitVec &&& 1#64 == 1#64) = false := by
  rw [beq_eq_false_iff_ne]
  intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_and, UInt64.toNat_toBitVec] at this
  rw [show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
  have h2 := Nat.and_mod_two_pow (a := p.address.toNat) (b := q.address.toNat) (n := 1)
  simp only [Nat.pow_one] at h2
  rw [h2] at this
  apply h
  rcases Nat.mod_two_eq_zero_or_one p.address.toNat with h0 | h0 <;>
    rcases Nat.mod_two_eq_zero_or_one q.address.toNat with h1 | h1 <;> simp_all

set_option maxRecDepth 20000 in
/-- The slow path of a binary `Nat` builtin: an argument that is not a box goes to `g`. -/
theorem run_big2 (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (rty : MTy) (g : String)
    (rest : List MBlock) (hb : fn.blocks = natEntry :: natBig rty g :: rest) (k : Nat)
    (m : MemoryState) (p q : Pointer)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1)) :
    runFuncCFG T call (k + 2) fn #[.addr (.val p), .addr (.val q)] m =
      (call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  simp only [runFuncCFG, hb]
  simp [natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    toBitVec_and2_one_even hev, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  rcases call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
theorem run_big2_one (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (rty : MTy) (g : String)
    (rest : List MBlock) (hb : fn.blocks = natEntry :: natBig rty g :: rest)
    (m : MemoryState) (p q : Pointer) :
    ∃ e, runFuncCFG T call 1 fn #[.addr (.val p), .addr (.val q)] m = .fail e := by
  refine ⟨none, ?_⟩
  simp only [runFuncCFG, hb]
  simp [natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
    Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  split
  · cases List.find? (fun x => x.label == "small") rest with
    | none => rfl
    | some b => simp only; split <;> rfl
  · rfl

theorem RtAlloc.refl {m : MemoryState} (h : HeapInv m) : RtAlloc m m :=
  ⟨Extends.refl m, h, fun _ _ h => h, fun _ _ => rfl, rfl⟩

/-- A function that returns the result of a call of an entry point: the postcondition of
    `PrimFnSpec` from the model of the entry point. -/
theorem callRet_spec {m : MemoryState} {x : Interp (MemoryState × Array RuntimeValue)}
    (Q : MemoryState → RuntimeValue → Prop) (hQ : ∀ m₁ m₂ rv, Extends m₁ m₂ → Q m₁ rv → Q m₂ rv)
    (hc : OkOrFail x fun r => RtAlloc { m with depth := m.depth + 1 } r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Q r.1 rv) :
    OkOrFail (x >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Q r.1 rv := by
  rcases hc with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, ha, rv, hrs, hq⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · simp only at hrs; subst hrs
    refine .inr ⟨(m'.popFrame m.depth, #[rv]), by rw [he]; rfl, ?_, ?_, rv, rfl, ?_⟩
    · exact ((extends_depth m _).trans ha.ext).trans (extends_popFrame _ _)
    · exact heapInv_popFrame ha.heap _
    · exact hQ _ _ _ (extends_popFrame _ _) hq

/-- The model of an entry point with a `Nat` result gives the postcondition at `.obj`. -/
theorem natRes_post {R : RtCtx} {m₁ : MemoryState} {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)}
    (h : OkOrFail x fun r => RtAlloc m₁ r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      NatObj R.nat r.1 p'.address.toNat n) :
    OkOrFail x fun r => RtAlloc m₁ r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num n) rv :=
  h.imp id fun ⟨r, hr, ha, p', hp, hn⟩ => ⟨r, hr, ha, _, hp, by simp only [Rv, RObj]; exact hn⟩

theorem rv_num_mono {R : RtCtx} {τ : RTy} {v : IVal} :
    ∀ m₁ m₂ rv, Extends m₁ m₂ → Rv R m₁ τ v rv → Rv R m₂ τ v rv :=
  fun _ _ _ he h => Rv_mono_ext he h

/-- The postcondition of `PrimFnSpec` on the slow path, from the model of the entry point. -/
theorem big2_spec (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (rty : MTy) (g : String)
    (rest : List MBlock) (hb : fn.blocks = natEntry :: natBig rty g :: rest) (k : Nat)
    (m : MemoryState) (hinv : HeapInv m) (p q : Pointer)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    (Q : MemoryState → RuntimeValue → Prop) (hQ : ∀ m₁ m₂ rv, Extends m₁ m₂ → Q m₁ rv → Q m₂ rv)
    (hc : OkOrFail (call (sym g) #[.addr (.val p), .addr (.val q)] { m with depth := m.depth + 1 })
      fun r => RtAlloc { m with depth := m.depth + 1 } r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Q r.1 rv) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Q r.1 rv := by
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 => exact .inl (run_big2_one T call fn rty g rest hb m p q)
  | k + 2 =>
    rw [run_big2 T call fn rty g rest hb k m p q hev]
    exact callRet_spec Q hQ hc

set_option maxRecDepth 20000 in
theorem run_cmp (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (hk : 2 ≤ k) (name : String)
    (pred : Nat) (pr : LLVM.IntPred) (hpr : LLVM.IntPred.fromNat pred = some pr) (g : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    runFuncCFG T call k (cmpFn name pred g) #[.addr (.val p), .addr (.val q)] m =
      .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
        #[.int 8 (.val ((BitVec.ofBool (LLVM.IntPred.eval pr (BitVec.ofNat 64 a)
          (BitVec.ofNat 64 b))).zeroExtend 8))]) := by
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp [runFuncCFG, cmpFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr, LLVM.Int.zext,
    toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, hpr, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

/-! ## The λpure side: the `Nat` builtins of `natPrims` -/

theorem toMono_nat {v : IVal} {n : Nat} (h : toMono? v = some (.nat n)) : v = .num n := by
  unfold toMono? at h
  split at h <;> try (cases h; done)
  · cases h; rfl
  · split at h <;> cases h

theorem mapM_toMono_nat2 {vs : List IVal} {a b : Nat}
    (h : vs.mapM toMono? = some [.nat a, .nat b]) : vs = [.num a, .num b] := by
  match vs, h with
  | [v0, v1], h =>
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x0, h0, x1, ⟨y1, h1, _, rfl, rfl⟩, he⟩ := h
    simp only [List.cons.injEq, and_true] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [toMono_nat h0, toMono_nat h1]
  | [], h => simp at h
  | [_], h =>
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x0, _, x1, rfl, he⟩ := h
    simp at he
  | _ :: _ :: _ :: _, h =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨x0, _, x1, ⟨y1, _, zs, hz, rfl⟩, he⟩ := h
    simp only [List.cons.injEq] at he
    obtain ⟨-, -, rfl⟩ := he
    simp at hz

/-- A binary `Nat` builtin of `natPrims` (with its `Decidable` result as a `Bool`, as
    `monoNatPrims`) returns only on two numbers. -/
theorem primRes_natPrims {g : Name} {f : Nat → Nat → Val}
    (h0 : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (h1 : natPrims false g = some (nat2 f)) {vs : List IVal} {w : IVal}
    (h : primRes g vs = some w) :
    ∃ a b, vs = [.num a, .num b] ∧ ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w := by
  simp only [primRes, h0, Mono.monoNatPrims, h1, Option.map_some, ofMono, nat2] at h
  split at h
  · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨ms, hms, h⟩ := h
    match ms, h with
    | [.nat a, .nat b], h =>
      simp only [Option.map_some, Option.some.injEq] at h
      obtain ⟨x, rfl, h⟩ := h
      exact ⟨a, b, mapM_toMono_nat2 hms, h⟩
  · cases h

/-- `Nat.decEq` and the other comparisons are builtins of `natPrims` (the tables before it in
    `impurePrims` do not have them). -/
theorem impurePrims_decEq : impurePrims false ``Nat.decEq = (Mono.monoNatPrims false ``Nat.decEq).map ofMono := rfl
theorem impurePrims_beq : impurePrims false ``Nat.beq = (Mono.monoNatPrims false ``Nat.beq).map ofMono := rfl
theorem impurePrims_decLt : impurePrims false ``Nat.decLt = (Mono.monoNatPrims false ``Nat.decLt).map ofMono := rfl
theorem impurePrims_blt : impurePrims false ``Nat.blt = (Mono.monoNatPrims false ``Nat.blt).map ofMono := rfl
theorem impurePrims_decLe : impurePrims false ``Nat.decLe = (Mono.monoNatPrims false ``Nat.decLe).map ofMono := rfl
theorem impurePrims_ble : impurePrims false ``Nat.ble = (Mono.monoNatPrims false ``Nat.ble).map ofMono := rfl

/-! ## The specification of the comparisons -/

/-- The arguments of a binary builtin on two related numbers represent them (`NatObj`). -/
theorem rvList_num2 {R : RtCtx} {m : MemoryState} {a b : Nat} {args : List RuntimeValue}
    (h : RvListT R m [.obj, .obj] [.num a, .num b] args) :
    ∃ p q : Pointer, args = [.addr (.val p), .addr (.val q)] ∧
      NatObj R.nat m p.address.toNat a ∧ NatObj R.nat m q.address.toNat b := by
  obtain ⟨hl, -, hr⟩ := h
  match args, hl with
  | [r0, r1], _ =>
    obtain ⟨p, rfl, hp⟩ := rv_obj_num (hr 0 (by simp) (by simp) (by simp))
    obtain ⟨q, rfl, hq⟩ := rv_obj_num (hr 1 (by simp) (by simp) (by simp))
    exact ⟨p, q, rfl, hp, hq⟩

/-- Two represented numbers are two boxes, or not both boxes (then not both pointers are odd). -/
theorem natObj2_cases {N : NatRep} {m : MemoryState} {p q : Pointer} {a b : Nat}
    (hp : NatObj N m p.address.toNat a) (hq : NatObj N m q.address.toNat b) :
    (p.address.toNat = 2 * a + 1 ∧ q.address.toNat = 2 * b + 1 ∧ a < 2 ^ 63 ∧ b < 2 ^ 63) ∨
      ((2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) ∧ ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1)) := by
  have ea := natObj_box_iff hp
  have eb := natObj_box_iff hq
  by_cases ha : a < 2 ^ 63
  · by_cases hb : b < 2 ^ 63
    · left
      rcases hp with ⟨-, hp⟩ | ⟨h, -⟩
      · rcases hq with ⟨-, hq⟩ | ⟨h, -⟩
        · exact ⟨hp, hq, ha, hb⟩
        · omega
      · omega
    · right; exact ⟨.inr (by omega), fun h => hb (eb.mp h.2)⟩
  · right; exact ⟨.inl (by omega), fun h => ha (ea.mp h.1)⟩

/-- A function that returns `rv` from the memory `m` one frame deeper meets the postcondition of
    `PrimFnSpec` when `rv` is related to `w`. -/
theorem prim_post {R : RtCtx} {m : MemoryState} {rt : RTy} {w : IVal} {rv : RuntimeValue}
    (hinv : HeapInv m)
    (hrv : ∀ m', Rv R m' rt w rv) :
    Extends m (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) ∧
      HeapInv (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) ∧
      ∃ rv', #[rv] = #[rv'] ∧
        Rv R (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth) rt w rv' :=
  ⟨(extends_depth m _).trans (extends_popFrame _ _), heapInv_popFrame (heapInv_depth hinv _) _,
    rv, rfl, hrv _⟩

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    omega
  · rintro rfl; rfl

theorem ofNat_ult {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ofNat_ule {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem toNat_zext_ofBool (c : Bool) :
    ((BitVec.ofBool c).zeroExtend 8).toNat = if c then 1 else 0 := by
  cases c <;> rfl

set_option maxRecDepth 20000 in
theorem run_cmp1 (T : MTy → TypeAttr) (call : CallOracle) (name : String)
    (pred : Nat) (pr : LLVM.IntPred) (hpr : LLVM.IntPred.fromNat pred = some pr)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (g : String) : ∃ e, runFuncCFG T call 1 (cmpFn name pred g) #[.addr (.val p), .addr (.val q)] m = .fail e := by
  refine ⟨none, ?_⟩
  simp [runFuncCFG, cmpFn, natEntry, natBig, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.zext,
    toBitVec_and_one ha hb, Id.run, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    LLVM.IntPred.eval]

/-- The specification of the emitted comparison `cmpFn name pred g`, for a binary builtin of
    `natPrims` whose result on two numbers below `2^63` is the truth value of the predicate, and
    on any two numbers that of `rel`, which the runtime's entry point `g` computes. -/
theorem cmp_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {pred : Nat}
    {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr) (gs : String)
    (rel : Nat → Nat → Bool) (hrt : ∀ {N E}, RtModels N E → NatCmp2 N (E (sym gs)) rel)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    {f : Nat → Nat → Val} (hf : natPrims false g = some (nat2 f))
    (hsem : ∀ a b w, a < 2 ^ 63 → b < 2 ^ 63 → ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w →
      w = .num (if LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then 1 else 0))
    (hsemB : ∀ a b w, ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w → w = .num (if rel a b then 1 else 0)) :
    PrimFnSpec R T g [.obj, .obj] (.u 8) (cmpFn name pred gs) := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  · have hw' := hsem a b w ha hb hw
    match k with
    | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
    | 1 => exact .inl (run_cmp1 T call name pred pr hpr m hp hq gs)
    | k + 2 =>
      refine .inr ⟨_, run_cmp T call (k + 2) (by omega) name pred pr hpr gs m hp hq, ?_⟩
      refine prim_post hinv fun m' => ?_
      rw [hw']
      exact ⟨rfl, toNat_zext_ofBool _⟩
  · have hw' := hsemB a b w hw
    subst hw'
    refine big2_spec T call _ (.i 8) gs _ rfl k m hinv p q hev
      (fun m' rv => Rv R m' (.u 8) (.num (if rel a b then 1 else 0)) rv)
      (fun _ _ _ _ h => Rv_mono_ext ‹_› h) ?_
    rcases hrt hmod { m with depth := m.depth + 1 } p q a b (heapInv_depth hinv _)
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) hbig with
      h | ⟨⟨m', rs⟩, he, h1, h2⟩
    · exact .inl h
    · simp only at h1 h2; subst h1 h2
      exact .inr ⟨_, he, RtAlloc.refl (heapInv_depth hinv _), _, rfl, rfl,
        by cases rel a b <;> rfl⟩

theorem eval_eq_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    LLVM.IntPred.eval .eq (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = (a == b) := by
  simp only [LLVM.IntPred.eval]
  by_cases h : a = b
  · subst h; simp
  · have : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun e => h ((ofNat_eq_iff ha hb).mp e)
    rw [beq_false_of_ne this, beq_false_of_ne h]

theorem eval_ult_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    LLVM.IntPred.eval .ult (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [LLVM.IntPred.eval]; exact ofNat_ult ha hb

theorem eval_ule_ofNat {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    LLVM.IntPred.eval .ule (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [LLVM.IntPred.eval]; exact ofNat_ule ha hb

theorem decEq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.decEq [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.decEq)) 0 "lean_nat_big_eq") :=
  cmp_spec R T _ (pr := .eq) rfl "lean_nat_big_eq" _ (fun h => h.eq) impurePrims_decEq rfl (fun a b w ha hb h => by
    rw [eval_eq_ofNat ha hb]
    by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])

theorem beq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.beq [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.beq)) 0 "lean_nat_big_eq") :=
  cmp_spec R T _ (pr := .eq) rfl "lean_nat_big_eq" _ (fun h => h.eq) impurePrims_beq rfl (fun a b w ha hb h => by
    rw [eval_eq_ofNat ha hb]
    by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])

theorem decLt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.decLt [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.decLt)) 6 "lean_nat_big_lt") :=
  cmp_spec R T _ (pr := .ult) rfl "lean_nat_big_lt" _ (fun h => h.lt) impurePrims_decLt rfl (fun a b w ha hb h => by
    rw [eval_ult_ofNat ha hb]
    by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;>
      simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;>
      simp [hab, ← h])

theorem blt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.blt [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.blt)) 6 "lean_nat_big_lt") :=
  cmp_spec R T _ (pr := .ult) rfl "lean_nat_big_lt" _ (fun h => h.lt) impurePrims_blt rfl (fun a b w ha hb h => by
    rw [eval_ult_ofNat ha hb]
    by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])

theorem decLe_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.decLe [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.decLe)) 7 "lean_nat_big_le") :=
  cmp_spec R T _ (pr := .ule) rfl "lean_nat_big_le" _ (fun h => h.le) impurePrims_decLe rfl (fun a b w ha hb h => by
    rw [eval_ule_ofNat ha hb]
    by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;>
      simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;>
      simp [hab, ← h])

theorem ble_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.ble [.obj, .obj] (.u 8) (cmpFn (mangle (nameStr ``Nat.ble)) 7 "lean_nat_big_le") :=
  cmp_spec R T _ (pr := .ule) rfl "lean_nat_big_le" _ (fun h => h.le) impurePrims_ble rfl (fun a b w ha hb h => by
    rw [eval_ule_ofNat ha hb]
    by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
    (fun a b w h => by
    by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])

end PureVeir.Proof

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The slow path of a binary `Nat` builtin with a `Nat` result: the model of the entry point
    `g` gives the λpure result `op a b`. -/
theorem big2_natFn (R : RtCtx) (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (g : String)
    (rest : List MBlock) (hb : fn.blocks = natEntry :: natBig .ptr g :: rest) (k : Nat)
    (m : MemoryState) (hinv : HeapInv m) {p q : Pointer} {a b : Nat}
    (hp : NatObj R.nat m p.address.toNat a) (hq : NatObj R.nat m q.address.toNat b)
    (hbig : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    (op : Nat → Nat → Nat) (hmodel : NatFn2 R.nat (call (sym g)) op) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num (op a b)) rv :=
  big2_spec T call fn .ptr g rest hb k m hinv p q hev _ rv_num_mono
    (natRes_post (hmodel _ p q a b (heapInv_depth hinv _) (hp.mono (extends_depth m _))
      (hq.mono (extends_depth m _)) hbig))

end PureVeir.Proof

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The symbols of the runtime entry points (`rtExterns`, `Emit.lean`). -/
def rtNames : List String := rtExterns.map (·.name)

/-- The symbol of every linked primitive is an external of the module. -/
theorem natCalls_rtNames : ∀ e ∈ natCalls, e.sym ∈ rtNames := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp [rtNames, rtExterns]

/-- An oracle that fails at every runtime entry point meets the models (every model allows
    failure). -/
theorem RtModels.ofFailRt (N : NatRep) {E : CallOracle}
    (h : ∀ s ∈ rtNames, ∀ a m, ∃ e, E (sym s) a m = .fail e) : RtModels N E := by
  have hf : ∀ s, s ∈ rtNames → ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
      OkOrFail (E (sym s) a m) Q :=
    fun s hs a m _ => let ⟨e, he⟩ := h s hs a m; .inl ⟨e, he⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun e he _ _ _ _ _ => hf _ (natCalls_rtNames e he) _ _ _⟩ <;>
    (simp only [NatFn2, NatCmp2, NatOfWord, NatOvfMul, UOfBigNat]; intros; refine hf _ ?_ _ _ _;
     simp [rtNames, rtExterns])

end PureVeir.Proof
