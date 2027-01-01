module

public import PureVeir.Semantics.WordArr
public import PureVeir.Proof.Prim.Stub

/-!
# The stub between numbers and a kernel on arrays of words

An array of `n` words is a number with `n + 1` limbs (`packW`, `Semantics/WordArr.lean`). In the runtime with counts the
limbs of a number lie one after the other in one heap object, so the address of the digits is the address of a flat
buffer with the `n` words, and a kernel reads them in place.

`stubFn A` is the entry point of the primitive `A : ArrCall`. It

1. checks each argument with `pg_arr_check`: it has `n + 1` limbs, the top limb is 1, and its words have only allowed bits.
   If a check fails the result is 0 and the kernel is not called;
2. allocates `res + 1` words; for a kernel that updates the argument `j` in place it copies the words of this argument there.
   It does so also when the argument is unique: the memory of a Lean argument is never reused;
3. calls the kernel with this buffer and the addresses of the digits of the other arguments;
4. writes 1 above the `res` words, and `pg_limbs_nat` makes the buffer the digits of the result.

The kernel meets `KernelSpec` (`Prim/Stub.lean`, unchanged) at the signature `sigOf A`, on the domain `domOf A`: every word
has only allowed bits. `stubFn_spec`: then the stub meets `FnCN` at `A.natF`, the contract of an entry of `natCalls`.
-/

@[expose] public section

namespace PureVeir.Proof.Prim.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean
open PureVeir.Proof.Mpn (isObjOps hopBlock sizeOff digitsOff Ext)

/-! ## The signature -/

/-- The types of the arguments. -/
def argTys (as : List (Nat × UInt64)) : List WTy := as.map fun a => .arr `Words a.1

/-- **The signature of the kernel**: arrays, and an array as the result. -/
def sigOf (A : ArrCall) : StubSig where
  args := argTys A.args
  res := .arr `Words A.res
  mode := match A.inPl with
    | none => .direct
    | some j => .inPlace j
  rc := true

/-- The words of the arguments. -/
def listsOf : (as : List (Nat × UInt64)) → StubArgs (argTys as) → List (List UInt64)
  | [], _ => []
  | _ :: as, x => Vector.toList x.1 :: listsOf as x.2

/-- Every word of every argument has only allowed bits. -/
def allowed : (as : List (Nat × UInt64)) → StubArgs (argTys as) → Prop
  | [], _ => True
  | a :: as, x => (∀ w ∈ Vector.toList x.1, w &&& ~~~a.2 = 0) ∧ allowed as x.2

/-- **The domain of the kernel.** -/
def domOf (A : ArrCall) (x : StubArgs (sigOf A).args) : Prop := allowed A.args x

/-- **What the kernel computes.** -/
def funOf (A : ArrCall) (x : StubArgs (sigOf A).args) : (sigOf A).res.repr.α := A.f (listsOf A.args x)

/-- The conditions on an entry: arrays are not empty, their sizes fit, and the argument that is updated in place has the
    length of the result. -/
def okB (A : ArrCall) : Bool :=
  (A.args.all fun a => decide (0 < a.1) && decide (8 * (a.1 + 1) < 2 ^ 31)) &&
  decide (0 < A.res) && decide (8 * (A.res + 1) < 2 ^ 31) &&
  match A.inPl with
  | none => true
  | some j => (A.args[j]?.map fun a => a.1 == A.res).getD false

/-! ## The code of the check -/

def ckEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("n", .i 64), ("nm", .i 64), ("acc", .i 64)],
    ops := (isObjOps "x" "w" "o" "b" "z" "e").toArray, term := .condBr "e" "obj" [] "no" [] }
def ckObj : MBlock :=
  { label := "obj", args := [],
    ops := #[.gep "a1" "x" sizeOff, .load "s" (.i 64) "a1", .binop "want" "add" (.i 64) "n" "o",
      .icmp "c" 0 (.i 64) "s" "want"],
    term := .condBr "c" "words" [] "no" [] }
def ckWords : MBlock :=
  { label := "words", args := [],
    ops := #[.gep "a2" "x" digitsOff, .load "d" .ptr "a2", .const "w8" (.i 64) 8, .binop "ot" "mul" (.i 64) "w8" "n",
      .gepDyn "qt" "d" "ot", .load "tl" (.i 64) "qt", .icmp "ct" 0 (.i 64) "tl" "o"],
    -- the shape check of a module (`termShapedB`) takes no arguments on a conditional branch: hence the block `start`
    term := .condBr "ct" "start" [] "no" [] }
def ckHead : MBlock :=
  { label := "head", args := [("k", .i 64)], ops := #[.icmp "e0" 0 (.i 64) "k" "z"],
    term := .condBr "e0" "yes" [] "test" [] }
def ckTest : MBlock :=
  { label := "test", args := [],
    ops := #[.binop "j" "sub" (.i 64) "k" "o", .const "c8" (.i 64) 8, .binop "off" "mul" (.i 64) "c8" "j",
      .gepDyn "q" "d" "off", .load "v" (.i 64) "q", .binop "u" "and" (.i 64) "v" "nm",
      .icmp "e1" 0 (.i 64) "u" "z"],
    term := .condBr "e1" "next" [] "no" [] }
def ckYes : MBlock := { label := "yes", args := [], ops := #[], term := .ret ("acc", .i 64) }
def ckNo : MBlock := { label := "no", args := [], ops := #[.const "one" (.i 64) 1], term := .ret ("one", .i 64) }

/-- `pg_arr_check(x, n, nm, acc)`: `acc` if the number `x` has `n + 1` limbs, the top one is 1 and no one of the low `n` has
    a bit of `nm`, and 1 else. -/
def checkFn : MFunc :=
  { name := "pg_arr_check", params := [.ptr, .i 64, .i 64, .i 64], ret := .i 64,
    blocks := [ckEntry, ckObj, ckWords, hopBlock "start" "head" [("n", .i 64)], ckHead, ckTest,
      hopBlock "next" "head" [("j", .i 64)], ckYes, ckNo] }

/-! ## The code of the stub -/

/-- The checks of the arguments from `i`; `c_i` is the result of those before `i`. -/
def checkOps : (as : List (Nat × UInt64)) → (i : Nat) → List MOp
  | [], _ => []
  | a :: as, i => .const (rg .k i) (.i 64) ((a.1 : Nat) : Int) ::
    .const (rg .m i) (.i 64) (((~~~a.2).toNat : Nat) : Int) ::
    .call (rg .c (i + 1)) (.i 64) "pg_arr_check"
      [(rg .x i, .ptr), (rg .k i, .i 64), (rg .m i, .i 64), (rg .c i, .i 64)] :: checkOps as (i + 1)

/-- The addresses of the digits of the arguments from `i`. -/
def digOps : (as : List (Nat × UInt64)) → (i : Nat) → List MOp
  | [], _ => []
  | _ :: as, i => .gep (rg .a i) (rg .x i) digitsOff :: .load (rg .p i) .ptr (rg .a i) :: digOps as (i + 1)

/-- The copy of the argument that the kernel updates. -/
def placeOps (A : ArrCall) : List MOp :=
  match A.inPl with
  | none => []
  | some j => [.const (rg .n 0) (.i 64) ((A.res : Nat) : Int), .const (rg .z 1) (.i 64) ((0 : Nat) : Int),
      .call (rg .u 1) (.i 64) "pg_limbs_incr"
        [(rg .d 0, .ptr), (rg .p j, .ptr), (rg .n 0, .i 64), (rg .z 1, .i 64)]]

def stEntry (A : ArrCall) : MBlock :=
  { label := "entry", args := params (sigOf A).args 0,
    ops := (.const (rg .c 0) (.i 64) ((0 : Nat) : Int) :: (checkOps A.args 0 ++
      [.const (rg .z 0) (.i 64) ((0 : Nat) : Int),
       .icmp (rg .e 0) 0 (.i 64) (rg .c A.args.length) (rg .z 0)])).toArray,
    term := .condBr (rg .e 0) "go" [] "no" [] }
/-- The kernel's result is unspecified, so it goes to `kv`, the register that no code of the runtime reads. -/
def goOps (A : ArrCall) : List MOp :=
  .const (rg .s 0) (.i 64) ((8 * (A.res + 1) : Nat) : Int) ::
  .call (rg .d 0) .ptr "pg_alloc" [(rg .s 0, .i 64)] :: (digOps A.args 0 ++ (placeOps A ++
    [.call "kv" (.i 64) A.kernel (sigOf A).operands,
     .const (rg .t 0) (.i 64) ((1 : Nat) : Int), .gep (rg .o 0) (rg .d 0) ((8 * A.res : Nat) : Int),
     .store (rg .t 0) (.i 64) (rg .o 0), .const (rg .n 1) (.i 64) ((A.res + 1 : Nat) : Int),
     .call (rg .h 0) .ptr "pg_limbs_nat" [(rg .d 0, .ptr), (rg .n 1, .i 64)]]))
def stGo (A : ArrCall) : MBlock :=
  { label := "go", args := [], ops := (goOps A).toArray, term := .ret (rg .h 0, .ptr) }
def stNo : MBlock :=
  { label := "no", args := [],
    ops := #[.const (rg .f 0) (.i 64) ((1 : Nat) : Int), .cast (rg .b 0) "inttoptr" (.i 64) .ptr (rg .f 0)],
    term := .ret (rg .b 0, .ptr) }

/-- **The stub of a primitive on arrays.** -/
def stubFn (A : ArrCall) : MFunc :=
  { name := A.sym, params := A.args.map fun _ => .ptr, ret := .ptr, blocks := [stEntry A, stGo A, stNo] }

/-- The declaration of the kernel. -/
def kernelDecl (A : ArrCall) : MFunc := (sigOf A).kernelDecl A.kernel

end PureVeir.Proof.Prim.Arr
