import PureVeir.Proof.Mpn.Runtime
import PureVeirTest.VeirHarness

/-!
# Evaluated checks of the entry points of the addition development through VeIR's parser and interpreter

The module of the functions of the limb-arithmetic development to the division development (`limbFns`, `midFns`, `mulFns`, `bigFns`) is
printed with `MModule.print`, parsed and verified by VeIR (`parseModule`) and run by `interpretSym`.
These are evaluations (`#eval`), not proofs. This file checks the functions of the addition development; those of the multiplication development
are in `MulCheck.lean` and `ShiftCheck.lean`, those of the division development in `DivCheck.lean`.

**The kernels are a stand-in.** The seven kernels of `usedKernels` are externals of the module, and
their implementation here is `kernelOracle` (`Kernels.lean`): it computes on numbers in Lean and
meets `KernelModels`. The linked machine code is not run.

The operands are built by `mkObj`; the result is read back by `decodeLimbs`, and checked to be a box
exactly below `2^63` and in normal form. A comparison must also return the memory of the call, up to
the number of its objects.

The file imports the test harness, so no other module imports it.
-/

namespace PureVeir.Proof.Mpn.BigCheck

open Veir PureVeir.Compiler PureVeirTest.VeirCheck

def allocDecl : MFunc := { name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }
def kernelDecl (n : String) : MFunc :=
  { name := n, params := [.ptr, .ptr, .ptr, .i 64], ret := .i 64, blocks := [] }
def mulDecl : MFunc :=
  { name := mulName, params := [.ptr, .ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := [] }
def shiftDecl : MFunc :=
  { name := shiftName, params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := [] }

/-- The kernels that the functions call: all but `mpn_cmp_ct`. -/
def usedKernels : List String := [addName, subName, mulName, andName, iorName, xorName, shiftName]

/-- Declarations first, then the functions, callees before callers. -/
def bigMod : MModule :=
  { funcs := [allocDecl, kernelDecl addName, kernelDecl subName, mulDecl, kernelDecl andName,
      kernelDecl iorName, kernelDecl xorName, shiftDecl] ++
      (limbFns ++ (midFns ++ (mulFns ++ bigFns))) }

/-- The environment of the harness, with the stand-in for the kernels. -/
def env (ctx : WfIRContext OpCode) (op : OperationPtr) : ModuleEnv ctx :=
  let M := moduleEnv ctx op
  { M with externals := fun s =>
      if usedKernels.any (fun n => s == sym n) then some (kernelOracle s) else M.externals s }

def okOf {α : Type} (what : String) (r : Interp α) : Except String α :=
  match r with
  | .ok a => .ok a
  | .ub _ => .error s!"{what}: ub"
  | .fail _ => .error s!"{what}: fail"

/-- The number `n` as an operand: a box, or a new object. -/
def mkNat (m : MemoryState) (n : Nat) : Except String (MemoryState × RuntimeValue) :=
  if n < 2 ^ 63 then .ok (m, argPtr (boxWord n))
  else do
    let (m, p) ← okOf "mkObj" (mkObj m (toLimbs n))
    return (m, .addr (.val p))

/-- The number of a result, checked to be in its canonical form. -/
def rdNat (m : MemoryState) (rs : Array RuntimeValue) : Except String Nat :=
  match rs.toList with
  | [.addr (.val p)] => do
    let a := p.address.toNat
    let ls := decodeLimbs m a
    let v := lval ls
    unless (a % 2 == 1) == decide (v < 2 ^ 63) do throw s!"box and size differ at {v}"
    unless ls == toLimbs v do throw s!"not in normal form: {ls}"
    return v
  | _ => .error "no pointer"

def rdBool (rs : Array RuntimeValue) : Except String Nat :=
  match rs.toList with
  | [.int 8 (.val v)] => .ok v.toNat
  | _ => .error "no i8"

/-- Operands: boxes, one to five limbs, all-ones limbs (a carry over full limbs), powers of
    `2^64` (a borrow over zero limbs), neighbours (results that become boxes or 0). -/
def operands : List Nat :=
  let B := 2 ^ 64
  [0, 1, 12345, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 63 + 1, B - 1, B, B + 1, B + 2 ^ 63, 2 ^ 127 + 77,
    B ^ 2 - 1, B ^ 2, B ^ 2 + 5, B ^ 3 - 1, B ^ 3 - B, B ^ 3, B ^ 5 - 1, B ^ 5 + 3 * B ^ 2 + 9]

def pairs : List (Nat × Nat) :=
  operands.flatMap fun a => (operands.filter fun b => 2 ^ 63 ≤ a || 2 ^ 63 ≤ b).map fun b => (a, b)

/-- The number of pairs on which the entry point `f` returns `op a b`. -/
def checkFn2 (f : String) (op : Nat → Nat → Nat) : Except String Nat := do
  let (ctx, o) ← parseModule bigMod.print
  let M := env ctx o
  let mut n := 0
  for (a, b) in pairs do
    let (m, x) ← mkNat (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkNat m b
    let (m, r) ← okOf s!"{f} {a} {b}" (interpretSym M (sym f) #[x, y] m)
    let v ← rdNat m r
    unless v == op a b do throw s!"{f}: differ at {(a, b)}"
    n := n + 1
  return n

/-- The number of pairs on which the comparison `f` returns `rel a b`, in the same memory. -/
def checkCmp (f : String) (rel : Nat → Nat → Bool) : Except String Nat := do
  let (ctx, o) ← parseModule bigMod.print
  let M := env ctx o
  let mut n := 0
  for (a, b) in pairs do
    let (m, x) ← mkNat (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkNat m b
    let (m', r) ← okOf s!"{f} {a} {b}" (interpretSym M (sym f) #[x, y] m)
    unless m'.objects.size == m.objects.size do throw s!"{f}: allocates"
    unless (← rdBool r) == (if rel a b then 1 else 0) do throw s!"{f}: differ at {(a, b)}"
    n := n + 1
  return n

def showR (r : Except String Nat) : String :=
  match r with
  | .ok a => s!"ok {a}"
  | .error e => s!"error {e}"

/-! 19 operands, of which 4 are boxes: `19 * 19 - 4 * 4 = 345` pairs that are not both boxes. -/

/-- info: 345 pairs -/
#guard_msgs in
#eval IO.println s!"{pairs.length} pairs"

/-- info: ok 345 -/
#guard_msgs in
#eval IO.println (showR (checkFn2 "lean_nat_big_add" (· + ·)))

/-- info: ok 345 -/
#guard_msgs in
#eval IO.println (showR (checkFn2 "lean_nat_big_sub" (· - ·)))

/-- info: ok 345; ok 345; ok 345 -/
#guard_msgs in
#eval IO.println s!"{showR (checkCmp "lean_nat_big_eq" (· == ·))}; {
  showR (checkCmp "lean_nat_big_lt" fun a b => decide (a < b))}; {
  showR (checkCmp "lean_nat_big_le" fun a b => decide (a ≤ b))}"

/-! The controls: against a wrong operation, the check reports a difference. -/

/-- info: error lean_nat_big_add: differ at (0, 9223372036854775808) -/
#guard_msgs in
#eval IO.println (showR (checkFn2 "lean_nat_big_add" fun a b => a + b + 1))

/-- info: error lean_nat_big_lt: differ at (9223372036854775808, 9223372036854775808) -/
#guard_msgs in
#eval IO.println (showR (checkCmp "lean_nat_big_lt" fun a b => decide (a ≤ b)))

end PureVeir.Proof.Mpn.BigCheck
