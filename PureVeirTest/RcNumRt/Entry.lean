import PureVeir.Proof.RcNumRt.Fns
import PureVeirTest.RcFree.Model
import PureVeir.Proof.Mpn.BigCheck

/-!
# The entry points of the counted runtime in VeIR's interpreter

The module of `cntFns` is printed, parsed and verified by VeIR and run by `interpretSym`, with `pgFreeModel`
for `pg_free` and the stand-in `kernelOracle` for the kernels. The operands are numbers with count 5. After a
call, besides the value, the live objects are compared: the operands with count 5 (6 for a returned operand),
and two new objects for a new number of count 1, none for a box. These are evaluations, not proofs.
This file has the harness; the checks are in the files `Entry*.lean` beside it, which do not depend on each
other.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt
open PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck PureVeir.Proof.RcMain.Free PureVeirTest.RcFree

namespace PureVeirTest.RcNumRt

def cntMod : MModule :=
  { funcs := [allocDecl, freeExtern, kernelDecl addName, kernelDecl subName, mulDecl, kernelDecl andName,
      kernelDecl iorName, kernelDecl xorName, shiftDecl] ++ PureVeir.arrCalls.map Prim.Arr.kernelDecl ++ cntFns }

def envC (ctx : WfIRContext OpCode) (op : OperationPtr) : ModuleEnv ctx :=
  let M := moduleEnv ctx op
  { M with externals := fun s =>
      if s = sym "pg_free" then some pgFreeModel
      else if usedKernels.any (fun n => s == sym n) then some (kernelOracle s) else M.externals s }

/-- An operand with count 5. -/
def mkC (m : MemoryState) (n : Nat) : Except String (MemoryState × RuntimeValue) := do
  let (m, x) ← mkNat m n
  match x with
  | .addr (.val p) =>
    if p.address.toNat % 2 = 1 then return (m, x)
    else return (← okOf "count" (setCnt m p.address.toNat 5), x)
  | _ => throw "operand"

def adr : RuntimeValue → Nat
  | .addr (.val p) => p.address.toNat
  | _ => 1

/-- The live objects and the counts after a call in `m` with the operands `xs`. -/
def tidy (m m' : MemoryState) (xs : List RuntimeValue) (rs : Array RuntimeValue) : Bool :=
  let r := adr (rs.toList.headD (.int 8 (.val 0)))
  let ops := (xs.map adr).filter (· % 2 = 0)
  let new := (liveO 0 m').length - (liveO 0 m).length
  let old := liveO m.objects.size m'
  new == old.length &&
  (if r % 2 = 1 then new == 0 && ops.all fun a => rd m' a 4 == 5
   else if r ∈ ops then new == 0 && ops.all fun a => rd m' a 4 == if a = r then 6 else 5
   else new == 2 && rd m' r 4 == 1 && (old.any fun e => e.1 == rd m' (r + 24) 8) &&
     ops.all fun a => rd m' a 4 == 5)

def check2 (f : String) (op : Nat → Nat → Nat) (L : List (Nat × Nat)) : Except String Nat := do
  let (ctx, o) ← parseModule cntMod.print
  let M := envC ctx o
  let mut n := 0
  for (a, b) in L do
    let (m, x) ← mkC (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkC m b
    let (m', r) ← okOf s!"{f} {a} {b}" (interpretSym M (sym f) #[x, y] m)
    let v ← rdNat m' r
    unless v == op a b do throw s!"{f}: differ at {(a, b)}"
    unless tidy m m' [x, y] r do throw s!"{f}: objects at {(a, b)}: {repr (liveO m.objects.size m')}"
    n := n + 1
  return n

def checkRel (f : String) (rel : Nat → Nat → Bool) : Except String Nat := do
  let (ctx, o) ← parseModule cntMod.print
  let M := envC ctx o
  let mut n := 0
  for (a, b) in pairs do
    let (m, x) ← mkC (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkC m b
    let (m', r) ← okOf s!"{f} {a} {b}" (interpretSym M (sym f) #[x, y] m)
    unless (liveO 0 m').length == (liveO 0 m).length do throw s!"{f}: allocates"
    unless (← rdBool r) == (if rel a b then 1 else 0) do throw s!"{f}: differ at {(a, b)}"
    n := n + 1
  return n

/-- Entry points on machine words. -/
def checkW (f : String) (L : List (List Nat)) (op : List Nat → Nat) : Except String Nat := do
  let (ctx, o) ← parseModule cntMod.print
  let M := envC ctx o
  let mut n := 0
  for xs in L do
    let m := MemoryState.ofModule M heapLimit
    let (m', r) ← okOf s!"{f} {xs}" (interpretSym M (sym f) (xs.map argWord).toArray m)
    unless (← rdNat m' r) == op xs do throw s!"{f}: differ at {xs}"
    unless tidy m m' [] r do throw s!"{f}: objects at {xs}"
    n := n + 1
  return n

def all2 : List (Nat × Nat) := operands.flatMap fun a => operands.map fun b => (a, b)
def small2 (L : List Nat) : List (Nat × Nat) := operands.flatMap fun a => L.map fun b => (a, b)
def ws : List Nat := [0, 1, 7, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1]

end PureVeirTest.RcNumRt
