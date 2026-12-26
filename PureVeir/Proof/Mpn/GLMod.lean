import PureVeir.Proof.Mpn.BigCheck

/-!
# The module with `lean_nat_gcd` and `lean_nat_log2`, for the evaluated checks

`glMod` is `bigMod` of `BigCheck.lean` with the functions `glFns`. The checks are as there: the module
is printed, parsed, verified and run by VeIR, with the stand-in `kernelOracle` for the kernels. The
tables are in `GcdCheck.lean` and `Log2Check.lean`, the shapes in `LinkCheck.lean`.

The file imports the test harness, so only these files import it.
-/

namespace PureVeir.Proof.Mpn.GLMod

open Veir PureVeir.Compiler PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck

def glMod : MModule := { bigMod with funcs := bigMod.funcs ++ glFns }

/-- The number of lists of operands of `cs` on which `f` returns `op` of the list. The operands must
    be unchanged after the call; with `noAlloc`, the call must not add an object to the memory. -/
def checkL (f : String) (op : List Nat → Nat) (cs : List (List Nat)) (noAlloc : Bool := false) :
    Except String Nat := do
  let (ctx, o) ← parseModule glMod.print
  let M := env ctx o
  let mut n := 0
  for c in cs do
    let mut m := MemoryState.ofModule M heapLimit
    let mut args : Array RuntimeValue := #[]
    for a in c do
      let (m', x) ← mkNat m a
      m := m'
      args := args.push x
    let (m', r) ← okOf s!"{f} {c}" (interpretSym M (sym f) args m)
    unless (← rdNat m' r) == op c do throw s!"{f}: differ at {c}"
    for (x, a) in args.toList.zip c do
      unless (← rdNat m' #[x]) == a do throw s!"{f}: operand changed at {c}"
    if noAlloc && m'.objects.size != m.objects.size then throw s!"{f}: allocates at {c}"
    n := n + 1
  return n

end PureVeir.Proof.Mpn.GLMod
