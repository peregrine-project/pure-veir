import Lean

/-!
# Defect D1 of the LCNF semantics, after the fix

A reference to a declaration without parameters (`.const c us args` with `c` a declaration whose
`params` are empty) used to evaluate to `Val.fn c []` without running the body of `c`: a constant
used as data made the evaluation stuck (in a builtin, a `cases` or a projection) or gave a wrong
value (`Val.fn c []` when returned). `evalLet` now runs the body and applies the value to the
arguments. Its reproducers, with their results after the fix (
before the fix, `d1` disagreed with `<k applied to 0> ≠ 5` and `d2`, `d3` were stuck).
-/

namespace PureVeirTest.Test.Defects

@[noinline] def k : Nat := 5
/-- Returned. -/
def d1 : Nat := k
/-- Passed to the builtin `Nat.add`. -/
@[noinline] def addK (n : Nat) : Nat := n + k
def d2 : Nat := addK 1
/-- `a[i]!` out of range: `Array.get!Internal` (a builtin of `Test/Builtins.lean`) takes the
default of `instInhabitedNat`, a parameterless declaration. -/
@[noinline] def getBang (a : Array Nat) (i : Nat) : Nat := a[i]!
def d3 : Nat := getBang #[1, 2, 3] 7


end PureVeirTest.Test.Defects
