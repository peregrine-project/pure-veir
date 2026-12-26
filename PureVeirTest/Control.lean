import PureVeirTest.ImpureCheck

/-!
# Negative control of `#lcnf_check_impure`

With `lcnfCheck.perturb`, the builtin `Nat.add` of the impure semantics returns `a + b + 1`; the
check must report the disagreement.
-/

namespace PureVeirTest.Control

def addTwice (n : Nat) : Nat := n + n + 1
def t01 : Nat := addTwice 6

/-- info: PureVeirTest.Control.t01 = 13 -/
#guard_msgs in
#lcnf_check_impure t01

/-- error: #lcnf_check_impure: PureVeirTest.Control.t01: disagree: 15 ≠ 13 -/
#guard_msgs in
set_option lcnfCheck.perturb true in
#lcnf_check_impure t01

end PureVeirTest.Control
