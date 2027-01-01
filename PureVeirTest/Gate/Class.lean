import PureVeirTest.Gate.Accept
import PureVeir.Proof.Gate.Class

/-!
# The generated programs are in the class `classB`

The class is not empty: `classB` holds for the hand-written programs and the generated ones. With `classB_accepts` the check
`cntGate` holds for each of them without a run of the passes.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.RcMain.Gate

namespace PureVeirTest.Gate

/-- The seeds of `n, n + 1, …` whose program is not in the class. -/
def outside (k size n seeds : Nat) : List Nat :=
  (List.range seeds).filterMap fun i =>
    if classB eN mainN (prog k size (n + i)) then none else some (n + i)

#guard [selfTail, nested, nested2, retField [4] [1], retField [] []].all (classB eN mainN)
#guard (outside 3 7 5000 40).isEmpty

end PureVeirTest.Gate
