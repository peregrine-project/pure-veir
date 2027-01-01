import PureVeirTest.ArrFront.ModRuns

/-!
# The command `arr_show`

`arr_show f`: the companions, the builtins and the array functions of the counted program of `f`; for each declaration its
flags, its borrowed variables and whether the gate accepts it; the code of the declarations that the gate refuses.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Proof PureVeir.Proof.ArrFront PureVeir.Proof.RcRlink
open PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.ArrFront

elab "arr_show " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← declsOf f
  let X := cntOfA eN f ds .br
  let Cs := csA f ds
  let Bs := bsA f ds
  logInfo m!"companions {Cs}, builtins {Bs}, without a declaration {X.no}"
  for d in X.dr do
    let ok := declA X.dr X.ss X.F X.Yv Cs Bs d
    logInfo m!"{d.name}: {ok}, flags {X.F d.name}, borrowed {(X.Yv d.name).map (·.name)}"
    unless ok do logInfo m!"{← ppDecl' d .impure}"

end PureVeirTest.ArrFront
