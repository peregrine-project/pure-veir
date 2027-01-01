import PureVeirTest.StrFront.ModRuns

/-!
# The command `str_show`

`str_show f`: the declarations of the counted program of `f` that the gate refuses, with their code; the declarations whose
flow check fails.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.ArrFront
open PureVeir.Proof.RcRlink PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeirTest.RcNumR.ModRuns PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

elab "str_show " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds := uszDs (strDs (← allDecls f))
  let X := cntOfA eN f ds .br
  let Cs := csA f ds
  let Bs := bsA f ds
  logInfo m!"companions {Cs}, builtins {Bs}, without a declaration {X.no}"
  for d in X.dr do
    unless declA X.dr X.ss X.F X.Yv Cs Bs d do logInfo m!"refused {d.name}: {← ppDecl' d .impure}"
  let D := srcD eN f ds
  logInfo m!"flow {Fl.flowA (Fl.tabM (Fl.solveA 100000 f D 1000)) 100000 f D}"

end PureVeirTest.StrFront
