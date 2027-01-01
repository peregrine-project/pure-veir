import PureVeirTest.StrFront.LibStr

/-!
# `LibStr.lean` through the whole route, third part

`splitCT` and `cmpT` agree with Lean in the runs before the counted program; the gate refuses them, because `Array.toList` and
`getObjTagNat` (`==` on `Ordering`) have no code in the runtime. `str_no` checks this, so that a change is noticed.
-/

open Lean Meta Elab Command PureVeir.Compiler PureVeir.Proof.RcRlink PureVeirTest.RcNumR.ModRuns PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

elab "str_no " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let es := uszDs (strDs (← allDecls f))
  for (K, lp, on) in [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)] do
    if (PureVeir.Proof.ArrFront.emitA eN f es K on lp).isSome then throwError "{f} is accepted"

str_ok interpT
str_ok showListT
str_src splitCT
str_no splitCT
str_src cmpT
str_no cmpT

end PureVeirTest.StrFront
