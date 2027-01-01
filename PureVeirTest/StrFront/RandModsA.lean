import PureVeirTest.StrFront.Texts

/-! # The random programs through the whole route -/

open Lean Meta Elab Command PureVeir.Impure PureVeir.Compiler PureVeir.Proof.ArrFront PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

/-- The names that a code calls. -/
partial def fapsOf : Lean.Compiler.LCNF.Code .impure → List Name
  | .let d k => (match d.value with | .fap f _ _ => [f] | .pap f _ _ => [f] | _ => []) ++ fapsOf k
  | .jp d k => fapsOf d.value ++ fapsOf k
  | .cases cs => cs.alts.toList.flatMap fun a => fapsOf a.getCode
  | _ => []

/-- The program calls each builtin of `bytCalls`. -/
elab "str_uses " n:ident : command => liftTermElabM do
  let ds := strDs (← allDecls (← realizeGlobalConstNoOverload n))
  let l := ds.flatMap fun d => match d.value with | .code c => fapsOf c | _ => []
  for e in PureVeir.Compiler.bytCalls do unless l.contains e.name do throwError "no call of {e.name}"

str_uses randRoot
str_randM randRoot randOne 987654 0 3

end PureVeirTest.StrFront
