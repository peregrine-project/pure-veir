import PureVeirTest.ImpureCheck

/-!
# A harness: the λpure of a declaration and its result

`#lambda_pure f`, for a declaration `f` without parameters, replays the compiler on `f` and the
test declarations it depends on up to `toImpure` (as `#lcnf_check_impure`), closes the program
under references (`closeProgram`), prints the `toImpure` output of the replayed declarations
(`ppDecl'`), the names of the other declarations of the closed program, and the result of
`evalDecl` (or the construct at which it is stuck). Unlike `#lcnf_check_impure` it needs no
`ToExpr` instance and does not compare with native evaluation.

`lambdaPureOf f` returns the same data for use by other code (the first emitter development): the replayed declarations,
the closed program as a map, and the names whose `toImpure` failed.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF

namespace PureVeir.Impure

/-- The `toImpure` output of `n` and its test dependencies, and the closed program. -/
def lambdaPureOf (n : Name) :
    MetaM (Array (Decl .impure) × NameMap (Decl .impure) × Array Name) := do
  let (decls, env) ← replayImpure n
  let (m, failed) ← closeProgram env decls
  return (decls, m, failed)

/-- The result of `evalDecl` on `n` in the program `m`, as text. -/
def lambdaPureResult (m : NameMap (Decl .impure)) (n : Name) (fuel : Nat := impureFuel) : String :=
  let P := progOfMap m
  match evalDecl P fuel n with
  | .ok v => s!"{v.fmt}"
  | .timeout => "timeout"
  | .stuck =>
    match diagDecl P fuel n with
    | .stuck why => s!"stuck: {why}"
    | _ => "stuck"

elab "#lambda_pure " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let (decls, m, failed) ← lambdaPureOf n
  let replayed : NameSet := decls.foldl (fun s d => s.insert d.name) {}
  let mut msg : MessageData := m!"λpure of {n}:"
  for d in decls do
    msg := msg ++ m!"\n{← ppDecl' d .impure}"
  let others := m.foldl (fun acc k _ => if replayed.contains k then acc else acc.push k) #[]
  unless others.isEmpty do
    msg := msg ++ m!"\nlibrary declarations: {others.qsort (·.toString < ·.toString) |>.toList}"
  unless failed.isEmpty do
    msg := msg ++ m!"\ntoImpure failed on: {failed.toList}"
  msg := msg ++ m!"\nevalDecl {n} = {lambdaPureResult m n}"
  logInfo msg

end PureVeir.Impure
