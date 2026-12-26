import PureVeirTest.VeirShapeScan
import PureVeirTest.SimNonVacuity

/-!
# The verified shape check on the corpus

`#veir_shapesB t₁ …` runs `shapesB` (`PureVeir/Proof/ShapesB.lean`, sound for `FuncShapedC` by
`shapesB_sound`) on every function of the knot (the compiled declarations of the closed program and their
companions `f._clo`) of the compiled module of each program, on the module environment of VeIR's
parse (`moduleEnv`), with `Tm` and `tyOf` of the module's functions. The other functions of the
module (`pg_apply_1`, the builtins such as `Nat.add`, and the declaration of `pg_alloc`) are not
compiled declarations and are counted apart. A function of the knot that fails is an error naming
it.
-/

namespace PureVeirTest.VeirShapeScanB

open Lean Lean.Elab Lean.Elab.Command Lean.Meta
open Veir PureVeir.Impure PureVeir.Compiler PureVeir.Proof

elab "#veir_shapesB " ids:ident* : command => liftTermElabM do
  let mut nprog := 0
  let mut nfun := 0
  let mut nskip := 0
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let r ← try
        let (decls, env) ← replayImpure n
        let (m, _) ← closeProgram env decls
        pure (some (progOfMap m, m.toList.map fun (k, _) => mangle (nameStr k)))
      catch _ => pure none
    let some (P, dnames) := r | continue
    let .ok C := compileProg P [n] | continue
    let (ctx, mop) ← match PureVeirTest.VeirCheck.parseModule C.module.print with
      | .ok r => pure r
      | .error e => throwError s!"{n}: parse/verify: {e.take 400}"
    nprog := nprog + 1
    let M := PureVeirTest.VeirCheck.moduleEnv ctx mop
    let fns := C.module.funcs
    for f in fns do
      -- the functions of the knot: compiled declarations and their companions
      let inKnot := dnames.contains f.name ||
        (f.name.endsWith "._clo" && dnames.contains (f.name.dropEnd 5).toString)
      if !inKnot then
        nskip := nskip + 1
        continue
      if funcShapedB M PureVeirTest.SimNonVacuity.Tm (tyOf fns) f (vmList M f) (ptrList M f) then
        nfun := nfun + 1
      else throwError s!"{n}: shapesB fails on {f.name}"
  logInfo m!"programs {nprog}, functions of the knot {nfun}: shapesB true on each (other functions: {nskip})"

end PureVeirTest.VeirShapeScanB
