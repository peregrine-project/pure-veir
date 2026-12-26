import PureVeirTest.MainNonVacuity
import PureVeirTest.VeirHarness
import PureVeir.Proof.CTreeLink.BlocksCheck
/-!
# `blocksLlvmB` on an emitted module

The check `blocksLlvmB` (`PureVeir/Proof/CTreeLink/BlocksCheck.lean`), which gives the hypothesis
`BlocksLlvm` of the link of VeIR's own choice-tree interpreter, evaluated on the parsed module that
`compileProg` emits for `Cases.isRed_t` (`MainNonVacuity.dsCall`). Expected output:
`blocksLlvmB = true`.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data
open PureVeirTest.MainNonVacuity

#eval show IO Unit from do
  match compileProg (PureVeir.Proof.IProg.ofDecls dsCall) [rootCall] false with
  | .ok C =>
    match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .ok (ctx, _) => IO.println s!"blocksLlvmB = {PureVeir.CTreeLink.blocksLlvmB ctx}"
    | .error e => IO.println e
  | .error e => IO.println (toString e)
