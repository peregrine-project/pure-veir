import PureVeirTest.ArrFront.Progs
import PureVeirTest.RcNumR.ModRuns
import PureVeir.Proof.ArrFront.EmitA
import PureVeir.Proof.ArrFront.Src

/-!
# The premises of `rcFrontA_src_start` and VeIR's run of modules with arrays

`premA`: the λpure of a program by a replay of Lean's compiler; its counted program `cntOfA`; the module of the table, printed
and parsed by VeIR; the computed premises of the theorem, with the three parts of `srcGateA`; the run of the λpure program
(the premise `hrun`); the evaluation of the counted program over opaque arrays, which the theorem derives; VeIR's run of the module, which must return the value of the Lean program and
free everything but the result.

These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeir.Proof.Arena PureVeir.Proof.NumAlloc PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Free.Reu.ArrS
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.ArrFront

/-- The premises, by name. -/
def premA (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on : Bool) (k : Nat) :
    Except String (List (String × Bool)) := do
  let X := cntOfA eN root ds K
  let Cs := csA root ds
  let Bs := bsA root ds
  let t := tabOfA root ds X
  let C : Compiled := { module := modA on lp t, clos := [], arities := [], widths := [] }
  let D := srcD eN root ds
  let m := Fl.solveA 100000 root D 1000
  let pre := [("gate", rcFragA X.dr X.ss X.F X.Yv Cs Bs), ("compiles", compBA X.dr X.ss), ("out", outA on lp X.dr X.ss Cs Bs),
    ("root", X.dr.any (·.name == root) && arA X.dr X.ss root == 0),
    ("counted run", srcIs (progO X.dr X.ss) root k), ("source", srcIs (progFull ds) root k),
    ("names", srcA eN root ds), ("flow", Fl.flowA (Fl.tabM m) 100000 root D), ("follows", fwdBA 100000 D X.dr X.ss)]
  if pre.any (!·.2) then return pre
  let (ctx, mop) ← parseModule C.module.print
  let M := envP ctx mop
  return pre ++ [("parsed", shapesA M Tm (finA on lp t)), ("runtime", ownShapesB M Tm),
    ("start", decide ((MemoryState.ofModule M heapLimit).nextBase < 2 ^ 64)), ("run", ← runP C root k)]

/-- What fails, for the 12 settings. -/
def badA (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  [Kd.br, .brn, .brd].flatMap fun K => [true, false].flatMap fun lp => [true, false].flatMap fun on =>
    bad (premA ds root K lp on k)

elab "arr_ok " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := badA (← declsOf f) f (← natOf f)
  unless l.isEmpty do throwError "{f}: {l.eraseDups}"

end PureVeirTest.ArrFront
