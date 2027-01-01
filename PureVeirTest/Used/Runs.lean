import PureVeirTest.RcNumRt.Runs
import PureVeirTest.Used.Harness

/-!
# The part of a module of the counted route

The modules of `compileProgRCN` and their parts, for programs of the test suite, with VeIR's runs (`Harness.lean`). `good r v s`:
the checks hold, both runs return `v`, and the numbers of functions, of declarations and of bytes are `s`, each before and
after. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeir.Proof.Mpn.BigCheck

namespace PureVeirTest.Used

def cntRow (ds : List (Decl .impure)) (root : Name) : Except String Row := do
  let C ← match compileProgRCN (progC ds) [root] with | .ok C => pure C | .error e => throw (toString e)
  cmp C.module (mangle (nameStr root)) (fun ctx op => withSha (PureVeirTest.RcNumRt.envC ctx op)) startU rdNat

/-- `unit`: a constructor without fields. (Written here; it is not the input of `RcMain/Census`.) -/
def unitDs : List (Decl .impure) :=
  [decl bigN [] (.let (lt 1 (.ctor { name := ``PUnit.unit, cidx := 0, size := 0, usize := 0, ssize := 0 } #[])) (ret 1))]

/-- `5 * 7`, in the short way of the product. -/
def mul35Ds : List (Decl .impure) :=
  [decl bigN [] (.let (lt 1 (nat 5)) <| .let (lt 2 (nat 7)) <| .let (lt 3 (app2 ``Nat.mul 1 2)) (ret 3))]

/-- One block step of SHA-256 on the state `[5, 0, …]` and the block `[7, 0, …]`, two arrays of words. -/
def shaDs : List (Decl .impure) :=
  [decl bigN [] (.let (lt 1 (nat 1)) <| .let (lt 2 (nat 512)) <| .let (lt 3 (app2 ``Nat.shiftLeft 1 2)) <|
    .let (lt 4 (nat 5)) <| .let (lt 5 (app2 ``Nat.add 3 4)) <|
    .let (lt 11 (nat 1)) <| .let (lt 12 (nat 1024)) <| .let (lt 13 (app2 ``Nat.shiftLeft 11 12)) <|
    .let (lt 14 (nat 7)) <| .let (lt 15 (app2 ``Nat.add 13 14)) <|
    .let (lt 21 (app2 `Prim.sha256Absorb 5 15)) (ret 21))]

#guard good (cntRow unitDs bigN) 0 ((70, 1), (11, 0), (157194, 357))
#guard good (cntRow mul35Ds bigN) 35 ((71, 40), (11, 5), (159446, 87792))
#guard good (cntRow mulDs bigN) (2 ^ 126) ((72, 43), (11, 5), (161338, 92541))
#guard good (cntRow factDs bigN) 15511210043330985984000000 ((74, 48), (11, 5), (163464, 100381))
-- `fib 10`, called through a closure
#guard good (cntRow fibCloDs mainCN) 55 ((75, 21), (11, 4), (169453, 45467))
#guard good (cntRow shaDs bigN) (PureVeir.shaCall.natF [2 ^ 512 + 5, 2 ^ 1024 + 7]) ((73, 17), (11, 5), (163285, 34321))

/-- The kernel on arrays is declared only in the module that calls it. -/
def hasSha (r : Except String Row) : Bool := match r with | .ok r => r.left.contains PureVeir.shaCall.kernel | _ => false

#guard hasSha (cntRow shaDs bigN) && !hasSha (cntRow mulDs bigN)
-- control: another value is refused
#guard !good (cntRow mul35Ds bigN) 36 ((71, 40), (11, 5), (159446, 87792))

end PureVeirTest.Used
