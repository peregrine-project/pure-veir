import PureVeirTest.ArrFront.LibLoops
import PureVeirTest.StrFront.Progs
import PureVeir.Compiler.StrSrc

/-!
# Programs with strings through the whole route

`str_ok f`: the λpure of `f` with the declarations that Lean specialises; the run of the source with Lean's own operations on
strings (`progStr`); the pass `strDs`; then everything that `arr_lib` checks for the result, and the run of the module in
VeIR's interpreter, which must return the value of the Lean program and free everything but the result.
`str_src f`: the run of the source and that of the program without strings only.
`str_allocs f k`: the run allocates `k` heap objects. These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.ArrFront
open PureVeir.Proof.RcRlink PureVeirTest.RcNumR.ModRuns PureVeirTest.ArrFront

namespace PureVeirTest.StrFront

/-- What fails of the runs before the counted program. -/
def badSrc (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  bad (.ok [("source with strings", srcIs (progStr ds) root k), ("new names", strOK ds), ("root", (srcPrimsS root).isNone),
    ("without strings", srcIs (progSrc (strDs ds)) root k)])

elab "str_src " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := badSrc (← allDecls f) f (← natOf f)
  unless l.isEmpty do throwError "{f}: {l}"

elab "str_ok " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← allDecls f
  let k ← natOf f
  let l := badSrc ds f k
  unless l.isEmpty do throwError "{f}: {l}"
  let l := badU (strDs ds) f k
  unless l.isEmpty do throwError "{f}: {l.eraseDups}"

elab "str_allocs " n:ident k:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← allDecls f
  for (K, lp, on) in [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)] do
    match allocsOf (uszDs (strDs ds)) f K lp on with
    | .error e => throwError "{f}: {e}"
    | .ok (a, l) => unless a == k.getNat && l == 0 do throwError "{f}: {a} allocations, {l} live"

end PureVeirTest.StrFront
