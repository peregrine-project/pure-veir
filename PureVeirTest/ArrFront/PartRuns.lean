import PureVeirTest.ArrFront.Hand
import PureVeir.Proof.ArrFront.PartA

/-!
# The part of a module that a program with arrays reaches

`arr_part f [n, …]`: the module of `f` and its part (`emitUA`), printed and parsed; the check `partB` of
`used_rcFrontA_src_start`; the run of the part returns the value of `f` and frees everything but the result; the array
functions with a body in the part are those of the names `n, …`. The premises `KeptP` and `KeptN` on the environment are
proved in `Used/Returns.lean` (`envP_keptP`, `envP_keptN`). These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeir.Proof.ArrFront PureVeir.Proof.Used
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.ArrFront

/-- The array functions of a part, and what fails. -/
def partOf (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on : Bool) (k : Nat) : Except String (List Name × List String) := do
  let some P := emitA eN root ds K on lp | throw "no module"
  let some P' := emitUA eN root ds K on lp | throw "no part"
  let r := mangle (nameStr root)
  let (ctx, op) ← parseModule P.print
  let (ctx', op') ← parseModule P'.print
  let ok := partB ((usedNames [r] P).map PureVeir.Compiler.sym) 100000 (envP ctx op) (envP ctx' op') (PureVeir.Compiler.sym r)
  let run ← runP { module := P', clos := [], arities := [], widths := [] } root k
  let has := fun n => P'.funcs.any fun f => f.name == mangle (nameStr n) && !f.blocks.isEmpty
  let ex := P'.funcs.any fun f => f.name == "pg_arr_excl"
  let ns := (PureVeir.Compiler.memCalls.map (·.name)).filter has
  return (if ex then ns ++ [`excl] else ns, bad (.ok [("part", ok), ("run", run)]))

elab "arr_part " n:ident "[" ns:ident,* "]" : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← declsOf f
  let k ← natOf f
  let want := ns.getElems.toList.map (·.getId)
  for (K, lp, on) in [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)] do
    match partOf ds f K lp on k with
    | .error e => throwError "{f}: {e}"
    | .ok (l, b) =>
      unless b.isEmpty do throwError "{f}: {b}"
      unless l.all want.contains && want.all l.contains do throwError "{f}: the array functions are {l}"

set_option compiler.extract_closed false

/-- A program without arrays. -/
@[noinline] def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + n * 4611686018427387904
def plainT : Nat := tri 20

arr_part plainT []
arr_part sumT [Array.size, Array.get!Internal, Array.push, Array.mkEmpty, excl]
arr_part sortT [Array.size, Array.get!Internal, Array.set!, Array.push, Array.mkEmpty, excl]
arr_part closT [Array.size, Array.getInternal, Array.push, Array.mkEmpty, excl]
arr_part rowsT [Array.size, Array.getInternal, Array.get!Internal, Array.set!, Array.push, Array.mkEmpty, excl]
arr_part popT [Array.size, Array.get!Internal, Array.push, Array.pop, Array.mkEmpty, excl]

end PureVeirTest.ArrFront
