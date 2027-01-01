import PureVeirTest.ArrFront.Hand
import PureVeirTest.RcFree.Model

/-!
# The number of allocations of a run

`arr_allocs f k`: VeIR's run of the module of `f` allocates `k` heap objects, in three settings of the emitter. The numbers in
the arrays are below `2^63`, so every object is an array. A write in place allocates nothing, so sorting allocates what the
pushes allocate; if the array is used again afterwards, it is copied once.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeir.Proof.ArrFront Veir Veir.Data
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.ArrFront

/-- The heap objects that the run allocates, and those that live at its end. -/
def allocsOf (ds : List (Decl .impure)) (root : Name) (K : Kd) (lp on : Bool) : Except String (Nat × Nat) := do
  let some P := emitA eN root ds K on lp | throw "no module"
  let (ctx, op) ← parseModule P.print
  let M := envP ctx op
  let m := MemoryState.ofModule M heapLimit
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] m with
  | .ok (m', _) => return (((m'.objects.toList.drop m.objects.size).filter (·.frame.isNone)).length,
                           (PureVeirTest.RcFree.liveO m.objects.size m').length)
  | _ => throw "no result"

elab "arr_allocs " n:ident k:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← declsOf f
  for (K, lp, on) in [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)] do
    match allocsOf ds f K lp on with
    | .error e => throwError "{f}: {e}"
    | .ok (a, l) => unless a == k.getNat && l == 0 do throwError "{f}: {a} allocations, {l} live"

set_option compiler.extract_closed false

/-- Built only. -/
@[noinline] def fillN (n : Nat) : Nat := let a := fill n #[]; a[0]! + a.size
/-- Built and sorted. -/
@[noinline] def sortN (n : Nat) : Nat := let a := sortUp n 0 (fill n #[]); a[0]! + a.size
/-- Built, sorted, and the unsorted array is used again. -/
@[noinline] def sortSh (n : Nat) : Nat := let a := fill n #[]; let b := sortUp n 0 a; b[0]! + a[0]!
def fill5 := fillN 5
def fill15 := fillN 15
def fill40 := fillN 40
def sort5 := sortN 5
def sort15 := sortN 15
def sort40 := sortN 40
def sortSh5 := sortSh 5
def sortSh15 := sortSh 15
def sortSh40 := sortSh 40

arr_allocs fill5 3
arr_allocs fill15 5
arr_allocs fill40 6
arr_allocs sort5 3
arr_allocs sort15 5
arr_allocs sort40 6
arr_allocs sortSh5 4
arr_allocs sortSh15 6
arr_allocs sortSh40 7

end PureVeirTest.ArrFront
