import PureVeirTest.ArrFront.PartRuns
import PureVeirTest.ArrFront.Counts
import PureVeir.Proof.ArrFront.USz

/-!
# Lean's own loops over arrays

`for x in a`, `foldl`, `foldr`, `map` and a loop with `break` have indices of the type `USize`. `arr_lib f`: the declarations of
`f` with those that Lean specialises, the run of the source with its builtins (`progSrc`), the pass `uszDs`, and all premises and
runs of `premA` for the result, also for the pruned module: the computed premises of `lib_rcFrontA_src_start`.
`lib_allocs f k`: the run allocates `k` heap objects. `LibRunsA.lean` and `LibRunsB.lean` run the programs. These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.ArrFront
open PureVeir.Proof.RcRlink PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.ArrFront

/-- All declarations of the program. -/
def allDecls (f : Name) : TermElabM (List (Decl .impure)) := do
  let (_, m, bad) ← lambdaPureOf f
  unless bad.isEmpty do throwError "missing declarations: {bad}"
  return m.toList.map fun (_, d) => { d with levelParams := [], inlineAttr? := none }

/-- What fails, for three settings of the emitter that together have each choice. -/
def badU (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  bad (.ok [("source with USize", srcIs (progSrc ds) root k), ("new names", uszOK ds), ("root", (srcPrims root).isNone)]) ++
  [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)].flatMap fun (K, lp, on) =>
    bad (premA (uszDs ds) root K lp on k) ++
      match partOf (uszDs ds) root K lp on k with | .ok (_, l) => l | .error e => [e]

elab "arr_lib " n:ident : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let l := badU (← allDecls f) f (← natOf f)
  unless l.isEmpty do throwError "{f}: {l.eraseDups}"

elab "lib_allocs " n:ident k:num : command => liftTermElabM do
  let f ← realizeGlobalConstNoOverload n
  let ds ← allDecls f
  for (K, lp, on) in [(Kd.br, true, true), (.brn, false, true), (.brd, true, false)] do
    match allocsOf (uszDs ds) f K lp on with
    | .error e => throwError "{f}: {e}"
    | .ok (a, l) => unless a == k.getNat && l == 0 do throwError "{f}: {a} allocations, {l} live"

set_option compiler.extract_closed false

/-! The operations that wrap around: `0 - 1`, `(0 - 1) + 6`, `(0 - 1) * (0 - 1)`, `7 - 3`, `3 - 7`, and a comparison. -/
@[noinline] def subU (x y : USize) : USize := x - y
@[noinline] def mixU (x y : USize) : USize := (x + 6) * (y + 1) + x * y
def wrapT : Nat :=
  let m := subU 0 1
  (mixU m m).toNat + m.toNat % 1000 + (subU 7 3).toNat + (subU 3 7).toNat % 1000 + (if m < 5 then 1 else 2) + (subU m m).toNat

@[noinline] def sumFor (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for x in a do s := s + x
  return s
def forT : Nat := sumFor (fill 9 #[]) + sumFor #[]
@[noinline] def foldA (a : Array Nat) : Nat := a.foldl (fun s x => s * 3 + x) 1
def foldLT : Nat := foldA (fill 9 #[]) + foldA #[]
@[noinline] def foldB (a : Array Nat) : Nat := a.foldr (fun x s => s * 3 + x) 1
def foldRT : Nat := foldB (fill 9 #[]) + foldB #[]
@[noinline] def mapA (a : Array Nat) : Array Nat := a.map (· + 5)
def mapLT : Nat := sumTo (mapA (fill 9 #[])) 9
/-- The array is used again after the map. -/
def mapSharedT : Nat := let a := fill 9 #[]; sumTo (mapA a) 9 * 1000 + sumTo a 9
@[noinline] def firstBig (a : Array Nat) (k : Nat) : Nat := Id.run do
  for x in a do
    if x > k then return x
  return 0
def breakT : Nat := firstBig (fill 9 #[]) 5 + firstBig (fill 9 #[]) 50
/-- Two loops, one in the other, over an array of arrays. -/
@[noinline] def sumAll (m : Array (Array Nat)) : Nat := Id.run do
  let mut s := 0
  for r in m do
    for x in r do s := s * 3 + x
  return s
def nestT : Nat := sumAll (rows 3 (fill 4 #[]) #[#[], #[7]])
/-- What is allocated without the loop, with a map in place, with a map of an array that is used again, and with a sum. -/
def plain9 : Nat := let a := fill 9 #[]; a[0]!
def map9 : Nat := let a := mapA (fill 9 #[]); a[0]!
def mapSh9 : Nat := let a := fill 9 #[]; let b := mapA a; a[0]! + b[0]!
def for9 : Nat := sumFor (fill 9 #[])
/-- A map to large numbers, and a map to arrays. -/
@[noinline] def mapBig (a : Array Nat) : Array Nat := a.map fun x => x * 4611686018427387904 * x
def mapBigT : Nat := sumFor (mapBig (fill 5 #[]))
@[noinline] def mapRep (a : Array Nat) : Array (Array Nat) := a.map fun x => Array.replicate x 1
def mapRepT : Nat := sumAll (mapRep (fill 5 #[]))

end PureVeirTest.ArrFront
