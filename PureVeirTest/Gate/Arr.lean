import PureVeirTest.Gate.Gen
import PureVeir.Proof.ArrFront.Src
import PureVeir.Proof.Gate.ArrGate

/-!
# The checks of the route with arrays on generated programs

`whyA`: the parts of `rcFragA`, `outA` and `srcGateA` that refuse a program, for the kind `K` and the flags for loops and
tagged words. The programs are those of `Gen.lean`, over the types with arrays of lists and byte arrays.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.Loop PureVeir.Proof.RcTag PureVeir.Proof.RcFront
open PureVeir.Proof.RcLink PureVeir.Compiler.Uniq
open PureVeir.Proof.RcMain.Free.Reu (altRB)

namespace PureVeirTest.Gate

open PureVeir.Proof.RcMain.Live.Reu in
/-- What fails of the checks of the route with arrays. -/
def whyA (K : Kd) (lp on : Bool) (ds : List (Decl .impure)) (root : Name) : List String :=
  let X := cntOfA eN root ds K
  let Cs := csA root ds
  let Bs := bsA root ds
  let t := tabOfA root ds X
  let D := srcD eN root ds
  let P := progO X.dr X.ss
  let frag := rcFragA X.dr X.ss X.F X.Yv Cs Bs
  let decls := if frag then [] else X.dr.flatMap fun d => match d.value with
    | .code b =>
      part s!"self tail call: {d.name}" (!hasSelfTail d.name b) ++
      part s!"tags and sequences: {d.name}" (nmkB b && altRB b) ++
      part s!"ownership: {d.name}" (ownB P X.F Cs Bs (spR X.ss) (X.Yv d.name) [] (tParams [] (declParams d))
        (selT (X.F d.name) (declParams d)) [] [] [] 0 0 b)
    | _ => [s!"no code: {d.name}"]
  let gate := if frag then [] else decls ++
    part "reset and reuse functions" (X.ss.all fun s => xOK X.dr (xnA X.ss) (skName s) && skOK X.F s) ++
    part "names" (nodupS (namesA X.dr X.ss Cs Bs)) ++ part "gate" false
  let m := Fl.solveA 100000 root D 1000
  gate ++ part "compiles" (compBA X.dr X.ss) ++ part "loops" (loopOKT lp t) ++
    part "inline" ((loopT lp t).all fun q => inlOK q.2) ++ part "typed" (typedRC (fueled 0 (tableLT false on lp t))) ++
    part "tags" (tagOKT on (tableLA false lp t)) ++ part "out" (outA on lp X.dr X.ss Cs Bs) ++
    part "source names" (srcA eN root ds) ++ part "flow" (Fl.flowA (Fl.tabM m) 100000 root D) ++
    part "follows" (fwdBA 1000 D X.dr X.ss)

def flg (i : Nat) : Bool × Bool := (i / 3 % 2 == 0, i / 6 % 2 == 0)

/-- The seeds that a part refuses; with `uq` after the pass for distinct names. -/
def scanA (k size n seeds : Nat) (uq : Bool := true) : List (Nat × List String) :=
  (List.range seeds).filterMap fun i =>
    let p := prog k size (n + i) Ty.allA
    let w := whyA (kd (n + i)) (flg (n + i)).1 (flg (n + i)).2 (if uq then uqP p else p) mainN
    if w.isEmpty then none else some (n + i, w)

/-- How many array functions the program calls. -/
def arrCount (ds : List (Decl .impure)) : Nat := ((ds.flatMap refsD).filter Fl.isA).length

-- each program calls 18 array functions or more
#guard (List.range 12).all fun i => 18 ≤ arrCount (prog 3 8 (100 + i) Ty.allA)
-- Scans of 264 programs in all (`3 8 200 120`, `5 12 1000 60`, `2 14 2000 60`, and `3 8 200 24` without `uqP`): no refusal.
#guard (scanA 3 8 100 12).isEmpty
-- The generated programs are in the class of `classA_frag` and `classA_gate`.
#guard (List.range 40).all fun i => Gate.classA mainN (prog 3 8 (100 + i) Ty.allA)

end PureVeirTest.Gate
