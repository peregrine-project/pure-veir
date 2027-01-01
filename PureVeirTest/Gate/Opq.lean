import PureVeirTest.Gate.Arr
import PureVeir.Proof.Gate.End

/-!
# The gate without an analysis of the values

`srcGateO` accepts the generated programs. A run over opaque arrays gives the number of the run over λpure arrays.
`depP` is a program that is typed with a dependent type (`x` is an array or a list, as `c` says) and that `flowA` refuses:
the analysis joins the calls of a recursive function. `srcGateO` accepts it. `apart` takes an array for a constructor: over
opaque arrays it has no result, so the program theorem says nothing of it.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.ArrFront PureVeir.Compiler.Uniq

namespace PureVeirTest.Gate

/-- The gate on the program after `uqP`. -/
def gateO (K : Kd) (ds : List (Decl .impure)) (root : Name) : Bool :=
  let X := cntOfA eN root (uqP ds) K
  srcGateO 1000 eN root (uqP ds) X.dr X.ss

def gateF (ds : List (Decl .impure)) (root : Name) : Bool :=
  let D := srcD eN root (uqP ds)
  Fl.flowA (Fl.tabM (Fl.solveA 100000 root D 1000)) 100000 root D

/-- The result of a run, if it is a number. -/
def numR (P : IProg) (root : Name) : Option Nat := match callDecl P 300 root [] with | .ok (.num k) => some k | _ => none

#guard (List.range 24).all fun i => gateO (kd i) (prog 3 8 (300 + i) Ty.allA) mainN
-- The two runs agree, on small programs; some of them return.
def small (i : Nat) : List (Decl .impure) := prog 1 4 (400 + i) Ty.allA
#guard (List.range 60).all fun i => numR (progV (small i)) mainN == numR (progFull (small i)) mainN
#guard (List.range 60).any fun i => (numR (progV (small i)) mainN).isSome
#guard (List.range 60).all fun i => numR (progV (uqP (small i))) mainN == numR (progV (small i)) mainN

def lNil (x : Nat) : LetDecl .impure := lt x (.ctor (Ty.lst.info 0) #[])
def lCons (x a l : Nat) : LetDecl .impure := lt x (.ctor (Ty.lst.info 1) (fvs [a, l]))

/-- `f c x`: the size of the array `x` for `c = []`, the head of the list `x` or `0` otherwise. -/
def depF : Decl .impure := decl `Gate.depF [1, 2] (.cases (.mk `lst tobj (v 1) (Alts .lst [
  (some 0, .let (lt 3 (.fap ``Array.size #[.erased, .fvar (v 2)])) (.return (v 3))),
  (some 1, .cases (.mk `lst tobj (v 2) (Alts .lst [
    (some 0, .let (lt 4 (nat 0)) (.return (v 4))),
    (some 1, .let (lt 5 (.oproj 0 (v 2))) (.return (v 5)))])))])))

/-- `g k c x`: calls `f` on `(c, x)`, on an array and on a list, `k` times. -/
def depG : Decl .impure := decl `Gate.depG [1, 2, 3] (.cases (.mk `lst tobj (v 1) (Alts .lst [
  (some 0, .let (lt 4 (.fap `Gate.depF (fvs [2, 3]))) (.return (v 4))),
  (some 1, .let (lt 5 (.oproj 1 (v 1))) (.let (lNil 6) (.let (lt 7 (nat 5)) (.let (lCons 8 7 6)
    (.let (lt 9 (.fap ``Array.mkEmpty #[.erased, .fvar (v 7)])) (.let (lt 10 (.fap ``Array.push #[.erased, .fvar (v 9), .fvar (v 6)]))
    (.let (lt 11 (.fap `Gate.depG (fvs [5, 6, 10]))) (.let (lt 12 (.fap `Gate.depG (fvs [5, 8, 8])))
    (.let (lt 13 (app2 ``Nat.add 11 12)) (.return (v 13)))))))))))])))

def depP : List (Decl .impure) := [depF, depG, decl mainN [] (.let (lNil 1) (.let (lt 2 (nat 7)) (.let (lCons 3 2 1)
  (.let (lCons 4 2 3) (.let (lt 5 (.fap `Gate.depG (fvs [4, 3, 3]))) (.return (v 5)))))))]

#guard Gate.classA mainN depP && namesO depP
#guard (numR (progFull depP) mainN).isSome && numR (progV depP) mainN == numR (progFull depP) mainN
#guard !gateF depP mainN
#guard [Kd.br, .brn, .brd].all fun K => gateO K depP mainN

def apart : List (Decl .impure) := [decl mainN [] (.let (lt 1 (nat 3)) (.let (lt 2 (.fap ``Array.mkEmpty #[.erased, .fvar (v 1)]))
  (.let (lt 3 (.oproj 0 (v 2))) (.return (v 1)))))]
#guard numR (progFull apart) mainN == some 3
#guard numR (progV apart) mainN == none

end PureVeirTest.Gate
