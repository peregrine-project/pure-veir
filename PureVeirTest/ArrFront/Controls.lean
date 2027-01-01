import PureVeirTest.ArrFront.Hand

/-!
# The checks refuse what they must

Controls of `premA`: each check is false for an input that breaks it. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink PureVeir.Proof.RcMain
open PureVeir.Proof.ArrFront PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns
open PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeirTest.SimNonVacuity

namespace PureVeirTest.ArrFront.Hand

def d₁ : Decl .impure := one [(20, popA 13)] 20
def d₂ : Decl .impure := one [(20, nat 1), (21, setB 13 20 20)] 21
def X (d : Decl .impure) := cntOfA eN d.name [d] .br
def fin (d : Decl .impure) := tabOfA d.name [d] (X d)

/-! ## A wrong value -/

#guard bad (premA [d₁] d₁.name .br true true (oneL #[2, 3])) == []
#guard bad (premA [d₁] d₁.name .br true true (oneL #[2, 3] + 1)) == ["counted run", "source"]
#guard (runP { module := modA true true (fin d₁), clos := [], arities := [], widths := [] } d₁.name (oneL #[2, 3] + 1)).toOption
  == some false

/-! ## A damaged module: `Array.pop` and `Array.size` change places -/

def shapes (d : Decl .impure) (h : MModule → MModule) : Except String Bool := do
  let (ctx, op) ← parseModule (h (modA true true (fin d))).print
  return shapesA (envP ctx op) Tm (finA true true (fin d))
def swap (P : MModule) : MModule :=
  let a := mangle (nameStr ``Array.pop); let b := mangle (nameStr ``Array.size)
  { P with funcs := P.funcs.map fun f => if f.name == a then { f with name := b } else if f.name == b then { f with name := a } else f }

#guard (shapes d₁ id).toOption == some true
#guard (shapes d₁ swap).toOption == some false

/-! ## The counted program of another program -/

#guard fwdBA 100000 (srcD eN d₁.name [d₁]) (X d₁).dr (X d₁).ss
#guard !fwdBA 100000 (srcD eN d₁.name [d₁]) (X d₂).dr (X d₂).ss
#guard !fwdBA 100000 (srcD eN d₂.name [d₂]) (X d₁).dr (X d₁).ss

/-! ## A program that takes an array apart

λpure has the array as a constructor with a list, so the source evaluates the projection; the module has no such object. -/

def flow (d : Decl .impure) : Bool :=
  let D := srcD eN d.name [d]
  Fl.flowA (Fl.tabM (Fl.solveA 100000 d.name D 1000)) 100000 d.name D
def apart : Decl .impure := mk `ArrP.apart [(1, nat 3), (2, mkA 1 1), (3, .oproj 0 (v 2)), (4, nat 7)] 4
/-- The same with a projection of an element of an array of arrays. -/
def apart₂ : Decl .impure := mk `ArrP.apart₂ [(1, nat 3), (2, mkA 1 1), (3, mkA 1 2), (4, nat 0), (5, getA 3 4), (6, .oproj 0 (v 5))] 1

#guard flow d₁ && flow d₂
#guard srcIs (progFull [apart]) apart.name 7
#guard !flow apart
#guard !flow apart₂

end PureVeirTest.ArrFront.Hand
