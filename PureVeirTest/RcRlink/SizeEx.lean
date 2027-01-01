import PureVeirTest.RcReuse.LinkEx
import PureVeir.Proof.RcRlink.FrontS

/-!
# The gate asks nothing about sizes

* `otherSize`: the source of `resetOnOtherSize` matches an object by an alternative of another size. It passes
  the check of the counted program `fwdB`, its run has a budget, and its counted program returns the same
  number. Before, an analysis of the sizes had to reject it.
* `twoSizes`: `idD` is one function that `mainI` applies to objects of two sizes with the same tag. An
  analysis with one set for each variable rejected it; the run has a budget and nothing is asked.
-/

namespace PureVeirTest.RcRlink.SizeEx

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.RcRlink PureVeirTest.RcReuse.LinkEx

/-- **An alternative of another size is accepted.** -/
theorem otherSize :
    fwdB 20 [PureVeirTest.RcReuse.LinkEx.srcD] [cntD] sk = true ∧
    callDecl (progC [PureVeirTest.RcReuse.LinkEx.srcD]) 20 nm [] = .ok (.num 7) ∧
    (∃ b, callDeclS (progC [PureVeirTest.RcReuse.LinkEx.srcD]) 20 nm [] = .ok (.num 7, b)) ∧
    callDecl (progR [cntD] sk) 20 nm [] = .ok (.num 7) :=
  ⟨by decide +kernel, by rfl, ⟨_, by rfl⟩, resetOnOtherSize.2.2⟩

def idN : Name := `PureVeir.SizeEx.idF
def mainN : Name := `PureVeir.SizeEx.main

def idD : Decl .impure :=
  { name := idN, levelParams := [], type := o, value := .code (.return (x 9)), inlineAttr? := none,
    params := #[{ fvarId := x 9, binderName := `x, type := o, borrow := false }] }

def mainI : Decl .impure :=
  { name := mainN, levelParams := [], type := o, params := #[], inlineAttr? := none, value := .code <|
    .let (lt (x 0) (.lit (.nat 7))) <| .let (lt (x 1) (.ctor c1 #[.fvar (x 0)])) <|
    .let (lt (x 2) (.ctor c2 #[.fvar (x 0), .fvar (x 0)])) <|
    .let (lt (x 3) (.fap idN #[.fvar (x 1)])) <| .let (lt (x 4) (.fap idN #[.fvar (x 2)])) <|
    .cases (.mk `C o (x 4) #[.ctorAlt c2 (.let (lt (x 5) (.oproj 1 (x 4))) (.return (x 5))) rfl]) }

/-- The run of `mainI` has a budget, and returns 7. -/
theorem twoSizes : ∃ b, callDeclS (progC [idD, mainI]) 20 mainN [] = .ok (.num 7, b) := ⟨_, by rfl⟩

end PureVeirTest.RcRlink.SizeEx
