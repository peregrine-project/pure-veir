import PureVeir.Proof.RcReuse.LinkB

/-!
# An object of another size than its alternative

In `srcD` an object with one field and tag 1 is matched by an alternative for tag 1 with two fields (ill-typed
data: `cases` reads the tag only). The source returns 7. In the counted program `cntD` the alternative resets
the object as one of two fields. Before, that reset had no meaning, no call of `cntD` returned, and
the gate asked an analysis of the sizes. Now the emitted reset compares the number of fields in the header
with its own and takes the slow path when they differ.

`resetOnOtherSize`: the check `simProgB` holds, and the counted program returns 7 as the source does.
-/


namespace PureVeirTest.RcReuse.LinkEx

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu

def o : Expr := .const `tobj []
def x (n : Nat) : FVarId := ⟨.num `_ex n⟩
def lt (y : FVarId) (v : LetValue .impure) : LetDecl .impure :=
  { fvarId := y, binderName := `v, type := o, value := v }
def tk : FVarId := ⟨.str (.num `_ex 2) "rcbw"⟩
def nm : Name := `PureVeir.LinkEx.main
def dc (b : Code .impure) : Decl .impure :=
  { name := nm, levelParams := [], type := o, params := #[], value := .code b, inlineAttr? := none }
def c1 : CtorInfo := { name := `C, cidx := 1, size := 1, usize := 0, ssize := 0 }
def c2 : CtorInfo := { name := `D, cidx := 1, size := 2, usize := 0, ssize := 0 }

def body (alt : Code .impure) : Code .impure :=
  .let (lt (x 0) (.lit (.nat 0))) <| .let (lt (x 1) (.ctor c1 #[.fvar (x 0)])) <|
    .cases (.mk `C o (x 1) #[.ctorAlt c2 alt rfl])

/-- The source. -/
def srcD : Decl .impure := dc <| body <|
  .let (lt (x 2) (.ctor c2 #[.fvar (x 0), .fvar (x 0)])) <|
  .let (lt (x 3) (.lit (.nat 7))) <| .return (x 3)

/-- The counted program. -/
def cntD : Decl .impure := dc <| body <|
  .let (lt tk (.fap (skName (.reset 2 0)) #[.fvar (x 1)])) <|
  .inc (x 0) 2 true false (h := rfl) <|
  .let (lt (x 2) (.fap (skName (.reuse 1 2)) #[.fvar tk, .fvar (x 0), .fvar (x 0)])) <|
  .dec (x 2) 1 true false none (h := rfl) <|
  .let (lt (x 3) (.lit (.nat 7))) <| .return (x 3)

def sk : List Sk := [.reset 2 0, .reuse 1 2]

/-- **A reset at another size has a meaning**: the counted program returns what the source returns. -/
theorem resetOnOtherSize :
    simProgB 20 [srcD] [cntD] sk = true ∧ callDecl (progC [srcD]) 20 nm [] = .ok (.num 7) ∧
      callDecl (progR [cntD] sk) 20 nm [] = .ok (.num 7) :=
  ⟨by decide +kernel, by rfl, by rfl⟩

end PureVeirTest.RcReuse.LinkEx
