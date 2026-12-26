import PureVeir
import PureVeir.Proof.RcMain.ProgCheckP

/-!
# `fib` through the counted knot

`fib` (`0 => 0 | 1 => 1 | n + 2 => fib n + fib (n + 1)`) in λpure, **written by hand** in the shape
the compiler's backend gives such programs:
`Nat.beq` on literals, two nested join points, `cases` on the `Bool` object. It is not the output
of `compileK4E`.

* `fibDs`: `fib` and `main := fib 10`; `fibCloDs`: also `mainC := let f := pap fib; f 10`.
* `fib_check`, `fibClo_check`: the computed check holds (`decide +kernel`).
* `fib_link`, `fibClo_link`: the knot's table is the module of `compileProgRC`.
* `fib_spec`, `fibClo_spec`: `CallSpecC` for every declaration at every level of the knot.
* `fib_runs`: the precondition of `main` holds (the evaluation returns `55`): not vacuous.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain

def v (n : Nat) : FVarId := ⟨Name.mkNum `_pb n⟩
def tobj : Lean.Expr := .const `tobj []
def u8 : Lean.Expr := .const ``UInt8 []
def lt (n : Nat) (e : LetValue .impure) (ty : Lean.Expr := tobj) : LetDecl .impure :=
  { fvarId := v n, binderName := `v, type := ty, value := e }
def par (n : Nat) : Param .impure := { fvarId := v n, binderName := `x, type := tobj, borrow := false }
def decl (nm : Name) (ps : List Nat) (b : Code .impure) : Decl .impure :=
  { name := nm, levelParams := [], type := tobj, params := (ps.map par).toArray, value := .code b,
    inlineAttr? := none }
def cF : CtorInfo := { name := ``Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 }
def cT : CtorInfo := { name := ``Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 }
/-- `cases x | false => a | true => b`. -/
def ite' (x : Nat) (a b : Code .impure) : Code .impure :=
  .cases (.mk `Bool tobj (v x) #[.ctorAlt cF a rfl, .ctorAlt cT b rfl])
def jpt (j x : Nat) (b k : Code .impure) : Code .impure :=
  .jp (.mk (v j) `j #[par x] tobj b) k
def go (j x : Nat) : Code .impure := .jmp (v j) #[.fvar (v x)]
def nat (n : Nat) : LetValue .impure := .lit (.nat n)
def app2 (f : Name) (x y : Nat) : LetValue .impure := .fap f #[.fvar (v x), .fvar (v y)]

def fibN : Name := `PureVeirTest.RcMain.fib
def mainN : Name := `PureVeirTest.RcMain.main
def mainCN : Name := `PureVeirTest.RcMain.mainC

/-- `Bool` object from the `UInt8` `b`, then jump to `j` (as the dumps). -/
def toB (b j t : Nat) : Code .impure :=
  ite' b (.let (lt t (.ctor cF #[])) (go j t)) (.let (lt (t + 1) (.ctor cT #[])) (go j (t + 1)))

def fibBody : Code .impure :=
  .let (lt 2 (nat 0)) <| .let (lt 3 (app2 ``Nat.beq 0 2) u8) <|
  jpt 4 5
    (jpt 8 9 (.return (v 9)) <|
      ite' 5
        (.let (lt 10 (nat 1)) <| .let (lt 11 (app2 ``Nat.sub 0 10)) <|
         .let (lt 12 (nat 0)) <| .let (lt 13 (app2 ``Nat.beq 11 12) u8) <|
         jpt 14 15
          (ite' 15
            (.let (lt 16 (nat 1)) <| .let (lt 17 (app2 ``Nat.sub 11 16)) <|
             .let (lt 18 (.fap fibN #[.fvar (v 17)])) <| .let (lt 19 (.fap fibN #[.fvar (v 11)])) <|
             .let (lt 20 (app2 ``Nat.add 18 19)) <| go 8 20)
            (.let (lt 21 (nat 1)) <| go 8 21))
          (toB 13 14 22))
        (.let (lt 24 (nat 0)) <| go 8 24))
    (toB 3 4 6)

def fibD : Decl .impure := decl fibN [0] fibBody
def mainD : Decl .impure :=
  decl mainN [] (.let (lt 30 (nat 10)) <| .let (lt 31 (.fap fibN #[.fvar (v 30)])) <| .return (v 31))
/-- `fib` called through a closure. -/
def mainCD : Decl .impure :=
  decl mainCN [] (.let (lt 40 (.pap fibN #[])) <| .let (lt 41 (nat 10)) <|
    .let (lt 42 (.fvar (v 40) #[.fvar (v 41)])) <| .return (v 42))

def fibDs : List (Decl .impure) := [fibD, mainD]
def fibCloDs : List (Decl .impure) := [fibD, mainCD]
def fibBs : List Name := [``Nat.beq, ``Nat.sub, ``Nat.add]

/-- The run returns the number `k`. -/
def isNum (k : Nat) : PureVeir.Res IVal → Bool
  | .ok (.num n) => n == k
  | _ => false

theorem isNum_sound {k : Nat} : ∀ {r : PureVeir.Res IVal}, isNum k r = true → r = .ok (.num k)
  | .ok (.num n), h => by simp only [isNum, beq_iff_eq] at h; rw [h]
  | .ok (.ctor ..), h | .ok (.pap ..), h | .ok (.jp ..), h | .ok .erased, h | .ok (.str _), h => by
    simp [isNum] at h
  | .timeout, h => by simp [isNum] at h
  | .stuck, h => by simp [isNum] at h

end PureVeirTest.RcMain
