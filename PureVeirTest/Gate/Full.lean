import PureVeirTest.Gate.Uniq
import PureVeirTest.Gate.Accept
import PureVeir.Proof.Gate.Full

/-!
# The whole gate on programs of the class

`classR_accepts` on real programs: scalar literals, tags from 245 on, code deeper than the former fuel, and the generated
programs before `uqP`. The class refuses a jump to a label that is not in scope, and only for such a jump the gate fails.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Compiler.Uniq

namespace PureVeirTest.Gate

/-- The gate with the fuel of `classR_accepts`. -/
def gate (K : Kd) (ds : List (Decl .impure)) : Bool :=
  let X := cntOf eN mainN (uqP ds) K
  rcCheckR (depP X.dr) eN mainN (uqP ds) X

/-- The program is of the class, and the gate accepts it for all kinds. -/
def full (ds : List (Decl .impure)) : Bool := classR mainN ds && kds.all fun K => gate K ds

def boolAlts (a b : Code .impure) : Array (Alt .impure) :=
  #[.ctorAlt { name := `Bool.false, cidx := 0, size := 0, usize := 0, ssize := 0 } a rfl,
    .ctorAlt { name := `Bool.true, cidx := 1, size := 0, usize := 0, ssize := 0 } b rfl]

/-- A `cases` on a scalar literal. -/
def scal (l : LitValue) (t : Expr) : List (Decl .impure) :=
  [decl mainN [] (.let (lt 1 (.lit l) t) (.cases (.mk `Bool tobj (v 1)
    (boolAlts (.let (lt 2 (nat 3)) (.return (v 2))) (.let (lt 3 (nat 4)) (.return (v 3)))))))]

#guard [scal (.uint8 1) u8, scal (.uint16 1) (.const ``UInt16 []), scal (.uint32 1) (.const ``UInt32 []),
  scal (.uint64 1) (.const ``UInt64 []), scal (.usize 1) (.const ``USize [])].all full

/-- An alternative with the tag `t`, then a constructor of the same size. -/
def tag (t : Nat) : List (Decl .impure) := one [0]
  (.cases (.mk `lst tobj (v 0) #[.ctorAlt { name := `big, cidx := t, size := 2, usize := 0, ssize := 0 }
      (.let (lt 1 (nat 5)) (.let (lt 4 (.ctor (Ty.lst.info 1) (fvs [1, 1]))) (.return (v 4)))) rfl,
    .default (.return (v 0))]))

#guard [tag 244, tag 245, tag 300].all full

/-- A main function with `n` numbers. -/
def deep (n : Nat) : List (Decl .impure) :=
  [decl mainN [] (((List.range n).map fun i => lt (i + 1) (nat i)).foldr (fun d k => .let d k) (.return (v 1)))]

-- with a fixed fuel deep code is refused; with the depth as the fuel it is not
#guard full (deep 1500)
#guard !(let X := cntOf eN mainN (uqP (deep 1500)) .br; rcCheckR 1000 eN mainN (uqP (deep 1500)) X)

#guard [selfTail, nested, nested2, retField [4] [1], retField [] []].all full
#guard (List.range 24).all fun i => full (prog 3 7 (5000 + i))
#guard (List.range 24).all fun i => full (deadP (shareP (prog 3 7 (5000 + i))))

/-- A jump to a label that is not in scope, with the name of a token. -/
def noLabel : List (Decl .impure) := one [0] (.jmp ⟨.str `x "rcbw"⟩ #[])

#guard classS mainN noLabel && !classR mainN noLabel && !gate .br noLabel

end PureVeirTest.Gate
