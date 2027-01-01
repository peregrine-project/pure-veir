import PureVeirTest.Gate.Full
import PureVeir.Proof.Gate.EmitProg

/-!
# The bounds of the class, at the edge

Each bound of `classR` is a number that a user can read. A program at the last allowed value is of the class and passes the
gate. One at the next value is not of the class; these programs show that the bound is where the text says.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Compiler.Uniq

namespace PureVeirTest.Gate

/-! ## Number literals: below 2^63 -/

def litP (n : Nat) : List (Decl .impure) := [decl mainN [] (.let (lt 1 (nat n)) (.return (v 1)))]
#guard [litP 0, litP (2 ^ 32), litP (2 ^ 63 - 1)].all full
#guard !classR mainN (litP (2 ^ 63))

/-! ## Constructors: below 256 fields, and an application has a number below 245 -/

def ctorP (cidx size : Nat) : List (Decl .impure) := one [0]
  (.let (lt 1 (.ctor { name := `c, cidx, size, usize := 0, ssize := 0 } (fvs (List.replicate size 0)))) (.return (v 1)))
#guard [ctorP 0 0, ctorP 244 0, ctorP 244 2, ctorP 3 255].all full
#guard [ctorP 245 0, ctorP 245 2, ctorP 0 256].all fun p => !classR mainN p

/-! ## Closures -/

/-- The number that the main function returns. -/
def numG (P : IProg) : Option Nat := match callDecl P 2000 mainN [] with
  | .ok (.num n) => some n
  | _ => none

/-- `k` with `n` parameters returns the first; a closure of it gets its arguments in the groups `gs`. -/
def cloP (n : Nat) (gs : List Nat) : List (Decl .impure) :=
  let k := decl `Gate.k (List.range n) (.return (v 0))
  let (ls, f, _) := gs.foldl (fun (ls, f, x) g =>
    (lt (x + 1) (.fvar (v f) (fvs (List.replicate g 1))) :: ls, x + 1, x + 1)) ([lt 2 (.pap `Gate.k #[]), lt 1 (nat 5)], 2, 2)
  [k, decl mainN [] (Lets.wrap ls (.return (v f)))]
/-- The program after `apP` is of the class and passes the gate, and `nmP` keeps the result of the run. -/
def fullN (ds : List (Decl .impure)) : Bool := full (apP ds) && numG (progC (nmP ds)) == numG (progC ds)

-- one argument at a time, some, all at once, more arguments than parameters (the run has no result)
#guard [cloP 3 [1, 1, 1], cloP 3 [3], cloP 3 [2, 1], cloP 17 [17], cloP 17 [5, 12], cloP 2 [5], cloP 40 [40]].all fullN
#guard [cloP 3 [1, 1, 1], cloP 3 [3], cloP 3 [2, 1], cloP 17 [17], cloP 17 [5, 12], cloP 40 [40]].all fun p =>
  numG (progC (nmP p)) == some 5
-- without `apP` an application to two arguments is not of the class
#guard !classR mainN (cloP 3 [2, 1])
-- a closure applied to no argument is another name for it; Lean does not write it, and it is not of the class
#guard !classR mainN (apP (cloP 3 [0, 3]))
-- the bound variable is also an argument (it hides an older one): the application stays, and is not of the class
#guard !classR mainN (apP [decl `Gate.k [0, 1] (.return (v 0)), decl mainN [] (.let (lt 2 (.pap `Gate.k #[]))
  (.let (lt 1 (nat 5)) (.let (lt 1 (.fvar (v 2) (fvs [1, 1]))) (.return (v 1)))))])

/-! ## Words: a parameter and a result are objects, so a comparison is used in its function -/

def wordP : List (Decl .impure) := [decl mainN [] (.let (lt 1 (nat 5)) (.let (lt 2 (app2 ``Nat.beq 1 1) u8)
  (.let (lt 3 (app2 ``Nat.decLt 1 1) u8) (.cases (.mk `Bool tobj (v 2) (boolAlts (.return (v 1))
    (.cases (.mk `Bool tobj (v 3) (boolAlts (.return (v 1)) (.return (v 1)))))))))))]
#guard full wordP

/-! ## A constructor with a function that takes it apart twice, with other sizes in each alternative -/

def mixP : List (Decl .impure) := one [0] (.cases (.mk `lst tobj (v 0) #[
  .ctorAlt { name := `a, cidx := 0, size := 1, usize := 0, ssize := 0 } (.let (lt 1 (.oproj 0 (v 0)))
    (.let (lt 2 (.ctor { name := `b, cidx := 1, size := 3, usize := 0, ssize := 0 } (fvs [1, 1, 1]))) (.return (v 2)))) rfl,
  .ctorAlt { name := `b, cidx := 1, size := 3, usize := 0, ssize := 0 } (.let (lt 1 (.oproj 2 (v 0)))
    (.let (lt 2 (.ctor { name := `a, cidx := 0, size := 1, usize := 0, ssize := 0 } (fvs [1]))) (.return (v 2)))) rfl]))
#guard full mixP

/-! ## Tags of a `match` and arguments of a jump: conditions on the source beside the class -/

#guard [tag 249, tag 251, tag 254].all fun p => full p && tagsS mainN p
#guard [tag 250, tag (2 ^ 63)].all fun p => full p && !tagsS mainN p

/-- The emitter has no error. -/
def emits (K : Kd) (ds : List (Decl .impure)) : Bool := match emitR eN mainN (nmP ds) K with
  | .ok _ => true
  | .error _ => false
/-- A join point with two parameters, and a jump to it with `n` arguments. -/
def jumpP (n : Nat) : List (Decl .impure) := one [0]
  (.jp (.mk (v 9) `j #[par 1, par 2] tobj (.return (v 1))) (.jmp (v 9) (fvs (List.replicate n 0))))
-- the gate accepts each of them; the emitter refuses a wrong number of arguments, and `jarS` says so
#guard [0, 1, 2, 3].all fun n => full (jumpP n) && (jarS mainN (jumpP n) == (n == 2)) &&
  [Kd.br, .brn, .brd].all fun K => emits K (jumpP n) == (n == 2)
-- every generated program has the two conditions, and the emitter accepts it
#guard (List.range 24).all fun i => let p := prog 3 7 (6000 + i)
  tagsS mainN (apP p) && jarS mainN (apP p) && [Kd.br, .brn, .brd].all fun K => emits K p

end PureVeirTest.Gate
