import PureVeirTest.Gate.Edge
import PureVeir.Proof.Gate.End

/-!
# The checks of the emitted text on programs of the class

`classR_text` on real programs, by evaluation of the checks: all values of the flags for tagged words (`on`), loops (`lp`)
and closures on registers (`d`). `natS` is needed: a program with its own function under the name of a builtin that has a
form on tagged words is refused with `on`, and only then.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain PureVeir.Proof.RcMain.Gate PureVeir.Compiler.Uniq PureVeir.Proof.Loop

namespace PureVeirTest.Gate

/-- The checks of the text for the flags. -/
def textB (on lp d : Bool) (ds : List (Decl .impure)) : Bool :=
  let X := cntOf eN mainN (nmP ds) .br
  match emitR eN mainN (nmP ds) .br with
  | .ok C => let t := tableSD d C mainN X
    loopChk lp t && rcOutL false on lp t
  | .error _ => false

/-- The conditions on the source, with `on`. -/
def condB (on : Bool) (ds : List (Decl .impure)) : Bool :=
  classR mainN (apP ds) && jarS mainN (apP ds) && natS on mainN (apP ds)

def flags : List (Bool × Bool × Bool) :=
  [false, true].flatMap fun a => [false, true].flatMap fun b => [false, true].map fun c => (a, b, c)

/-- The conditions hold, and so do the checks for all flags. -/
def textAll (ds : List (Decl .impure)) : Bool := condB true ds && flags.all fun (on, lp, d) => textB on lp d ds

#guard (List.range 12).all fun i => textAll (prog 3 7 (7000 + i))
#guard [cloP 3 [1, 1, 1], cloP 3 [3], cloP 17 [5, 12], cloP 8 [8], cloP 9 [9], wordP, mixP, selfTail, nested, nested2, jumpP 2].all textAll
-- the pass for closures on registers applies to these programs
#guard [cloP 3 [3], cloP 8 [8]].all fun p => match emitR eN mainN (nmP p) .br with
  | .ok C => dirOK C
  | .error _ => false

/-- The checks of the text with the allocation in line, which `classR_text` does not have; only tested. -/
def textAlc (ds : List (Decl .impure)) : Bool := flags.all fun (on, lp, d) =>
  match emitR eN mainN (nmP ds) .br with
  | .ok C => rcOutL true on lp (tableSD d C mainN (cntOf eN mainN (nmP ds) .br))
  | .error _ => false
#guard (List.range 12).all fun i => textAlc (prog 3 7 (7000 + i))
#guard [cloP 3 [1, 1, 1], cloP 3 [3], cloP 17 [5, 12], cloP 8 [8], wordP, mixP, selfTail, nested, nested2, jumpP 2].all textAlc

/-- The program has its own function with the name of the addition: it returns its first argument. -/
def ownAdd (f : Name) : List (Decl .impure) := [decl f [0, 1] (.return (v 0)),
  decl mainN [] (.let (lt 1 (nat 5)) (.let (lt 2 (app2 f 1 1)) (.return (v 2))))]

#guard textAll (ownAdd `Gate.add)
#guard condB false (ownAdd ``Nat.add) && !condB true (ownAdd ``Nat.add)
#guard flags.all fun (on, lp, d) => textB on lp d (ownAdd ``Nat.add) == !on

end PureVeirTest.Gate
