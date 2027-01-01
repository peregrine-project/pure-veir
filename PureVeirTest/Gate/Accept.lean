import PureVeirTest.Gate.Gen

/-!
# The checks accept what the passes produce: tests

Programs of the class, written after the grammar, and generated programs (`prog`). Each `#guard` runs the passes and every
part of the checks `rcCheckR` and `cntGate`; `why` gives the parts that refuse.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain

namespace PureVeirTest.Gate

def fN : Name := `Gate.f

/-- `f` with this body, and a main function that calls it with a list of one element for each parameter. -/
def one (ps : List Nat) (b : Code .impure) : List (Decl .impure) :=
  let ls : Lets := [lt 903 (.ctor (Ty.lst.info 1) (fvs [901, 902])), lt 902 (.ctor (Ty.lst.info 0) #[]), lt 901 (nat 1)]
  [decl mainN [] (ls.wrap (.let (lt 904 (.fap fN (fvs (ps.map fun _ => 903)))) (.return (v 904)))), decl fN ps b]

def onList (x : Nat) (nil cons : Code .impure) : Code .impure :=
  .cases (.mk `lst tobj (v x) (Alts .lst [(some 0, nil), (some 1, cons)]))

/-- A self tail call without a count before it. -/
def selfTail : List (Decl .impure) := one [0, 1]
  (onList 0 (.return (v 1)) (.let (lt 2 (.oproj 1 (v 0))) (.let (lt 3 (.fap fN (fvs [2, 1]))) (.return (v 3)))))

/-- A `cases x` inside an alternative of `cases x`, with a constructor to reuse. -/
def nested : List (Decl .impure) := one [0]
  (onList 0 (.return (v 0)) (.let (lt 2 (.oproj 0 (v 0))) (.let (lt 3 (.oproj 1 (v 0)))
    (onList 0 (.return (v 3)) (.let (lt 4 (.ctor (Ty.lst.info 1) (fvs [2, 3]))) (.return (v 4)))))))

/-- Two constructors after the nested `cases x`: the memory is taken once. -/
def nested2 : List (Decl .impure) := one [0]
  (onList 0 (.return (v 0)) (.let (lt 2 (.oproj 0 (v 0))) (.let (lt 3 (.oproj 1 (v 0)))
    (onList 0 (.return (v 3)) (.let (lt 4 (.ctor (Ty.lst.info 1) (fvs [2, 3])))
      (.let (lt 5 (.ctor (Ty.lst.info 1) (fvs [2, 4]))) (.return (v 5))))))))

/-- A join point with the parameters `ps` that returns a borrowed field. -/
def retField (ps args : List Nat) : List (Decl .impure) := one [0, 1]
  (onList 0 (.return (v 1)) (.let (lt 2 (.oproj 1 (v 0)))
    (.jp (.mk (v 3) `j (ps.map par).toArray tobj (.return (v 2)))
      (onList 1 (.jmp (v 3) (fvs args)) (.jmp (v 3) (fvs args))))))

def kds : List Kd := [.br, .brn, .brd]
def ok (p : List (Decl .impure)) : Bool := kds.all fun K => (why K p mainN).isEmpty

#guard ok selfTail
#guard ok nested
#guard ok nested2
#guard ok (retField [4] [1])
#guard ok (retField [] [])

-- generated programs, some of which had two resets on a path or a self tail call without a count
#guard (scan 3 7 5000 12).isEmpty
#guard (why (kd 2001) (prog 2 11 2001) mainN).isEmpty
#guard (why (kd 10035) (prog 3 10 10035) mainN).isEmpty

end PureVeirTest.Gate
