import PureVeirTest.RcNumAlloc.ChecksR
import PureVeirTest.Used.Harness

/-!
# The part of a module over the arena

The module of the emitter with reset and reuse, `arMod true true` of it with the number runtime of its own allocator, run over
the arena: the module of `rcFrontS_big_start` without loops. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.RcNumAlloc

namespace PureVeirTest.Used

def rdBox (_ : MemoryState) (r : Array RuntimeValue) : Except String Nat :=
  match r.toList with
  | [.addr (.val p)] => if p.address.toNat % 2 == 1 then .ok (p.address.toNat / 2) else .error "the result is no box"
  | _ => .error "the result is no address"

def rowA (ds : List (Decl .impure)) : Except String Row := do
  cmp (← compR ds .br true true).module (mangle (nameStr mainN)) envOwn PureVeirTest.Arena.FrontRun.startM rdBox

#guard good (rowA (loopDs 5 (2 ^ 31) 7)) 385523 ((75, 58), (13, 8), (190542, 143809))
#guard good (rowA (mulDs (2 ^ 31) 3)) (2 ^ 31 * 3) ((71, 40), (13, 6), (167455, 93052))

end PureVeirTest.Used
