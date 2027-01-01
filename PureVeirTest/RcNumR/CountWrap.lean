import PureVeirTest.RcNumRt.Runs

/-!
# The count of a number at its largest value

`pg_inc` fails where the new count would be `0` (`PureVeirTest/RCIncMax.lean`). The number functions have one increment of
their own, the block `dmInc` of `lean_nat_big_mod` (the remainder is the dividend, which is returned with one more
reference), with the same test. These runs, of the functions of an emitted and parsed module, show it: at the count
`2^32 - 1` the call `a % 0` fails, by the request of `2^64 - 1` bytes. Without the test the count would become `0`, which
marks a persistent object, so no later `pg_dec` would free it.

These are evaluations of one call of one function, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeirTest.RcNumRt PureVeir.Proof.Mpn PureVeir.Proof.Mpn.BigCheck

namespace PureVeirTest.RcNumR.CountWrap

/-- The four bytes of the count word at `p`. -/
def countAt (m : MemoryState) (p : Pointer) : Nat :=
  (List.range 4).foldl (fun n j => n + (m.byte (p.address + UInt64.ofNat j)).value.toNat * 256 ^ j) 0

/-- A number object `a = 2^63` in the module's memory gets the count `c`; then `a % 0` is called. The counts of `a` after
    the call, and whether the result is `a`. -/
def runMod (c : Nat) : Except String (Nat × Bool) := do
  let C ← match compileProgRCN (progC two64Ds) [bigN] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := envC ctx mop
  let m := MemoryState.ofModule M heapLimit
  let (m1, r1) ← okOf "number" (interpretSym M (sym "lean_big_usize_to_nat") #[.int 64 (.val (BitVec.ofNat 64 (2 ^ 63)))] m)
  let #[.addr (.val p)] := r1 | throw "no pointer"
  let m2 ← match m1.llvmStore p (.int 32 (.val (BitVec.ofNat 32 c))) with
    | .ok m2 => pure m2 | _ => throw "store"
  let zero : RuntimeValue := .addr (.val ⟨1⟩)
  let (m3, r3) ← okOf "mod" (interpretSym M (sym "lean_nat_big_mod") #[.addr (.val p), zero] m2)
  let #[.addr (.val q)] := r3 | throw "no result"
  return (countAt m3 p, q == p)

def showMod (r : Except String (Nat × Bool)) : String :=
  match r with
  | .ok (n, same) => s!"count {n}, result is the argument: {same}"
  | .error e => s!"error {e}"

/-- info: "count 2, result is the argument: true" -/
#guard_msgs in #eval showMod (runMod 1)
/-- info: "count 4294967295, result is the argument: true" -/
#guard_msgs in #eval showMod (runMod (2 ^ 32 - 2))
/-- info: "error mod: fail" -/
#guard_msgs in #eval showMod (runMod (2 ^ 32 - 1))

end PureVeirTest.RcNumR.CountWrap
