import PureVeirTest.RcNumRt.Runs

/-!
# The range of the short way of `Nat.shiftLeft`

As `MulRange.lean`: the module that `compileProgRCN` emits for a program with one left shift is printed, parsed and
verified by VeIR, and its function `Nat.shiftLeft` is called on the boxes of `a` and `b`. Two things are checked for
each pair: the result is Lean's `a <<< b`, and the call allocates no object when `b < 64` and `a <<< b < 2^63` (the short way),
and allocates when `a <<< b ≥ 2^63`.

These are evaluations, not proofs; the theorems are `run_shl` and `shiftLeft_spec` (`PureVeir/Proof/PrimShl.lean`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeirTest.RcNumRt PureVeir.Proof.Mpn PureVeir.Proof.Mpn.BigCheck

namespace PureVeirTest.ShlRange

/-- A program that contains `Nat.shiftLeft`. -/
def shlOneDs := bigDs (.let (lt 4 (app2 ``Nat.shiftLeft 3 3)) (ret 4))

def bases : List Nat :=
  [0, 1, 2, 3, 5, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 62 - 1, 2 ^ 62, 2 ^ 63 - 1]

/-- All shifts up to 66, and larger ones. -/
def shifts : List Nat := List.range 67 ++ [127, 128, 129, 200]

/-- For each shift the largest number whose result is below `2^63`, and the next one. -/
def near : List (Nat × Nat) :=
  (List.range 64).flatMap fun b => [((2 ^ 63 - 1) >>> b, b), ((2 ^ 63 - 1) >>> b + 1, b)]

def pairs : List (Nat × Nat) :=
  ((bases.flatMap fun a => shifts.map fun b => (a, b)) ++ near).filter fun q => q.1 < 2 ^ 63

/-- The calls that go wrong: the pair, the result, the number of new objects. -/
def bad : Except String (List (Nat × Nat × Nat × Nat)) := do
  let C ← match compileProgRCN (progC shlOneDs) [bigN] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := envC ctx mop
  let m := MemoryState.ofModule M heapLimit
  let box (n : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat (2 * n + 1)⟩)
  let mut out := []
  for (a, b) in pairs do
    let (m1, r) ← okOf s!"{a} <<< {b}" (interpretSym M (sym (mangle (nameStr ``Nat.shiftLeft))) #[box a, box b] m)
    let v ← rdNat m1 r
    let new := m1.objects.size - m.objects.size
    if v != a <<< b || (decide (b < 64 ∧ a <<< b < 2 ^ 63) && new != 0) || (decide (2 ^ 63 ≤ a <<< b) && new == 0) then
      out := (a, b, v, new) :: out
  return out

/-- How many pairs there are, and how many go the short way. -/
def shortCount : Nat × Nat :=
  (pairs.length, (pairs.filter fun q => q.2 < 64 ∧ q.1 <<< q.2 < 2 ^ 63).length)

/-- info: (1050, 539) -/
#guard_msgs in #eval shortCount

/-- info: Except.ok [] -/
#guard_msgs in #eval bad

end PureVeirTest.ShlRange
