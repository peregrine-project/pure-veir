import PureVeirTest.RcNumRt.Runs

/-!
# The range of the short way of `Nat.mul`

The module that `compileProgRCN` emits for a program with one multiplication is printed, parsed and verified by
VeIR. Its function `Nat.mul` is then called on the boxes of `a` and `b`, for factors on both sides of `2^31` and `2^32` and
for products on both sides of `2^31`, `2^32`, `2^62`, `2^63` and `2^64`. Two things are checked for each pair: the result
is Lean's `a * b`, and the call allocates no object exactly when the product is below `2^63` (the short way).

These are evaluations, not proofs; the theorems are `run_mul`, `run_mul_ovf` and `mul_spec` (`PureVeir/Proof/PrimArith.lean`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeirTest.RcNumRt PureVeir.Proof.Mpn PureVeir.Proof.Mpn.BigCheck

namespace PureVeirTest.MulRange

/-- A program that contains `Nat.mul`. -/
def mulDs := bigDs (.let (lt 4 (app2 ``Nat.mul 3 3)) (ret 4))

/-- The factors: small ones, and those around `2^31`, `2^32`, `2^62` and the largest box. -/
def factors : List Nat :=
  [0, 1, 2, 3, 31, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 31 + 1, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 32 + 1, 2 ^ 58 - 1, 2 ^ 62 - 1, 2 ^ 62,
   2 ^ 62 + 1, 2 ^ 63 - 1]

/-- Pairs with a product `p - 1`, `p` or `p + 1` for `p` one of the bounds (the factors of `2^31 - 1`, `2^32 - 1`, …). -/
def near : List (Nat × Nat) :=
  [31, 32, 62, 63, 64].flatMap fun k => [2 ^ k - 1, 2 ^ k, 2 ^ k + 1].flatMap fun p =>
    [2, 3, 5, 7, 17, 641, 65537, 2147483647, 4294967295, 4294967296].flatMap fun d =>
      -- the largest multiple of `d` below or at `p`, and the next one
      [(d, p / d), (p / d, d), (d, p / d + 1)]

def pairs : List (Nat × Nat) :=
  ((factors.flatMap fun a => factors.map fun b => (a, b)) ++ near).filter fun q => q.1 < 2 ^ 63 ∧ q.2 < 2 ^ 63

/-- The calls that go wrong: the pair, the result, the number of new objects. -/
def bad : Except String (List (Nat × Nat × Nat × Nat)) := do
  let C ← match compileProgRCN (progC mulDs) [bigN] with
    | .ok C => pure C | .error e => throw (toString e)
  let (ctx, mop) ← parseModule C.module.print
  let M := envC ctx mop
  let m := MemoryState.ofModule M heapLimit
  let box (n : Nat) : RuntimeValue := .addr (.val ⟨UInt64.ofNat (2 * n + 1)⟩)
  let mut out := []
  for (a, b) in pairs do
    let (m1, r) ← okOf s!"{a} * {b}" (interpretSym M (sym (mangle (nameStr ``Nat.mul))) #[box a, box b] m)
    let v ← rdNat m1 r
    let new := m1.objects.size - m.objects.size
    if v != a * b || (new == 0) != decide (a * b < 2 ^ 63) then out := (a, b, v, new) :: out
  return out

/-- How many pairs go the short way, and how many of these have a factor of `2^31` or more (the earlier test sent
    them to `lean_nat_overflow_mul`). -/
def shortCount : Nat × Nat × Nat :=
  let s := pairs.filter fun q => q.1 * q.2 < 2 ^ 63
  (pairs.length, s.length, (s.filter fun q => 2 ^ 31 ≤ q.1 ∨ 2 ^ 31 ≤ q.2).length)

/-- info: (699, 450, 277) -/
#guard_msgs in #eval shortCount

/-- info: Except.ok [] -/
#guard_msgs in #eval bad

end PureVeirTest.MulRange
