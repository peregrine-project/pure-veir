import PureVeir.Proof.Mpn.MulCheck

/-!
# Evaluated checks of the shifts and the power

As in `BigCheck.lean` and `MulCheck.lean`. Here some calls must fail: a shift or an exponent for
which the result cannot be stored. These are evaluations (`#eval`), not proofs.

The file imports the test harness, so no other module imports it.
-/

namespace PureVeir.Proof.Mpn.ShiftCheck

open Veir PureVeir.Compiler PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck
open PureVeir.Proof.Mpn.MulCheck

/-- The number of pairs on which `f` fails (and does not run into undefined behaviour). -/
def checkFail (f : String) (ps : List (Nat × Nat)) : Except String Nat := do
  let (ctx, o) ← parseModule bigMod.print
  let M := env ctx o
  let mut n := 0
  for (a, b) in ps do
    let (m, x) ← mkNat (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkNat m b
    match interpretSym M (sym f) #[x, y] m with
    | .fail _ => n := n + 1
    | .ok _ => throw s!"{f}: returns at {(a, b)}"
    | .ub _ => throw s!"{f}: undefined behaviour at {(a, b)}"
  return n

/-- Shift amounts: no bits, no whole limbs, both, exactly the length of an operand, beyond it. -/
def amounts : List Nat :=
  [0, 1, 7, 62, 63, 64, 65, 127, 128, 129, 191, 192, 193, 319, 320, 321, 383, 384, 1000]

/-- Amounts at the edge of a box, of one limb, and of two and three limbs. -/
def largeAmounts : List Nat :=
  [2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 1, 2 ^ 128, 2 ^ 130 + 3]

def cross (as bs : List Nat) : List (Nat × Nat) := as.flatMap fun a => bs.map fun b => (a, b)

/-! ## Shifts: 19 operands, 19 amounts, 7 large amounts -/

/-- info: ok 494 -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_big_shiftr" (· >>> ·)
  (cross operands (amounts ++ largeAmounts))))

/-- info: ok 361 -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_shiftl" (· <<< ·) (cross operands amounts)))

/-- info: zero ok 7, not zero ok 126 -/
#guard_msgs in
#eval IO.println s!"zero {showR (checkOn "lean_nat_shiftl" (fun _ _ => 0) (cross [0] largeAmounts))}, not zero {
  showR (checkFail "lean_nat_shiftl" (cross (operands.filter (· != 0)) largeAmounts))}"

/-! ## Power -/

def bases : List Nat :=
  [0, 1, 2, 3, 10, 2 ^ 32, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 128 - 1, 2 ^ 192 + 5]
def exponents : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 13, 16, 31, 63, 64]

/-- info: ok 168 -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_pow" (· ^ ·) (cross bases exponents)))

/-! `0 ^ e` and `1 ^ e` return for every exponent; another base fails for an exponent of two limbs. -/

/-- info: ok 12, two limbs ok 22 -/
#guard_msgs in
#eval IO.println s!"{showR (checkOn "lean_nat_pow" (fun a _ => a)
  (cross [0, 1] [2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 1, 2 ^ 64, 2 ^ 64 + 5, 2 ^ 128]))}, two limbs {
  showR (checkFail "lean_nat_pow" (cross (bases.drop 2 ++ [4]) [2 ^ 64, 2 ^ 128]))}"

/-! The controls. -/

/-- info: error lean_nat_big_shiftr: differ at (1, 1) -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_big_shiftr" (fun a b => (a + b) >>> b)
  (cross operands amounts)))

/-- info: error lean_nat_pow: returns at (0, 0) -/
#guard_msgs in
#eval IO.println (showR (checkFail "lean_nat_pow" (cross bases exponents)))

end PureVeir.Proof.Mpn.ShiftCheck
