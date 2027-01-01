import PureVeir.Proof.Mpn.BigCheck

/-!
# Evaluated checks of multiplication and the bitwise operations

As in `BigCheck.lean`: the module is printed, parsed, verified and run by VeIR, with the stand-in
`kernelOracle` for the kernels. These are evaluations (`#eval`), not proofs.

The file imports the test harness, so only `ShiftCheck.lean` imports it.
-/

namespace PureVeir.Proof.Mpn.MulCheck

open Veir PureVeir.Compiler PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck

/-- The number of pairs of `ps` on which the entry point `f` returns `op a b`. The operands must
    also be unchanged after the call. -/
def checkOn (f : String) (op : Nat → Nat → Nat) (ps : List (Nat × Nat)) : Except String Nat := do
  let (ctx, o) ← parseModule bigMod.print
  let M := env ctx o
  let mut n := 0
  for (a, b) in ps do
    let (m, x) ← mkNat (MemoryState.ofModule M heapLimit) a
    let (m, y) ← mkNat m b
    let (m, r) ← okOf s!"{f} {a} {b}" (interpretSym M (sym f) #[x, y] m)
    let v ← rdNat m r
    unless v == op a b do throw s!"{f}: differ at {(a, b)}"
    unless (← rdNat m #[x]) == a && (← rdNat m #[y]) == b do throw s!"{f}: operand changed"
    n := n + 1
  return n

/-- The same for `lean_nat_overflow_mul`, on two words. -/
def checkWords (op : Nat → Nat → Nat) (ps : List (Nat × Nat)) : Except String Nat := do
  let (ctx, o) ← parseModule bigMod.print
  let M := env ctx o
  let mut n := 0
  for (a, b) in ps do
    let (m, r) ← okOf s!"overflow_mul {a} {b}" (interpretSym M (sym "lean_nat_overflow_mul")
      #[argWord a, argWord b] (MemoryState.ofModule M heapLimit))
    unless (← rdNat m r) == op a b do throw s!"overflow_mul: differ at {(a, b)}"
    n := n + 1
  return n

/-- All pairs of operands, two boxes included. -/
def allPairs : List (Nat × Nat) := operands.flatMap fun a => operands.map fun b => (a, b)

/-- Words: products on both sides of `2^63` and `2^64`. -/
def words : List Nat :=
  [0, 1, 2, 3, 2 ^ 31, 2 ^ 32 - 1, 2 ^ 32, 2 ^ 62, 2 ^ 63 - 1, 2 ^ 63, 2 ^ 64 - 2, 2 ^ 64 - 1]

/-! 19 operands: 361 pairs, two boxes included (`lean_nat_pow` multiplies boxes); 144 word pairs. -/

/-- info: ok 361 -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_big_mul" (· * ·) allPairs))

/-- info: ok 144 -/
#guard_msgs in
#eval IO.println (showR (checkWords (· * ·)
  (words.flatMap fun a => words.map fun b => (a, b))))

/-- info: ok 345; ok 345; ok 345 -/
#guard_msgs in
#eval IO.println s!"{showR (checkOn "lean_nat_big_land" (· &&& ·) pairs)}; {
  showR (checkOn "lean_nat_big_lor" (· ||| ·) pairs)}; {
  showR (checkOn "lean_nat_big_xor" (· ^^^ ·) pairs)}"

/-! The controls: against a wrong operation, the check reports a difference. -/

/-- info: error lean_nat_big_mul: differ at (0, 0) -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_big_mul" (fun a b => a * b + 1) allPairs))

/-- info: error lean_nat_big_lor: differ at (1, 9223372036854775809) -/
#guard_msgs in
#eval IO.println (showR (checkOn "lean_nat_big_lor" (· ^^^ ·) pairs))

end PureVeir.Proof.Mpn.MulCheck
