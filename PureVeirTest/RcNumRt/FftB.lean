import PureVeirTest.RcNumRt.Kara

/-! The product by three primes at the crossover 16: `n + k - 1` at a power of two and beside it, so the number of layers changes. -/

open PureVeirTest.RcNumRt

/-- info: Except.ok 48 -/
#guard_msgs in
#eval checkMulAt 16 16 ((List.range 4).flatMap fun i => (List.range 4).map fun j => (16 + 16 * j + i, 16 + i % 2))
