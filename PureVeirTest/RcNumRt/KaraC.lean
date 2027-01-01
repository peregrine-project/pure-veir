import PureVeirTest.RcNumRt.Kara

/-! The other caller of the product, `lean_nat_pow`, through the crossover. -/

open PureVeirTest.RcNumRt

/-- info: Except.ok 3 -/
#guard_msgs in
#eval check2 "lean_nat_pow" (· ^ ·) [(3, 5000), (2 ^ 64 - 1, 70), (2 ^ 2048 - 1, 3)]
