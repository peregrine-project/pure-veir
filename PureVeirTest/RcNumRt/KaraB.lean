import PureVeirTest.RcNumRt.Kara

/-! Products of unequal lengths: no rest, a rest for the kernel, a rest that is padded, both orders of the operands, and
a short operand below the crossover. -/

open PureVeirTest.RcNumRt

/-- info: Except.ok 147 -/
#guard_msgs in
#eval checkMul ([(48, 24), (24, 48), (49, 24), (73, 25), (56, 30), (30, 56), (90, 23), (1, 70)] ++
  (List.range 41).map fun i => (30 + 2 * i, 30))
