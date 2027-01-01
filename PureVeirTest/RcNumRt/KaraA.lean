import PureVeirTest.RcNumRt.Kara

/-! Products at the crossover, with equal and nearly equal lengths, and one to four levels of the recursion. -/

open PureVeirTest.RcNumRt

/-- info: Except.ok 162 -/
#guard_msgs in
#eval checkMul (((List.range 7).flatMap fun i => (List.range 7).map fun j => (22 + i, 22 + j)) ++
  [(47, 47), (48, 48), (49, 49), (97, 97), (200, 200)])
