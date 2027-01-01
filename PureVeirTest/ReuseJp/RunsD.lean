import PureVeirTest.ReuseJp.Count
import PureVeirTest.ArrFront.Progs
import PureVeirTest.ArrFront.LibLoops

/-! # Old rule and new rule of the real pass on programs with arrays -/

set_option compiler.extract_closed false

rr_counts 0/1 [PureVeirTest.ArrFront.Progs, PureVeirTest.ArrFront.LibLoops]
