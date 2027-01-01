import PureVeirTest.RcNumR.ModRuns

/-! # `ModRuns.lean`: shared objects, and damaged counts -/

namespace PureVeirTest.RcNumR.ModRuns

set_option compiler.extract_closed false

run_control dagT "pg_inc"
run_control dagT "pg_dec"
prem_ok dagT
prem_ok subT
prem_ok tailsT

end PureVeirTest.RcNumR.ModRuns
