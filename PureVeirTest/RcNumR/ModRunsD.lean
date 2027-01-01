import PureVeirTest.RcNumR.ModRuns

/-! # `ModRuns.lean`: two large numbers, and loops with a large accumulator -/

namespace PureVeirTest.RcNumR.ModRuns

set_option compiler.extract_closed false

prem_ok twoT
prem_ok factT
-- a self tail call without a counting operation before it
prem_ok tailT

end PureVeirTest.RcNumR.ModRuns
