import PureVeirTest.RcNumR.Prem

/-!
# A number captured in a closure, and two references to one number, with the plain allocator:
evaluations, see `Checks.lean`
-/

namespace PureVeirTest.RcNumR
open PureVeirTest.Loop (bad)

-- a number captured in a closure
#guard badP closDs ``closT closT == []
#guard badP dropDs ``dropT dropT == []
-- two references to one number
#guard badP twoDs ``twoT twoT == []
#guard badP selfDs ``selfT selfT == []

-- control: another number is rejected
#guard bad (premP twoDs ``twoT .br true true true (twoT + 1)) == ["source", "run"]

end PureVeirTest.RcNumR
