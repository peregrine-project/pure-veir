import PureVeirTest.RcNumR.Prem

/-!
# Numbers in reused cells and in a loop, with the plain allocator: evaluations, see `Checks.lean`
-/

namespace PureVeirTest.RcNumR
open PureVeirTest.Loop (bad)

-- a number in a reused cell
#guard badP cellDs ``cellT cellT == []
#guard badP cellTwiceDs ``cellTwiceT cellTwiceT == []
#guard badP cellDownDs ``cellDownT cellDownT == []
-- a self tail call without a counting operation before it
#guard bad (premP tailDs ``tailT .br true true true tailT) == []
-- a loop with a large accumulator
#guard badP factDs ``factT factT == []

end PureVeirTest.RcNumR
