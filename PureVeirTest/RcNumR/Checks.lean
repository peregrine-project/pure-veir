import PureVeirTest.RcNumR.Prem

/-!
# Numbers across `2^63`, with the plain allocator: evaluations

For each program and all 24 settings of the emitter (`badP`): the computed premises of `rcFrontP_big_start` hold, and VeIR's
run of the parsed module is the first alternative of the theorem. The other cases are in `ChecksB.lean` to `ChecksD.lean`.
-/

namespace PureVeirTest.RcNumR
open PureVeirTest.Loop (bad)

-- the programs reach the bound from both sides
#guard crossT < 2 ^ 63 && edgeBelowT == 2 ^ 63 - 1 && edgeAboveT == 2 ^ 63
#guard [closT, cellT, modLessT, modZeroT, modLastT, modCopyT, twoT, selfT, factT].all (2 ^ 63 < ·)

-- results that cross 2^63 in both directions
#guard badP crossDs ``crossT crossT == []
#guard badP edgeBelowDs ``edgeBelowT edgeBelowT == []
#guard badP edgeAboveDs ``edgeAboveT edgeAboveT == []

-- control: another number is rejected
#guard bad (premP crossDs ``crossT .br true true true (crossT + 1)) == ["source", "run"]

end PureVeirTest.RcNumR
