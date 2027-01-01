import PureVeirTest.ArrFront.RandProgs

/-! # The random programs of the seeds 0 to 35 -/

open PureVeirTest.ArrFront.Rand

#guard okS 0 36 == []
-- the programs of all seeds call every function on arrays of the fragment (those on byte arrays: `PureVeirTest/StrFront`)
#guard PureVeir.Proof.RcMain.ArrF.arrMemA.all fun e => (List.range 108).any fun s => (used s).contains e.name
