import PureVeirTest.ArrFront.Hand

/-! # The premises and the runs of the programs of `Hand.lean`; these are evaluations, not proofs -/

open Lean Lean.Compiler.LCNF PureVeir.Compiler PureVeirTest.RcMain

namespace PureVeirTest.ArrFront.Hand

#guard [0, 1, 5, 40].all fun n => okD [buildD, sumAD] (sum 0 n) (sumL n)
#guard [1, 5, 13].all fun n => okD [buildD, sumAD] (sum 5 n) (sumL n)
#guard [0, 1, 4, 12].all fun n => okD [buildD] (shPush n) (shPushL n)
#guard [0, 1, 4, 12].all fun n => okD [buildD] (selfPush n) (n + 1 + 100 * n)

#guard okD [] (one [] 13) (oneL #[2, 3, 5])
#guard okD [] (one [(20, popA 13)] 20) (oneL #[2, 3])
#guard [0, 2, 3, 9].all fun i => okD [] (one [(20, nat i), (21, setB 13 20 20)] 21) (oneL (#[2, 3, 5].setIfInBounds i i))
#guard [0, 1, 2].all fun i => okD [] (one [(20, nat i), (21, setA 13 20 20)] 21) (oneL (#[2, 3, 5].set! i i))
#guard [1, 2, 7].all fun n => okD [] (one [(20, nat n), (21, mkA 20 7)] 21) (oneL (Array.replicate n 5))
-- the array before an update is unchanged
#guard okD [] (one [(20, popA 13), (21, nat 1), (22, setB 13 21 7), (23, pushA 13 1)] 13) (oneL #[2, 3, 5])
#guard okD [] self 4
#guard okD [] nested 5

end PureVeirTest.ArrFront.Hand
