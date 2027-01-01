import PureVeirTest.ArrFront.Hand

/-! # The premises and the runs of the programs of `Hand.lean`: a stack and a sieve; these are evaluations, not proofs -/

namespace PureVeirTest.ArrFront.Hand

#guard [0, 1, 4, 12].all fun n => okD [buildD, drainD] (stack n) (stackL n)
#guard [2, 4, 30].all fun n => okD [onesD, markD, loopD, sumAD] (sieve n) (sieveL n)

end PureVeirTest.ArrFront.Hand
