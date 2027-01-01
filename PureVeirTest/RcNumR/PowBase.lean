import PureVeirTest.RcNumR.Need

/-!
# Powers of 0 and 1 with an exponent of two words

`1 ^ 2^64` and `0 ^ (2^64 + 5)` return, as in Lean's runtime, in a memory of exactly the counted bytes. For the base 2 the
run fails and the counted bytes are `2^64` or more.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcNumR

set_option compiler.extract_closed false

@[noinline] def powN (a b : Nat) : Nat := a ^ b
/-- `2^64 + k` -/
@[noinline] def bigE (k : Nat) : Nat := addN (mulN 4294967296 4294967296) k

def pow1T : Nat := powN 1 (bigE 0)
def pow0T : Nat := powN 0 (bigE 5)
/-- The base is computed and is an object before it is 1. -/
def pow1cT : Nat := powN (subN (bigE 1) (bigE 0)) (bigE 7)
/-- The program is not evaluated here: its result does not fit in a memory. -/
def pow2T (_ : Unit) : Nat := powN 2 (bigE 0)

lcnf_of pow1T pow1Ds
lcnf_of pow0T pow0Ds
lcnf_of pow1cT pow1cDs

#guard badN pow1Ds ``pow1T 1 == []
#guard badN pow0Ds ``pow0T 0 == []
#guard badN pow1cDs ``pow1cT 1 == []
-- all settings of the emitter
#guard badP pow1cDs ``pow1cT 1 == []

-- the bounds of the base 2 and of the bases 0 and 1
#guard PureVeir.Proof.RcRet.powB 2 (2 ^ 64) == 2 ^ 64 && PureVeir.Proof.RcRet.powB 1 (2 ^ 64) == 0 &&
  PureVeir.Proof.RcRet.powB 0 (2 ^ 64) == 0

end PureVeirTest.RcNumR
