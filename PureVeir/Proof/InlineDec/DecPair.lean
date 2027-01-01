module

public import PureVeir.Proof.InlineDec.DecFast

/-!
# The code of `pg_dec` that a knot runs

`DecC.code` is the `pg_dec` of the knots. Without another choice it is `decFnNLit`, so a statement that does not mention
the class is about that function. The programs with arrays choose `decFnNALit` (`ArrFront/DecArr.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open PureVeir.Compiler PureVeir.Proof.RcMain

/-- The code of `pg_dec` that a knot runs. -/
class DecC where
  code : MFunc

/-- Without another choice it is the `pg_dec` that frees numbers. -/
@[reducible] instance (priority := low) decCNum : DecC := ⟨Free.decFnNLit⟩

end PureVeir.Proof.Arena
