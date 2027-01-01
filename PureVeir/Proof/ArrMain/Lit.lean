module

public import PureVeir.Proof.RcFree.DecLitA
public import PureVeir.Proof.RcMain.EmitLit
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic
import all Init.Prelude
import all Init.Core
import all Init.Data.Repr
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# The emitted `pg_dec` of programs with arrays is the literal of the proofs
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.NA

open PureVeir.Compiler PureVeir.Impure

/-- **`decFnNA` emits `decFnNALit`**, for every program. -/
theorem decFnNA_eq (P : IProg) : decFnNA P = .ok decFnNALit := by kernel_refl

end PureVeir.Proof.RcMain.Free.NA
