module

public import PureVeir.Compiler.NatTag
import all PureVeir.Compiler.Mlir
import all PureVeir.Compiler.NatTag
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all Init.Data.Repr
import all Init.Data.Char.Basic
import all Init.Data.ToString.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.Array.Basic

/-!
# The symbols of the builtins that `natTag` replaces

None of them is `pg_inc` or `pg_dec` (a kernel computation).
-/

@[expose] public section

namespace PureVeir.Proof.RcTag

open PureVeir.Compiler

theorem natTagPrims_rt : (natTagPrims.all fun g =>
    mangle (nameStr g) != "pg_inc" && mangle (nameStr g) != "pg_dec") = true := by decide +kernel

end PureVeir.Proof.RcTag
