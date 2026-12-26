module

public import PureVeir.RtHandlers.ApplyPoison
public import PureVeir.RtHandlers.ApplyModel

/-!
# A model of `pg_apply_1` on pointers of every kind

The handler development defined here `applyOneFnP`, the Lean-runtime model of `pg_apply_1` with the second
argument any pointer value, with `applyOneFnP_val`, `applyOneFnP_runs_lit` and `applyLinkP_lit`.
Since the handler development the knots `knotCall2CE`/`knotCall2SE` use `applyOneFnP`, so these declarations
are in `ApplyModel.lean`, which the knots import; this module imports it together with the
refutation of the model without poison (`ApplyPoison.lean`).
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

end PureVeir.RtHandlers
