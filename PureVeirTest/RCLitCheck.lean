import PureVeir.Proof.RCLink
import PureVeir.Proof.RCApplyLit

/-!
# The literals of `pg_inc`, `pg_dec` and `pg_apply_1`

`incFn P`, `decFn P` and `applyFnRC P` emit `incFnLit`, `decFnLit` and `applyRCLit`, by evaluation.
-/

open PureVeir.Compiler PureVeir.Impure PureVeir.Proof

namespace PureVeirTest.RCLitCheck

def P0 : IProg := ⟨fun _ => none, fun _ => none⟩

def isLit (r : Except CompileError MFunc) (fn : MFunc) : Bool :=
  match r with
  | .ok f => decide (f = fn)
  | .error _ => false

#guard isLit (incFn P0) incFnLit
#guard isLit (decFn P0) decFnLit
#guard isLit (applyFnRC P0) applyRCLit

end PureVeirTest.RCLitCheck
