import PureVeir.Proof.ApplyNLit

/-!
# The literals of `pg_apply_n` and `pg_apply_w<k>`

`applyNFn P` and `applyWrapFn P k` (`k = 1, …, 16`) emit `applyNFnLit` and `applyWrapLit k`,
by evaluation (the generator's names are not evaluated by the kernel).
-/

open PureVeir.Compiler PureVeir.Impure PureVeir.Proof

namespace PureVeirTest.ApplyNLitCheck

/-- A program without declarations (the generators do not read it). -/
def P0 : IProg := ⟨fun _ => none, fun _ => none⟩

/-- The emitted function equals the literal. -/
def isLit (r : Except CompileError MFunc) (fn : MFunc) : Bool :=
  match r with
  | .ok f => decide (f = fn)
  | .error _ => false

#guard isLit (applyNFn P0) applyNFnLit

#guard (List.range 16).all fun j => isLit (applyWrapFn P0 (j + 1)) (applyWrapLit (j + 1))

end PureVeirTest.ApplyNLitCheck
