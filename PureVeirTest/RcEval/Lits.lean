import PureVeirTest.RcNumRt.Link
import PureVeir.Proof.RcEval.Freed

/-!
# The emitted functions of the example programs as literals

The kernel cannot run the emitter. `literal x := t` runs the compiled code of `t : MFunc` and defines `x` as the
resulting constructor term. Nothing is assumed about `x`: that it is what the emitter gives is a hypothesis of the
theorems in `Ex.lean`, which the `#guard`s in `Checks.lean` evaluate.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeirTest.RcMain PureVeirTest.RcBig PureVeirTest.RcNumRt

namespace PureVeirTest.RcEval

deriving instance Lean.ToExpr for MTy
deriving instance Lean.ToExpr for MOp
deriving instance Lean.ToExpr for MTerm
deriving instance Lean.ToExpr for MBlock
deriving instance Lean.ToExpr for MFunc

open Elab Command Meta in
/-- `literal x := t`: the value of `t`, as a constructor term. -/
elab "literal " n:ident " := " t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``MFunc)
  Term.synthesizeSyntheticMVarsNoPostponing
  let f ← unsafe evalExpr MFunc (mkConst ``MFunc) (← instantiateMVars e)
  let nm := (← getCurrNamespace) ++ n.getId
  addAndCompile (.defnDecl (mkDefinitionValEx nm [] (mkConst ``MFunc) (toExpr f) (.regular 0) .safe [nm]))

/-- The emitted function of the declaration `i` of `ds`. -/
def emitted (ds : List (Decl .impure)) (i : Nat) : MFunc := (compC (progC ds) (ds.getD i default)).getD default

literal main64 := emitted two64Ds 0
literal dropLit := emitted (dropDs 20) 0
literal main20 := emitted (dropDs 20) 1
literal main200 := emitted (dropDs 200) 1
literal factLit := emitted factDs 0
literal main25 := emitted factDs 1
literal mainShl := emitted shlDs 0
literal mainMod := emitted modDs 0

def factBs : List Name := [``Nat.beq, ``Nat.sub, ``Nat.mul]

end PureVeirTest.RcEval
