import PureVeirTest.RcMain.DumpTerm
import PureVeir.Proof.RcMain.GateP

/-!
# The program of `binarytrees` for the gate

The dump `binarytrees` as a term, the variable `rcErased`, and the compiled answers.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain.Dump

def eR : FVarId := ⟨`rcErased⟩
def mainR : Name := `passB.main

/-- The dump, the variables as strings. -/
def btS : List (Decl .impure) := dump_term% "binarytrees"
/-- The dump, the variables as numbers. -/
def btN : List (Decl .impure) := dump_num% "binarytrees"

def isOkC : Except CompileError Compiled → Bool
  | .ok _ => true
  | .error _ => false

#eval s!"declarations {btS.length}, reached names {(reachD mainR btS).length}"
#eval s!"check: {rcCheckB eR mainR btS} (strings), {rcCheckB eR mainR btN} (numbers)"
#eval s!"emitter: {isOkC (emitRC0 eR mainR btS)}, {isOkC (emitRC0 eR mainR btN)}"

end PureVeirTest.RcMain.Dump
