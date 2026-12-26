module

public import PureVeir.Compiler.Emit
public import Veir.Input

/-!
# From λpure to a VeIR module

`compileToVeir P roots`: `compileProg`, printed in MLIR's generic syntax and read by VeIR's
parser (`Veir.Input.parseSourceString`), which runs VeIR's verifier (`WfIRContext.verify`). The
result is VeIR's IR context and the module operation. A compile error is `CompileError`, a
rejection by VeIR's parser or verifier its message.
-/

@[expose] public section

namespace PureVeir.Compiler

open Veir

def compileToVeir (P : PureVeir.Impure.IProg) (roots : List Lean.Name) :
    Except String (Compiled × WfIRContext OpCode × OperationPtr) := do
  let C ← (compileProg P roots).mapError toString
  match Veir.Input.parseSourceString C.module.print.toUTF8 with
  | .ok (ctx, op, _) => return (C, ctx, op)
  | .error e => throw s!"VeIR rejects the module: {e}"

end PureVeir.Compiler
