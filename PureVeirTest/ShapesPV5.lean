import PureVeirTest.VeirShapeScan
import PureVeirTest.MainNonVacuity

/-!
# The shape check on the modules of the whole-program instances

`#veir_shapes` (the control-flow simulation development, with the alignment requirement of the whole-program development) on the module `compileProg` emits
for each of the four programs of `MainNonVacuity` (the three corpus programs are also in the
corpus scan; the written closure program is not).
-/

open Lean Veir PureVeir.Compiler PureVeir.Proof PureVeirTest.MainNonVacuity

namespace PureVeirTest.ShapesPV5

open PureVeirTest.VeirShapeScan in
def shapesOf (C : Compiled) : String := Id.run do
  let (ctx, mop) ← match PureVeirTest.VeirCheck.parseModule C.module.print with
    | .ok r => pure r
    | .error e => return s!"parse/verify: {e.take 200}"
  let tops := PureVeirTest.VeirCheck.topOps ctx.raw mop
  let mut fops : Std.HashMap String OperationPtr := {}
  for op in tops do
    if h : op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome then
      let fo := (FunctionOp.of? op ctx.raw).get h.2
      fops := fops.insert (String.fromUTF8! fo.getSymName.value) op
  let mut nfun := 0
  let mut nops := 0
  for f in C.module.funcs do
    let some fop := fops[f.name]? | return s!"no parsed function {f.name}"
    match checkFunc ctx.raw fop f with
    | .ok (_, o) => nfun := nfun + 1; nops := nops + o
    | .error e => return s!"{f.name}: {e}"
  return s!"functions {nfun}, operations {nops}: shapes as required"

#eval shapesOf (compiled dsCall rootCall)
#eval shapesOf (compiled dsRec rootRec)
#eval shapesOf (compiled dsClo2 rootClo2)
#eval shapesOf (compiled dsW mainName)

/-! ## The verified check `shapesB`

`shapesB M Tm ty fns` (`PureVeir/Proof/ShapesB.lean`) is the `Bool` whose soundness lemma
`shapesB_sound` gives the hypothesis `∀ fn ∈ fns, FuncShapedC M Tm ty fn` of the instances, for
the module environment `M` of the parsed module (`moduleEnv`, as the harness builds it) and the
functions `fns` of the knot. The parsed module does not reduce in the kernel (the parser works on
strings), so the check is evaluated. -/

def shapesBOf (C : Compiled) (fns : List MFunc) (ty : ByteArray → Option MTy) : String :=
  match PureVeirTest.VeirCheck.parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := PureVeirTest.VeirCheck.moduleEnv ctx mop
    s!"functions {fns.length}: shapesB = {shapesB M PureVeirTest.SimNonVacuity.Tm ty fns}"
  | .error e => s!"parse/verify: {e.take 200}"

/-- info: "functions 3: shapesB = true" -/
#guard_msgs in
#eval shapesBOf (compiled dsCall rootCall)
  (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall))
  (tyOf (declFns (IProg.ofDecls dsCall) dsCall (emitted dsCall rootCall)))

/-- info: "functions 6: shapesB = true" -/
#guard_msgs in
#eval shapesBOf (compiled dsRec rootRec)
  (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec))
  (tyOf (declFns (IProg.ofDecls dsRec) dsRec (emitted dsRec rootRec)))

/-- info: "functions 7: shapesB = true" -/
#guard_msgs in
#eval shapesBOf (compiled dsClo2 rootClo2)
  (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2))
  (tyOf (declFns (IProg.ofDecls dsClo2) dsClo2 (emitted dsClo2 rootClo2)))

/-- info: "functions 3: shapesB = true" -/
#guard_msgs in
#eval shapesBOf (compiled dsW mainName)
  (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName])
  (tyOf2 (fns2 (IProg.ofDecls dsW) dsW (emitted dsW mainName) [kcName]))

/-! ## `pg_apply_1`

`funcShapedA` (the shapes with `gepDyn`, `alloca`, `memcpy` and the indirect call) on the parsed
`pg_apply_1` of the closure program's module, with the oracle that masks non-pointer results:
`funcLinkMask_of_shapedA` then gives its masked link. -/

def applyShapesOf (C : Compiled) : String :=
  match PureVeirTest.VeirCheck.parseModule C.module.print with
  | .ok (ctx, mop) =>
    let M := PureVeirTest.VeirCheck.moduleEnv ctx mop
    match C.module.funcs.find? (·.name == "pg_apply_1") with
    | some fn => s!"pg_apply_1: {fn.blocks.length} blocks, funcShapedA = {funcShapedA M PureVeirTest.SimNonVacuity.Tm tyPtrAll fn (vmList M fn) (ptrList M fn)}"
    | none => "no pg_apply_1"
  | .error e => s!"parse/verify: {e.take 200}"

/-- info: "pg_apply_1: 3 blocks, funcShapedA = true" -/
#guard_msgs in
#eval applyShapesOf (compiled dsW mainName)

end PureVeirTest.ShapesPV5
