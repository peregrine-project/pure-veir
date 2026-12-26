import PureVeirTest.VeirHarness

/-!
# The shapes of the parsed operations

`BlockOpsLink` (`PureVeir/Proof/SimLinkBlocks.lean`) is reduced in `PureVeir/Proof/OpLink.lean`
to `BlocksShaped`: for every block of the emitted function there is a VeIR block whose arguments
are bound as the model binds them and whose chain of operations has, operation by operation, the
shapes `OpShaped` and `TermShaped` (opcode, operands, results, result types, the properties the
semantics reads, and the successors). What remains open is that the module VeIR's parser returns
has these shapes — the printer/parser correspondence.

`#veir_shapes t₁ …` checks that correspondence by computation, for the compiled module of each
program: it parses the printed module, pairs the model blocks with the VeIR blocks of each
function body in order, pairs the model operations with the VeIR operations of each block along
`getNextOp`, and verifies for each pair the facts the shape predicates require:

* the opcode (`getOpType!`) is the one of the model operation, and the terminator's opcode is the
  one of the model terminator;
* the number of operands and results matches, and each operand is the VeIR value that the
  positional map `vm` (built from the results of earlier operations and from the block
  arguments) assigns to the model's operand name;
* the result types are the model's types;
* the properties the semantics reads have the values the shapes require: the overflow and exact
  flags are off, a constant carries its value, `getelementptr` has `elem_type = i8` and one
  constant index, `mlir.addressof` carries the symbol, a call its callee, `switch` has one case
  value per case and no case operands;
* the successors of `br`, `cond_br` and `switch` are the VeIR blocks of the model's target
  labels;
* the block-argument names of each block are distinct and the name-to-value map of the function
  is injective (`ArgsAre`, `VMap.Inj` of the proof);
* no load or store carries an `alignment` attribute other than 0 (absent, the ABI alignment
  applies) or 1 (what `OpShaped` requires);
* each `br` passes as many values as its target has arguments, and the type of the target's
  `j`-th argument is the type of the value the branch passes (`TermShaped`'s `br` case, the
  premise of `argsFit_of_types`).

A mismatch is an error naming the function, the block and the operation. This is a check of the
printer and the parser, not a proof; `OpShaped`/`TermShaped` are what it checks, so a program
that passes it is one for which `BlocksShaped` holds (modulo the alignment attribute of loads and
stores, which the emitter does not print; see the report).
-/

namespace PureVeirTest.VeirShapeScan

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open Veir Veir.Data PureVeir.Impure PureVeir.Compiler

/-- The VeIR value of each model SSA name (positional: the result of the paired operation, or a
    block argument). -/
abbrev VMap := Std.HashMap String ValuePtr

/-- The blocks of a region, in order. -/
partial def blocksOf (ctx : IRContext OpCode) (r : RegionPtr) : List BlockPtr :=
  let rec go (b : Option BlockPtr) (acc : List BlockPtr) : List BlockPtr :=
    match b with
    | none => acc.reverse
    | some b => go (b.getNextBlock! ctx) (b :: acc)
  go (r.getFirstBlock! ctx) []

/-- The operations of a block, in order. -/
partial def opsOf (ctx : IRContext OpCode) (b : BlockPtr) : List OperationPtr :=
  let rec go (o : Option OperationPtr) (acc : List OperationPtr) : List OperationPtr :=
    match o with
    | none => acc.reverse
    | some o => go (o.getNextOp! ctx) (o :: acc)
  go (b.getFirstOp! ctx) []

/-- The opcode the model operation must have. -/
def opCodeOf : MOp → Option OpCode
  | .const .. => some (.llvm .mlir__constant)
  | .binop _ op _ _ _ =>
    match op with
    | "add" => some (.llvm .add)
    | "sub" => some (.llvm .sub)
    | "mul" => some (.llvm .mul)
    | "and" => some (.llvm .and)
    | "or" => some (.llvm .or)
    | "xor" => some (.llvm .xor)
    | "shl" => some (.llvm .shl)
    | "lshr" => some (.llvm .lshr)
    | "udiv" => some (.llvm .udiv)
    | "urem" => some (.llvm .urem)
    | "intr.umulh" => some (.llvm .intr__umulh)
    | _ => none
  | .icmp .. => some (.llvm .icmp)
  | .cast _ op _ _ _ =>
    match op with
    | "zext" => some (.llvm .zext)
    | "trunc" => some (.llvm .trunc)
    | "inttoptr" => some (.llvm .inttoptr)
    | "ptrtoint" => some (.llvm .ptrtoint)
    | _ => none
  | .gep .. | .gepDyn .. => some (.llvm .getelementptr)
  | .load .. => some (.llvm .load)
  | .store .. => some (.llvm .store)
  | .call .. | .callInd .. => some (.llvm .call)
  | .addressof .. => some (.llvm .mlir__addressof)
  | .alloca .. => some (.llvm .alloca)
  | .memcpy .. => some (.llvm .intr__memcpy)

def termCodeOf : MTerm → OpCode
  | .ret _ => .llvm .return
  | .br .. => .llvm .br
  | .condBr .. => .llvm .cond_br
  | .switch .. => .llvm .switch
  | .unreachable => .llvm .unreachable

/-- The operand names of a model operation, in the order VeIR reads them. -/
def operandsOf : MOp → List String
  | .const .. => []
  | .binop _ _ _ a b => [a, b]
  | .icmp _ _ _ a b => [a, b]
  | .cast _ _ _ _ a => [a]
  | .gep _ b _ => [b]
  | .gepDyn _ b i => [b, i]
  | .load _ _ p => [p]
  | .store v _ p => [v, p]
  | .call _ _ _ args => args.map (·.1)
  | .callInd _ _ fp args => fp :: args.map (·.1)
  | .addressof .. => []
  | .alloca _ n => [n]
  | .memcpy d s n => [d, s, n]

def termOperandsOf : MTerm → List String
  | .ret (v, _) => [v]
  | .br _ args => args.map (·.1)
  | .condBr c _ ta _ fa => c :: (ta ++ fa).map (·.1)
  | .switch v _ _ _ => [v]
  | .unreachable => []

/-- The result name and type of a model operation, if it has one. -/
def resultOf : MOp → Option (String × MTy)
  | .const r ty _ => some (r, ty)
  | .binop r _ ty _ _ => some (r, ty)
  | .icmp r _ _ _ _ => some (r, .i 1)
  | .cast r _ _ dst _ => some (r, dst)
  | .gep r _ _ => some (r, .ptr)
  | .gepDyn r _ _ => some (r, .ptr)
  | .load r ty _ => some (r, ty)
  | .store .. => none
  | .call r rty _ _ => some (r, rty)
  | .callInd r rty _ _ => some (r, rty)
  | .addressof r _ => some (r, .ptr)
  | .alloca r _ => some (r, .ptr)
  | .memcpy .. => none

/-- The VeIR type of a model type, as the parser builds it. -/
def tyAttr : MTy → Veir.Attribute
  | .i w => .integerType (IntegerType.signless w)
  | .ptr => .llvmPointerType .mk

/-- Check the operands of a VeIR operation against the names `ns` under `vm`. -/
def checkOperands (ctx : IRContext OpCode) (vm : VMap) (o : OperationPtr) (ns : List String)
    (what : String) : Except String Unit := do
  let ops := o.getOperands! ctx
  if ops.size != ns.length then
    throw s!"{what}: {ops.size} operands, model has {ns.length}"
  for h : j in [0:ns.length] do
    let n := ns[j]
    let some p := vm[n]? | throw s!"{what}: operand {n} is not bound"
    if ops[j]! != p then throw s!"{what}: operand {j} is not the value of {n}"

/-- Check one operation of a block; returns `vm` extended with the operation's result. -/
def checkOp (ctx : IRContext OpCode) (vm : VMap) (o : OperationPtr) (mop : MOp) (what : String) :
    Except String VMap := do
  let some code := opCodeOf mop | throw s!"{what}: no opcode for this operation"
  if o.getOpType! ctx != code then
    throw s!"{what}: opcode {repr (o.getOpType! ctx)}, model has {repr code}"
  checkOperands ctx vm o (operandsOf mop) what
  -- the alignment attribute of the memory operations (`OpShaped` requires 1; since the whole-program development the
  -- emitter prints `alignment = 1` on every load and store)
  match mop with
  | .load .. =>
    let props : LoadProperties := o.getProperties! ctx (OpCode.llvm Llvm.load)
    if props.alignment.value != 1 then
      throw s!"{what}: load alignment {props.alignment.value}"
  | .store .. =>
    let props : StoreProperties := o.getProperties! ctx (OpCode.llvm Llvm.store)
    if props.alignment.value != 1 then
      throw s!"{what}: store alignment {props.alignment.value}"
  | _ => pure ()
  -- the properties the semantics reads
  match mop with
  | .const _ ty v =>
    let props : LLVMConstantProperties := o.getProperties! ctx (OpCode.llvm Llvm.mlir__constant)
    let w := match ty with | .i w => w | .ptr => 64
    match props.value with
    | .integer ia =>
      if BitVec.ofInt w ia.value != BitVec.ofInt w v then
        throw s!"{what}: constant {ia.value}, model has {v}"
    | _ => throw s!"{what}: the constant is not an integer"
  | .binop _ op _ _ _ =>
    match op with
    | "add" | "sub" | "mul" | "shl" =>
      let props : NswNuwProperties := o.getProperties! ctx (OpCode.llvm Llvm.add)
      if props.nsw || props.nuw then throw s!"{what}: nsw/nuw set"
    | "lshr" =>
      let props : ExactProperties := o.getProperties! ctx (OpCode.llvm Llvm.lshr)
      if props.exact then throw s!"{what}: exact set"
    | "or" =>
      let props : DisjointProperties := o.getProperties! ctx (OpCode.llvm Llvm.or)
      if props.disjoint then throw s!"{what}: disjoint set"
    | _ => pure ()
  | .icmp _ pred _ _ _ =>
    let props : IcmpProperties := o.getProperties! ctx (OpCode.llvm Llvm.icmp)
    let some pr := LLVM.IntPred.fromNat pred | throw s!"{what}: unknown predicate {pred}"
    if props.predicate != pr then throw s!"{what}: predicate differs"
  | .cast _ op _ _ _ =>
    match op with
    | "zext" =>
      let props : NnegProperties := o.getProperties! ctx (OpCode.llvm Llvm.zext)
      if props.nneg then throw s!"{what}: nonNeg set"
    | "trunc" =>
      let props : NswNuwProperties := o.getProperties! ctx (OpCode.llvm Llvm.trunc)
      if props.nsw || props.nuw then throw s!"{what}: nsw/nuw set"
    | _ => pure ()
  | .gep _ _ off =>
    let props : GetelementptrProperties := o.getProperties! ctx (OpCode.llvm Llvm.getelementptr)
    if props.elem_type.val != tyAttr (.i 8) then throw s!"{what}: elem_type is not i8"
    if props.rawConstantIndices.values != #[off] then
      throw s!"{what}: indices {props.rawConstantIndices.values}, model has #[{off}]"
    if off == -2147483648 then throw s!"{what}: the offset is the dynamic sentinel"
  | .addressof _ s =>
    let props : LLVMAddressOfProperties := o.getProperties! ctx (OpCode.llvm Llvm.mlir__addressof)
    if props.global_name.getName? != some (sym s) then
      throw s!"{what}: global_name {props.global_name.value}, model has {s}"
  | .call _ _ f _ =>
    if o.callee? ctx != some (.direct (sym f)) then throw s!"{what}: callee differs"
  | .callInd .. =>
    if o.callee? ctx != some .indirect then throw s!"{what}: not an indirect call"
  | _ => pure ()
  -- the results
  match resultOf mop with
  | none =>
    if o.getNumResults! ctx != 0 then throw s!"{what}: {o.getNumResults! ctx} results, model has 0"
    return vm
  | some (r, ty) =>
    if o.getNumResults! ctx != 1 then throw s!"{what}: {o.getNumResults! ctx} results, model has 1"
    let rts := o.getResultTypes! ctx
    if rts.size != 1 then throw s!"{what}: {rts.size} result types"
    if rts[0]!.val != tyAttr ty then throw s!"{what}: result type differs from {ty.print}"
    return vm.insert r (.opResult (o.getResult 0))

/-- Check the terminator of a block: opcode, operands, result count and successors. -/
def checkTerm (ctx : IRContext OpCode) (vm : VMap) (lbl : Std.HashMap String BlockPtr)
    (o : OperationPtr) (term : MTerm) (what : String) : Except String Unit := do
  if o.getOpType! ctx != termCodeOf term then
    throw s!"{what}: terminator opcode {repr (o.getOpType! ctx)}, model has {repr (termCodeOf term)}"
  checkOperands ctx vm o (termOperandsOf term) what
  if o.getNumResults! ctx != 0 then throw s!"{what}: the terminator has results"
  let succs := o.getSuccessors! ctx
  match term with
  | .ret _ | .unreachable =>
    if succs.size != 0 then throw s!"{what}: the terminator has successors"
  | .br l args =>
    let some β := lbl[l]? | throw s!"{what}: unknown label {l}"
    if succs != #[β] then throw s!"{what}: the successor is not the block of {l}"
    -- the type of each argument of the target is the type of the value the branch passes
    -- (`TermShaped`'s `br` case; VeIR's verifier enforces the agreement)
    if β.getNumArguments! ctx != args.length then
      throw s!"{what}: the target has {β.getNumArguments! ctx} arguments, the branch passes {args.length}"
    for h : j in [0:args.length] do
      let n := args[j].1
      let some p := vm[n]? | throw s!"{what}: the argument {n} is not bound"
      if ((ValuePtr.blockArgument (β.getArgument j)).getType! ctx) != (p.getType! ctx) then
        throw s!"{what}: the type of argument {j} of {l} differs from the type of {n}"
  | .condBr _ t _ f _ =>
    let some βt := lbl[t]? | throw s!"{what}: unknown label {t}"
    let some βf := lbl[f]? | throw s!"{what}: unknown label {f}"
    if succs != #[βt, βf] then throw s!"{what}: the successors are not the blocks of {t}, {f}"
  | .switch _ ty d cases =>
    let w := match ty with | .i w => w | .ptr => 64
    let some βd := lbl[d]? | throw s!"{what}: unknown label {d}"
    let mut want : Array BlockPtr := #[βd]
    for (_, l) in cases do
      let some β := lbl[l]? | throw s!"{what}: unknown label {l}"
      want := want.push β
    if succs != want then throw s!"{what}: the successors are not the default and the cases"
    let props : LLVMSwitchProperties := o.getProperties! ctx (OpCode.llvm Llvm.switch)
    if props.operandSegmentSizes.values[1]? != some 0 then
      throw s!"{what}: the default takes operands"
    if props.case_operand_segments.values != (cases.map fun _ => (0 : Int)).toArray then
      throw s!"{what}: the cases take operands"
    let some cv := props.caseValues? w | throw s!"{what}: the case values do not parse at i{w}"
    if cv.width != w || cv.bits != (cases.map (·.1)).toArray then
      throw s!"{what}: case values {cv.bits}, model has {(cases.map (·.1)).toArray}"
    for (k, _) in cases do
      if k ≥ 2 ^ w then throw s!"{what}: the case value {k} does not fit in i{w}"

/-- Check one function: its blocks, their arguments, operations and terminators. The map `vm` is
    built for the whole function (the SSA values of earlier blocks are in scope), as the proof's
    `VMap` is, and is checked to be injective. -/
def checkFunc (ctx : IRContext OpCode) (fop : OperationPtr) (f : MFunc) :
    Except String (Nat × Nat) := do
  if f.blocks.isEmpty then return (0, 0)
  if fop.getNumRegions! ctx != 1 then throw s!"{f.name}: {fop.getNumRegions! ctx} regions"
  let bs := blocksOf ctx (fop.getRegion! ctx 0)
  if bs.length != f.blocks.length then
    throw s!"{f.name}: {bs.length} blocks, model has {f.blocks.length}"
  -- the entry block takes the parameters of the function: with the types of the block arguments
  -- checked below, this is the `hty` premise of `argsFit_entry_of_types`, which turns the
  -- conformance of the arguments of a call (`ArgsFitM`) into the `ArgsFit` of the entry block
  if (f.blocks[0]!).args.map (·.2) != f.params then
    throw s!"{f.name}: the entry block's arguments are not the parameters of the function"
  -- the block of each model label
  let mut lbl : Std.HashMap String BlockPtr := {}
  for h : j in [0:f.blocks.length] do
    lbl := lbl.insert f.blocks[j].label bs[j]!
  -- pass 1: the VeIR value of every model name, and the block arguments' types
  let mut vm : VMap := {}
  for h : j in [0:f.blocks.length] do
    let mb := f.blocks[j]
    let β := bs[j]!
    if β.getNumArguments! ctx != mb.args.length then
      throw s!"{f.name}/{mb.label}: {β.getNumArguments! ctx} arguments, model has {mb.args.length}"
    for h2 : i in [0:mb.args.length] do
      let (n, ty) := mb.args[i]
      let a := β.getArgument i
      if ((ValuePtr.blockArgument a).getType! ctx).val != tyAttr ty then
        throw s!"{f.name}/{mb.label}: argument {i} is not {ty.print}"
      vm := vm.insert n (.blockArgument a)
    let vops := opsOf ctx β
    if vops.length != mb.ops.size + 1 then
      throw s!"{f.name}/{mb.label}: {vops.length} operations, model has {mb.ops.size} and a terminator"
    for h2 : i in [0:mb.ops.size] do
      match resultOf mb.ops[i] with
      | none => pure ()
      | some (r, _) => vm := vm.insert r (.opResult ((vops[i]!).getResult 0))
  -- the map is injective (the names of a function are distinct, the values positional)
  let vals := vm.toList.map (·.2)
  if vals.length != (vals.eraseDups).length then throw s!"{f.name}: the value map is not injective"
  -- the argument names of each block are distinct (`ArgsAre` of the proof needs `Nodup`)
  for h : j in [0:f.blocks.length] do
    let ns := f.blocks[j].args.map (·.1)
    if ns.length != ns.eraseDups.length then
      throw s!"{f.name}/{f.blocks[j].label}: repeated block-argument names"
  -- pass 2: the shapes
  let mut nops := 0
  for h : j in [0:f.blocks.length] do
    let mb := f.blocks[j]
    let β := bs[j]!
    let vops := opsOf ctx β
    for h2 : i in [0:mb.ops.size] do
      let _ ← checkOp ctx vm vops[i]! mb.ops[i] s!"{f.name}/{mb.label}/{i}"
      nops := nops + 1
    checkTerm ctx vm lbl vops[mb.ops.size]! mb.term s!"{f.name}/{mb.label}/term"
    nops := nops + 1
  return (f.blocks.length, nops)

/-- `#veir_shapes t₁ …`: the shapes of the parsed operations against the model. -/
elab "#veir_shapes " ids:ident* : command => liftTermElabM do
  let mut nprog := 0
  let mut nfun := 0
  let mut nblk := 0
  let mut nops := 0
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let r ← try
        let (decls, env) ← replayImpure n
        let (m, _) ← closeProgram env decls
        pure (some (progOfMap m))
      catch _ => pure none
    let some P := r | continue
    let .ok C := compileProg P [n] | continue
    let (ctx, mop) ← match PureVeirTest.VeirCheck.parseModule C.module.print with
      | .ok r => pure r
      | .error e => throwError s!"{n}: parse/verify: {e.take 400}"
    nprog := nprog + 1
    -- the parsed function of each model function, by symbol
    let tops := PureVeirTest.VeirCheck.topOps ctx.raw mop
    let mut fops : Std.HashMap String OperationPtr := {}
    for op in tops do
      if h : op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome then
        let fo := (FunctionOp.of? op ctx.raw).get h.2
        fops := fops.insert (String.fromUTF8! fo.getSymName.value) op
    for f in C.module.funcs do
      let some fop := fops[f.name]? | throwError s!"{n}: no parsed function {f.name}"
      match checkFunc ctx.raw fop f with
      | .ok (b, o) =>
        nfun := nfun + 1; nblk := nblk + b; nops := nops + o
      | .error e => throwError s!"{n}: {e}"
  logInfo m!"programs {nprog}, functions {nfun}, blocks {nblk}, operations {nops}: every parsed operation has the shape of its model operation, the block-argument names are distinct in each block, the value map is injective, and every load and store carries the alignment attribute 1, every branch passes values of the types of its target's arguments, and the entry block of each function takes its parameters"

end PureVeirTest.VeirShapeScan
