module

public import PureVeir.Compiler.Mlir

/-!
# Textual LLVM IR of an `MModule` (the first emitter development)

No `mlir-translate` is available, so the module of the emitter is printed as LLVM IR directly,
operation by operation, for the native comparison (`PureVeirTest/VeirNative.lean`). Block
arguments become `phi` nodes over the predecessors that branch with arguments; the entry block's
arguments are the parameters. This printer is test tooling, outside the verified path.
-/

@[expose] public section

namespace PureVeir.Compiler

def MTy.ll : MTy → String
  | .i w => s!"i{w}"
  | .ptr => "ptr"

def llv (s : String) : String := "%" ++ s
def llg (s : String) : String := "@\"" ++ s ++ "\""

def icmpName : Nat → String
  | 0 => "eq" | 1 => "ne" | 2 => "slt" | 3 => "sle" | 4 => "sgt" | 5 => "sge"
  | 6 => "ult" | 7 => "ule" | 8 => "ugt" | _ => "uge"

def llArgs (args : List MArg) : String :=
  ", ".intercalate (args.map fun (v, t) => s!"{t.ll} {llv v}")

def MOp.ll : MOp → String
  | .const r ty v =>
    let w := match ty with | .i w => w | .ptr => 64
    s!"{llv r} = add {ty.ll} 0, {signedOf w v}"
  | .binop r op ty a b =>
    let op := if op == "intr.umulh" then "mul" else op
    s!"{llv r} = {op} {ty.ll} {llv a}, {llv b}"
  | .icmp r p ty a b => s!"{llv r} = icmp {icmpName p} {ty.ll} {llv a}, {llv b}"
  | .cast r op s d a => s!"{llv r} = {op} {s.ll} {llv a} to {d.ll}"
  | .gep r b off => s!"{llv r} = getelementptr i8, ptr {llv b}, i64 {off}"
  | .gepDyn r b i => s!"{llv r} = getelementptr i8, ptr {llv b}, i64 {llv i}"
  | .load r ty p => s!"{llv r} = load {ty.ll}, ptr {llv p}"
  | .store v ty p => s!"store {ty.ll} {llv v}, ptr {llv p}"
  | .call r rty f args => s!"{llv r} = call {rty.ll} {llg f}({llArgs args})"
  | .callInd r rty fp args => s!"{llv r} = call {rty.ll} {llv fp}({llArgs args})"
  | .addressof r s => s!"{llv r} = getelementptr i8, ptr {llg s}, i64 0"
  | .alloca r n => s!"{llv r} = alloca i8, i64 {llv n}, align 16"
  | .memcpy d s n => s!"call void @llvm.memcpy.p0.p0.i64(ptr {llv d}, ptr {llv s}, i64 {llv n}, i1 false)"

/-- A label as it is printed. In LLVM text labels and registers share one table of names, in `MFunc` they do not, so a block and a
    register may have one name (`big` in `lean_nat_pow`). No register of the emitter or of the runtime has a dot in its name. -/
def lll (l : String) : String := l ++ ".bb"

def MTerm.ll : MTerm → String
  | .ret (v, t) => s!"ret {t.ll} {llv v}"
  | .br d _ => s!"br label {llv (lll d)}"
  | .condBr c t _ f _ => s!"br i1 {llv c}, label {llv (lll t)}, label {llv (lll f)}"
  | .switch v ty d cases =>
    let w := match ty with | .i w => w | .ptr => 64
    let cs := " ".intercalate (cases.map fun (k, l) => s!"{ty.ll} {signedOf w k}, label {llv (lll l)}")
    s!"switch {ty.ll} {llv v}, label {llv (lll d)} [ {cs} ]"
  | .unreachable => "unreachable"

/-- The edges with arguments of a function: target, predecessor, arguments. -/
def edges (bs : List MBlock) : List (String × String × List MArg) :=
  bs.flatMap fun b => match b.term with
    | .br d args => [(d, b.label, args)]
    | .condBr _ t ta f fa => [(t, b.label, ta), (f, b.label, fa)]
    | _ => []

def MFunc.ll (f : MFunc) : String :=
  match f.blocks with
  | [] => s!"declare {f.ret.ll} {llg f.name}({", ".intercalate (f.params.map MTy.ll)})\n"
  | entry :: _ =>
    let es := edges f.blocks
    let hdr := s!"define {f.ret.ll} {llg f.name}({llArgs entry.args}) \{\n"
    let body := f.blocks.map fun (b : MBlock) =>
      let phis := if b.label == entry.label then [] else
        (List.range b.args.length).map fun k =>
          let (v, t) := b.args[k]!
          let ins := (es.filter (·.1 == b.label)).map fun (e : String × String × List MArg) =>
            s!"[ {llv (e.2.2[k]!).1}, {llv (lll e.2.1)} ]"
          s!"  {llv v} = phi {t.ll} {", ".intercalate ins}"
      s!"{lll b.label}:\n" ++ String.join ((phis ++ b.ops.toList.map (fun (o : MOp) => "  " ++ o.ll) ++
        ["  " ++ b.term.ll]).map (· ++ "\n"))
    hdr ++ String.join body ++ "}\n"

def MModule.ll (m : MModule) : String :=
  "declare void @llvm.memcpy.p0.p0.i64(ptr, ptr, i64, i1)\n" ++ String.join (m.funcs.map MFunc.ll)

end PureVeir.Compiler
