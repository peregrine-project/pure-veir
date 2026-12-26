import PureVeir.Compiler.Emit
import Veir.Input
import Veir.Printer
import Veir.Interpreter.Calls
import PureVeir.VeirCompat
import Veir.Dialects.LLVM.Module
import PureVeirTest.ImpureCheck

/-!
# Differential harness: λpure (`evalDecl`) against VeIR (`interpretSym`)

`#veir_check t₁ t₂ …` replays the compiler on each `tᵢ` up to `toImpure` (as
`#lcnf_check_impure`), compiles the closed λpure program with `compileProg`, prints the module,
parses it with VeIR's parser (which runs VeIR's verifier), prints it with VeIR's printer and
parses that again (the second and third printings must be equal), runs `interpretSym` on the
symbol of `tᵢ` in the memory `MemoryState.ofModule M 2^32`, and compares the result with the
value of `evalDecl` by the layout (`relObj`): the bytes of the objects reachable from the result
are read from VeIR's memory.

Verdicts: `agree`, `differ` (with the first difference), `unsupported` (a compile error naming
the construct, or the external `pg_unsupported` reached at run time), `stuck` (the λpure
semantics is stuck or times out), `ub`, `fail` (VeIR's interpretation fails otherwise),
`invalid` (VeIR's parser or verifier rejects the module, or the round trip differs), `replay`
(the replay of Lean's compiler up to `toImpure` fails).
-/

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open Veir Veir.Input Veir.Printer PureVeir.Compiler PureVeir.Impure

namespace PureVeirTest.VeirCheck

/-! ## Parsing, printing, verification -/

def parseModule (txt : String) : Except String (WfIRContext OpCode × OperationPtr) :=
  match parseSourceString txt.toUTF8 with
  | .ok (c, op, _) => .ok (c, op)
  | .error e => .error e

def printVeir (ctx : WfIRContext OpCode) (op : OperationPtr) : IO String := do
  let (out, _) ← IO.FS.withIsolatedStreams (printModule ctx.raw op)
  return out

/-- The top-level operations of a module. -/
partial def topOps (ctx : IRContext OpCode) (moduleOp : OperationPtr) : List OperationPtr :=
  let region := moduleOp.getRegion! ctx 0
  match region.getFirstBlock! ctx with
  | none => []
  | some b =>
    let rec go (o : Option OperationPtr) (acc : List OperationPtr) : List OperationPtr :=
      match o with
      | none => acc.reverse
      | some op => go (op.getNextOp! ctx) (op :: acc)
    go (b.getFirstOp! ctx) []

def externals (sym : ByteArray) : Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue)) :=
  if sym == PureVeir.Compiler.sym "pg_alloc" then some pgAlloc
  else if sym == PureVeir.Compiler.sym "pg_unsupported" then some fun _ _ => .fail none
  -- the runtime entry points: not linked here, the run fails there
  else if PureVeir.Compiler.rtExterns.any (fun e => sym == PureVeir.Compiler.sym e.name) then
    some fun _ _ => .fail none
  -- those of the realised `Array` and `Int` builtins: the same. Without this case a call
  -- of one is a call of an unknown symbol, which VeIR's interpreter reports as undefined behaviour
  else if PureVeir.Compiler.realExterns.any (fun e => sym == PureVeir.Compiler.sym e.name) then
    some fun _ _ => .fail none
  else none

/-- The module environment: every function with a body, by its symbol. A symbol is the
    decoded name (`Compiler.sym`), as VeIR resolves the callee of a call. -/
def moduleEnv (ctx : WfIRContext OpCode) (moduleOp : OperationPtr) : ModuleEnv ctx := Id.run do
  let mut fs : Std.HashMap ByteArray
      {op : OperationPtr // op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome} := {}
  for op in topOps ctx.raw moduleOp do
    if h : op.InBounds ctx.raw ∧ (FunctionOp.of? op ctx.raw).isSome then
      let f := (FunctionOp.of? op ctx.raw).get h.2
      let body := f.getFunctionBody!
      if (body.getFirstBlock! ctx.raw).isSome then
        fs := fs.insert f.getSymName.value ⟨op, h⟩
  return { functions := fs, externals }

/-! ## Reading values back from VeIR's memory -/

def rdLE (mem : MemoryState) (a : Nat) (n : Nat) : Except String Nat := do
  let mut acc := 0
  for i in [0:n] do
    let b := mem.byte (a + i).toUInt64
    if b.poison != 0 then throw s!"poison byte at {a + i}"
    acc := acc + b.value.toNat * 256 ^ i
  return acc

/-- The scalar fields of a constructor value, first occurrence of each key. -/
def firstKeys (sc : List (Nat × Nat)) : List (Nat × Nat) :=
  sc.foldl (fun acc (k, m) => if acc.any (·.1 == k) then acc else acc ++ [(k, m)]) []

/-- `relObj C mem v p`: the object word `p` represents the λpure value `v` in the layout. -/
partial def relObj (C : Compiled) (mem : MemoryState) (v : IVal) (p : Nat) : Except String Unit := do
  let isBox := p % 2 == 1
  let need (b : Bool) (msg : String) : Except String Unit := if b then pure () else throw msg
  match v with
  | .erased => need (p == 1) s!"erased ≠ word {p}"
  | .num n =>
    if isBox then need (p / 2 == n) s!"{n} ≠ box {p / 2}"
    else
      let tag ← rdLE mem (p + 7) 1
      let other ← rdLE mem (p + 6) 1
      need (tag == 0 && other == 0) s!"{n} ≠ object with tag {tag}"
      let m ← rdLE mem (p + 8) 8
      need (m == n) s!"{n} ≠ boxed {m}"
  | .ctor i objs sc =>
    if i.size == 0 && i.usize == 0 && i.ssize == 0 then
      need (isBox && p / 2 == i.cidx) s!"{i.name} (tag {i.cidx}) ≠ word {p}"
    else
      need (!isBox) s!"{i.name} ≠ box {p / 2}"
      let rc ← rdLE mem p 4
      let tag ← rdLE mem (p + 7) 1
      let other ← rdLE mem (p + 6) 1
      need (rc == 0 && tag == i.cidx && other == i.size)
        s!"{i.name}: header rc {rc} other {other} tag {tag}, expected 0 {i.size} {i.cidx}"
      need (objs.length == i.size) s!"{i.name}: {objs.length} fields, size {i.size}"
      for h : k in [0:objs.length] do
        let q ← rdLE mem (p + 8 + 8 * k) 8
        try relObj C mem objs[k] q catch e => throw s!"{i.name}.{k}: {e}"
      let n := i.size + i.usize
      for (key, m) in firstKeys sc do
        let m' ← if key < n then rdLE mem (p + 8 + 8 * key) 8
          else match C.widths.find? (·.1 == (i.name, key)) with
            | some (_, w) => rdLE mem (p + 8 + 8 * n + (key - n)) w
            | none => throw s!"{i.name}: width of scalar field {key} unknown"
        need (m == m') s!"{i.name}: scalar field {key}: {m} ≠ {m'}"
  | .pap f args =>
    need (!isBox) s!"pap {f} ≠ box {p / 2}"
    let tag ← rdLE mem (p + 7) 1
    need (tag == 245) s!"pap {f}: tag {tag}"
    let fp ← rdLE mem (p + 8) 8
    let some s := mem.globalAt? ⟨fp.toUInt64⟩ | throw s!"pap {f}: m_fun {fp} is no symbol"
    need ((C.clos.find? (PureVeir.Compiler.sym ·.1 == s)).map (·.2) == some f) s!"pap {f}: m_fun is {s}"
    let ar ← rdLE mem (p + 16) 2
    let nf ← rdLE mem (p + 18) 2
    need (some ar == (C.arities.find? (·.1 == f)).map (·.2)) s!"pap {f}: arity {ar}"
    need (nf == args.length) s!"pap {f}: num_fixed {nf}, {args.length} arguments"
    for h : k in [0:args.length] do
      let q ← rdLE mem (p + 24 + 8 * k) 8
      try relObj C mem args[k] q catch e => throw s!"pap {f}.{k}: {e}"
  | .str _ => throw "string value"
  | .jp .. => throw "join point value"

def relResult (C : Compiled) (mem : MemoryState) (v : IVal) (r : RuntimeValue) :
    Except String Unit :=
  match r, v with
  | .addr (.val p), v => relObj C mem v p.address.toNat
  | .int _ (.val bv), .num n => if bv.toNat == n then pure () else throw s!"{n} ≠ {bv.toNat}"
  | r, v => throw s!"{v.fmt} ≠ {r}"

/-! ## The check -/

inductive Verdict where
  | agree | differ | unsupported | stuck | ub | fail | invalid | replay
  deriving BEq, Repr, Inhabited

def Verdict.name : Verdict → String
  | .agree => "agree" | .differ => "differ" | .unsupported => "unsupported" | .stuck => "stuck"
  | .ub => "ub" | .fail => "fail" | .invalid => "invalid" | .replay => "replay"

/-- The mutation of `veirCheck.mutate`: every constant that is a constructor header word
    (`headerWord tag other` with `tag < 244`, i.e. a nonzero multiple of `2^48`) gets tag `+1`. -/
def mutateHeaders (m : MModule) : MModule :=
  { funcs := m.funcs.map fun f => { f with blocks := f.blocks.map fun b =>
      { b with ops := b.ops.map fun
        | .const r ty v =>
          if v > 0 && v % 2 ^ 48 == 0 && v / 2 ^ 56 < 244 then .const r ty (v + 2 ^ 56) else .const r ty v
        | o => o } } }

/-- The heap limit of the runs. -/
def heapLimit : Nat := 2 ^ 32

/-- Check one program: the verdict and a message. -/
def checkProg (P : IProg) (root : Name) (refP : IProg := P) (fuel : Nat := impureFuel)
    (mutate : Bool := false) (applyN : Bool := false) (bitTag : Bool := false) : IO (Verdict × String) := do
  let ref := evalDecl refP fuel root
  let .ok v := ref | return (.stuck, match ref with | .timeout => "λpure: timeout" | _ => "λpure: stuck")
  match P.decl? root with
  | some d => if !d.params.isEmpty then return (.unsupported, "root with parameters")
  | none => return (.stuck, "no declaration")
  let C ← match compileProg P [root] applyN (bitTag := bitTag) with
    | .ok C => pure (if mutate then { C with module := mutateHeaders C.module } else C)
    | .error e => return (.unsupported, toString e)
  let txt := C.module.print
  let (ctx, op) ← match parseModule txt with
    | .ok r => pure r
    | .error e => return (.invalid, s!"parse/verify: {e.take 600}")
  let txt2 ← printVeir ctx op
  let (ctx2, op2) ← match parseModule txt2 with
    | .ok r => pure r
    | .error e => return (.invalid, s!"reparse: {e.take 600}")
  let txt3 ← printVeir ctx2 op2
  if txt2 != txt3 then return (.invalid, "round trip: the printings differ")
  let M := moduleEnv ctx op
  let mem := MemoryState.ofModule M heapLimit
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] mem with
  | .ok (mem, rs) =>
    let some r := rs[0]? | return (.fail, "no result")
    match relResult C mem v r with
    | .ok () =>
      let t := v.fmt.pretty
      return (.agree, if t.length > 80 then (t.take 80).toString ++ " …" else t)
    | .error e => return (.differ, e)
  | .ub _ => return (.ub, "VeIR: undefined behaviour")
  | .fail _ =>
    -- `pg_unsupported` fails, as do allocation past the heap limit and other failures
    return (.fail, "VeIR: interpretation fails (pg_unsupported, heap limit or other)")

/-- The compiled module of `n`, printed. -/
def moduleText (n : Name) : MetaM String := do
  let (decls, env) ← replayImpure n
  let (m, _) ← closeProgram env decls
  match compileProg (progOfMap m) [n] with
  | .ok C => return C.module.print
  | .error e => return toString e

register_option veirCheck.mutate : Bool := {
  defValue := false
  descr := "negative control: add one to the tag byte of every constructor header the emitter writes"
}

register_option veirCheck.applyN : Bool := {
  defValue := false
  descr := "emit `fvar` as one call of `pg_apply_w<k>` and `pg_apply_n` instead of a chain of `pg_apply_1`"
}

register_option veirCheck.bitTag : Bool := {
  defValue := false
  descr := "emit a `cases` that passes `bitPlan` as a test of the low bit of the pointer"
}

register_option veirCheck.perturb : Bool := {
  defValue := false
  descr := "compare with the λpure semantics in which `Nat.add` is wrong by one (negative control)"
}

/-- `#veir_check t₁ …`: one line per program, then the counts. -/
elab "#veir_check " ids:ident* : command => liftTermElabM do
  let perturb := veirCheck.perturb.get (← getOptions)
  let mutate := veirCheck.mutate.get (← getOptions)
  let applyN := veirCheck.applyN.get (← getOptions)
  let bitTag := veirCheck.bitTag.get (← getOptions)
  let mut counts : Array (String × Nat) := #[]
  let mut lines : Array String := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let (verdict, msg) ← try
        let (decls, env) ← replayImpure n
        let (m, _) ← closeProgram env decls
        checkProg (progOfMap m) n (refP := progOfMap m perturb) (mutate := mutate) (applyN := applyN)
          (bitTag := bitTag)
      catch e => pure (Verdict.replay, s!"replay: {← e.toMessageData.toString}")
    lines := lines.push s!"{n.componentsRev.head!}: {verdict.name}: {msg}"
    let k := verdict.name
    counts := match counts.findIdx? (·.1 == k) with
      | some i => counts.modify i fun (a, c) => (a, c + 1)
      | none => counts.push (k, 1)
  let summary := ", ".intercalate (counts.toList.map fun (k, c) => s!"{k} {c}")
  logInfo m!"{"\n".intercalate lines.toList}\ntotal {ids.size}: {summary}"

/-- Static counts of the constructs of a compiled module (see `VeirFeatures.lean`). -/
def features (C : Compiled) : String := Id.run do
  let mut clo := 0; let mut ap := 0; let mut loop := 0; let mut jp := 0; let mut sw := 0
  let mut alloc := 0; let mut istore := 0
  let cloHdr : Int := 245 * 2 ^ 56
  for f in C.module.funcs do
    if f.name == "pg_apply_1" then continue
    for b in f.blocks do
      if b.label == "loop" then loop := loop + 1
      if b.label.startsWith "jp" then jp := jp + 1
      if let .switch .. := b.term then sw := sw + 1
      for o in b.ops do
        match o with
        | .const _ _ v => if v == cloHdr then clo := clo + 1
        | .call _ _ "pg_apply_1" _ => ap := ap + 1
        | .call _ _ "pg_alloc" _ => alloc := alloc + 1
        | .store _ (.i _) _ => istore := istore + 1
        | _ => pure ()
  return s!"clo {clo}, ap {ap}, loop {loop}, jp {jp}, switch {sw}, alloc {alloc - clo}, istore {istore}"

/-- `#veir_features t₁ …`: the constructs present in the compiled modules. -/
elab "#veir_features " ids:ident* : command => liftTermElabM do
  let mut lines : Array String := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let (decls, env) ← replayImpure n
    let (m, _) ← closeProgram env decls
    let line := match compileProg (progOfMap m) [n] with
      | .ok C => features C
      | .error e => toString e
    lines := lines.push s!"{n.componentsRev.head!}: {line}"
  logInfo ("\n".intercalate lines.toList)

/-- `#veir_print t`: the compiled module of `t`. -/
elab "#veir_print " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  logInfo (← moduleText n)

end PureVeirTest.VeirCheck
