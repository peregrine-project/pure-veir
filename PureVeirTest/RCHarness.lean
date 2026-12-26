import PureVeir.Compiler.EmitRC
import PureVeirTest.VeirHarness
import PureVeir.Proof.RcMul.Model

/-!
# Differential harness with reference counting

`#veir_check_rc t₁ …` is `#veir_check` for `compileProgRC`: the λpure program goes through the
`inc`/`dec` pass (`rcProg`), the emitter writes headers with `m_rc = 1`, and `pg_free` is
interpreted by `pgFreeModel`, which kills the freed object (a later access of it is undefined
behaviour in VeIR, a second free fails). The value is compared with `evalDecl` of the program
*without* the pass. The comparison accepts any `m_rc ≥ 1` in the headers of the result
(`relObjRC`). After an agreement the message reports the heap: `live L/A` is the number of
heap objects live at the end out of the `A` allocated, `reach R` the number reachable from the
result; `L = R` means that every object not part of the result was freed.
-/

open Lean Lean.Compiler.LCNF Lean.Elab Lean.Elab.Command Lean.Meta
open Veir Veir.Input Veir.Printer PureVeir.Compiler PureVeir.Impure

namespace PureVeirTest.VeirCheck

def externalsRC (sym : ByteArray) : Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue)) :=
  if sym == PureVeir.Compiler.sym "pg_free" then some pgFreeModel
  -- the box of a product below `2^63`, a failure from there on
  else if sym == PureVeir.Compiler.sym "lean_nat_overflow_mul" then some PureVeir.Proof.ovfMulModel
  else externals sym

def moduleEnvRC (ctx : WfIRContext OpCode) (moduleOp : OperationPtr) : ModuleEnv ctx :=
  { moduleEnv ctx moduleOp with externals := externalsRC }

/-- `relObj` with any positive count in the headers. -/
partial def relObjRC (C : Compiled) (mem : MemoryState) (v : IVal) (p : Nat) : Except String Unit := do
  let isBox := p % 2 == 1
  let need (b : Bool) (msg : String) : Except String Unit := if b then pure () else throw msg
  match v with
  | .erased => need (p == 1) s!"erased ≠ word {p}"
  | .num n =>
    if isBox then need (p / 2 == n) s!"{n} ≠ box {p / 2}"
    else
      let tag ← rdLE mem (p + 7) 1
      need (tag == 0) s!"{n} ≠ object with tag {tag}"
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
      need (rc ≥ 1 && tag == i.cidx && other == i.size)
        s!"{i.name}: header rc {rc} other {other} tag {tag}, expected ≥1 {i.size} {i.cidx}"
      for h : k in [0:objs.length] do
        let q ← rdLE mem (p + 8 + 8 * k) 8
        try relObjRC C mem objs[k] q catch e => throw s!"{i.name}.{k}: {e}"
      let n := i.size + i.usize
      for (key, m) in firstKeys sc do
        let m' ← if key < n then rdLE mem (p + 8 + 8 * key) 8
          else match C.widths.find? (·.1 == (i.name, key)) with
            | some (_, w) => rdLE mem (p + 8 + 8 * n + (key - n)) w
            | none => throw s!"{i.name}: width of scalar field {key} unknown"
        need (m == m') s!"{i.name}: scalar field {key}: {m} ≠ {m'}"
  | .pap f args =>
    need (!isBox) s!"pap {f} ≠ box {p / 2}"
    let rc ← rdLE mem p 4
    let tag ← rdLE mem (p + 7) 1
    need (tag == 245 && rc ≥ 1) s!"pap {f}: tag {tag} rc {rc}"
    let fp ← rdLE mem (p + 8) 8
    let some s := mem.globalAt? ⟨fp.toUInt64⟩ | throw s!"pap {f}: m_fun {fp} is no symbol"
    need ((C.clos.find? (PureVeir.Compiler.sym ·.1 == s)).map (·.2) == some f) s!"pap {f}: m_fun is {s}"
    let nf ← rdLE mem (p + 18) 2
    need (nf == args.length) s!"pap {f}: num_fixed {nf}, {args.length} arguments"
    for h : k in [0:args.length] do
      let q ← rdLE mem (p + 24 + 8 * k) 8
      try relObjRC C mem args[k] q catch e => throw s!"pap {f}.{k}: {e}"
  | .str _ => throw "string value"
  | .jp .. => throw "join point value"

/-- The heap objects of a memory: live, not on a stack frame, of positive size, not globals. -/
def heapObjs (mem : MemoryState) (live : Bool) : List Nat := Id.run do
  let gs := mem.globals.toList.map (·.2)
  let mut acc := []
  for h : i in [0:mem.objects.size] do
    let o := mem.objects[i]
    if o.frame.isNone && 0 < o.size && !gs.contains i && (!live || o.live) then acc := o.base.toNat :: acc
  return acc

/-- The heap objects reachable from a word (constructor fields, captured arguments). -/
partial def reach (mem : MemoryState) (heap : List Nat) (p : Nat) (seen : Std.HashSet Nat) :
    Std.HashSet Nat := Id.run do
  if p % 2 == 1 || seen.contains p || !heap.contains p then return seen
  let seen := seen.insert p
  let tag := (rdLE mem (p + 7) 1).toOption.getD 0
  let (n, base) := if tag == 245 then ((rdLE mem (p + 18) 2).toOption.getD 0, p + 24)
    else if tag < 245 then ((rdLE mem (p + 6) 1).toOption.getD 0, p + 8) else (0, 0)
  let mut s := seen
  for k in [0:n] do
    let q := (rdLE mem (base + 8 * k) 8).toOption.getD 1
    s := reach mem heap q s
  return s

def checkProgRC (P : IProg) (root : Name) (fuel : Nat := impureFuel) (bitTag : Bool := false) :
    IO (Verdict × String) := do
  let ref := evalDecl P fuel root
  let .ok v := ref | return (.stuck, match ref with | .timeout => "λpure: timeout" | _ => "λpure: stuck")
  match P.decl? root with
  | some d => if !d.params.isEmpty then return (.unsupported, "root with parameters")
  | none => return (.stuck, "no declaration")
  let C ← match compileProgRC P [root] bitTag with
    | .ok C => pure C
    | .error e => return (.unsupported, toString e)
  let txt := C.module.print
  let (ctx, op) ← match parseModule txt with
    | .ok r => pure r
    | .error e => return (.invalid, s!"parse/verify: {e.take 600}")
  let M := moduleEnvRC ctx op
  let mem := MemoryState.ofModule M heapLimit
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] mem with
  | .ok (mem', rs) =>
    let some r := rs[0]? | return (.fail, "no result")
    let rel := match r, v with
      | .addr (.val p), v => relObjRC C mem' v p.address.toNat
      | r, v => relResult C mem' v r
    match rel with
    | .ok () =>
      let t := v.fmt.pretty
      let t := if t.length > 60 then (t.take 60).toString ++ " …" else t
      let heap := heapObjs mem' true
      let all := (heapObjs mem' false).length - (heapObjs mem false).length
      let rch := match r with
        | .addr (.val p) => (reach mem' heap p.address.toNat {}).size
        | _ => 0
      return (.agree, s!"{t} [live {heap.length}/{all}, reach {rch}]")
    | .error e => return (.differ, e)
  | .ub _ => return (.ub, "VeIR: undefined behaviour (an access of a freed object?)")
  | .fail _ =>
    return (.fail, "VeIR: interpretation fails (pg_unsupported, heap limit, double free or other)")

/-- `#veir_check_rc t₁ …`: one line per program, then the counts. -/
elab "#veir_check_rc " ids:ident* : command => liftTermElabM do
  let bitTag := veirCheck.bitTag.get (← getOptions)
  let mut counts : Array (String × Nat) := #[]
  let mut lines : Array String := #[]
  for id in ids do
    let n ← realizeGlobalConstNoOverloadWithInfo id
    let (verdict, msg) ← try
        let (decls, env) ← replayImpure n
        let (m, _) ← closeProgram env decls
        checkProgRC (progOfMap m) n (bitTag := bitTag)
      catch e => pure (Verdict.replay, s!"replay: {← e.toMessageData.toString}")
    lines := lines.push s!"{n.componentsRev.head!}: {verdict.name}: {msg}"
    let k := verdict.name
    counts := match counts.findIdx? (·.1 == k) with
      | some i => counts.modify i fun (a, c) => (a, c + 1)
      | none => counts.push (k, 1)
  let summary := ", ".intercalate (counts.toList.map fun (k, c) => s!"{k} {c}")
  logInfo m!"{"\n".intercalate lines.toList}\ntotal {ids.size}: {summary}"

/-- `#veir_print_rc t`: the compiled module of `t` with reference counting. -/
elab "#veir_print_rc " id:ident : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let (decls, env) ← replayImpure n
  let (m, _) ← closeProgram env decls
  match compileProgRC (progOfMap m) [n] with
  | .ok C => logInfo C.module.print
  | .error e => logInfo (toString e)

end PureVeirTest.VeirCheck
