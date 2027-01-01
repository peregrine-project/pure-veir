module

public import PureVeir.Compiler.MSLay
public import PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The structured emitter `emitS`

`genCodeS` is `genCode` (`PureVeir.Compiler.Emit`) with `startBlock`/`terminate` replaced by
opening and closing levels of MS (`PureVeir.Compiler.MS`): it calls the same straight-line
generators (`genLet`, `coerce`, `argAs`, `storeAt`, …) in the same order, so the fresh names and the
operations are `genCode`'s, and builds the structure:

* a join point `jp` opens a `block` whose body (the continuation, laid out inline in the current
  flat block) is followed by the join-point block as its successor; `jmp` is `branch` to that level;
* `cases` closes the current block with a nest of `block`s, the innermost ending with
  `branchTable`; the alternatives are the successors in emission order, the default the outermost;
* the tag test of an object (`objTagS`) is an `ifte` whose successor receives the tag;
* a self tail call is `branch` to the function's `loop` level.

The runtime helpers (`pg_apply_1`/`_n`/`_w<k>`, `pg_inc`, `pg_dec`, reset/reuse, the builtins, the
`._clo` companions) are MS functions whose control is written here (`helperS`: the merge levels each
helper opens, at which block, and its loop headers) over the operations of the blocks of the
helper's generator; a branch to a level is translated by name. The inline passes of `pg_dec` and of
the allocation are rewritten on MS (`inlineDecS`, `inlineAllocS`), with `splitDec`'s and
`splitAlloc`'s names and operations.

`compileProgS` mirrors `compileProg`, `compileProgRCBRS` mirrors `compileProgRCBR`; neither
changes `emit`. The check that the structured code is laid out in the emitted CFG is
`flattenOK` (`layFB` per function).
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-! ## The structured generation monad -/

/-- `GenM` with the blocks of the current region. -/
abbrev GenS := StateT (Array SBlock) GenM

/-- Close the current block with a structured terminator (the structured `terminate`). -/
def closeS (t : STerm) : GenS Unit := do
  let s ← getThe FnState
  modify fun (a : Array SBlock) => a.push (.mk s.cur s.curArgs s.ops t)
  modifyThe FnState fun s => { s with ops := #[], cur := "dead", curArgs := [] }

/-- The blocks that `m` generates, as a region of their own. -/
def regionS (m : GenS Unit) : GenS (List SBlock) := do
  let saved ← get
  set (#[] : Array SBlock)
  m
  let bs ← get
  set saved
  return bs.toList

/-- The index of the level labelled `l`. -/
def lvlS (lv : List String) (l : String) : GenS Nat :=
  match lv.findIdx? (· == l) with
  | some k => pure k
  | none => throw (.malformed s!"MS: {l} is not an enclosing level")

/-- Open a `block` level with the successor `succ`: the current block ends with it, and `body`
    continues in its region's entry (laid out inline). The caller then starts `succ`. -/
def blockS (succ : String) (body : GenS Unit) : GenS Unit := do
  let s ← getThe FnState
  modifyThe FnState fun st => { st with cur := succ ++ ".in", curArgs := [], ops := #[] }
  let bs ← regionS body
  modify fun (a : Array SBlock) => a.push (.mk s.cur s.curArgs s.ops (.block (.mk bs) [] succ))
  modifyThe FnState fun st => { st with ops := #[], cur := "dead", curArgs := [] }

/-- `objTag` as an `ifte`: the tag of a box in the then region, of an object in the else region,
    received by the successor. -/
def objTagS (p : String) : GenS String := do
  let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) p)
  let one ← constI 64 1
  let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
  let isS ← fresh; emit (.icmp isS 0 (.i 64) lo one)
  let lS ← fresh "sc"; let lO ← fresh "ob"; let lT ← fresh "tag"
  let s ← getThe FnState
  startBlock lS []
  let t1 ← fresh; emit (.binop t1 "lshr" (.i 64) i one)
  let ts ← regionS (closeS (.branch 0 [(t1, .i 64)]))
  startBlock lO []
  let b ← loadAt (.i 8) p 7
  let t2 ← fresh; emit (.cast t2 "zext" (.i 8) (.i 64) b)
  let es ← regionS (closeS (.branch 0 [(t2, .i 64)]))
  let t ← fresh "t"
  modify fun (a : Array SBlock) => a.push (.mk s.cur s.curArgs s.ops (.ifte isS (.mk ts) (.mk es) lT))
  startBlock lT [(t, .i 64)]
  return t

theorem sizeOf_funDecl_value (d : FunDecl .impure) : sizeOf d.value < sizeOf d := by
  cases d; simp [FunDecl.value]; omega

/-- **The structured code generator**: `genCode` with levels; `lv` are the labels of the enclosing
    levels, the innermost first. -/
def genCodeS (lv : List String) (env : Env) : Code .impure → GenS Unit
  | .let d k => do
    let ctx ← read
    -- a self tail call: a branch to the loop's level
    if let (.fap f args _, .return x, some loop) := (d.value, k, ctx.loop) then
      if f == ctx.self && x == d.fvarId && args.size == ctx.selfParams.length then
        let vs ← (args.toList.zip ctx.selfParams).mapM fun (a, t) => do
          return (← argAs env a t, t.mty)
        closeS (.branch (← lvlS lv loop) vs)
        return
    let bt ← rty d.type
    let v ← genLet env d.value bt
    let env := { env with vars := env.vars.insert d.fvarId (v, bt) }
    let env := match d.value with
      | .ctor i _ _ => { env with ctors := env.ctors.insert d.fvarId i.name }
      | _ => env
    genCodeS lv env k
  | .jp d k => do
    let l ← fresh "jp"
    let ps ← d.params.toList.mapM fun p => rty p.type
    blockS l (genCodeS (l :: lv) { env with jps := env.jps.insert d.fvarId (l, ps) } k)
    let names ← d.params.toList.mapM fun _ => fresh "p"
    startBlock l (names.zip (ps.map RTy.mty))
    let vars := (d.params.toList.zip (names.zip ps)).foldl
      (fun m (p, v) => m.insert p.fvarId v) env.vars
    genCodeS lv { env with vars } d.value
  | .jmp j args => do
    let some (l, ps) := env.jps[j]? | throwM s!"unknown join point {j.name}"
    if ps.length != args.size then throwM s!"jmp {j.name}: {args.size} arguments, {ps.length} parameters"
    let vs ← (args.toList.zip ps).mapM fun (a, t) => do return (← argAs env a t, t.mty)
    closeS (.branch (← lvlS lv l) vs)
  | .cases cs => do
    let (x, t) ← env.var cs.discr
    let (tag, w) ← match t with
      | .u w => pure (x, w)
      | .obj => do pure (← objTagS x, 64)
    let mut seen : Array Nat := #[]
    let mut alts : Array (Nat × String × Nat) := #[]
    let mut dflt : Option Nat := none
    for h : j in [0:cs.alts.size] do
      match cs.alts[j] with
      | .ctorAlt i _ _ =>
        if !seen.contains i.cidx then
          seen := seen.push i.cidx
          alts := alts.push (i.cidx, ← fresh "alt", j)
      | .default _ => if dflt.isNone then dflt := some j
      | .alt .. => throwU "cases alternative `alt` (pure phase)"
    let ld ← fresh "dflt"
    let s ← getThe FnState
    -- the nest: the region `reg` of the level whose successor is the `i`-th alternative
    let labels := alts.toList.map (·.2.1) ++ [ld]
    let table : STerm := .branchTable tag (.i w)
      (alts.toList.zipIdx.map fun (a, i) => (a.1, i)) alts.size
    let mut reg : List SBlock := [.mk (labels.getD 0 ld ++ ".in") [] #[] table]
    for h : i in [0:alts.size] do
      let (_, mi, j) := alts[i]
      let lvs := labels.drop (i + 1) ++ lv
      let inner := reg
      reg ← regionS do
        modify fun (a : Array SBlock) =>
          a.push (.mk (labels.getD (i + 1) ld ++ ".in") [] #[] (.block (.mk inner) [] mi))
        startBlock mi []
        if h : j < cs.alts.size then genCodeS lvs env cs.alts[j].getCode
    modify fun (a : Array SBlock) => a.push (.mk s.cur s.curArgs s.ops (.block (.mk reg) [] ld))
    startBlock ld []
    match dflt with
    | some j => if h : j < cs.alts.size then genCodeS lv env cs.alts[j].getCode
    | none => closeS .unreachable
  | .return x => do
    let (v, t) ← env.var x
    let r := (← read).selfRet
    closeS (.ret (← coerce v t r, r.mty))
  | .unreach _ => closeS .unreachable
  | .uset x i y k _ => do
    let (p, _) ← env.var x
    let (v, t) ← env.var y
    storeAt (← coerce v t (.u 64)) (.i 64) p (ctorScalarOff i 0)
    genCodeS lv env k
  | .sset x n off y ty k _ => do
    let (p, _) ← env.var x
    let (v, t) ← env.var y
    let .u w ← rty ty | throwU "sset of an object type"
    if let some c := env.ctors[x]? then addWidth c (n + off) (w / 8)
    storeAt (← coerce v t (.u w)) (.i w) p (ctorScalarOff n off)
    genCodeS lv env k
  | .fun .. => throwU "local function"
  | .oset .. => throwU "oset"
  | .setTag .. => throwU "setTag"
  | .inc x n cc pp k _ => do
    let (p, t) ← env.var x
    if t == .obj then
      if !cc && pp then
        let h ← constI 64 n
        emit (.store h (.i 64) p)
      else
        for _ in [0:n] do
          let r ← fresh; emit (.call r .ptr "pg_inc" [(p, .ptr)])
    genCodeS lv env k
  | .dec x n _ _ _ k _ => do
    let (p, t) ← env.var x
    if t == .obj then
      for _ in [0:n] do
        let r ← fresh; emit (.call r .ptr "pg_dec" [(p, .ptr)])
    genCodeS lv env k
  | .del .. => throwU "del"
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := sizeOf_funDecl_value d; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts j h
       have h2 := Alt.sizeOf_getCode_lt cs.alts[j]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

/-- Run a structured generator for one function body: entry block with `params`. -/
def runFnS (ctx : FnCtx) (ms : ModState) (params : List MArg) (g : GenS Unit) :
    Except CompileError (List SBlock × ModState) := do
  let (((_, bs), _), ms) ← (((g.run #[]).run ctx).run { curArgs := params }).run ms
  return (bs.toList, ms)

/-- `compileDecl` with `genCodeS`: the self tail call's header is a `loop` entered from the entry
    block. -/
def compileDeclS (P : IProg) (ms : ModState) (d : Decl .impure) (applyN : Bool := false) :
    Except CompileError (SFunc × ModState) := do
  let .code body := d.value | throw (.unsupported s!"extern declaration {d.name}")
  let ps ← d.params.toList.mapM fun p => rtyOf p.type
  let r ← rtyOf d.type
  let loop := if hasSelfTail d.name body then some "loop" else none
  let ctx : FnCtx := { prog := P, self := d.name, selfParams := ps, selfRet := r, loop, applyN }
  let g : GenS Unit := do
    let names ← ps.mapM fun _ => fresh "x"
    let env0 := fun (names : List String) =>
      ({ vars := (d.params.toList.zip (names.zip ps)).foldl
          (fun m (p, v) => m.insert p.fvarId v) {} } : Env)
    match loop with
    | some l =>
      let lnames ← ps.mapM fun _ => fresh "l"
      let s ← getThe FnState
      startBlock l (lnames.zip (ps.map RTy.mty))
      let bs ← regionS (genCodeS [l] (env0 lnames) body)
      modify fun (a : Array SBlock) =>
        a.push (.mk s.cur s.curArgs s.ops (.loop (.mk bs) (names.zip (ps.map RTy.mty))))
    | none => genCodeS [] (env0 names) body
  let params := (List.range ps.length).map (fun k => s!"x{k}") |>.zip (ps.map RTy.mty)
  let (blocks, ms) ← runFnS ctx ms params g
  return ({ name := mangle (nameStr d.name), params := ps.map RTy.mty, ret := r.mty,
            body := .mk blocks }, ms)

/-! ## The runtime helpers in MS -/

abbrev SE := Except CompileError

/-- The flat block `l` of `f`. -/
def fblk (f : MFunc) (l : String) : SE MBlock :=
  match f.blocks.find? (·.label == l) with
  | some b => .ok b
  | none => .error (.malformed s!"MS: {f.name} has no block {l}")

def ixS (lv : List String) (l : String) : Option Nat := lv.findIdx? (· == l)

/-- The control of a helper: the merge levels that a block opens (outermost first), and the loop
    headers. -/
structure Shape where
  opens : String → List String := fun _ => []
  loops : List String := []

/-- **A helper's structured code** from its block `l` on, under the levels `lv`: the block with
    `l`'s label, arguments and operations; its terminator: the merge levels `sh.opens l` (each
    merge block the successor of its level), then `l`'s branches, where a target among the levels
    is a branch to that level, a loop header is a `loop`, a target of the true edge outside the
    levels opens a `block` level for it (its code the successor), a target of the else edge
    outside the levels continues in the same region, and an else edge to a level goes through a
    threaded else block `l.thr`; when both targets are outside the levels, their code follows in
    the order of `f`'s blocks, so that the pre-order of the structured blocks is `f`'s order (it
    numbers the names of the inline passes). `fuel` bounds the depth. -/
def shapeS (f : MFunc) (sh : Shape) : Nat → List String → String → SE (List SBlock)
  | 0, _, l => .error (.malformed s!"MS: {f.name}: shape too deep at {l}")
  | n + 1, lv, l => do
    let b ← fblk f l
    let before (x y : String) : Bool :=
      (f.blocks.findIdx? (·.label == x)).getD 0 < (f.blocks.findIdx? (·.label == y)).getD 0
    -- the core terminator of `l` under the levels `lv'`, with the blocks it adds to its region
    let core (lv' : List String) : SE (STerm × List SBlock) := do
      match b.term with
      | .ret v => return (.ret v, [])
      | .unreachable => return (.unreachable, [])
      | .br d args =>
        match ixS lv' d with
        | some k => return (.branch k args, [])
        | none =>
          if sh.loops.contains d then
            return (.loop (.mk (← shapeS f sh n (d :: lv') d)) args, [])
          else
            -- a block reached only from here: the successor of a level
            let rest ← shapeS f sh n lv' d
            return (.block (.mk [.mk (d ++ ".in") [] #[] (.branch 0 args)]) [] d, rest)
      | .condBr c t ta e ea =>
        match ixS lv' t, ixS lv' e with
        | some kt, some ke =>
          return (.branchIf c kt ta (l ++ ".thr") [], [.mk (l ++ ".thr") [] #[] (.branch ke ea)])
        | some kt, none => return (.branchIf c kt ta e ea, ← shapeS f sh n lv' e)
        | none, some ke =>
          let tbs ← shapeS f sh n lv' t
          return (.block (.mk [.mk (t ++ ".in") [] #[] (.branchIf c 0 ta (l ++ ".thr") []),
            .mk (l ++ ".thr") [] #[] (.branch (ke + 1) ea)]) [] t, tbs)
        | none, none =>
          if before t e then
            -- the true target's code first: `block { block { branch_if c to t else thr;
            -- thr: branch e } > t; t… } > e; e…`
            let tbs ← shapeS f sh n (e :: lv') t
            let ebs ← shapeS f sh n lv' e
            return (.block (.mk (.mk (e ++ ".in") [] #[]
              (.block (.mk [.mk (t ++ ".in") [] #[] (.branchIf c 0 ta (l ++ ".thr") []),
                .mk (l ++ ".thr") [] #[] (.branch 1 ea)]) [] t) :: tbs)) [] e, ebs)
          else
            -- the else target's code first: `block { branch_if c to t else e; e… } > t; t…`
            let ebs ← shapeS f sh n (t :: lv') e
            let tbs ← shapeS f sh n lv' t
            return (.block (.mk (.mk (t ++ ".in") [] #[] (.branchIf c 0 ta e ea) :: ebs)) [] t, tbs)
      | .switch v ty d cs =>
        match ixS lv' d, cs.mapM (fun p => (ixS lv' p.2).map (p.1, ·)) with
        | some kd, some ks => return (.branchTable v ty ks kd, [])
        | _, _ => .error (.malformed s!"MS: {f.name}: switch at {l} to a non-level")
    -- the merge levels, outermost first
    let rec wrap (ms : List String) (lv' : List String) : SE (STerm × List SBlock) :=
      match ms with
      | [] => core lv'
      | m :: ms => do
        let (t, extra) ← wrap ms (m :: lv')
        let mb ← shapeS f sh n lv' m
        return (.block (.mk (.mk (m ++ ".in") [] #[] t :: extra)) [] m, mb)
    let (t, extra) ← wrap (sh.opens l) lv
    return .mk l b.args b.ops t :: extra

/-- A helper in MS: the structured code from the entry block. -/
def helperS (f : MFunc) (sh : Shape := {}) : SE SFunc := do
  let body ← match f.blocks with
    | [] => pure []
    | e :: _ => shapeS f sh (f.blocks.length + 1) [] e.label
  return { name := f.name, params := f.params, ret := f.ret, body := .mk body }

/-- The shapes of the helpers: the merge levels and the loop headers. -/
def shapeOf (name : String) : Shape :=
  if name == "pg_dec" then
    { opens := fun l => if l == "entry" then ["done"] else [], loops := ["top", "cl", "kl"] }
  else if name == "pg_inc" then
    { opens := fun l => if l == "entry" then ["done"] else [] }
  else if name == "pg_apply_1" then
    -- RC: both paths of the saturated call meet at `call`
    { opens := fun l => if l == "full" then ["call"] else [], loops := ["pl", "fl"] }
  else if (name.startsWith "_rcb_reuse" || name.startsWith "_rcb_resett") then
    -- the count check's `decf` continues at `fresh`
    { opens := fun l => if l == "entry" then ["fresh"] else [] }
  else
    -- the builtins: the boxing block `box` after the small path; `getObjTagNat`: `objTag`'s merge
    { opens := fun l => if l == "small" then ["box"] else [] }

/-- `helperS` with the helper's shape; a merge block that the function does not have is not
    opened; the merge block `tag<n>` of `objTag` (in `getObjTagNat`) is opened at the entry. -/
def helperSN (f : MFunc) : SE SFunc :=
  let sh := shapeOf f.name
  let has (l : String) := f.blocks.any (·.label == l)
  let tags := f.blocks.filterMap fun (b : MBlock) =>
    if b.label.startsWith "tag" && 3 < b.label.length && (b.label.drop 3).all Char.isDigit then
      some b.label else none
  helperS f { sh with opens := fun l =>
    (if l == "entry" then tags else []) ++ (sh.opens l).filter has }

/-! ## The inline passes on MS -/

/-- The blocks of one structured block split at each call of `pg_dec` into the inline fast path
    (`splitDec`'s names and operations): the level `rcd<k>_done`, whose body tests the box and the
    count, and whose successor continues with the operations after the call. -/
def splitDecS (term : STerm) : Nat → String → List MArg → List MOp → List MOp → Nat × List SBlock
  | k, lbl, args, acc, [] => (k, [.mk lbl args acc.reverse.toArray term])
  | k, lbl, args, acc, o :: rest =>
    match o with
    | .call r .ptr "pg_dec" [(p, .ptr)] =>
      let n := s!"rcd{k}_"
      let (k', bs) := splitDecS term (k + 1) (n ++ "done") [] [] rest
      let r3 : List SBlock :=
        [.mk (n ++ "slow.in") [] #[] (.branchIf (n ++ "one") 0 [] (n ++ "thr") []),
         .mk (n ++ "thr") [] #[] (.branch 2 [])]
      let r2 : List SBlock :=
        [.mk (n ++ "decr.in") [] #[] (.branchIf (n ++ "gt") 0 [] (n ++ "low") []),
         .mk (n ++ "low") [] #[.icmp (n ++ "one") 0 (.i 32) (n ++ "rc") (n ++ "o32")]
           (.block (.mk r3) [] (n ++ "slow")),
         .mk (n ++ "slow") [] #[.call r .ptr "pg_dec" [(p, .ptr)]] (.branch 1 [])]
      let r1 : List SBlock :=
        [.mk (n ++ "done.in") [] #[] (.branchIf (n ++ "s") 0 [] (n ++ "obj") []),
         .mk (n ++ "obj") []
           #[.load (n ++ "rc") (.i 32) p, .const (n ++ "o32") (.i 32) 1,
             .icmp (n ++ "gt") 6 (.i 32) (n ++ "o32") (n ++ "rc")]
           (.block (.mk r2) [] (n ++ "decr")),
         .mk (n ++ "decr") []
           #[.binop (n ++ "rc1") "sub" (.i 32) (n ++ "rc") (n ++ "o32"), .store (n ++ "rc1") (.i 32) p]
           (.branch 0 [])]
      let b0 : SBlock := .mk lbl args (acc.reverse ++ ([
         .cast (n ++ "i") "ptrtoint" .ptr (.i 64) p, .const (n ++ "c1") (.i 64) 1,
         .binop (n ++ "lo") "and" (.i 64) (n ++ "i") (n ++ "c1"),
         .icmp (n ++ "s") 0 (.i 64) (n ++ "lo") (n ++ "c1")] : List MOp)).toArray
        (.block (.mk r1) [] (n ++ "done"))
      (k', b0 :: bs)
    | _ => splitDecS term k lbl args (o :: acc) rest

/-- The blocks of one structured block split at each call of `pg_alloc` with a constant size into
    the inline fast path (`splitAlloc`'s names and operations). -/
def splitAllocS (term : STerm) : Nat → String → List MArg → List MOp → List MOp → Nat × List SBlock
  | k, lbl, args, acc, [] => (k, [.mk lbl args acc.reverse.toArray term])
  | k, lbl, args, acc, op :: rest =>
    match op with
    | .call o .ptr "pg_alloc" [(c, .i 64)] =>
      match constOf c acc with
      | some v =>
        let n := v.toNat
        if 0 < n ∧ (n + 7) / 8 < allocClasses then
          let pre := s!"rca{k}_"
          let (k', bs) := splitAllocS term (k + 1) (pre ++ "done") [(o, .ptr)] [] rest
          let cls := (n + 7) / 8
          let fb := allocBlocks pre c n
          let bpop := fb.getD 0 default
          let bbump := fb.getD 1 default
          let bbok := fb.getD 2 default
          let bslow := fb.getD 3 default
          let r3 : List SBlock :=
            [.mk (pre ++ "bok.in") [] #[] (.branchIf (pre ++ "fits") 0 [] (pre ++ "slow") []),
             .mk (pre ++ "slow") [] bslow.ops (.branch 1 [(pre ++ "r", .ptr)])]
          let r2 : List SBlock :=
            [.mk (pre ++ "bump.in") [] #[] (.branchIf (pre ++ "nil") 0 [] (pre ++ "pop") []),
             .mk (pre ++ "pop") [] bpop.ops (.branch 1 [(pre ++ "h", .ptr)])]
          let r1 : List SBlock :=
            [.mk (pre ++ "done.in") [] #[] (.block (.mk r2) [] (pre ++ "bump")),
             .mk (pre ++ "bump") [] bbump.ops (.block (.mk r3) [] (pre ++ "bok")),
             .mk (pre ++ "bok") [] bbok.ops (.branch 0 [(pre ++ "p", .ptr)])]
          let b0 : SBlock := .mk lbl args (acc.reverse ++ ([
             .const (pre ++ "af") (.i 64) (allocState + 16 + 8 * cls),
             .cast (pre ++ "fl") "inttoptr" (.i 64) .ptr (pre ++ "af"),
             .load (pre ++ "h") .ptr (pre ++ "fl"),
             .cast (pre ++ "hi") "ptrtoint" .ptr (.i 64) (pre ++ "h"),
             .const (pre ++ "z") (.i 64) 0,
             .icmp (pre ++ "nil") 0 (.i 64) (pre ++ "hi") (pre ++ "z")] : List MOp)).toArray
            (.block (.mk r1) [] (pre ++ "done"))
          (k', b0 :: bs)
        else splitAllocS term k lbl args (op :: acc) rest
      | none => splitAllocS term k lbl args (op :: acc) rest
    | _ => splitAllocS term k lbl args (op :: acc) rest

mutual
/-- A block splitter applied to the regions of a terminator, in pre-order. -/
def splitT (sp : STerm → Nat → String → List MArg → List MOp → List MOp → Nat × List SBlock)
    (k : Nat) : STerm → Nat × STerm
  | .block (.mk bs) i s => let (k, bs) := splitBs sp k bs; (k, .block (.mk bs) i s)
  | .loop (.mk bs) i => let (k, bs) := splitBs sp k bs; (k, .loop (.mk bs) i)
  | .ifte c (.mk ts) (.mk es) s =>
    let (k, ts) := splitBs sp k ts
    let (k, es) := splitBs sp k es
    (k, .ifte c (.mk ts) (.mk es) s)
  | t => (k, t)
/-- A block splitter applied to a list of blocks in pre-order: a block's operations, then the
    regions of its terminator, then the next block. -/
def splitBs (sp : STerm → Nat → String → List MArg → List MOp → List MOp → Nat × List SBlock)
    (k : Nat) : List SBlock → Nat × List SBlock
  | [] => (k, [])
  | .mk l a os t :: bs =>
    -- the operations are split first with a placeholder terminator, then the terminator's regions
    let (k1, pieces) := sp .unreachable k l a [] os.toList
    let (k2, t') := splitT sp k1 t
    let pieces := match pieces.reverse with
      | .mk l' a' o' _ :: before => (.mk l' a' o' t' :: before).reverse
      | [] => []
    let (k3, bs') := splitBs sp k2 bs
    (k3, pieces ++ bs')
end

/-- `inlineDec` on MS. -/
def inlineDecS (f : SFunc) : SFunc := { f with body := .mk (splitBs splitDecS 0 f.body.blocks).2 }

/-- `inlineAlloc` on MS. -/
def inlineAllocS (f : SFunc) : SFunc := { f with body := .mk (splitBs splitAllocS 0 f.body.blocks).2 }

/-! ## The programs -/

/-- The structured functions of the flat functions `fs` compiled from the declarations of `P`
    reachable from `roots`: `compileDeclS` for each declaration (`compileProg`'s worklist, protocol
    `applyN`), `helperSN` for the other functions (helpers, builtins, companions, externals) and for
    the declarations whose compiled function a build replaces by a helper (`replaced`). -/
def structureOf (P : IProg) (roots : List Name) (fs : List MFunc) (applyN : Bool := false)
    (replaced : List String := []) : Except CompileError (List SFunc) := do
  let mut ms : ModState := { refs := roots.toArray }
  let mut done : Array Name := #[]
  let mut decls : Array SFunc := #[]
  let mut i := 0
  for _ in [0:maxNames] do
    if h : i < ms.refs.size then
      let f := ms.refs[i]
      i := i + 1
      if done.contains f then continue
      done := done.push f
      match P.decl? f with
      | some d =>
        let (sf, ms') ← compileDeclS P ms d applyN
        ms := ms'
        decls := decls.push sf
      | none => pure ()
    else break
  fs.mapM fun f =>
    if replaced.contains f.name then helperSN f
    else match decls.find? (·.name == f.name) with
      | some sf => pure sf
      | none => helperSN f

/-- **`emitS` of the uncounted build** (`compileProg`). -/
def compileProgS (P : IProg) (roots : List Name) (applyN : Bool := false) :
    Except CompileError (List SFunc) := do
  let C ← compileProg P roots applyN
  structureOf P roots C.module.funcs applyN

/-- The inline passes of a build on MS (`inlineDecS`, then `inlineAllocS` with `alloc`). -/
def inlineS (alloc : Bool) (f : SFunc) : SFunc :=
  if alloc then inlineAllocS (inlineDecS f) else inlineDecS f

/-- `compileProgRCBR` (outside the counting build) before its inline passes: the λpure program
    that it compiles, and the functions. -/
def compileProgRCBRPre (P : IProg) (roots : List Name) (rr : Bool) (projB : Bool := true)
    (mask : Bool := true) (chk : Bool := false) (rrd : RCB.RMode := false) :
    Except CompileError (IProg × List MFunc × List String) := do
  let rrd : RCB.RMode := { rrd with d := rrd.d && !chk }
  let (P1, shapes) := if rr then RCB.rrProg P roots chk rrd else (P, [])
  let keep := shapes.map fun
    | (n, none) => if chk then RCB.resetTName n else RCB.resetName n
    | (n, some t) => RCB.reuseName t n
  let S := RCB.inferBorrow P1 (roots ++ keep) projB
  let P2 := RCB.rcProgB P1 S true projB
  let (P3, mshapes) :=
    if rr && mask && !chk && !rrd.d then RCB.rmProg P2 (RCB.reach P1 (roots ++ keep)) else (P2, [])
  let C ← compileProg P3 roots false
  let m := C.module
  let apply ← applyFnRC P1
  let mut mine : List MFunc := []
  for sh in shapes do
    match sh with
    | (n, none) => mine := (← if chk then resetFnT P1 n else resetFn P1 n) :: mine
    | (n, some t) =>
      mine := (← if rrd.d then reuseFnD P1 t n else if chk then reuseFnC P1 t n
        else reuseFn P1 t n false) :: mine
  for (n, M) in mshapes do
    mine := (← resetMFn P1 n M) :: mine
  let funcs := m.funcs.map fun f =>
    if f.name == "pg_apply_1" then apply
    else match mine.find? (·.name == f.name) with
      | some g => g
      | none => f
  return (P3, funcs ++ [← incFn P1, ← decFnN P1, freeExtern, freeBigExtern],
    mine.map (·.name))

/-- **`emitS` of the RC build** (`compileProgRCBR P roots rr alloc false`: borrowing, reset/reuse
    with `rr`, the inline path of `pg_dec`, the inline allocation path with `alloc`). -/
def compileProgRCBRS (P : IProg) (roots : List Name) (rr alloc : Bool) (projB : Bool := true)
    (mask : Bool := true) (chk : Bool := false) (rrd : RCB.RMode := false) :
    Except CompileError (List SFunc) := do
  let (P3, fs, mine) ← compileProgRCBRPre P roots rr projB mask chk rrd
  let sfs ← structureOf P3 roots fs false mine
  return sfs.map (inlineS alloc)

/-! ## The check -/

/-- **`flattenOK`**: the structured functions are laid out in the emitted functions, one for one
    (`layFB`, `PureVeir.Compiler.MSLay`). -/
def flattenOK (sfs : List SFunc) (m : MModule) : Bool :=
  sfs.length == m.funcs.length && (m.funcs.zip sfs).all fun (f, s) => layFB f s

/-- The check per function: the name and the result. -/
def flattenOKs (sfs : List SFunc) (m : MModule) : List (String × Bool) :=
  (m.funcs.zip sfs).map fun (f, s) => (f.name, layFB f s)

end PureVeir.Compiler
