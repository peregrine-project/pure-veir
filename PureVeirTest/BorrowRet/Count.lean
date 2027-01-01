import PureVeirTest.ArrFront.ModRuns

/-!
# Counts of a run: updates, reuses, allocations, live objects

`countsOf`: VeIR's run of the counting build of a program. In this build (`countCalls`) each function calls `pg_inc_c` and
`pg_dec_c` in place of `pg_inc` and `pg_dec`. Here these two are functions of the module: they call a marker and then the
real one. A marker is an external that allocates a block of 1 byte (`inc`), 2 bytes (`dec`), 3 bytes (a reuse in place) or
4 bytes (a call of `pg_free`). Objects have at least 8 bytes, so the memory at the end of the run has the
numbers, and the order of the blocks gives the largest number of live objects. The calls that `pg_dec` makes for the fields
of an object that it frees are not counted.

These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeir.Proof.ArrFront Veir Veir.Data
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns

namespace PureVeirTest.BorrowRet

structure Counts where
  incs : Nat
  decs : Nat
  reuses : Nat
  allocs : Nat
  /-- live objects at the end -/
  live : Nat
  /-- the largest number of live objects -/
  peak : Nat
  deriving Repr, DecidableEq

def Counts.updates (c : Counts) : Nat := c.incs + c.decs

def Counts.show (c : Counts) : String :=
  s!"updates {c.updates} (inc {c.incs}, dec {c.decs}), reuses {c.reuses}, allocs {c.allocs}, live {c.live}, peak {c.peak}"

/-- `g_c`: the marker `mk`, then `g`. -/
def wrapFn (g mk : String) : MFunc :=
  { name := g ++ "_c", params := [.ptr], ret := .ptr,
    blocks := [{ label := "entry", args := [("x0", .ptr)],
                 ops := #[.call "m" .ptr mk [], .call "r" .ptr g [("x0", .ptr)]], term := .ret ("r", .ptr) }] }

def mkExtern (n : String) : MFunc := { name := n, params := [], ret := .ptr, blocks := [] }

/-- The counting functions in place of their declarations. -/
def withCounters (fs : List MFunc) : List MFunc :=
  fs.filter (fun f => f.name != "pg_inc_c" && f.name != "pg_dec_c") ++
    [wrapFn "pg_inc" "pg_mk_inc", wrapFn "pg_dec" "pg_mk_dec", mkExtern "pg_mk_inc", mkExtern "pg_mk_dec"]

def marker (n : Nat) : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue) :=
  fun _ m => pgAlloc #[.int 64 (.val (BitVec.ofNat 64 n))] m

def envC (ctx : WfIRContext OpCode) (mop : OperationPtr) : ModuleEnv ctx :=
  let M := envP ctx mop
  { M with externals := fun s =>
      if s = PureVeir.Compiler.sym "pg_mk_inc" then some (marker 1)
      else if s = PureVeir.Compiler.sym "pg_mk_dec" then some (marker 2)
      else if s = PureVeir.Compiler.sym "pg_cnt_reuse" then some (marker 3)
      else if s = PureVeir.Compiler.sym "pg_free" then
        some fun a m => do let r ← pgFreeModel a m; let r' ← marker 4 #[] r.1; return (r'.1, r.2)
      else M.externals s }

/-- The largest number of live objects, from the sizes of the blocks in the order of their allocation. -/
def peakOf (l : List Nat) : Nat :=
  (l.foldl (fun (n, p) s => if s ≥ 8 then (n + 1, max p (n + 1)) else if s == 4 then (n - 1, p) else (n, p)) (0, 0)).2

/-- The run of a module of the counting build. -/
def runC (P : MModule) (root : Name) : Except String Counts := do
  let (ctx, op) ← parseModule P.print
  let M := envC ctx op
  let m := MemoryState.ofModule M heapLimit
  match interpretSym M (PureVeir.Compiler.sym (mangle (nameStr root))) #[] m with
  | .ok (m', _) =>
    let new := (m'.objects.toList.drop m.objects.size).filter (·.frame.isNone)
    let sz := new.map (·.size)
    let k := fun n => sz.countP (· == n)
    return { incs := k 1, decs := k 2, reuses := k 3, allocs := sz.countP (8 ≤ ·), peak := peakOf sz
             live := new.countP fun o => 8 ≤ o.size && o.live }
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

/-- The route `compileProgRCBR`; `mask`: with masked resets; `jp`: with tokens across join points. -/
def countsP (P : IProg) (root : Name) (mask : Bool) (jp : Bool := true) : Except String Counts := do
  let C ← match compileProgRCBR P [root] true false true (mask := mask) (rrd := { d := false, jp }) with
    | .ok C => pure C | .error e => throw (toString e)
  runC (NumAlloc.linkOwn { funcs := withCounters C.module.funcs }) root

/-- The route with arrays. -/
def countsA (ds : List (Decl .impure)) (root : Name) (K : Kd) : Except String Counts := do
  let t := tabOfA root ds (cntOfA eN root ds K)
  runC (NumAlloc.linkOwn { funcs := withCounters ((t.map (·.2) ++ [incFnLit, decFnAI]).map countCalls) ++
    [{ name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }, freeExtern, freeBigExtern] }) root

/-- A closed program: a definition without parameters and universe levels that is data. -/
def isRoot (n : Name) : MetaM Bool := do
  let some (.defnInfo d) := (← getEnv).find? n | return false
  if n.isInternalDetail || !d.levelParams.isEmpty then return false
  let t ← whnf d.type
  return !(t.isForall || t.isSort || (← isProp t))

/-- The clock of the source run: a program that needs more is left out. -/
def srcFuel : Nat := 20000

/-- The counts of the program `n` for each kind of the emitter; without `jp`: with the old rule (`Kd.noJp`). -/
def countsN (n : Name) (jp : Bool := true) : TermElabM (List (String × Except String Counts)) := withCurrHeartbeats do
  try
    let (ds, m, bad) ← lambdaPureOf n
    let ds' := ds.toList.map fun d => { d with levelParams := [], inlineAttr? := none }
    let arr := bad.isEmpty && ds'.any fun d => (declRefs d).any fun f => memCalls.any (·.name == f)
    let P := progOfMap m
    let kd (K : Kd) : Kd := if jp then K else K.noJp
    if arr then
      return [("br", countsA ds' n (kd .br)), ("brn", countsA ds' n (kd .brn)), ("brd", countsA ds' n (kd .brd))]
    match evalDecl P srcFuel n with
    | .ok _ => return [("br", countsP P n true jp), ("brn", countsP P n false jp)]
    | _ => return [("src", .error "no value of the source")]
  catch e => return [("replay", .error (← e.toMessageData.toString))]

def logCounts (ns : List Name) : TermElabM Unit := do
  let mut lines : Array String := #[]
  let mut skip : Array String := #[]
  for n in ns do
    for (k, r) in ← countsN n do
      match r with
      | .ok c => lines := lines.push s!"{n} {k}: {c.show}"
      | .error e => skip := skip.push s!"{n} {k}: {e.take 60}"
  logInfo m!"{"\n".intercalate lines.toList}\nleft out {skip.size}:\n{"\n".intercalate skip.toList}"

/-- `rc_counts i/k [M, …]`: a line of counts for each closed program of the modules whose place in the list is `i` modulo `k`.
Each program has the heartbeats of one command. -/
elab "rc_counts " i:num "/" k:num " [" ms:ident,* "]" : command => liftTermElabM do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for m in ms.getElems do
    let some idx := env.getModuleIdx? m.getId | throwError "{m.getId} is not imported"
    for n in env.header.moduleData[idx]!.constNames do
      if ← withCurrHeartbeats (isRoot n) then roots := roots.push n
  logCounts ((roots.toList.zipIdx.filter fun q => q.2 % k.getNat == i.getNat).map (·.1))

/-- `sig_ok n f [b, …]`: the inferred flags of `f` in the program `n`, `true` for an owned parameter. -/
elab "sig_ok " n:ident f:ident " [" bs:ident,* "]" : command => liftTermElabM do
  let n ← realizeGlobalConstNoOverload n
  let f ← realizeGlobalConstNoOverload f
  let (_, m, _) ← lambdaPureOf n
  let P := (RCB.rrProg (progOfMap m) [n]).1
  let fl := RCB.Sig.flags (RCB.inferBorrow P [n]) f
  let want := bs.getElems.toList.map (·.getId == `true)
  unless fl == some want do throwError "{f}: {fl}"

/-- `counts_ok n u a l`: for each kind of the emitter the run of `n` makes at most `u` updates, allocates `a` objects and leaves `l` alive. -/
elab "counts_ok " n:ident u:num a:num l:num : command => liftTermElabM do
  for (k, r) in ← countsN (← realizeGlobalConstNoOverload n) do
    match r with
    | .error e => throwError "{k}: {e}"
    | .ok c => unless c.updates ≤ u.getNat && c.allocs == a.getNat && c.live == l.getNat do throwError "{k}: {c.show}"

/-- `rc_counts_of n …`: the same for the programs `n …`. -/
elab "rc_counts_of " ids:ident* : command => liftTermElabM do
  logCounts (← ids.toList.mapM fun (i : Ident) => realizeGlobalConstNoOverload i)

end PureVeirTest.BorrowRet
