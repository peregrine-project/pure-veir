import PureVeirTest.ReuseJp.Count

/-!
# Where stock Lean reuses memory and we do not

The pass `insertResetReuse` of the Lean that is installed here runs on the λpure declarations of a program. Its `reset` and
`reuse` are translated to the calls of our pass (`resetName`, `reuseName`), and the rest is our own route: borrow inference,
counts, masked resets, emission, VeIR's run (`BorrowRet/Count.lean`). So the counts differ only by the choice of the places.

`stock_counts i/k [M, …]` and `stock_counts_of n …` show the programs with different allocations or updates.
A `reuse` for a constructor with scalar fields has no translation (`scalar`): such programs are listed apart.
These are evaluations, not proofs.
-/

open Lean Meta Elab Command
open Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns PureVeirTest.BorrowRet

namespace PureVeirTest.ReuseJp

/-- Stock Lean's pass on one declaration. -/
def stockDecl (d : Decl .impure) : CompilerM (Array (Decl .impure)) := do
  -- the pass looks up variables and join points in the local context
  let d ← d.internalize
  let ds ← withPhase insertResetReuse.phase do
    Purity.impure.withAssertPurity insertResetReuse.phase.toPurity fun h => insertResetReuse.run (h ▸ #[d])
  match (⟨insertResetReuse.phaseOut.toPurity, ds⟩ : (pu : Purity) × Array (Decl pu)) with
  | ⟨.impure, ds⟩ => return ds
  | ⟨.pure, _⟩ => throwError "insertResetReuse: the output is not impure"

/-- The resets and reuses as calls of our functions. With `sc` a `reuse` for a constructor with scalar fields is a new object. -/
partial def conv (sc : Bool := false) : Code .impure → Except String (Code .impure)
  | .let d k => do
    let k ← conv sc k
    match d.value with
    | .reset n x _ => return .let { d with type := objTy, value := .fap (resetName n) #[.fvar x] } k
    | .reuse _ ci _ args _ =>
      if ci.usize != 0 || ci.ssize != 0 then
        if sc then return .let { d with value := .ctor ci args } k else throw s!"scalar: {ci.name}"
      let .reuse w _ _ _ _ := d.value | throw "reuse"
      return .let { d with type := objTy, value := .fap (reuseName ci.cidx ci.size) (#[.fvar w] ++ args) } k
    | _ => return .let d k
  | .jp d k => return .jp (RC.funWith d (← conv sc d.value)) (← conv sc k)
  | .cases cs => return .cases (cs.updateAlts (← cs.alts.mapM fun a => return RC.altWith a (← conv sc a.getCode)))
  | .uset x i y k h => return .uset x i y (← conv sc k) h
  | .sset x i off y ty k h => return .sset x i off y ty (← conv sc k) h
  | c => return c

/-- The declarations of the program after stock Lean's pass, with the functions for the shapes. -/
def stockProg (P : IProg) (root : Name) (sc : Bool := false) : CoreM (Except String (IProg × List (Nat × Option Nat))) := withoutModifyingEnv do
  let mut tab : Std.HashMap Name (Decl .impure) := {}
  -- the pass reads the signatures of the called functions
  for f in reach P [root] do
    if let some d := P.decl? f then d.saveImpure
  for f in reach P [root] do
    if let some d := P.decl? f then
      for d' in ← (stockDecl d).run (phase := .impure) do
        match d'.value with
        | .code b => match conv sc b with
          | .ok b => tab := tab.insert d'.name { d' with value := .code b }
          | .error e => return .error e
        | .extern _ => tab := tab.insert d'.name d'
  let T := tab
  let P1 : IProg := { P with decl? := fun f => (T[f]?).or (P.decl? f) }
  let shapes := ((reach P [root]).flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rrShapes b
    | none => []).eraseDups
  let extra := shapes.map fun
    | (n, none) => rrDecl (resetName n) 1
    | (n, some t) => rrDecl (reuseName t n) (n + 1)
  return .ok ({ P with decl? := fun f => (P1.decl? f).or (extra.find? (·.name == f)) }, shapes)

/-- The rest of `compileProgRCBR` (the counting build) after a reset/reuse pass with the output `P1`, `shapes`. -/
def compileAfter (P1 : IProg) (shapes : List (Nat × Option Nat)) (root : Name) : Except CompileError Compiled := do
  let keep := shapes.map fun
    | (n, none) => resetName n
    | (n, some t) => reuseName t n
  let S := inferBorrow P1 ([root] ++ keep) true
  let P2 := rcProgB P1 S true true
  let (P3, mshapes) := rmProg P2 (reach P1 ([root] ++ keep))
  let C ← compileProg P3 [root] false
  let apply ← applyFnRC P1
  let mut mine : List MFunc := []
  for sh in shapes do
    match sh with
    | (n, none) => mine := (← resetFn P1 n) :: mine
    | (n, some t) => mine := (← reuseFn P1 t n true) :: mine
  for (n, M) in mshapes do
    mine := (← resetMFn P1 n M) :: mine
  let funcs := C.module.funcs.map fun f =>
    if f.name == "pg_apply_1" then apply
    else match mine.find? (·.name == f.name) with
      | some g => g
      | none => f
  let funcs := funcs ++ [← incFn P1, ← decFnN P1, freeExtern, freeBigExtern, cntReuseExtern]
  return { C with module := { funcs := funcs.map countCalls ++ cntExterns } }

/-- The counts of a program: stock Lean's choice of the places, and ours. -/
def pairStock (n : Name) (sc : Bool := false) : TermElabM (Except String (Counts × Counts)) := withCurrHeartbeats do
  try
    let (_, m, _) ← lambdaPureOf n
    let P := progOfMap m
    let .ok _ := evalDecl P srcFuel n | return .error "no value of the source"
    let ours := countsP P n true
    let .ok b := ours | return .error "our run gives no counts"
    match ← stockProg P n sc with
    | .error e => return .error e
    | .ok (P1, shapes) => return do
      let C ← match compileAfter P1 shapes n with
        | .ok C => pure C | .error e => throw (toString e)
      return (← runC (NumAlloc.linkOwn { funcs := withCounters C.module.funcs }) n, b)
  catch e => return .error (← e.toMessageData.toString)

def logStock (ns : List Name) : TermElabM Unit := do
  let mut lines : Array String := #[]
  let mut same : Nat := 0
  let mut skip : Array String := #[]
  for n in ns do
    match ← pairStock n with
    | .ok (a, b) =>
      if a.allocs = b.allocs && a.updates = b.updates then same := same + 1
      else lines := lines.push s!"{n}\n  stock {a.show}\n  ours  {b.show}"
    | .error e => skip := skip.push s!"{n}: {e.take 80}"
  logInfo m!"{"\n".intercalate lines.toList}\nequal: {same}, different: {lines.size}, left out: {skip.size}\n{"\n".intercalate skip.toList}"

elab "stock_counts " i:num "/" k:num " [" ms:ident,* "]" : command => liftTermElabM do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for m in ms.getElems do
    let some idx := env.getModuleIdx? m.getId | throwError "{m.getId} is not imported"
    for n in env.header.moduleData[idx]!.constNames do
      if ← withCurrHeartbeats (isRoot n) then roots := roots.push n
  logStock ((roots.toList.zipIdx.filter fun q => q.2 % k.getNat == i.getNat).map (·.1))

elab "stock_counts_of " ids:ident* : command => liftTermElabM do
  logStock (← ids.toList.mapM fun (i : Ident) => realizeGlobalConstNoOverload i)

end PureVeirTest.ReuseJp
