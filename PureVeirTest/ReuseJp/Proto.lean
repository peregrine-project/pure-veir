import PureVeirTest.BorrowRet.Count

/-!
# Reuse across join points: the prototype and its counts

The reset/reuse pass with a parameter `Rule`, and the counts of a run (`BorrowRet/Count.lean`) for each rule:

* `old`: join-point bodies are not entered;
* `paper`: Ullrich and de Moura's `S` and `D`: if the body of a join point has a constructor for the token, the token goes
  into the body and the code after the declaration stays as it is; otherwise the code after the declaration is searched;
* `both`: as `paper`, and a path of the code after the declaration that does not reach a join point with the token
  uses the token itself.

These are evaluations, not proofs.
-/

open Lean Meta Elab Command Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC PureVeir.Compiler.RCB
open PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeirTest.VeirCheck PureVeirTest.RcMain PureVeirTest.RcNumR.ModRuns PureVeirTest.BorrowRet

namespace PureVeirTest.ReuseJp

inductive Rule | old | paper | both
  deriving DecidableEq, Repr

/-- Whether code jumps to a join point of `B`. -/
partial def jumps (B : List FVarId) : Code .impure → Bool
  | .let _ k => jumps B k
  | .jp d k => jumps B d.value || jumps B k
  | .jmp j _ => B.contains j
  | .cases cs => cs.alts.any fun a => jumps B a.getCode
  | _ => false

/-- `S`: `B` has the join points whose body uses the token. -/
partial def sR (r : Rule) (w : FVarId) (n : Nat) (B : List FVarId) : Code .impure → Code .impure × Bool
  | .let d k =>
    match d.value with
    | .ctor ci args _ =>
      if ci.size == n && ci.usize == 0 && ci.ssize == 0 && ci.cidx < 245 && !jumps B k then
        (.let { d with value := .fap (reuseName ci.cidx n) (#[.fvar w] ++ args) } k, true)
      else let q := sR r w n B k; (.let d q.1, q.2)
    | _ => let q := sR r w n B k; (.let d q.1, q.2)
  | .jp d k =>
    match r with
    | .old => let q := sR r w n B k; (.jp d q.1, q.2)
    | .paper =>
      let b := sR r w n B d.value
      if b.2 then (.jp (funWith d b.1) k, true) else let q := sR r w n B k; (.jp d q.1, q.2)
    | .both =>
      let b := sR r w n B d.value
      let q := sR r w n (if b.2 || jumps B d.value then d.fvarId :: B else B) k
      (.jp (funWith d b.1) q.1, b.2 || q.2)
  | .cases cs =>
    let rs := cs.alts.map fun a => (altWith a (sR r w n B a.getCode).1, (sR r w n B a.getCode).2)
    (.cases (cs.updateAlts (rs.map (·.1))), rs.any (·.2))
  | c => (c, false)

def tryR (r : Rule) (z : FVarId) (n : Nat) (c : Code .impure) : Code .impure :=
  let w : FVarId := ⟨.str z.name "rcbw"⟩
  let (c', found) := sR r w n [] c
  if found then
    .let { fvarId := w, binderName := `w, type := objTy, value := .fap (resetName n) #[.fvar z] } c'
  else c

/-- `D`. -/
partial def dR (r : Rule) (z : FVarId) (n : Nat) (J : FVarId → List FVarId) : Code .impure → Code .impure
  | .let d k =>
    if takes z d.value then .let d k
    else if (letVars d.value).contains z || (fv J k).contains z then .let d (dR r z n J k)
    else tryR r z n (.let d k)
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    let J' := fun j => if j == d.fvarId then b else J j
    if b.contains z then
      if r == .old then .jp d k else .jp (funWith d (dR r z n J d.value)) (dR r z n J' k)
    else if r != .old && !(fv J' k).contains z then tryR r z n (.jp d k)
    else .jp d (dR r z n J' k)
  | .cases cs =>
    if r != .old && !(fv J (.cases cs)).contains z then tryR r z n (.cases cs)
    else .cases (cs.updateAlts (cs.alts.map fun a => altWith a (dR r z n J a.getCode)))
  | c => if (fv J c).contains z then c else tryR r z n c

partial def codeR (r : Rule) (isObj : FVarId → Bool) (J : FVarId → List FVarId) : Code .impure → Code .impure
  | .let d k => .let d (codeR r isObj J k)
  | .jp d k =>
    let b := (fv J d.value).filter fun x => !(d.params.toList.any (·.fvarId == x))
    .jp (funWith d (codeR r isObj J d.value)) (codeR r isObj (fun j => if j == d.fvarId then b else J j) k)
  | .cases cs =>
    .cases (cs.updateAlts (cs.alts.map fun a =>
      let c := codeR r isObj J a.getCode
      altWith a (match altObjSize a with
        | some n => if isObj cs.discr then dR r cs.discr n J c else c
        | none => c)))
  | c => c

/-- `rrProg` with the rule `r`. -/
def progR (r : Rule) (P : IProg) (roots : List Name) : IProg × List (Nat × Option Nat) :=
  let fs := reach P roots
  let tab : Std.HashMap Name (Decl .impure) := fs.foldl (fun m f => match P.decl? f with
    | some d => m.insert f (match d.value with
      | .code b => { d with value := .code (codeR r (declCtx P d).isObj (fun _ => []) b) }
      | .extern _ => d)
    | none => m) {}
  let dec1 (f : Name) : Option (Decl .impure) := match tab[f]? with | some d => some d | none => P.decl? f
  let P1 : IProg := { P with decl? := dec1 }
  let shapes := (fs.flatMap fun f => match bodyOf P1 f with
    | some (_, b) => rrShapes b
    | none => []).eraseDups
  let extra := shapes.map fun
    | (n, none) => rrDecl (resetName n) 1
    | (n, some t) => rrDecl (reuseName t n) (n + 1)
  ({ P with decl? := fun f => match dec1 f with
      | some d => some d
      | none => extra.find? (·.name == f) }, shapes)

/-- `compileProgRCBR` (with reuse and masks, the counting build) with the rule `r`. -/
def compileR (r : Rule) (P : IProg) (roots : List Name) : Except CompileError Compiled := do
  let (P1, shapes) := progR r P roots
  let keep := shapes.map fun
    | (n, none) => resetName n
    | (n, some t) => reuseName t n
  let S := inferBorrow P1 (roots ++ keep) true
  let P2 := rcProgB P1 S true true
  let (P3, mshapes) := rmProg P2 (reach P1 (roots ++ keep))
  let C ← compileProg P3 roots false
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

def countsR (r : Rule) (P : IProg) (root : Name) : Except String Counts := do
  let C ← match compileR r P [root] with
    | .ok C => pure C | .error e => throw (toString e)
  runC (NumAlloc.linkOwn { funcs := withCounters C.module.funcs }) root

/-- The counts of `n` for the three rules; programs with arrays are left out. -/
def cmp (n : Name) : TermElabM (Except String (Counts × Counts × Counts)) := withCurrHeartbeats do
  try
    let (_, m, _) ← lambdaPureOf n
    let P := progOfMap m
    match evalDecl P srcFuel n with
    | .ok _ => return do return (← countsR .old P n, ← countsR .paper P n, ← countsR .both P n)
    | _ => return .error "no value of the source"
  catch e => return .error (← e.toMessageData.toString)

def logCmp (ns : List Name) : TermElabM Unit := do
  let mut lines : Array String := #[]
  let mut same : Nat := 0
  let mut skip : Array String := #[]
  for n in ns do
    match ← cmp n with
    | .ok (a, b, c) =>
      if a = b ∧ b = c then same := same + 1
      else lines := lines.push s!"{n}\n  old   {a.show}\n  paper {b.show}\n  both  {c.show}"
    | .error e => skip := skip.push s!"{n}: {e.take 60}"
  logInfo m!"{"\n".intercalate lines.toList}\nequal for the three rules: {same}\nleft out {skip.size}:\n{"\n".intercalate skip.toList}"

/-- `jp_counts i/k [M, …]`: as `rc_counts`. -/
elab "jp_counts " i:num "/" k:num " [" ms:ident,* "]" : command => liftTermElabM do
  let env ← getEnv
  let mut roots : Array Name := #[]
  for m in ms.getElems do
    let some idx := env.getModuleIdx? m.getId | throwError "{m.getId} is not imported"
    for n in env.header.moduleData[idx]!.constNames do
      if ← withCurrHeartbeats (isRoot n) then roots := roots.push n
  logCmp ((roots.toList.zipIdx.filter fun q => q.2 % k.getNat == i.getNat).map (·.1))

/-- `jp_counts_of n …`: the same for the programs `n …`. -/
elab "jp_counts_of " ids:ident* : command => liftTermElabM do
  logCmp (← ids.toList.mapM fun (i : Ident) => realizeGlobalConstNoOverload i)

end PureVeirTest.ReuseJp
