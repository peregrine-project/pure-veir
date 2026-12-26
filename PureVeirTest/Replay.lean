import Lean
import PureVeir

/-!
# Replay of the compiler up to `toImpure`

Ported from `proof/LcnfProof/Test/PassDiff.lean` (and the option `lcnfCheck.perturb` of
`Test/Check.lean`, `fixedNat?` of `Test/CheckMono.lean`) of lean-to-lambdabox
(Lean v4.35.0): only what `#lcnf_check_impure` uses, namely the snapshots
of the pipeline (`Snap`, `runPass`, `runGroup`), the dependency groups (`depGroups`), the cache
resets (`resetSpecCache`, `resetClosedTermCache`) and the diagnostic result type `DRes`. The
per-pass comparison with the pure semantics (`#lcnf_passdiff`) is not ported.

The replay follows `Lean.Compiler.LCNF.PassManager.run` (`Compiler/LCNF/Main.lean`): for each
mutual group, `toDecl` on the names that `shouldGenerateCode` accepts, `markRecDecls`, then the
passes of `getPassManager`: `basePasses` and `monoPasses` on the group, `splitScc`, and
`monoPassesNoLambda` on each SCC in turn, up to the first pass with impure output (`toImpure`).
-/

open Lean Meta Elab Command Lean.Compiler.LCNF

namespace PureVeirTest

register_option lcnfCheck.perturb : Bool := {
  defValue := false
  descr := "#lcnf_check_impure: interpret Nat.add as a + b + 1 (a negative control)"
}

/-- The number of a native fixed-width or `Char` value, if `e` is one. -/
def fixedNat? (e : Expr) : MetaM (Option Nat) := do
  let .const c _ := e.getAppFn | return none
  if !(c.getPrefix ∈ [`UInt8, `UInt16, `UInt32, `UInt64, `USize, `Char, `OfNat]) then return none
  let some a := e.getAppArgs.back? | return none
  let a ← whnfR a
  if let some k := a.nat? <|> a.rawNatLit? then return some k
  -- `UInt8.ofNatLT n h` and the like: the number is the first explicit argument
  return e.getAppArgs.findSome? fun a => a.nat? <|> a.rawNatLit?

end PureVeirTest

namespace PureVeirTest.PassDiff

/-- The declarations of all groups after one pass. `decls = none` for an impure output. -/
structure Snap where
  pass : Name
  occ : Nat
  phase : Phase
  decls : Option (Array (Decl .pure))
  /-- The environment after the pass: it holds the declarations that a pass saves without
  returning them (the closed terms of `extractClosed`, the specializations of `specialize`). -/
  env : Environment
  /-- The impure declarations of the output, for a pass whose output is impure (`toImpure`). -/
  imp : Array (Decl .impure)

def pureDecls : (pu : Purity) × Array (Decl pu) → Option (Array (Decl .pure))
  | ⟨.pure, ds⟩ => some ds
  | ⟨.impure, _⟩ => none

def runPass (pass : Pass) (state : (pu : Purity) × Array (Decl pu)) :
    CompilerM ((pu : Purity) × Array (Decl pu)) := do
  checkSystem "LCNF compiler"
  let decls ← withPhase pass.phase do
    state.fst.withAssertPurity pass.phase.toPurity fun h => do
      pass.run (h ▸ state.snd)
  pure ⟨_, decls⟩

/-- Replay the pipeline on one group: the snapshots after `toDecl` and after each pass. -/
def runGroup (names : Array Name) : CompilerM (Array Snap) := do
  let names ← names.filterM (shouldGenerateCode ·)
  if names.isEmpty then return #[]
  let decls ← names.mapM toDecl
  let decls := markRecDecls decls
  let manager ← getPassManager
  let mut snaps : Array Snap := #[⟨`toLCNF, 0, .base, some decls, ← getEnv, #[]⟩]
  let mut state : (pu : Purity) × Array (Decl pu) := ⟨.pure, decls⟩
  for pass in manager.basePasses ++ manager.monoPasses do
    state ← runPass pass state
    snaps := snaps.push ⟨pass.name, pass.occurrence, pass.phaseOut, pureDecls state, ← getEnv, #[]⟩
  let some monoDecls := pureDecls state | throwError "#lcnf_passdiff: impure before splitScc"
  let sccs ← withPhase .mono <| splitScc monoDecls
  -- `monoPassesNoLambda` on each SCC in turn, as the compiler does; snapshot `j` holds every SCC
  -- after pass `j`.
  let passes := manager.monoPassesNoLambda
  let mut perPass : Array (Array (Decl .pure)) := passes.map fun _ => #[]
  let mut impure : Array Bool := passes.map fun _ => false
  let mut impPerPass : Array (Array (Decl .impure)) := passes.map fun _ => #[]
  let env0 ← getEnv
  let mut envs : Array Environment := passes.map fun _ => env0
  for scc in sccs do
    let mut st : (pu : Purity) × Array (Decl pu) := ⟨.pure, scc⟩
    for h : j in [0:passes.size] do
      st ← runPass passes[j] st
      envs := envs.set! j (← getEnv)
      match pureDecls st with
      | some ds => perPass := perPass.modify j (· ++ ds)
      | none =>
        impure := impure.set! j true
        if let ⟨.impure, ds⟩ := st then impPerPass := impPerPass.modify j (· ++ ds)
      if impure[j]! then break
  for h : j in [0:passes.size] do
    let p := passes[j]
    snaps := snaps.push ⟨p.name, p.occurrence, p.phaseOut,
      if impure[j]! || p.phaseOut == .impure then none else some perPass[j]!, envs[j]?.getD env0,
      impPerPass[j]!⟩
    if p.phaseOut == .impure then break
  return snaps

/-- The mutual group of a declaration, as passed to `compileDecls`. -/
def groupOf (n : Name) : CoreM (Array Name) := do
  match (← getEnv).find? n with
  | some (.defnInfo d) => return d.all.toArray
  | some (.opaqueInfo d) => return d.all.toArray
  | _ => return #[n]

/-- A declaration of the test programs: in the current module, or in an imported module that is
not part of Lean (`Init`, `Std`, `Lean`, `Lake`). -/
def isUserDecl (env : Environment) (c : Name) : Bool :=
  match env.getModuleIdxFor? c with
  | none => true
  | some i => !([`Init, `Std, `Lean, `Lake].contains (env.header.moduleNames[i.toNat]!.getRoot))

/-- The groups of the test programs that `root` depends on, dependencies first, `root` last. -/
partial def depGroups (root : Name) : CoreM (Array (Array Name)) := do
  let env ← getEnv
  let rec visit (n : Name) (st : NameSet × Array (Array Name)) :
      CoreM (NameSet × Array (Array Name)) := do
    let n := (Compiler.isUnsafeRecName? n).getD n
    if st.1.contains n then return st
    let grp ← groupOf n
    let mut st := (grp.foldl (·.insert ·) st.1, st.2)
    for m in grp do
      let some info ← getDeclInfo? m | continue
      let some v := info.value? (allowOpaque := true) | continue
      for c in v.getUsedConstants do
        if isUserDecl env c then
          if (← shouldGenerateCode c) then st ← visit c st
    return (st.1, st.2.push grp)
  return (← visit root ({}, #[])).2

/-- Whether `d` is a specialization made at one of the declarations `ns` (its name contains
`._at_.n.` for some `n` in `ns`). -/
def specAt (ns : Array Name) (d : Name) : Bool :=
  let s := d.toString
  ns.any fun n => (s.splitOn s!"._at_.{n}.").length > 1

/-- Remove from the specialization cache the specializations made at the declarations `ns`, whether
they were added by the current module or by an imported one, so that the replay creates them
again; the other entries are kept, as in the original compilation. With `allLocal`, every entry of
the current module is removed (used only to reproduce G3 of `PassDiffGaps.lean`). -/
unsafe def resetSpecCache (ns : Array Name) (allLocal : Bool := false) : CoreM Unit := do
  let n := Name.mkNum `_private.Lean.Compiler.LCNF.Specialize 0 ++
    `Lean.Compiler.LCNF.Specialize.specCacheExt
  let ext ← evalConst (SimplePersistentEnvExtension Specialize.CacheEntry Specialize.Cache) n
  modifyEnv fun env => ext.modifyState env fun s =>
    { s with map₁ := s.map₁.filter fun _ d => !specAt ns d
             map₂ := if allLocal then {} else
               s.map₂.foldl (fun m k d => if specAt ns d then m else m.insert k d) {} }

/-- Remove from the closed-term cache of `extractClosed` (a non-persistent extension, so it holds
only the closed terms of the current module) the terms extracted from the declarations `ns`, so
that the replay extracts them again. Without this, the replay reuses the cached names of the
original compilation while it numbers its new closed terms from `_closed_0` again, and the two
sets of names collide. -/
def resetClosedTermCache (ns : Array Name) : CoreM Unit := do
  let from? (c : Name) : Bool := ns.contains c.getPrefix || specAt ns c.getPrefix
  modifyEnv fun env => closedTermCacheExt.modifyState env fun s =>
    { map := s.map.foldl (fun m e c => if from? c then m else m.insert e c) {}
      constNames := s.constNames.foldl (fun m c => if from? c then m else m.insert c) {}
      revExprs := s.revExprs.filter fun e => !((s.map.find? e).map from? |>.getD false) }

/-- Results with a description of a stuck evaluation, for the diagnostic copy of the interpreter. -/
inductive DRes (α : Type) where
  | ok (a : α)
  | stuck (why : String)
  | timeout

instance : Monad DRes where
  pure := .ok
  bind r f := match r with | .ok a => f a | .stuck w => .stuck w | .timeout => .timeout

def DRes.ofOption {α} (why : String) : Option α → DRes α
  | some a => .ok a
  | none => .stuck why

end PureVeirTest.PassDiff
