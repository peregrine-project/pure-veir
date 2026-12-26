module

public import Lean
public import PureVeir.Semantics.Builtins

/-!
# The `toImpure`-stage program of an environment

The compiler stores the impure code of a declaration (`impureExt`) only after all the impure
passes (reset/reuse, boxing, reference counting), so the `toImpure` output must be recomputed. For
the declarations of the test programs, `LcnfProof.PassDiff.runGroup` replays the pipeline up to
`toImpure`; this file closes the result under references: every name that the code calls (`fap`)
or partially applies (`pap`) and that has no builtin gets the `toImpure` output of its stored
mono-phase declaration (`monoExt`, which is saved by `saveMono`, the pass just before `toImpure`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir.Impure

/-- The global names that a piece of impure code calls or partially applies. -/
partial def codeRefs (acc : NameSet) : Code .impure → NameSet
  | .let d k =>
    let acc := match d.value with
      | .fap f _ _ | .pap f _ _ => acc.insert f
      | _ => acc
    codeRefs acc k
  | .jp d k => codeRefs (codeRefs acc d.value) k
  | .cases c => c.alts.foldl (fun acc a => codeRefs acc a.getCode) acc
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ | .oset _ _ _ k _ | .setTag _ _ k _
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ | .del _ k _ => codeRefs acc k
  | _ => acc

def declRefs (d : Decl .impure) : NameSet :=
  match d.value with
  | .code c => codeRefs {} c
  | .extern _ => {}

/-- The pass `toImpure` on one mono declaration (`Decl.toImpure` is private to its module). -/
def toImpureDecl (d : Decl .pure) : CompilerM (Array (Decl .impure)) := do
  let ds ← withPhase toImpure.phase do
    Purity.pure.withAssertPurity toImpure.phase.toPurity fun h => toImpure.run (h ▸ #[d])
  let r : (pu : Purity) × Array (Decl pu) := ⟨_, ds⟩
  match r with
  | ⟨.impure, ds⟩ => pure ds
  | ⟨.pure, _⟩ => throwError "toImpure: the output is not impure"

/-- The `toImpure` output of the stored mono-phase declarations that `roots` reach, together with
`roots`, in the environment `env` (the environment of the replay after `toImpure`). Names without
a mono declaration (externs implemented natively) are left out; `failed` lists the names whose
`toImpure` throws. -/
def closeProgram (env : Environment) (roots : Array (Decl .impure)) (perturb : Bool := false) :
    CoreM (NameMap (Decl .impure) × Array Name) := withoutModifyingEnv do
  setEnv env
  let mut m : NameMap (Decl .impure) := roots.foldl (fun m d => m.insert d.name d) {}
  let mut work : Array Name := roots.foldl (fun w d => w ++ (declRefs d).toArray) #[]
  let mut failed : Array Name := #[]
  while h : work.size > 0 do
    let c := work.back
    work := work.pop
    if m.contains c || failed.contains c || (impurePrims perturb c).isSome then continue
    let some d := getDeclCore? env monoExt c | continue
    try
      for d' in ← (toImpureDecl d).run (phase := .mono) do
        m := m.insert d'.name d'
        work := work ++ (declRefs d').toArray
    catch _ => failed := failed.push c
  return (m, failed)

/-- The impure program of a map of declarations. -/
def progOfMap (m : NameMap (Decl .impure)) (perturb : Bool := false) : IProg where
  decl? n := if (impurePrims false n).isSome then none else m.find? n
  prim? := impurePrims perturb

end PureVeir.Impure
