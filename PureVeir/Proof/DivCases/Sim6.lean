module

public import PureVeir.Proof.DivCases.FvarND
public import PureVeir.Proof.DivCases.CasesD
public import PureVeir.Proof.DivCases.Sim

/-!
# The divergence simulation

`DivCasesOpen` (`DivCases/Sim.lean`, the divergence development) has one field per constructor of `CodeOKB`
whose case lemma the divergence development did not prove. This file proves them all:

* `letLit`, `letUproj`, `letSproj`, `letFapT` (`DivCases/LetTerm.lean`);
* `cases`, `casesU` (`DivCases/CasesD.lean`);
* `let` (`DivCases/LetObj.lean` for the values that end on every environment and the calls of
  object declarations, `DivCases/LetCtor.lean` for the constructors with fields,
  `DivCases/PapD.lean` for the partial applications, `DivCases/FvarD.lean` and
  `DivCases/FvarND.lean` for the applications of a variable under the two protocols);
* `init` (`DivCases/InitD.lean`), `inc`, `dec` (`DivCases/RCD.lean`).

`divCasesOpen : DivCasesOpen`, and the divergence simulation `sim_cfg_div : SimCfgDivStatement`
by the induction `sim_cfg_div_of` (CertiRocq's `sim_exp`, `LLVM_sim_exp.v`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The case lemmas of the divergence simulation**, one per constructor of `CodeOKB` that the divergence development left open. -/
theorem divCasesOpen : DivCasesOpen where
  «let» := fun H => fun hv hla hty hΓx ih => sim_div_case_let_of H hv hla hty hΓx ih
    (fun _ _ hval h1 h2 h3 h4 => sim_div_case_letCtor H hval h1 h2 h3 h4 hla hty hΓx ih)
    (fun _ _ hval => sim_div_case_letFvar H hval hla hty hΓx ih)
    (fun _ _ _ hval hsig hlt => sim_div_case_letPap H hval hsig hlt hla hty hΓx ih)
  letLit := fun _ => sim_div_case_letLit
  letUproj := fun H => sim_div_case_letUproj H
  letSproj := fun H => sim_div_case_letSproj H
  init := fun H => sim_div_case_init H
  letFapT := fun H => sim_div_case_letFapT H
  inc := fun H => sim_div_case_inc H
  dec := fun H => sim_div_case_dec H
  cases := fun H => sim_div_case_cases H
  casesU := fun _ => fun hΓd _ hw ih => sim_div_case_casesU hΓd hw ih

/-- **The divergence simulation of the generated code** (the dual of pure-veir's
`SimCfgStatement`): for every instance of `CfgHypD` and every derivation of `CodeOKB`, the blocks
of the generated code do not return from a state whose λpure run does not end. -/
theorem sim_cfg_div : SimCfgDivStatement :=
  sim_cfg_div_of divCasesOpen

/-! ## The clauses of `CfgHypD` added by the divergence development are satisfiable -/

/-- An oracle that returns one value meets `RCOne`. -/
theorem rcOne_single : RCOne (fun _ _ m => .ok (m, #[.int 64 (.val 0)])) := by
  intro f _ a m m' rs h
  cases h
  rfl

/-- An oracle that diverges (`ub none`) on every call meets `ApplyDivM` under both protocols. -/
theorem applyDivM_ub (b : Bool) (R : RtCtx) (Pg : IProg) :
    ApplyDivM b R Pg (fun _ _ _ => .ub none) := by
  cases b
  · intro m g us u c x _ _ _ _; exact .inl rfl
  · intro m v vs c xs _ _ _ _ _; exact .inl rfl

/-- A program without declarations meets `CloGlobals`. -/
theorem cloGlobals_noDecls (R : RtCtx) (m₀ : MemoryState) :
    CloGlobals R ⟨fun _ => none, fun _ => none⟩ m₀ := by
  intro f d h
  exact absurd h.1 (by simp)

end PureVeir.Proof
