module

public import PureVeir.Proof.SimCfgCases.CasesBit
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The case on an object of the code-level simulation

`cases x` on an object: the tag byte selects the alternative (`objCases_spec`), or, with the flag
`bitTag` of the context, the low bit of the pointer (`objCasesBit_spec`); CertiRocq's `Ecase`
(`sim_case_case`, `LLVM_sim_cases_read.v:941`).

The case is stated as an implication between `CfgSim` instances, its premise the simulation of
the sub-codes (the induction hypothesis), as the case lemmas of CertiRocq's
`LLVM_sim_cases_*.v`. The proof is `sim_case_casesB` (`CasesBit.lean`), whose extra premise for the
flag on is the clause of `SrcOK` for `cases`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {rcOn : Bool} {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {R : RtCtx}
  {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy} {K : Nat} {m₀ : MemoryState}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

theorem sim_case_cases (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {cs : Cases .impure} (hΓd : Γ cs.discr = some .obj)
    (hnS : cs.typeName ∉ scalarTypeNames)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 250)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), CfgSim ctx T call R Pg K m₀ Δ Γ cs.alts[j].getCode) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.cases cs) := by
  intro env hobj hjo ρ w
  refine CTriple.conseq (sim_case_casesB H hΓd hnS hw hobj fun j h => ih j h env hobj hjo ρ w) ?_
    (fun _ _ h => h)
  intro bs n regs m hp
  refine ⟨hp, fun hb v hv => ?_⟩
  obtain ⟨-, -, -, -, ⟨kf, -, hsrc, hdisc⟩, -⟩ := hp
  obtain ⟨kf', -, -, -, rfl, -⟩ := evalCode_cases_inv hsrc
  simp only [SrcOK] at hdisc
  cases hK : bitPlanIf R.bitTag .obj cs with
  | none => exact absurd hK hb
  | some K =>
    obtain ⟨h1, h2⟩ := bitPlanIf_some hK
    exact hdisc.1 h1 (by rw [h2]; simp) v hv

end PureVeir.Proof
