module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The jump case of the code-level simulation

`jmp j ys`: a branch to the block of the join point `j` with the registers of `ys` (`sim_jmp_cfg`); in CertiRocq a join point is a local function, so its jump is a case of `Eapp`.

The case is stated as an implication between `CfgSim` instances, its premise the simulation of
the sub-codes (the induction hypothesis), as the case lemmas of CertiRocq's
`LLVM_sim_cases_*.v`. The proof is the case of the induction of `sim_cfgB`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {rcOn : Bool} {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {R : RtCtx}
  {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy} {K : Nat} {m₀ : MemoryState}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

theorem sim_case_jmp {j : FVarId} {args : Array (Arg .impure)}
    (hargs : ∀ ps, Δ j = some ps → ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.jmp j args) := by
  intro env hobj hjo ρ w
  exact sim_jmp_cfg fun l ps hl p hp => (hargs ps (hjo j l ps hl) p hp).toEnv hobj

end PureVeir.Proof
