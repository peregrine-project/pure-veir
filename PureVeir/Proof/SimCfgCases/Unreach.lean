module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The unreachable case of the code-level simulation

`unreach`: the precondition is unsatisfiable (λpure's run of `unreach` fails, `sim_unreach_cfg`); CertiRocq has no such construct (its `Eprim` case is vacuous by `body_ok`).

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

theorem sim_case_unreach (e : Expr) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.unreach e) := by
  intro env _ _ ρ w; exact sim_unreach_cfg e

end PureVeir.Proof
