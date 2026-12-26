module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The return case of the code-level simulation

`return x`: the register of `x` is the result (`sim_ret_cfg`); CertiRocq's `Ehalt` (`sim_case_halt`, `LLVM_sim_cases_read.v:657`).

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

theorem sim_case_ret (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {x : FVarId} (hx : Γ x = some rt) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.return x) := by
  have hret := H.ret
  intro env hobj _ ρ w
  exact sim_ret_cfg fun s t h => by
    have := hobj x s t h; rw [hx] at this; rw [hret]; exact (Option.some.inj this).symm

end PureVeir.Proof
