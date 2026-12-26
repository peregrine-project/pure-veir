module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The join-point case of the code-level simulation

`jp j xs := b; k`: the block of `b` is emitted, and the continuation runs with `JpOK` for `j` (`sim_jp_cfg`); CertiRocq's `Efun` (`sim_case_fun`, `LLVM_sim_cases_call.v`), vacuous there because `llvm_restricted` lifts local functions.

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

theorem sim_case_jp {d : FunDecl .impure} {k : Code .impure} {ps : List RTy}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hΔ : Δ d.fvarId = some ps)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < ps.length), Γ d.params[j].fvarId = some ps[j])
    (ihb : CfgSim ctx T call R Pg K m₀ Δ Γ d.value) (ihk : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.jp d k) := by
  intro env hobj hjo ρ w
  refine sim_jp_cfg (Ek := EnvTy Γ) (Eb := EnvTy Γ) (fun l => hobj) (fun names => ?_) hjo hps hΔ ihk ihb
  refine envTy_foldVars (Γ := Γ) _ env.vars (fun e he => ?_) hobj
  obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
  simp only [List.getElem_zip, List.length_zip] at hjj ⊢
  exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)

end PureVeir.Proof
