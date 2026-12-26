module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The `inc` case of the code-level simulation

`inc x n`: `n` calls of `pg_inc` on the register of `x`, each extending the heap (`RCNop`), then the continuation; no case of CertiRocq's source (no reference counting).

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

theorem sim_case_inc (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {x : FVarId} {N : Nat} {c p : Bool} {k : Code .impure}
    {hh : Purity.impure = .impure} (hon : rcOn = true) (hx : Γ x = some .obj)
    (hm : (!c && p) = false) (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.inc x N c p k hh) := by
  have hrc := H.rc
  intro env hobj hjo ρ w
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q, t⟩ := st
  have ht : t = .obj := by
    have := hobj x q t hst; rw [hx] at this; exact (Option.some.inj this).symm
  subst ht
  simp only [hm, Bool.false_eq_true, ite_false]
  refine sim_rc_cfg (hrc hon).inc hst (fun kf hkf hsrc => ?_) (ih env hobj hjo ρ w)
  match kf, hkf, hsrc with
  | kf' + 1, hkf, hsrc =>
    simp only [evalCode] at hkf
    simp only [SrcOK] at hsrc
    exact ⟨kf', rfl, hkf, hsrc⟩

end PureVeir.Proof
