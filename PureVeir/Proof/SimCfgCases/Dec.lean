module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The `dec` case of the code-level simulation

`dec x`: a call of `pg_dec` on the register of `x`, extending the heap (`RCNop`), then the continuation; no case of CertiRocq's source.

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

theorem sim_case_dec (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {x : FVarId} {N : Nat} {c p : Bool} {o : Option Nat}
    {k : Code .impure} {hh : Purity.impure = .impure} (hon : rcOn = true) (hx : Γ x = some .obj)
    (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.dec x N c p o k hh) := by
  have hrc := H.rc
  intro env hobj hjo ρ w
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q, t⟩ := st
  have ht : t = .obj := by
    have := hobj x q t hst; rw [hx] at this; exact (Option.some.inj this).symm
  subst ht
  refine sim_rc_cfg (hrc hon).dec hst (fun kf hkf hsrc => ?_) (ih env hobj hjo ρ w)
  match kf, hkf, hsrc with
  | kf' + 1, hkf, hsrc =>
    simp only [evalCode] at hkf
    simp only [SrcOK] at hsrc
    exact ⟨kf', rfl, hkf, hsrc⟩

end PureVeir.Proof
