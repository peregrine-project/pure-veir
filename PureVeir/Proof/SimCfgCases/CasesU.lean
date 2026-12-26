module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The case on a scalar of the code-level simulation

`cases x` on a scalar of width `w`: a `switch` on the register (`casesTail_spec`); CertiRocq's `Ecase` on an unboxed constructor (`sim_case_case`).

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

theorem sim_case_casesU {cs : Cases .impure} {wd : Nat} (hΓd : Γ cs.discr = some (.u wd))
    (_hS : cs.typeName ∈ scalarTypeNames)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ wd)
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), CfgSim ctx T call R Pg K m₀ Δ Γ cs.alts[j].getCode) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.cases cs) := by
  intro env hobj hjo ρ w
  rw [genCode_casesB]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  have ht : t = .u wd := by
    have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
  subst ht
  refine CTriple.conseq (casesTail_spec (fun c => genCode env c R.bitTag) cs p wd hw
    (fun code => CPre R Pg K ctx T call m₀ env ρ code w) (CodePostR R ctx.selfRet m₀ w)
    (fun j h => ih j h env hobj hjo ρ w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hvs, hnb, hinv, hext, ⟨kf, hkf, hsrc, hdisc⟩, hjp, hlp⟩
  obtain ⟨kf', v, tg, code, rfl, hv, htg, halt, hcode⟩ := evalCode_cases_inv hsrc
  simp only [SrcOK] at hdisc
  obtain ⟨-, hctor, hdalt⟩ := hdisc
  have hnum : (∃ i os sc, v = .ctor i os sc) ∨ ∃ kk, v = .num kk := tagOf_some htg
  have hfc : IVal.FirstClass v := by
    rcases hnum with ⟨i, os, sc, rfl⟩ | ⟨kk, rfl⟩ <;> trivial
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv hfc) hfc
  rw [hst] at hs; cases hs
  rcases hnum with ⟨i, os, sc, rfl⟩ | ⟨kk, rfl⟩
  · exact (rv_u_ctor hrel).elim
  · obtain ⟨b, rfl, hb⟩ := rv_u_num hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    refine ⟨b, Regs.int_of hr, code, by rw [hb]; exact halt, fun n' hn' => ?_⟩
    exact ⟨hvs, hnb.mono hn', hinv, hext,
      ⟨kf', by omega, hcode, hdalt _ _ (by simp [hv, tagOf]) halt⟩,
      hjp.mono hn' (AgreeBelow.refl _ _) (Extends.refl m), hlp⟩

end PureVeir.Proof
