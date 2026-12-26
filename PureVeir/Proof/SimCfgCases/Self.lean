module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The self tail call of the code-level simulation

`let x := self ys; return x` in loop mode: a branch to the loop header with the registers of `ys` (`sim_self_cfg`); CertiRocq's `Eapp` in tail position (`sim_case_app`, `LLVM_sim_cases_call.v`).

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

theorem sim_case_self (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {d : LetDecl .impure} {s : Name} {ps : List RTy}
    {args : Array (Arg .impure)} (hsl' : sl = some (s, ps)) (hval : d.value = .fap s args)
    (hn : args.size = ps.length) (hargs : ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d (.return d.fvarId)) := by
  have hsl := H.loop
  intro env hobj _ ρ w
  obtain ⟨hs, hlp, hln⟩ := hsl s ps hsl'
  obtain ⟨loop, hloop⟩ := Option.isSome_iff_exists.mp hlp
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x loop' heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hval', hkx, hlp'⟩ := heq
    rw [hval] at hval'; cases hval'
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hf, hx⟩, hlen⟩ := hcond
      cases hkx
      exact sim_self_cfg (fun p hp => (hargs p (by rw [← hln]; exact hp)).toEnv hobj) hval hf hx hlen hlp'
    · rename_i hcond
      cases hkx
      exfalso; apply hcond
      simp [hs, hn, hln]
  · rename_i hne
    exfalso
    exact hne _ _ _ _ _ (by rw [hval, hloop])

end PureVeir.Proof
