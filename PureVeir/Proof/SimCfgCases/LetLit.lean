module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The fixed-width literal of the code-level simulation

`let x := n` at a scalar binder `uN`: a constant in a register (`sim_lit_uint`); CertiRocq's `Eprim_val` (`sim_case_prim_val`, `LLVM_sim_cases_read.v:759`).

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

theorem sim_case_letLit {d : LetDecl .impure} {k : Code .impure} {l : LitValue} {kk wd : Nat}
    (hval : d.value = .lit l) (hlit : litUInt l = some (kk, wd)) (hty : rtyOf d.type = .ok (.u wd))
    (hΓx : Γ d.fvarId = some (.u wd)) (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d k) := by
  intro env hobj hjo ρ w
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
        CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧
        i.2.2.2.1 < K ∧ evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
        evalCode Pg i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k = .ok w ∧
        SrcOK R Pg ctx.self i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k)
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
      have hlet := sim_lit_uint (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg) (kf := kf')
        (ρ := fcEnv ρ) (env := env) (w' := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) hlit
      rw [← hval] at hlet
      let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
        Extends m₀ m₁ ∧ JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
        LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
        evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧ SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k ∧
        IVal.FirstClass v
      refine CTriple.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ (.u wd) v r n regs m ∧ Φ bs)
        (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
      · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hl, hk', hd⟩
        have hfc : IVal.FirstClass v := by
          rw [hval] at hl; have := evalLet_lit hl; subst this; cases l <;> trivial
        refine ⟨⟨rfl, rfl, rfl, hvs, hinv, ?_⟩, hvs, hnb, hext, hjp, hlp, hkK, hk', hd, hfc⟩
        rw [hval] at hl ⊢
        rw [evalLet_fc (by trivial)]; exact hl
      · split
        all_goals
          refine CTriple.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo) ((d.fvarId, v) :: ρ) w) ?_ (fun _ _ h => h)
          rintro bs n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hext₀, hjp,
            hlp, hkK, hk', hd, hfc⟩
          refine ⟨?_, ?_, hinv, hext₀.trans hext, ⟨kf', by omega, hk', hd⟩,
            (hjp.mono hle hagree hext).cons rfl hfc, hlp⟩
          · have := varState_let hvs hnb hext hagree hr hrel (x := d.fvarId)
            rw [fcEnv_cons_fc hfc]
            unfold VarState at this ⊢; exact this
          · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := .u wd)
            unfold NamesBelow at this ⊢; exact this
    · rintro bs n r m hp
      obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hdisc⟩, -⟩ := id hp
      obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
      simp only [SrcOK] at hdisc
      exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hl, hk',
        hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩

end PureVeir.Proof
