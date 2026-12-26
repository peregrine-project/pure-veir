module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The call of a declaration of the code-level simulation

`let x := f ys` for a callee of any parameter and result representations (`SigT`): the callee meets `CallSpecT` below the bound `K` (`sim_fapT`), then the continuation; CertiRocq's `Eletapp` (`sim_case_letapp`, `LLVM_sim_cases_call.v`). The call's own simulation is the knot's declaration case (lean-to-lambdabox `Middle/Contract/SimCaseDecl.lean`).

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

theorem sim_case_fap (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {args : Array (Arg .impure)} {dd : Decl .impure} {ps : List RTy} {rt' : RTy}
    (hval : d.value = .fap f args) (hsig : FSig Pg f dd ps rt') (hn : args.size = ps.length)
    (hargs : ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) (hty : rtyOf d.type = .ok rt')
    (hΓx : Γ d.fvarId = some rt') (hfne : ∀ s pps, sl = some (s, pps) → f ≠ s)
    (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d k) := by
  have hctx := H.prog
  have hcsT := H.csT
  have hsl := H.loop
  have hsl0 := H.noLoop
  intro env hobj hjo ρ w
  have good : ∀ (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) (kf' : Nat) (v : IVal),
      (∀ j, j < kf' → CallSpecT R Pg call f ps rt' j) →
      CTriple ctx T call (genLet env d.value rt' >>= fun r =>
        genCode (match d.value with
          | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, rt')) env.jps
              (env.ctors.insert d.fvarId i.name)
          | _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, rt')) env.jps env.ctors) k R.bitTag)
        (fun bs n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧
          CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧ kf' < K ∧ LetFC ρ d.value ∧
          evalLet Pg kf' ρ d.value = .ok v ∧
          evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧
          SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k) (CodePostR R ctx.selfRet m₀ w) := by
    intro n₀ regs₀ m₁ kf' v hcs'
    have hlet := sim_fapT (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg) (kf := kf')
      (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁)
      (f := f) (args := args) (d := dd) (ps := ps) (rt := rt')
      (fun p hp => (hargs p hp).toEnv hobj) hctx hsig hn hcs'
    rw [← hval] at hlet
    let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧
      NamesBelow env n₀ ∧ Extends m₀ m₁ ∧
      JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
      LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
      evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧
      SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k
    refine CTriple.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ rt' v r n regs m ∧ Φ bs)
      (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
    · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hlfc, hl, hk', hd⟩
      refine ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hlfc]; exact hl⟩, hnb,
        fcEnv_rhoFC ρ⟩, hvs, hnb, hext, hjp, hlp, hkK, hk', hd⟩
    · split
      all_goals
        refine CTriple.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo)
          ((d.fvarId, v) :: ρ) w) ?_ (fun _ _ h => h)
        rintro bs n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hext₀,
          hjp, hlp, hkK, hk', hd⟩
        have hfc : IVal.FirstClass v := hrel.firstClassT
        refine ⟨?_, ?_, hinv, hext₀.trans hext, ⟨kf', by omega, hk', hd⟩,
          (hjp.mono hle hagree hext).cons rfl hfc, hlp⟩
        · have := varState_let hvs hnb hext hagree hr hrel (x := d.fvarId)
          rw [fcEnv_cons_fc hfc]
          unfold VarState at this ⊢; exact this
        · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := rt')
          unfold NamesBelow at this ⊢; exact this
  have normal : CTriple ctx T call (rty d.type >>= fun bt => genLet env d.value bt >>= fun r =>
      genCode (match d.value with
        | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, bt)) env.jps
            (env.ctors.insert d.fvarId i.name)
        | _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, bt)) env.jps env.ctors) k R.bitTag)
      (CPre R Pg K ctx T call m₀ env ρ (.let d k) w) (CodePostR R ctx.selfRet m₀ w) := by
    simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
        CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧
        i.2.2.2.1 < K ∧ LetFC ρ d.value ∧ evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
        evalCode Pg i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k = .ok w ∧
        SrcOK R Pg ctx.self i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k)
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
      by_cases hk'K : kf' < K
      · exact good n₀ regs₀ m₁ kf' v (fun j hj => hcsT f dd ps rt' hsig j (by omega))
      · exact CTriple.conseq
          (good n₀ regs₀ m₁ 0 v (fun j hj => absurd hj (Nat.not_lt_zero _)))
          (fun bs n r m hp => absurd hp.2.2.2.2.1 hk'K) (fun _ _ h => h)
    · rintro bs n r m hp
      obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hdisc⟩, -⟩ := id hp
      obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
      simp only [SrcOK] at hdisc
      exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hdisc.1, hl, hk',
        hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hh x loop heq
    have hval' : d.value = .fap f' args' := congrArg Prod.fst heq
    rw [hval] at hval'
    have hff : f = f' := by cases hval'; rfl
    have hsome : ctx.loop = some loop := congrArg (fun q => q.2.2) heq
    split
    · rename_i hcond
      exfalso
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hsl1 : sl with
      | none => rw [hsl0 hsl1] at hsome; cases hsome
      | some sp =>
        obtain ⟨s, pps⟩ := sp
        obtain ⟨hs, -, -⟩ := hsl s pps hsl1
        exact hfne s pps hsl1 (by rw [hff, hcond.1.1, hs])
    · exact normal
  · exact normal

end PureVeir.Proof
