module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The `let` of the object fragment of the code-level simulation

`let x := e; k` for `e` of the straight-line simulation object fragment (constructors without scalars, projections, calls of object declarations, literals), `fvar` and `pap`: `sim_letValueT`, `sim_fvarM`, `sim_pap`, then the continuation; in loop mode a self tail call `let x := f ys; return x` is the branch to the loop header (`sim_self_cfg`). CertiRocq's `Econstr` (`sim_case_constr`, `LLVM_sim_cases_constr.v`), `Eproj` (`sim_case_proj`, `LLVM_sim_cases_read.v:792`), `Eletapp` (`sim_case_letapp`, `LLVM_sim_cases_call.v`).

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

theorem sim_case_let (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {d : LetDecl .impure} {k : Code .impure}
    (hv : LetOK2 Pg d.value) (hla : LetArgsOK Γ d.value) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d k) := by
  obtain ⟨pa, hT⟩ := H.ptr
  have hA := H.alloc
  have hsp := H.selfParams
  have hctx := H.prog
  have hcs := H.cs
  have hap := H.ap
  have hRar := H.arity
  have hRclo := H.clo
  have har16 := H.ar16
  have hpm := H.papMem
  intro env hobj hjo ρ w
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hval, hkx, hlp⟩ := heq
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hf, hx⟩, hlen⟩ := hcond
      subst hkx
      have hla' := hla; rw [hval] at hla'
      have hpo : ∀ t ∈ ctx.selfParams, t = .obj := (hsp loop hlp).resolve_right fun hn => by
        obtain ⟨d', hd'⟩ := hv.fap_sig hval; rw [hf] at hd'; exact hn d' hd'
      exact sim_self_cfg (fun p hp => by
        rw [hpo _ (List.of_mem_zip hp).2]
        exact ArgTy.of_obj (hobj.objArg (hla' _ (List.of_mem_zip hp).1))) hval hf hx hlen hlp
    · simp only [rty, hty, pure_bind]
      -- the instance pinned at the start state, the fuel and the value of the `let`
      have good : ∀ (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) (kf' : Nat) (v : IVal),
          (∀ g d, ObjSig Pg g d → ∀ j, j < kf' → CallSpec R Pg call g j) →
          (∀ j, j < kf' → ApplySpecM ctx.applyN R Pg call j) → CTriple ctx T call (genLet env d.value .obj >>= fun r => genCode
            (match d.value with
              | LetValue.ctor i _ _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors.insert d.fvarId i.name }
              | _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors }) k R.bitTag)
            (fun bs n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧
              CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧ kf' < K ∧ LetFC ρ d.value ∧
              FvarOK R Pg ρ d.type d.value ∧
              evalLet Pg kf' ρ d.value = .ok v ∧ evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧
              SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k) (CodePostR R ctx.selfRet m₀ w) := by
        intro n₀ regs₀ m₁ kf' v hcs' hap'
        -- the `let` value
        have key : ∀ e, LetOK2 Pg e → LetArgsOK Γ e → Triple ctx T call (genLet env e .obj)
            (fun n regs m => SemPre R Pg kf' (fcEnv ρ) env e v n₀ regs₀ m₁ n regs m ∧
              NamesBelow env n₀ ∧ RhoFC (fcEnv ρ) ∧ LetFC ρ e ∧ FvarOK R Pg ρ d.type e ∧ Extends m₀ m₁)
            (LetPost R n₀ regs₀ m₁ .obj v) := by
          intro e hv hle
          cases hv with
          | base e he =>
            exact Triple.conseq (sim_letValueTN (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ))
              (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) hT hA hobj hctx hcs' he hle.toObj)
              (fun _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.2.1.letPlain h.2.2.2.1⟩) (fun _ _ _ _ h => h)
          | fvar f args =>
            refine Triple.conseq (sim_fvarM (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ))
              (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (f := f) (args := args)
              (hobj.objVar hle.1) (fun a ha => hobj.objArg (hle.2 a ha)) hRar hap')
              (fun n regs m ⟨h1, h2, h3, hlfc, hfv, _⟩ => ⟨h1, h2, h3, ?_⟩) (fun _ _ _ _ h => h)
            intro u us hu hus
            rw [fcEnv_agree hlfc.1] at hu
            rw [argVals_fc hlfc.2] at hus
            exact hfv u us hu hus
          | pap f args d hsig hlt =>
            have hRf : R.arity f = d.params.size := by
              apply hRar; obtain ⟨hd, -⟩ := hsig; simp [IProg.arity?, hd]
            exact Triple.conseq (sim_papN (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ)) (env := env)
              (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (d := d) hA (fun k hk => hobj.objArg (hle _ (Array.getElem_mem_toList _)))
              hctx hsig (hRclo f d hsig) hRf (har16 f d hsig))
              (fun n regs m ⟨h1, h2, h3, _, _, hext⟩ => ⟨h1, h2, h3, hpm f d hsig m₁ hext⟩)
              (fun _ _ _ _ h => h)
        have hlet := key d.value hv hla
        let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
          Extends m₀ m₁ ∧ JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
          LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
          evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧ SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k
        refine CTriple.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ .obj v r n regs m ∧ Φ bs)
          (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
        · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hlfc, hfv, hl, hk', hd⟩
          exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hlfc]; exact hl⟩, hnb, fcEnv_rhoFC ρ,
            hlfc, hfv, hext⟩, hvs, hnb, hext, hjp, hlp, hkK, hk', hd⟩
        · split
          all_goals
            refine CTriple.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo) ((d.fvarId, v) :: ρ) w) ?_ (fun _ _ h => h)
            rintro bs n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hext₀, hjp,
              hlp, hkK, hk', hd⟩
            refine ⟨?_, ?_, hinv, hext₀.trans hext, ⟨kf', by omega, hk', hd⟩,
              (hjp.mono hle hagree hext).cons rfl hrel.firstClass, hlp⟩
            · have := varState_let hvs hnb hext hagree hr hrel (x := d.fvarId)
              rw [fcEnv_cons_fc hrel.firstClass]
              unfold VarState at this ⊢; exact this
            · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := .obj)
              unfold NamesBelow at this ⊢; exact this
      refine CTriple.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
        (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
          CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧
          i.2.2.2.1 < K ∧ LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧
          evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
          evalCode Pg i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k = .ok w ∧
          SrcOK R Pg ctx.self i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k)
        (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
      · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
        by_cases hk'K : kf' < K
        · exact good n₀ regs₀ m₁ kf' v (fun g d' hd j hj => hcs g d' hd j (by omega))
            (fun j hj => hap j (by omega))
        · -- unsatisfiable; the shape from another instance
          exact CTriple.conseq (good n₀ regs₀ m₁ 0 v (fun g d' hd j hj => absurd hj (Nat.not_lt_zero _))
              (fun j hj => absurd hj (Nat.not_lt_zero _)))
            (fun bs n r m hp => absurd hp.2.2.2.2.1 hk'K) (fun _ _ h => h)
      
      · rintro bs n r m hp
        obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hdisc⟩, -⟩ := id hp
        obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
        simp only [SrcOK] at hdisc
        exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hdisc.1, hdisc.2.1, hl, hk',
          hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩
  · simp only [rty, hty, pure_bind]
    -- the instance pinned at the start state, the fuel and the value of the `let`
    have good : ∀ (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) (kf' : Nat) (v : IVal),
        (∀ g d, ObjSig Pg g d → ∀ j, j < kf' → CallSpec R Pg call g j) →
        (∀ j, j < kf' → ApplySpecM ctx.applyN R Pg call j) → CTriple ctx T call (genLet env d.value .obj >>= fun r => genCode
          (match d.value with
            | LetValue.ctor i _ _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors.insert d.fvarId i.name }
            | _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors }) k R.bitTag)
          (fun bs n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧
            CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧ kf' < K ∧ LetFC ρ d.value ∧
            FvarOK R Pg ρ d.type d.value ∧
            evalLet Pg kf' ρ d.value = .ok v ∧ evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧
            SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k) (CodePostR R ctx.selfRet m₀ w) := by
      intro n₀ regs₀ m₁ kf' v hcs' hap'
      -- the `let` value
      have key : ∀ e, LetOK2 Pg e → LetArgsOK Γ e → Triple ctx T call (genLet env e .obj)
          (fun n regs m => SemPre R Pg kf' (fcEnv ρ) env e v n₀ regs₀ m₁ n regs m ∧
            NamesBelow env n₀ ∧ RhoFC (fcEnv ρ) ∧ LetFC ρ e ∧ FvarOK R Pg ρ d.type e ∧ Extends m₀ m₁)
          (LetPost R n₀ regs₀ m₁ .obj v) := by
        intro e hv hle
        cases hv with
        | base e he =>
          exact Triple.conseq (sim_letValueTN (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ))
            (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) hT hA hobj hctx hcs' he hle.toObj)
            (fun _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2.2.1.letPlain h.2.2.2.1⟩) (fun _ _ _ _ h => h)
        | fvar f args =>
          refine Triple.conseq (sim_fvarM (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ))
            (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (f := f) (args := args)
            (hobj.objVar hle.1) (fun a ha => hobj.objArg (hle.2 a ha)) hRar hap')
            (fun n regs m ⟨h1, h2, h3, hlfc, hfv, _⟩ => ⟨h1, h2, h3, ?_⟩) (fun _ _ _ _ h => h)
          intro u us hu hus
          rw [fcEnv_agree hlfc.1] at hu
          rw [argVals_fc hlfc.2] at hus
          exact hfv u us hu hus
        | pap f args d hsig hlt =>
          have hRf : R.arity f = d.params.size := by
            apply hRar; obtain ⟨hd, -⟩ := hsig; simp [IProg.arity?, hd]
          exact Triple.conseq (sim_papN (R := R) (Pg := Pg) (kf := kf') (ρ := (fcEnv ρ)) (env := env)
            (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (d := d) hA (fun k hk => hobj.objArg (hle _ (Array.getElem_mem_toList _)))
            hctx hsig (hRclo f d hsig) hRf (har16 f d hsig))
            (fun n regs m ⟨h1, h2, h3, _, _, hext⟩ => ⟨h1, h2, h3, hpm f d hsig m₁ hext⟩)
            (fun _ _ _ _ h => h)
      have hlet := key d.value hv hla
      let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
        Extends m₀ m₁ ∧ JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
        LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
        evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧ SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k
      refine CTriple.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ .obj v r n regs m ∧ Φ bs)
        (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
      · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hlfc, hfv, hl, hk', hd⟩
        exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hlfc]; exact hl⟩, hnb, fcEnv_rhoFC ρ,
          hlfc, hfv, hext⟩, hvs, hnb, hext, hjp, hlp, hkK, hk', hd⟩
      · split
        all_goals
          refine CTriple.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo) ((d.fvarId, v) :: ρ) w) ?_ (fun _ _ h => h)
          rintro bs n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hext₀, hjp,
            hlp, hkK, hk', hd⟩
          refine ⟨?_, ?_, hinv, hext₀.trans hext, ⟨kf', by omega, hk', hd⟩,
            (hjp.mono hle hagree hext).cons rfl hrel.firstClass, hlp⟩
          · have := varState_let hvs hnb hext hagree hr hrel (x := d.fvarId)
            rw [fcEnv_cons_fc hrel.firstClass]
            unfold VarState at this ⊢; exact this
          · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := .obj)
            unfold NamesBelow at this ⊢; exact this
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
        CPre R Pg K ctx T call m₀ env ρ (.let d k) w bs n r m ∧
        i.2.2.2.1 < K ∧ LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧
        evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
        evalCode Pg i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k = .ok w ∧
        SrcOK R Pg ctx.self i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k)
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
      by_cases hk'K : kf' < K
      · exact good n₀ regs₀ m₁ kf' v (fun g d' hd j hj => hcs g d' hd j (by omega))
          (fun j hj => hap j (by omega))
      · -- unsatisfiable; the shape from another instance
        exact CTriple.conseq (good n₀ regs₀ m₁ 0 v (fun g d' hd j hj => absurd hj (Nat.not_lt_zero _))
            (fun j hj => absurd hj (Nat.not_lt_zero _)))
          (fun bs n r m hp => absurd hp.2.2.2.2.1 hk'K) (fun _ _ h => h)
        
    · rintro bs n r m hp
      obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hdisc⟩, -⟩ := id hp
      obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
      simp only [SrcOK] at hdisc
      exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hdisc.1, hdisc.2.1, hl, hk',
        hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩

end PureVeir.Proof
