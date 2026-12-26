module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The scalar projection of the code-level simulation

`let x := sproj n off y` at a binder `u8`, `u16`, `u32` or `u64`: a load from the scalar area (`sim_sproj`); CertiRocq's `Eproj` (`sim_case_proj`, `LLVM_sim_cases_read.v:792`).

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

theorem sim_case_sproj (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {d : LetDecl .impure} {k : Code .impure} {nn off : Nat} {x : FVarId}
    {wd : Nat} (hval : d.value = .sproj nn off x) (hty : rtyOf d.type = .ok (.u wd))
    (hw8 : wd = 8 ∨ wd = 16 ∨ wd = 32 ∨ wd = 64) (hΓx : Γ d.fvarId = some (.u wd))
    (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d k) := by
  obtain ⟨sg, hT8⟩ := H.int8
  obtain ⟨sg16, hT16⟩ := H.int16
  obtain ⟨sg32, hT32⟩ := H.int32
  obtain ⟨sg64, hT64⟩ := H.int64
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
        i.2.2.2.1 < K ∧ LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧
        evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
        evalCode Pg i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k = .ok w ∧
        SrcOK R Pg ctx.self i.2.2.2.1 ((d.fvarId, i.2.2.2.2) :: ρ) k)
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
      obtain ⟨sgw, hTw⟩ : ∃ sgw, (T (.i wd)).val = .integerType ⟨wd, sgw⟩ := by
        rcases hw8 with rfl | rfl | rfl | rfl
        · exact ⟨_, hT8⟩
        · exact ⟨_, hT16⟩
        · exact ⟨_, hT32⟩
        · exact ⟨_, hT64⟩
      have hsp := fun (R : RtCtx) (hpl : VarPlain R (fcEnv ρ) x) => sim_sproj (ctx := ctx) (T := T)
        (call := call) (R := R) (Pg := Pg) (kf := kf')
        (ρ := fcEnv ρ) (env := env) (w' := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (n := nn)
        (off := off) (x := x) hTw (by rcases hw8 with rfl | rfl | rfl | rfl <;> simp) hpl
      have hlet := Triple.of_pre (hsp R) (hsp .plain (NoKinds.varPlain _ _))
      rw [← hval] at hlet
      let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
        Extends m₀ m₁ ∧ JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
        LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
        evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧ SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) k ∧
        IVal.FirstClass v
      refine CTriple.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ (.u wd) v r n regs m ∧ Φ bs)
        (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
      · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hlfc, hfv, hl, hk', hd⟩
        rw [hval] at hl hlfc hfv
        have hfc : IVal.FirstClass v := by
          obtain ⟨_, _, _, _, _, _, rfl⟩ := evalLet_scalar (P := Pg) (k := 0) (evalLet_sproj hl)
          trivial
        refine ⟨⟨⟨⟨rfl, rfl, rfl, hvs, hinv, ?_⟩, fcEnv_rhoFC ρ, ?_⟩, hfv.2.fc hlfc⟩, hvs, hnb, hext, hjp, hlp, hkK, hk', hd, hfc⟩
        · rw [hval, evalLet_fc hlfc]; exact hl
        · intro ci objs sc hx
          rw [fcEnv_agree hlfc] at hx
          exact hfv.1 wd hty ci objs sc hx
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
      exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hdisc.1, hdisc.2.1, hl, hk',
        hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩

end PureVeir.Proof
