module

public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The initialisation chain of the code-level simulation

`let x := ctor i ys; sset x …; uset x …; k`: an allocation, the header and the fields (`sim_ctor_init`), the stores of the chain (`sim_chain_cfg`), then the continuation; CertiRocq's `Econstr` (`sim_case_constr`, `LLVM_sim_cases_constr.v`), whose allocation goes through the collector.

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

theorem sim_case_init (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {d : LetDecl .impure} {c k : Code .impure} {i : CtorInfo}
    {args : Array (Arg .impure)} (hval : d.value = .ctor i args) (h1 : i.cidx < 256)
    (h2 : i.size < 256) (h3 : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (h4 : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (hargs : ∀ a ∈ args.toList, ArgObjΓ Γ a)
    (hch : InitChain R Γ d.fvarId i [] c k) (ih : CfgSim ctx T call R Pg K m₀ Δ Γ k) :
    CfgSim ctx T call R Pg K m₀ Δ Γ (.let d c) := by
  have hA := H.alloc
  intro env hobj hjo ρ w
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    rw [hval]
    dsimp only
    let env1 : String → Compiler.Env := fun r =>
      Compiler.Env.mk (env.vars.insert d.fvarId (r, RTy.obj)) env.jps (env.ctors.insert d.fvarId i.name)
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
      (Pi := fun j bs n r m => n = j.1 ∧ r = j.2.1 ∧ m = j.2.2.1 ∧
        CPre R Pg K ctx T call m₀ env ρ (.let d c) w bs n r m ∧
        j.2.2.2.1 < K ∧ LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧ evalLet Pg j.2.2.2.1 ρ d.value = .ok j.2.2.2.2 ∧
        evalCode Pg j.2.2.2.1 ((d.fvarId, j.2.2.2.2) :: ρ) c = .ok w ∧
        SrcOK R Pg ctx.self j.2.2.2.1 ((d.fvarId, j.2.2.2.2) :: ρ) c)
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun j => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := j
      have hini := fun (R : RtCtx) (hpl : CtorPlain R i) => sim_ctor_initN (ctx := ctx) (T := T)
        (call := call) (R := R) (Pg := Pg) (kf := kf')
        (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (i := i)
        (args := args) hA (fun k hk => hobj.objArg (hargs _ (Array.getElem_mem_toList _)))
        h1 h2 h3 h4 hpl
      have hlet := Triple.of_pre (hini R) (hini .plain (NoKinds.plain _))
      let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
        Extends m₀ m₁ ∧ JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
        LoopOK R Pg K ctx T call bs m₀ ∧ kf' < K ∧
        evalCode Pg kf' ((d.fvarId, v) :: ρ) c = .ok w ∧ SrcOK R Pg ctx.self kf' ((d.fvarId, v) :: ρ) c
      refine CTriple.bind (Q' := fun bs r n regs m => InitPost R n₀ regs₀ m₁ i v r n regs m ∧ Φ bs)
        (fun bs => Triple.conseq (Triple.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
      · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, hjp, hlp⟩, hkK, hlfc, hfv, hl, hk', hd⟩
        rw [hval] at hl hlfc hfv
        exact ⟨⟨⟨⟨rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hlfc]; exact hl⟩, hnb, fcEnv_rhoFC ρ⟩, hfv⟩,
          hvs, hnb, hext, hjp, hlp, hkK, hk', hd⟩
      · have hΓ1 : EnvTy Γ (env1 r) := hobj.insert_same hΓx rfl
        refine CTriple.of_forall (ι := Pointer × List IVal)
          (Pi := fun pv => ChainPreC R Pg K ctx T call m₀ env ((d.fvarId, v) :: ρ) d.fvarId r pv.1 i pv.2
            [] c w n₀ regs₀ m₁)
          (Q := fun _ => CodePostR R ctx.selfRet m₀ w)
          (fun pv => sim_chain_cfg (env := env) (env1 := env1 r) rfl rfl hΓ1
            (fun ρ' => ih (env1 r) hΓ1 (by exact hjo) ρ' w) hch [] rfl pv.1 pv.2
            ((d.fvarId, v) :: ρ) n₀ regs₀ m₁) ?_
        rintro bs n regs m ⟨⟨hle, hold, hag, hinv, P, vs, hrP, rfl, hii⟩, hvs, hnb, hext₀, hjp, hlp,
          hkK, hk', hd⟩
        refine ⟨(P, vs), ⟨⟨hle, hold, hag, hrP, hii⟩, fun y u hy hfy hu => ?_, hnb, ?_,
          ⟨kf', by omega, hk', hd⟩, hjp.cons rfl trivial, hlp, hext₀⟩, fun _ _ h => h⟩
        · rw [fcEnv_cons_fc (x := d.fvarId) (v := IVal.ctor i vs []) (ρ := ρ) trivial,
            IEnv.find?_cons] at hfy
          have : (d.fvarId == y) = false := by simpa using Ne.symm hy
          simp only [this, Bool.false_eq_true, ite_false] at hfy
          exact hvs y u hfy hu
        · rw [IEnv.find?_cons]; simp
    · rintro bs n r m hp
      obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hdisc⟩, -⟩ := id hp
      obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
      simp only [SrcOK] at hdisc
      exact ⟨(n, r, m, kf', v), ⟨rfl, rfl, rfl, hp, Nat.lt_of_succ_le hkf, hdisc.1, hdisc.2.1, hl, hk',
        hdisc.2.2.2 v hl⟩, fun _ _ h => h⟩

end PureVeir.Proof
