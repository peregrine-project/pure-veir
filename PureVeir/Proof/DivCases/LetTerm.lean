module

public import PureVeir.Proof.DivCases.Cases
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` cases of the divergence simulation whose value ends

`let x := e; k` whose λpure run does not end, where `e` ends on every environment (a literal, a
scalar projection, …): `e` returns a value `v` at some fuel, and `k` with `x := v` does not end
(`evalCode_let_divP`). The operations of `e` return (the strong triple `TripleS` of `genLet`, from
the λpure run of `e`), and the continuation's blocks do not return by the induction hypothesis
(`sim_div_let_term`, the counterpart of the forward `let` cases of `SimCfgCases/`). The case
lemmas of this file instantiate it with the strong triple of each value.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Runs of λpure -/

/-- **A `let` that does not end**: its value does not end, or it returns `v` at some fuel and the
continuation with `x := v` is out of fuel at every fuel. -/
theorem evalCode_let_divP {P : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure}
    (h : ∀ n, evalCode P n ρ (.let d k) = .timeout) :
    (∀ n, evalLet P n ρ d.value = .timeout) ∨
      ∃ v n₀, evalLet P n₀ ρ d.value = .ok v ∧ ∀ n, evalCode P n ((d.fvarId, v) :: ρ) k = .timeout := by
  by_cases hv : ∃ v n₀, evalLet P n₀ ρ d.value = .ok v
  · obtain ⟨v, n₀, h0⟩ := hv
    refine .inr ⟨v, n₀, h0, fun n => ?_⟩
    have e := h (n + n₀ + 1)
    rw [evalCode, evalLet_mono P h0 (by simp) (by omega)] at e
    exact evalCode_timeout_mono P e (by omega)
  · refine .inl fun n => ?_
    have e := h (n + 1)
    rw [evalCode] at e
    cases hl : evalLet P n ρ d.value with
    | timeout => rfl
    | stuck => rw [hl] at e; cases e
    | ok a => exact absurd ⟨a, n, hl⟩ hv

/-- The source checks of the continuation of a `let` whose value returns `v`, at every fuel. -/
theorem srcOK_let_cont {R : RtCtx} {P : IProg} {self : Name} {ρ : IEnv} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {n₀ : Nat} (h0 : evalLet P n₀ ρ d.value = .ok v)
    (h : ∀ n, SrcOK R P self n ρ (.let d k)) : ∀ n, SrcOK R P self n ((d.fvarId, v) :: ρ) k := by
  intro n
  have e := h (n + n₀ + 1)
  simp only [SrcOK] at e
  exact SrcOK.anti _ _ _ n (e.2.2.2 v (evalLet_mono P h0 (by simp) (by omega))) (by omega)

/-! ## Join points -/

variable {rcOn : Bool} {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {R : RtCtx} [NoKinds R]
  {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy} {m₀ : MemoryState}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- A `let` binding a first-class value keeps the join points. -/
theorem JpOKD.cons {self : Name} {G : TailSet} {bs : List MBlock}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState} {x : FVarId}
    {v : IVal} (h : JpOKD R Pg self T call G bs m₀ env ρ n regs m) (hjps : env'.jps = env.jps)
    (hv : IVal.FirstClass v) : JpOKD R Pg self T call G bs m₀ env' ((x, v) :: ρ) n regs m := by
  intro j l ps ρ' xs body hj hρ
  rw [hjps] at hj
  rw [IEnv.find?_cons] at hρ
  split at hρ
  · cases hρ; exact absurd hv id
  · exact h j l ps ρ' xs body hj hρ

/-! ## The `let` whose value ends -/

/-- **`let x := e; k` that does not end, where `e` ends**: the operations of `e` return (its strong
triple, from the λpure run of `e`), then the continuation's blocks do not return (the induction
hypothesis, with `x := v`). -/
theorem sim_div_let_ok {env : Compiler.Env} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure}
    {bt : RTy} (hobj : EnvTy Γ env) (hjo : JpsTy Δ env) (hΓx : Γ d.fvarId = some bt)
    (hlet : ∀ kf v n₀ regs₀ m₁, TripleS ctx T call (genLet env d.value bt)
      (fun n r m => LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧ NamesBelow env n ∧
        Extends m₀ m ∧ SemPre R Pg kf (fcEnv ρ) env d.value v n₀ regs₀ m₁ n r m)
      (LetPost R n₀ regs₀ m₁ bt v))
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (do
        let v ← genLet env d.value bt
        genCode
            (match d.value with
            | LetValue.ctor i _ _ =>
              { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps,
                ctors := env.ctors.insert d.fvarId i.name }
            | _ => { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps, ctors := env.ctors })
            k)
      (fun bs n r m => CPreD R Pg ctx T call m₀ env ρ (Code.let d k) bs n r m ∧
        ¬ ∀ j, evalLet Pg j ρ d.value = .timeout) := by
  refine CTripleD.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
      CPreD R Pg ctx T call m₀ env ρ (.let d k) bs n r m ∧ LetFC ρ d.value ∧
      FvarOK R Pg ρ d.type d.value ∧ evalLet Pg i.2.2.2.1 ρ d.value = .ok i.2.2.2.2 ∧
      (∀ kf, evalCode Pg kf ((d.fvarId, i.2.2.2.2) :: ρ) k = .timeout) ∧
      (∀ kf, SrcOK R Pg ctx.self kf ((d.fvarId, i.2.2.2.2) :: ρ) k)) (fun i => ?_) ?_
  · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := i
    let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
      Extends m₀ m₁ ∧ JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρ n₀ regs₀ m₁ ∧
      LoopOKD ctx bs ∧ (∀ kf, evalCode Pg kf ((d.fvarId, v) :: ρ) k = .timeout) ∧
      (∀ kf, SrcOK R Pg ctx.self kf ((d.fvarId, v) :: ρ) k)
    refine CTripleD.bind (Q' := fun bs r n regs m => LetPost R n₀ regs₀ m₁ bt v r n regs m ∧ Φ bs)
      (fun bs => ?_) fun r => ?_
    · refine TripleS.conseq (TripleS.frame (Φ bs) (hlet kf' v n₀ regs₀ m₁)) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, -, hjp, hlp⟩, hfcv, hfo, hl, hk', hd⟩
      exact ⟨⟨hfcv, hfo, hnb, hext, rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hfcv]; exact hl⟩, hvs, hnb,
        hext, hjp, hlp, hk', hd⟩
    · split
      all_goals
        refine CTripleD.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo) ((d.fvarId, v) :: ρ)) ?_
        rintro bs n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hext₀, hjp,
          hlp, hk', hd⟩
        have hfc : IVal.FirstClass v := hrel.firstClassT
        refine ⟨?_, ?_, hinv, hext₀.trans hext, hk', hd,
          (hjp.mono hle hagree hext).cons rfl hfc, hlp⟩
        · have := varState_let hvs hnb hext hagree hr hrel (x := d.fvarId)
          rw [fcEnv_cons_fc hfc]
          unfold VarState at this ⊢; exact this
        · have := namesBelow_let hnb hle hold (x := d.fvarId) (bt := bt)
          unfold NamesBelow at this ⊢; exact this
  · rintro bs n r m hp
    obtain ⟨hp, hend⟩ := hp
    obtain ⟨-, -, -, -, hdiv, hsok, -⟩ := id hp
    rcases evalCode_let_divP hdiv with hv | ⟨v, n₀, h0, hk⟩
    · exact absurd hv hend
    · have h1 := hsok 1
      simp only [SrcOK] at h1
      exact ⟨(n, r, m, n₀, v), rfl, rfl, rfl, hp, h1.1, h1.2.1, h0, hk, srcOK_let_cont h0 hsok⟩

/-- **`let x := e; k` that does not end, where `e` ends on `ρ`**. -/
theorem sim_div_let_term {env : Compiler.Env} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure}
    {bt : RTy} (hobj : EnvTy Γ env) (hjo : JpsTy Δ env) (hΓx : Γ d.fvarId = some bt)
    (hlet : ∀ kf v n₀ regs₀ m₁, TripleS ctx T call (genLet env d.value bt)
      (fun n r m => LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧ NamesBelow env n ∧
        Extends m₀ m ∧ SemPre R Pg kf (fcEnv ρ) env d.value v n₀ regs₀ m₁ n r m)
      (LetPost R n₀ regs₀ m₁ bt v))
    (hend : ¬ ∀ n, evalLet Pg n ρ d.value = .timeout) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (do
        let v ← genLet env d.value bt
        genCode
            (match d.value with
            | LetValue.ctor i _ _ =>
              { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps,
                ctors := env.ctors.insert d.fvarId i.name }
            | _ => { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps, ctors := env.ctors })
            k)
      (CPreD R Pg ctx T call m₀ env ρ (Code.let d k)) :=
  CTripleD.conseq (sim_div_let_ok hobj hjo hΓx hlet ih) fun _ _ _ _ hp => ⟨hp, hend⟩

theorem CTripleD.or {G : List MBlock → TailSet} {g : GenM Unit}
    {P₁ P₂ : List MBlock → Nat → Regs → MemoryState → Prop}
    (h₁ : CTripleD ctx T call G g P₁) (h₂ : CTripleD ctx T call G g P₂) :
    CTripleD ctx T call G g (fun bs n r m => P₁ bs n r m ∨ P₂ bs n r m) := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, hs₁⟩ := h₁ fs ms fs' ms' hr
  obtain ⟨-, new', term', more', hb', -, hs₂⟩ := h₂ fs ms fs' ms' hr
  obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hb.symm.trans hb')
  exact ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp =>
    hp.elim (hs₁ bs hres regs m) (hs₂ bs hres regs m)⟩

/-- **`let x := e; k` from a state where `e` does not end**: the operations of `e` run to a direct
call on which the oracle diverges or fails (a strong triple with postcondition `False`); the
continuation's blocks are those of the induction hypothesis. -/
theorem sim_div_let_div {env : Compiler.Env} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure}
    {bt : RTy} (hobj : EnvTy Γ env) (hjo : JpsTy Δ env) (hΓx : Γ d.fvarId = some bt)
    (hdlet : ∀ n₀ regs₀ m₁, TripleS ctx T call (genLet env d.value bt)
      (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ LetFC ρ d.value ∧
        FvarOK R Pg ρ d.type d.value ∧ VarState R m env (fcEnv ρ) r ∧ NamesBelow env n ∧
        HeapInv m ∧ Extends m₀ m ∧ ∀ j, evalLet Pg j ρ d.value = .timeout)
      (fun _ _ _ _ => False))
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (do
        let v ← genLet env d.value bt
        genCode
            (match d.value with
            | LetValue.ctor i _ _ =>
              { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps,
                ctors := env.ctors.insert d.fvarId i.name }
            | _ => { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps, ctors := env.ctors })
            k)
      (fun bs n r m => CPreD R Pg ctx T call m₀ env ρ (Code.let d k) bs n r m ∧
        ∀ j, evalLet Pg j ρ d.value = .timeout) := by
  refine CTripleD.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CPreD R Pg ctx T call m₀ env ρ (.let d k) bs n r m ∧ LetFC ρ d.value ∧
      FvarOK R Pg ρ d.type d.value ∧ ∀ j, evalLet Pg j ρ d.value = .timeout) (fun i => ?_) ?_
  · obtain ⟨n₀, regs₀, m₁⟩ := i
    refine CTripleD.bind (Q' := fun _ _ _ _ _ => False) (fun bs => ?_) fun r => ?_
    · refine TripleS.conseq (hdlet n₀ regs₀ m₁) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -⟩, hfcv, hfo, hd⟩
      exact ⟨rfl, rfl, rfl, hfcv, hfo, hvs, hnb, hinv, hext, hd⟩
    · split
      all_goals
        exact CTripleD.conseq (ih _ (hobj.insert_same hΓx rfl) (by exact hjo) ρ)
          (fun _ _ _ _ h => h.elim)
  · rintro bs n r m ⟨hp, hd⟩
    have h1 := hp.2.2.2.2.2.1 1
    simp only [SrcOK] at h1
    exact ⟨(n, r, m), rfl, rfl, rfl, hp, h1.1, h1.2.1, hd⟩

/-- **`let x := e; k` that does not end**: `e` ends (`sim_div_let_ok`) or does not
(`sim_div_let_div`). -/
theorem sim_div_let_call {env : Compiler.Env} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure}
    {bt : RTy} (hobj : EnvTy Γ env) (hjo : JpsTy Δ env) (hΓx : Γ d.fvarId = some bt)
    (hlet : ∀ kf v n₀ regs₀ m₁, TripleS ctx T call (genLet env d.value bt)
      (fun n r m => LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧ NamesBelow env n ∧
        Extends m₀ m ∧ SemPre R Pg kf (fcEnv ρ) env d.value v n₀ regs₀ m₁ n r m)
      (LetPost R n₀ regs₀ m₁ bt v))
    (hdlet : ∀ n₀ regs₀ m₁, TripleS ctx T call (genLet env d.value bt)
      (fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ LetFC ρ d.value ∧
        FvarOK R Pg ρ d.type d.value ∧ VarState R m env (fcEnv ρ) r ∧ NamesBelow env n ∧
        HeapInv m ∧ Extends m₀ m ∧ ∀ j, evalLet Pg j ρ d.value = .timeout)
      (fun _ _ _ _ => False))
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (do
        let v ← genLet env d.value bt
        genCode
            (match d.value with
            | LetValue.ctor i _ _ =>
              { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps,
                ctors := env.ctors.insert d.fvarId i.name }
            | _ => { vars := env.vars.insert d.fvarId (v, bt), jps := env.jps, ctors := env.ctors })
            k)
      (CPreD R Pg ctx T call m₀ env ρ (Code.let d k)) :=
  CTripleD.conseq (CTripleD.or (sim_div_let_ok hobj hjo hΓx hlet ih)
    (sim_div_let_div hobj hjo hΓx hdlet ih)) fun _ _ _ _ hp => by
      by_cases hd : ∀ j, evalLet Pg j ρ d.value = .timeout
      · exact .inr ⟨hp, hd⟩
      · exact .inl ⟨hp, hd⟩

/-! ## Strong triples of the generators of scalar values -/

theorem TripleS.var (env : Compiler.Env) (x : FVarId)
    (Q : String × RTy → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (env.var x) (fun n r m => ∀ st, env.vars[x]? = some st → Q st n r m) Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    exact TripleS.conseq (TripleS.pure st Q) (fun n r m h => h st hst) (fun _ _ _ _ h => h)
  · intro fs ms a fs' ms' h; cases h

/-- `p + off` for `off ≠ 0`: a `getelementptr` on a defined pointer. -/
theorem at_specS {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (at_ p off)
      (fun n r m => ∃ P, r p = some (.addr P) ∧
        Q (nm "a" n) (n + 1) (r.set (nm "a" n) (.addr (gepSem P off))) m) Q := by
  unfold at_
  have : (off == 0) = false := by simpa using hoff
  simp only [this, Bool.false_eq_true, ite_false]
  refine TripleS.conseq (TripleS.bind (TripleS.fresh _) fun c =>
    TripleS.bind (TripleS.emit_ok _ _) fun _ => TripleS.pure c Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, h⟩
  refine ⟨(r.set (nm "a" n) (.addr (gepSem P off)), m), ?_, h⟩
  simp only [execOp, hP]

/-- A load at `p + off` that returns. -/
theorem loadAt_specS {ty : MTy} {p : String} {off : Nat} (hoff : off ≠ 0)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (loadAt ty p off)
      (fun n r m => ∃ P, r p = some (.addr (.val P)) ∧ ∃ rv,
        m.llvmLoad (gepPtr P off) (T ty) = .ok rv ∧
          Q (nm "v" (n + 1)) (n + 2)
            ((r.set (nm "a" n) (.addr (.val (gepPtr P off)))).set (nm "v" (n + 1)) rv) m) Q := by
  unfold loadAt
  refine TripleS.conseq (TripleS.bind (at_specS hoff _) fun q =>
    TripleS.bind (TripleS.fresh _) fun r => TripleS.bind (TripleS.emit_ok _ _) fun _ =>
      TripleS.pure r Q) ?_ (fun _ _ _ _ h => h)
  rintro n r m ⟨P, hP, rv, hl, hq⟩
  refine ⟨.val P, hP, ((r.set (nm "a" n) (.addr (.val (gepPtr P off)))).set (nm "v" (n + 1)) rv, m),
    ?_, hq⟩
  simp only [execOp, Regs.set_same, gepSem_val, hl]
  rfl

/-- `let x := (v : UIntN)` at the binder `uN`. -/
theorem sim_lit_uintS {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w' : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {l : LitValue} {k w : Nat}
    (hl : litUInt l = some (k, w)) :
    TripleS ctx T call (genLet env (.lit l) (.u w))
      (SemPre R Pg kf ρ env (.lit l) w' n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ (.u w) w') := by
  obtain ⟨hk, hv⟩ := litUInt_spec hl
  have hgen : genLet env (.lit l) (.u w) = constI w k := by
    cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
      obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
  rw [hgen]
  refine TripleS.conseq (constI_specS _ _ _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_lit hsrc, hv]
  refine ⟨by omega, oldName_new digitFree_c, AgreeBelow.set digitFree_c (Nat.le_refl _) _,
    Extends.refl _, hinv, _, Regs.set_same _ _ _, ?_⟩
  show w = w ∧ (BitVec.ofInt w (k : Int)).toNat = k
  refine ⟨rfl, ?_⟩
  rw [bitVec_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

theorem sim_uprojS {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : Nat} {x : FVarId}
    {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) :
    TripleS ctx T call (genLet env (.uproj i x) (.u 64))
      (fun n regs m => SemPre R Pg kf ρ env (.uproj i x) w n₀ regs₀ m₀ n regs m ∧ RhoFC ρ ∧
        UprojLayout ρ x i)
      (LetPost R n₀ regs₀ m₀ (.u 64) w) := by
  simp only [genLet, coerce, beq_self_eq_true, ite_true]
  refine TripleS.conseq (TripleS.bind (TripleS.var env x _) fun st =>
    TripleS.bind (loadAt_specS (by unfold ctorScalarOff; omega) _) fun r => TripleS.pure r _) ?_
    (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hfc, hlay⟩ st hst
  obtain ⟨ci, objs, sc, v, hx, hv, rfl⟩ := evalLet_scalar (P := Pg) (k := 0) (evalLet_uproj hsrc)
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
  obtain ⟨P', rfl, hsa⟩ := scalar_of_rv hrel hv
  have hil := hlay ci objs sc hx
  simp only [scalarOff, scalarWidth, hil, ite_true] at hsa
  rw [hs] at hst; cases hst
  refine ⟨P', hr, ?_⟩
  have hlt := hsa.lt (by decide)
  rw [gepPtr_eq (by omega)]
  refine ⟨_, llvmLoad_i64_of_wordAt hsa (by unfold ctorScalarOff; omega) hT,
    by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _, Regs.set_same _ _ _, rfl, ?_⟩
  · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
      (AgreeBelow.set digitFree_v (by omega) _)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsa.1; simpa using this)]

/-- `let y := sproj n off x` at the binder `uw`, `w ∈ {8, 16, 32, 64}`. -/
theorem sim_sprojS {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w' : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {n off : Nat} {x : FVarId}
    {w : Nat} {sg : IntegerType.Signedness} (hT : (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) :
    TripleS ctx T call (genLet env (.sproj n off x) (.u w))
      (fun n' regs m => SemPre R Pg kf ρ env (.sproj n off x) w' n₀ regs₀ m₀ n' regs m ∧
        RhoFC ρ ∧ SprojLayout R ρ x n off w)
      (LetPost R n₀ regs₀ m₀ (.u w) w') := by
  simp only [genLet]
  refine TripleS.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  have hload : TripleS ctx T call (loadAt (.i w) p (ctorScalarOff n off))
      (fun n' regs m => SemPre R Pg kf ρ env (.sproj n off x) w' n₀ regs₀ m₀ n' regs m ∧
        RhoFC ρ ∧ SprojLayout R ρ x n off w)
      (LetPost R n₀ regs₀ m₀ (.u w) w') := by
    refine TripleS.conseq (loadAt_specS (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
    rintro n' regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hfc, hlay⟩
    obtain ⟨ci, objs, sc, v, hx, hv, rfl⟩ :=
      evalLet_scalar (P := Pg) (k := 0) (evalLet_sproj hsrc)
    obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
    obtain ⟨P', rfl, hsa⟩ := scalar_of_rv hrel hv
    obtain ⟨hn, hwid⟩ := hlay ci objs sc hx
    have hoff : scalarOff ci (n + off) = ctorScalarOff n off := by
      simp only [scalarOff, ← hn, show ¬ (n + off < n) by omega, ite_false]
      congr 1; omega
    rw [hoff, hwid] at hsa
    rw [hst] at hs; cases hs
    refine ⟨P', hr, ?_⟩
    have hlt := hsa.lt (by rcases hw with rfl | rfl | rfl | rfl <;> decide)
    rw [gepPtr_eq (by omega)]
    refine ⟨_, llvmLoad_of_scalarAt hsa (by unfold ctorScalarOff; omega) hT hw,
      by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _, Regs.set_same _ _ _, rfl, ?_⟩
    · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_v (by omega) _)
    · have hv8 := hsa.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        rcases hw with rfl | rfl | rfl | rfl <;> simpa using hv8)]
  simp only
  split
  · exact TripleS.bind (TripleS.conseq (TripleS.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => hload
  · exact hload

/-! ## Strong triples of direct calls -/

theorem TripleS.bind_det {α β : Type} {g : GenM α} {k : α → GenM β} {a : α}
    {P : Nat → Regs → MemoryState → Prop} {Q : β → Nat → Regs → MemoryState → Prop}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : TripleS ctx T call (k a) P Q) :
    TripleS ctx T call (g >>= k) P Q := by
  intro fs ms b fs' ms' hr
  rw [run_bind_ok (hg fs ms)] at hr
  exact h fs ms b fs' ms' hr

theorem TripleS.by_cases {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (φ : Prop)
    (h : φ → TripleS ctx T call g P Q) (hs : TripleS ctx T call g (fun _ _ _ => False) Q) :
    TripleS ctx T call g (fun n r m => P n r m ∧ φ) Q := by
  by_cases hφ : φ
  · exact TripleS.conseq (h hφ) (fun _ _ _ hp => hp.1) (fun _ _ _ _ h => h)
  · exact TripleS.conseq hs (fun _ _ _ hp => hφ hp.2) (fun _ _ _ _ h => h)

theorem OkOrDivFail.mono {γ : Type} {x : Interp γ} {Q Q' : γ → Prop} (h : OkOrDivFail x Q)
    (hQ : ∀ a, Q a → Q' a) : OkOrDivFail x Q' := by
  rcases h with h | ⟨a, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨a, h1, hQ a h2⟩

/-- An oracle below `callT` in VeIR's flat order: where `callT` returns or fails, it returns the
same or diverges. -/
theorem okOrDivFail_of_le {callT : CallOracle} {s : ByteArray}
    {vs : Array RuntimeValue} {m : MemoryState}
    (hle : call s vs m = .ub none ∨ call s vs m = callT s vs m)
    {Q : MemoryState × Array RuntimeValue → Prop}
    (h : OkOrFail (callT s vs m) Q) : OkOrDivFail (call s vs m) Q := by
  rcases hle with e | e <;> rw [e]
  · exact .inl (.inl rfl)
  · exact h.okOrDivFail

/-- `let x := f args` (a callee with a signature) whose λpure call returns `w`: the arguments,
then the call, which returns a related value against an oracle below `callT` or diverges or
fails. -/
theorem sim_fapTS {callT : CallOracle} {m₀ : MemoryState}
    (hle : ∀ s vs m, (s = sym "pg_alloc" ∨ Extends m₀ m) → call s vs m = .ub none ∨
      call s vs m = callT s vs m)
    {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (hty : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) (hctx : ctx.prog = Pg)
    (hsig : FSig Pg f d ps rt) (hlen : args.size = ps.length)
    (hcs : ∀ k, k < kf → CallSpecT R Pg callT f ps rt k) :
    TripleS ctx T call (genLet env (.fap f args) rt)
      (fun n regs m => SemPre R Pg kf ρ env (.fap f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ rt w) := by
  simp only [genLet]
  refine TripleS.bind_det (sigOf_runF hctx hsig) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hlen]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  have hlmap : (args.toList.zip ps).map (·.1) = args.toList :=
    List.map_fst_zip (by simp [hlen])
  have hlsnd : (args.toList.zip ps).map (·.2) = ps :=
    List.map_snd_zip (by simp [hlen])
  let Fr : List IVal × Nat → Prop := fun X =>
    callDecl Pg X.2 f X.1 = .ok w ∧ kf = X.2 + 1 ∧ HeapInv m₀ ∧ X.1.length = args.size
  refine TripleS.bind (TripleS.conseq (TripleS.exists (ι := List IVal × Nat) fun X =>
      TripleS.by_cases (P := fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₀ ∧ n₀ ≤ n₀ ∧
          AgreeBelow n₀ regs₀ regs₀)
        (Q := fun names n r m => ArgsPostT R m₀ X.1 n₀ regs₀ ((args.toList.zip ps).map (·.2))
          names n r m ∧ Fr X)
        ((VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          ((args.toList.zip ps).map (·.1)).mapM (argVal ρ) = .ok X.1) ∧ Fr X)
        (fun hS => TripleS.conseq (TripleS.frame (Fr X) (argsList_specTS hS.1.1 hS.1.2.1
            hS.1.2.2.1 _ X.1 n₀ regs₀ hS.1.2.2.2 hty)) (fun n r m h => ⟨h, hS.2⟩)
          (fun _ _ _ _ h => h))
        (argsList_shapeTS _ _ hty)) ?_ (fun _ _ _ _ h => h)) fun names => ?_
  · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc⟩
    obtain ⟨kf', vs, rfl, hargs, hcd⟩ := evalLet_fap hsrc
    refine ⟨(vs, kf'), ⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩,
      ⟨hvs, hnb, hfc, ?_⟩, hcd, rfl, hinv, (argVals_get hargs).1⟩
    rw [hlmap]; exact hargs
  · have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
        TripleS ctx T call (addRef f) (Q ()) Q := fun Q => by
      unfold addRef; exact TripleS.modifyMod _ Q
    refine TripleS.conseq (TripleS.bind (hadd _) fun _ => TripleS.bind (TripleS.fresh _) fun x =>
      TripleS.bind (TripleS.emit_call _) fun _ => TripleS.pure x (LetPost R n₀ regs₀ m₀ rt w)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨vs, kf'⟩, ⟨hmeq, hn0, hag, hnl, hnames⟩, hcd, hkf, hinv, hvsl⟩
    rw [hmeq]
    have hvl : vs.length = names.length := by
      rw [hnl, hvsl, hlsnd, hlen]
    obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := regs) (R := R) (m := m₀) names vs
      ((args.toList.zip ps).map (·.2)) hvl.symm (by rw [hnl] at *; omega)
      (fun j h1 h2 h3 => (hnames j h1 (by omega) (by omega)).2.2)
    rw [hlsnd] at hrl
    refine ⟨rvs, hm, (okOrDivFail_of_le (hle _ _ _ (.inr (Extends.refl _)))
      (hcs kf' (by omega) m₀ vs rvs w hinv hrl hcd)).mono ?_⟩
    rintro r ⟨hext, hinv', rv, hr, hrel⟩
    refine ⟨rv, hr, by omega, oldName_new digitFree_v, ?_, hext, hinv', rv, Regs.set_same _ _ _,
      hrel⟩
    exact hag.trans (AgreeBelow.set digitFree_v hn0 _)

/-- `let x := f args` whose λpure call does not end: the arguments, then the call, on which the
oracle diverges or fails (`CfgHypD`'s clause on the calls of declarations that do not end). -/
theorem sim_fapTS_div {R : RtCtx} {Pg : IProg} {ρ : IEnv} {env : Compiler.Env}
    {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : Name}
    {args : Array (Arg .impure)} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (hty : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) (hctx : ctx.prog = Pg)
    (hsig : FSig Pg f d ps rt) (hlen : args.size = ps.length)
    (hdc : ∀ (vs : List IVal) (rvs : List RuntimeValue), HeapInv m₀ → RvListT R m₀ ps vs rvs →
      (∀ n, callDecl Pg n f vs = .timeout) →
      DivOrFailI (call (sym (mangle (nameStr f))) rvs.toArray m₀)) :
    TripleS ctx T call (genLet env (.fap f args) rt)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧ HeapInv m ∧
        (∀ j, evalLet Pg j ρ (.fap f args) = .timeout) ∧ NamesBelow env n₀ ∧ RhoFC ρ)
      (fun _ _ _ _ => False) := by
  simp only [genLet]
  refine TripleS.bind_det (sigOf_runF hctx hsig) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hlen]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
  have hlmap : (args.toList.zip ps).map (·.1) = args.toList :=
    List.map_fst_zip (by simp [hlen])
  have hlsnd : (args.toList.zip ps).map (·.2) = ps :=
    List.map_snd_zip (by simp [hlen])
  let Fr : List IVal → Prop := fun vs =>
    (∀ n, callDecl Pg n f vs = .timeout) ∧ HeapInv m₀ ∧ vs.length = args.size
  refine TripleS.bind (TripleS.conseq (TripleS.exists (ι := List IVal) fun X =>
      TripleS.by_cases (P := fun n r m => n = n₀ ∧ r = regs₀ ∧ m = m₀ ∧ n₀ ≤ n₀ ∧
          AgreeBelow n₀ regs₀ regs₀)
        (Q := fun names n r m => ArgsPostT R m₀ X n₀ regs₀ ((args.toList.zip ps).map (·.2))
          names n r m ∧ Fr X)
        ((VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          ((args.toList.zip ps).map (·.1)).mapM (argVal ρ) = .ok X) ∧ Fr X)
        (fun hS => TripleS.conseq (TripleS.frame (Fr X) (argsList_specTS hS.1.1 hS.1.2.1
            hS.1.2.2.1 _ X n₀ regs₀ hS.1.2.2.2 hty)) (fun n r m h => ⟨h, hS.2⟩)
          (fun _ _ _ _ h => h))
        (argsList_shapeTS _ _ hty)) ?_ (fun _ _ _ _ h => h)) fun names => ?_
  · rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hdiv, hnb, hfc⟩
    obtain ⟨vs, hargs, hcd⟩ := evalLet_fap_divP hdiv
    refine ⟨vs, ⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩,
      ⟨hvs, hnb, hfc, ?_⟩, hcd, hinv, (argVals_get hargs).1⟩
    rw [hlmap]; exact hargs
  · have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
        TripleS ctx T call (addRef f) (Q ()) Q := fun Q => by
      unfold addRef; exact TripleS.modifyMod _ Q
    refine TripleS.conseq (TripleS.bind (hadd _) fun _ => TripleS.bind (TripleS.fresh _) fun x =>
      TripleS.bind (TripleS.emit_call _) fun _ => TripleS.pure x (fun _ _ _ _ => False)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨vs, ⟨hmeq, hn0, hag, hnl, hnames⟩, hcd, hinv, hvsl⟩
    rw [hmeq]
    have hvl : vs.length = names.length := by
      rw [hnl, hvsl, hlsnd, hlen]
    obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := regs) (R := R) (m := m₀) names vs
      ((args.toList.zip ps).map (·.2)) hvl.symm (by rw [hnl] at *; omega)
      (fun j h1 h2 h3 => (hnames j h1 (by omega) (by omega)).2.2)
    rw [hlsnd] at hrl
    exact ⟨rvs, hm, .inl (hdc vs rvs hinv hrl hcd)⟩

/-- The generated code of `let x := f args` other than a self tail call, `f` a callee with a
signature: `sim_div_let_call` with the strong triples of the call (`sim_fapTS`, `sim_fapTS_div`). -/
theorem sim_div_fap_normal (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {dd : Decl .impure} {ps : List RTy}
    {rt' : RTy} {env : Compiler.Env} {ρ : IEnv} (hval : d.value = .fap f args)
    (hsig : FSig Pg f dd ps rt') (hn : args.size = ps.length)
    (hargs : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) (hty : rtyOf d.type = .ok rt')
    (hΓx : Γ d.fvarId = some rt') (hobj : EnvTy Γ env) (hjo : JpsTy Δ env)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      (rty d.type >>= fun bt => genLet env d.value bt >>= fun r =>
        genCode (match d.value with
          | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, bt)) env.jps
              (env.ctors.insert d.fvarId i.name)
          | _ => Compiler.Env.mk (env.vars.insert d.fvarId (r, bt)) env.jps env.ctors) k)
      (CPreD R Pg ctx T call m₀ env ρ (.let d k)) := by
  obtain ⟨callT, hle, hfwd, hdc, -⟩ := H
  have hctx := (hfwd 0).prog
  simp only [rty, hty, pure_bind]
  refine sim_div_let_call hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_) (fun n₀ regs₀ m₁ => ?_) ih
  · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
      sim_fapTS (ctx := ctx) (T := T) (call := call) (m₀ := m₂)
        (fun s vs m h => hle s vs m (h.imp_right hE.trans)) (R := R) (Pg := Pg) (kf := kf)
        (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀)
        (f := f) (args := args) (d := dd) (ps := ps) (rt := rt')
        hargs hctx hsig hn
        (fun j hj => (hfwd kf).csT f dd ps rt' hsig j hj)
    have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
    rw [← hval] at hlet
    refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨-, -, hnb, hext, hsem⟩
    exact ⟨⟨hsem, hsem.1 ▸ hnb, fcEnv_rhoFC ρ⟩, hsem.2.2.1 ▸ hext⟩
  · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
      sim_fapTS_div (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg)
        (ρ := fcEnv ρ) (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₂)
        (f := f) (args := args) (d := dd) (ps := ps) (rt := rt')
        hargs hctx hsig hn
        (fun vs rvs hinv hrl hcd => hdc f dd ps rt' vs rvs m₂ hsig hE hinv hrl hcd)
    have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
    rw [← hval] at hlet
    refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hlfc, -, hvs, hnb, hinv, hext, hd⟩
    refine ⟨⟨rfl, rfl, rfl, hvs, hinv, fun j => ?_, hnb, fcEnv_rhoFC ρ⟩, hext⟩
    rw [evalLet_fc hlfc]; exact hd j

/-- **`let x := f args` that does not end, `f` a callee with a signature other than the
declaration's own loop**: the call returns and the continuation does not end, or the call does
not end and the oracle diverges or fails at it. -/
theorem sim_div_case_letFapT (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {dd : Decl .impure} {ps : List RTy}
    {rt' : RTy} (hval : d.value = .fap f args) (hsig : FSig Pg f dd ps rt')
    (hn : args.size = ps.length) (hargs : ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2)
    (hty : rtyOf d.type = .ok rt') (hΓx : Γ d.fvarId = some rt')
    (hfne : ∀ s pps, sl = some (s, pps) → f ≠ s) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  have hsl : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps := by
    obtain ⟨_, -, hfwd, -⟩ := H; exact (hfwd 0).loop
  have hsl0 : sl = none → ctx.loop = none := by
    obtain ⟨_, -, hfwd, -⟩ := H; exact (hfwd 0).noLoop
  intro env hobj hjo ρ
  have normal := sim_div_fap_normal (ρ := ρ) H hval hsig hn (fun p hp => (hargs p hp).toEnv hobj) hty
    hΓx hobj hjo ih
  rw [genCode]
  refine CTripleD.bind_read ?_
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

/-! ## The case lemmas -/

theorem evalLet_lit_ne_div {ρ : IEnv} {l : LitValue} :
    ¬ ∀ n, evalLet Pg n ρ (.lit l) = .timeout := fun h => by
  have := h 1
  simp [evalLet] at this

theorem evalLet_uproj_ne_div {ρ : IEnv} {i : Nat} {x : FVarId} :
    ¬ ∀ n, evalLet Pg n ρ (.uproj i x) = .timeout := fun h => by
  have := h 1
  simp only [evalLet] at this
  unfold scalarAt at this
  split at this
  · simp only [Res.ofOption] at this; split at this <;> cases this
  · cases this

theorem evalLet_sproj_ne_div {ρ : IEnv} {nn off : Nat} {x : FVarId} :
    ¬ ∀ n, evalLet Pg n ρ (.sproj nn off x) = .timeout := fun h => by
  have := h 1
  simp only [evalLet] at this
  unfold scalarAt at this
  split at this
  · simp only [Res.ofOption] at this; split at this <;> cases this
  · cases this

/-- **`let x := n` (a fixed-width literal) that does not end**: the continuation does not end. -/
theorem sim_div_case_letLit {d : LetDecl .impure} {k : Code .impure} {l : LitValue} {kk wd : Nat}
    (hval : d.value = .lit l) (hlit : litUInt l = some (kk, wd)) (hty : rtyOf d.type = .ok (.u wd))
    (hΓx : Γ d.fvarId = some (.u wd)) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine sim_div_let_term hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_)
      (by rw [hval]; exact evalLet_lit_ne_div) ih
    · have hlet := sim_lit_uintS (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg) (kf := kf)
        (ρ := fcEnv ρ) (env := env) (w' := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) hlit
      rw [← hval] at hlet
      exact TripleS.conseq hlet (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ _ h => h)

/-- **`let x := uproj i y` that does not end**: the continuation does not end. -/
theorem sim_div_case_letUproj (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {i : Nat} {x : FVarId}
    (hval : d.value = .uproj i x) (hty : rtyOf d.type = .ok (.u 64))
    (hΓx : Γ d.fvarId = some (.u 64)) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, -, hfwd, -⟩ := H
  obtain ⟨sg64, hT64⟩ := (hfwd 0).int64
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine sim_div_let_term hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_)
      (by rw [hval]; exact evalLet_uproj_ne_div) ih
    · have hlet := sim_uprojS (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg) (kf := kf)
        (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (i := i)
        (x := x) hT64
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨hlfc, -, -, -, hsem⟩
      rw [hval] at hlfc
      refine ⟨hsem, fcEnv_rhoFC ρ, ?_⟩
      intro ci objs sc hx
      rw [fcEnv_agree hlfc.1] at hx
      exact hlfc.2 ci objs sc hx

/-- **`let x := sproj n off y` that does not end**: the continuation does not end. -/
theorem sim_div_case_letSproj (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {nn off : Nat} {x : FVarId} {wd : Nat} (hval : d.value = .sproj nn off x)
    (hty : rtyOf d.type = .ok (.u wd)) (hw8 : wd = 8 ∨ wd = 16 ∨ wd = 32 ∨ wd = 64)
    (hΓx : Γ d.fvarId = some (.u wd)) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, -, hfwd, -⟩ := H
  obtain ⟨sg, hT8⟩ := (hfwd 0).int8
  obtain ⟨sg16, hT16⟩ := (hfwd 0).int16
  obtain ⟨sg32, hT32⟩ := (hfwd 0).int32
  obtain ⟨sg64, hT64⟩ := (hfwd 0).int64
  obtain ⟨sgw, hTw⟩ : ∃ sgw, (T (.i wd)).val = .integerType ⟨wd, sgw⟩ := by
    rcases hw8 with rfl | rfl | rfl | rfl
    · exact ⟨_, hT8⟩
    · exact ⟨_, hT16⟩
    · exact ⟨_, hT32⟩
    · exact ⟨_, hT64⟩
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine sim_div_let_term hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_)
      (by rw [hval]; exact evalLet_sproj_ne_div) ih
    · have hlet := sim_sprojS (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg) (kf := kf)
        (ρ := fcEnv ρ) (env := env) (w' := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁) (n := nn)
        (off := off) (x := x) hTw (by rcases hw8 with rfl | rfl | rfl | rfl <;> simp)
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨hlfc, hfv, -, -, hsem⟩
      rw [hval] at hlfc hfv
      refine ⟨hsem, fcEnv_rhoFC ρ, ?_⟩
      intro ci objs sc hx
      rw [fcEnv_agree hlfc] at hx
      exact hfv.1 wd hty ci objs sc hx

end PureVeir.Proof
