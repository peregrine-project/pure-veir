module

public import PureVeir.Proof.DivCases.Stmt
public import PureVeir.Proof.DivCases.GenS
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Cases of the divergence simulation

One lemma per constructor of `CodeOKB`, each an implication between `CfgSimD` instances (premise:
the induction hypothesis for the sub-codes), as the forward case lemmas of `SimCfgCases/` and
CertiRocq's `LLVM_sim_cases_*.v`:

* `return` and `unreachable` (`sim_div_case_ret`, `sim_div_case_unreach`): λpure's run of these
  codes ends (a value or stuck), so the precondition does not hold; the shape of the emitted
  blocks is that of the forward simulation (`CTripleD.of_cTriple_false`);
* `jmp` (`sim_div_case_jmp`): the arguments (`argsList_specTS`, operations that return) and the
  branch to the join point's block, whose body does not end on them (`JpOKD`);
* `jp` (`sim_div_case_jp`): the code with the join point bound does not end; the join point's
  block does not return on the arguments on which its body does not end (the induction
  hypothesis for the body gives `JpOKD`);
* the self tail call (`sim_div_case_self`): the arguments and the branch to the loop header, on
  arguments on which the declaration's λpure call does not end: a tail of `LoopTails`, the guard
  of the parametrised coinduction.

The inversions of λpure's runs that do not end (`evalCode_jmp_divP`, `evalCode_cases_divP`) are
those of lean-to-lambdabox's `Middle/Div/PureDivSplit.lean`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Runs of λpure that do not end -/

theorem res_bind_timeoutP {α β : Type} {x : Res α} {f : α → Res β} :
    Res.bind x f = .timeout ↔ x = .timeout ∨ ∃ a, x = .ok a ∧ f a = .timeout := by
  cases x <;> simp [Res.bind]

theorem argVal_ne_timeoutP (ρ : IEnv) (a : Arg .impure) : argVal ρ a ≠ .timeout := by
  unfold argVal
  split
  · cases h : ρ.find? _ <;> simp [Res.ofOption]
  · simp

theorem mapM_loop_argVal_ne_timeoutP (ρ : IEnv) :
    ∀ (l : List (Arg .impure)) (bs : List IVal), List.mapM.loop (argVal ρ) l bs ≠ .timeout
  | [], _ => by simp [List.mapM.loop, pure]
  | a :: l, bs => by
    intro e
    change Res.bind (argVal ρ a) (fun b => List.mapM.loop (argVal ρ) l (b :: bs)) = _ at e
    rcases res_bind_timeoutP.1 e with e | ⟨_, -, e⟩
    · exact argVal_ne_timeoutP ρ a e
    · exact mapM_loop_argVal_ne_timeoutP ρ l _ e

theorem argVals_ne_timeoutP (ρ : IEnv) (args : Array (Arg .impure)) : argVals ρ args ≠ .timeout :=
  mapM_loop_argVal_ne_timeoutP ρ args.toList []

/-- **A jump that does not end** does not end in the join point's body with the arguments
bound. -/
theorem evalCode_jmp_divP {P : IProg} {ρ : IEnv} {j : FVarId} {args : Array (Arg .impure)}
    (h : ∀ n, evalCode P n ρ (.jmp j args) = .timeout) :
    ∃ vs ρ' ps body, argVals ρ args = .ok vs ∧ ρ.find? j = some (.jp ρ' ps body) ∧
      ps.length = vs.length ∧ ∀ n, evalCode P n (bindParams ρ' ps vs) body = .timeout := by
  have e1 := h 1
  cases ha : argVals ρ args with
  | stuck =>
    change Res.bind (argVals ρ args) _ = _ at e1
    rw [ha] at e1; cases e1
  | timeout => exact absurd ha (argVals_ne_timeoutP ρ args)
  | ok vs =>
    change Res.bind (argVals ρ args) _ = _ at e1
    rw [ha] at e1
    simp only [Res.bind] at e1
    split at e1
    · rename_i ρ' ps body hj
      split at e1
      · rename_i hl
        refine ⟨vs, ρ', ps, body, rfl, hj, by simpa using hl, fun n => ?_⟩
        have e := h (n + 1)
        change Res.bind (argVals ρ args) _ = _ at e
        rw [ha] at e
        simp only [Res.bind, hj, hl, ite_true] at e
        exact e
      · cases e1
    · cases e1

/-- **A `cases` that does not end** does not end in the alternative of the scrutinee's tag. -/
theorem evalCode_cases_divP {P : IProg} {ρ : IEnv} {c : Cases .impure}
    (h : ∀ n, evalCode P n ρ (.cases c) = .timeout) :
    ∃ t code, (ρ.find? c.discr).bind tagOf = some t ∧ altForTag c.alts.toList t = some code ∧
      ∀ n, evalCode P n ρ code = .timeout := by
  have e1 := h 1
  simp only [evalCode] at e1
  split at e1
  · rename_i t ht
    split at e1
    · rename_i code hc
      refine ⟨t, code, ht, hc, fun n => ?_⟩
      have e := h (n + 1)
      simp only [evalCode, ht, hc] at e
      exact e
    · cases e1
  · cases e1

/-! ## Rules -/

variable {rcOn : Bool} {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {R : RtCtx}
  {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy} {m₀ : MemoryState}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx} {G : List MBlock → TailSet}

theorem CTripleD.throwM {e : String} {P : List MBlock → Nat → Regs → MemoryState → Prop} :
    CTripleD ctx T call G (Compiler.throwM e : GenM Unit) P := by
  intro fs ms fs' ms' h; cases h

theorem CTripleD.of_forall {ι : Type} [Inhabited ι] {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Pi : ι → List MBlock → Nat → Regs → MemoryState → Prop}
    (h : ∀ i, CTripleD ctx T call G g (Pi i))
    (hP : ∀ bs n r m, P bs n r m → ∃ i, Pi i bs n r m) :
    CTripleD ctx T call G g P := by
  intro fs ms fs' ms' hr
  obtain ⟨hn, new, term, more, hb, hl, -⟩ := h default fs ms fs' ms' hr
  refine ⟨hn, new, term, more, hb, hl, fun bs hres regs m hp => ?_⟩
  obtain ⟨i, hi⟩ := hP _ _ _ _ hp
  obtain ⟨-, new', term', more', hb', -, hs'⟩ := h i fs ms fs' ms' hr
  obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hb.symm.trans hb')
  exact hs' bs hres regs m hi

/-- A block closed by `br l args`. -/
theorem CTripleD.br (l : String) (args : List MArg)
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    (h : ∀ bs n regs m, P bs n regs m → DivTailG T call bs (G bs) [] (.br l args) regs m) :
    CTripleD ctx T call G (terminate (.br l args)) P := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  exact ⟨Nat.le_refl _, [], .br l args, [], by simp [closeBlock], LabelsIn.nil _ _,
    fun bs _ regs m hp => h bs _ regs m hp⟩

/-- The forward simulation of `c` gives the shape of its blocks; a code whose λpure run ends at
some fuel from every environment has no state of `CPreD`. -/
theorem cfgSimD_of_ends [NoKinds R] (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {c : Code .impure}
    (hc : CodeOKB rcOn R Pg sl Δ rt Γ c) (hend : ∀ ρ, ¬ ∀ kf, evalCode Pg kf ρ c = .timeout) :
    CfgSimD ctx T call R Pg m₀ Δ Γ c := by
  obtain ⟨callT, -, hfwd, -⟩ := H
  intro env henv hjps ρ
  have h := sim_cfg_split rcOn ctx T callT R Pg sl rt 0 m₀ (hfwd 0) Δ Γ c hc env henv hjps ρ .erased
  rw [NoKinds.bit (R := R)] at h
  exact CTripleD.of_cTriple_false h fun bs n r m h => hend ρ h.2.2.2.2.1

/-! ## `return`, `unreachable` -/

theorem sim_div_case_ret [NoKinds R] (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {x : FVarId}
    (hx : Γ x = some rt) : CfgSimD ctx T call R Pg m₀ Δ Γ (.return x) :=
  cfgSimD_of_ends H (.ret x hx) fun _ => evalCode_return_ne_timeout

theorem sim_div_case_unreach [NoKinds R] (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) (e : Expr) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.unreach e) :=
  cfgSimD_of_ends H (.unreach e) fun _ => evalCode_unreach_ne_timeout

/-! ## `jmp` -/

/-- **A jump whose λpure run does not end**: the arguments, then the branch to the join point's
block, whose tail does not return (`JpOKD`). -/
theorem sim_div_jmp_cfg {env : Compiler.Env} {ρ : IEnv} {j : FVarId} {args : Array (Arg .impure)}
    (hargs : ∀ l ps, env.jps[j]? = some (l, ps) → ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env (.jmp j args))
      (CPreD R Pg ctx T call m₀ env ρ (.jmp j args)) := by
  rw [genCode]
  split
  · rename_i l ps hjp
    have hty : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2 := hargs l ps hjp
    split
    · exact CTripleD.throw
    · rename_i hlen
      have hlen' : ps.length = args.size := by simpa using hlen
      let L := args.toList.zip ps
      have hL2 : L.map (·.2) = ps := List.map_snd_zip (by simp [hlen'])
      have hlmap : L.map (·.1) = args.toList := List.map_fst_zip (by simp [hlen'])
      refine CTripleD.of_forall (ι := Nat × Regs × MemoryState × List IVal × IEnv × List FVarId ×
          Code .impure)
        (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
          CPreD R Pg ctx T call m₀ env ρ (.jmp j args) bs n r m ∧ ArgsFC ρ args ∧
          argVals ρ args = .ok i.2.2.2.1 ∧
          ρ.find? j = some (.jp i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2) ∧
          i.2.2.2.2.2.1.length = i.2.2.2.1.length ∧
          (∀ kf, evalCode Pg kf (bindParams i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.1) i.2.2.2.2.2.2 =
            .timeout) ∧
          ∀ kf, SrcOK R Pg ctx.self kf (bindParams i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.1)
            i.2.2.2.2.2.2) (fun i => ?_) ?_
      · obtain ⟨n₀, regs₀, m₁, vs, ρ', xs, body⟩ := i
        let Φ : List MBlock → Prop := fun bs =>
          JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρ n₀ regs₀ m₁ ∧
          HeapInv m₁ ∧ Extends m₀ m₁ ∧ argVals ρ args = .ok vs ∧ ρ.find? j = some (.jp ρ' xs body) ∧
          xs.length = vs.length ∧
          (∀ kf, evalCode Pg kf (bindParams ρ' xs vs) body = .timeout) ∧
          ∀ kf, SrcOK R Pg ctx.self kf (bindParams ρ' xs vs) body
        refine CTripleD.bind (Q' := fun bs names n r m =>
            ArgsPostT R m₁ vs n₀ regs₀ (L.map (·.2)) names n r m ∧ Φ bs) (fun bs => ?_)
          (fun names => ?_)
        · by_cases hφ : VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
              argVals (fcEnv ρ) args = .ok vs
          · refine TripleS.conseq (TripleS.frame (Φ bs) (argsList_specTS hφ.1 hφ.2.1
              (fcEnv_rhoFC ρ) L vs n₀ regs₀ (by rw [hlmap]; exact hφ.2.2) hty)) ?_
              (fun _ _ _ _ h => h)
            rintro n r m ⟨rfl, rfl, rfl, ⟨-, -, hinv, hext, -, -, hjpok, -⟩, -, hav, hj', hxs, hd, hs⟩
            exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩, hjpok, hinv, hext, hav, hj',
              hxs, hd, hs⟩
          · refine TripleS.conseq (argsList_shapeTS L _ hty) ?_ (fun _ _ _ _ h => h)
            rintro n r m ⟨rfl, rfl, rfl, ⟨hvs, hnb, -, -, -, -, -, -⟩, hafc, hav, -⟩
            exact hφ ⟨hvs, hnb, by rw [argVals_fc hafc]; exact hav⟩
        · refine CTripleD.br _ _ fun bs n r m hp => ?_
          obtain ⟨⟨hmeq, hn0, hag, hnl, hnames⟩, hjpok, hinv, hext, hav, hj', hxs, hd, hs⟩ := hp
          subst hmeq
          have hvl : vs.length = names.length := by
            rw [hnl]; simp only [L, List.length_map, List.length_zip, Array.length_toList, hlen']
            have := (argVals_get hav).1
            omega
          obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := r) (R := R) (m := m) names vs (L.map (·.2))
            hvl.symm (by rw [← hnl]; exact hvl.symm) (fun j h1 h2 h3 => (hnames j h1 h2 h3).2.2)
          rw [hL2] at hrl
          obtain ⟨b, hb, -, hbl, hrun⟩ := hjpok j l ps ρ' xs body hjp hj'
          obtain ⟨r'', hr''⟩ := bindInto_some r b.args rvs (by rw [hbl, hxs]; exact hrl.1)
          exact DivTailG.branch (execOps_nil _ _ _) rfl hm hb hr''
            (.inl (hrun r m vs rvs hag (Extends.refl _) hinv hext hrl hd hs r'' hr''))
      · rintro bs n r m hp
        obtain ⟨-, -, -, -, hdiv, hsok, -⟩ := id hp
        obtain ⟨vs, ρ', xs, body, hav, hj', hxs, he⟩ := evalCode_jmp_divP hdiv
        refine ⟨(n, r, m, vs, ρ', xs, body), rfl, rfl, rfl, hp, (hsok 1).1, hav, hj', hxs, he,
          fun kf => ?_⟩
        have := hsok (kf + 1)
        simp only [SrcOK] at this
        exact this.2 vs ρ' xs body hav hj'
  · exact CTripleD.throwM

theorem sim_div_case_jmp {j : FVarId} {args : Array (Arg .impure)}
    (hargs : ∀ ps, Δ j = some ps → ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.jmp j args) := by
  intro env hobj hjo ρ
  exact sim_div_jmp_cfg fun l ps hl p hp => (hargs ps (hjo j l ps hl) p hp).toEnv hobj

/-! ## Join points -/

theorem JpOKD.mono {Pg : IProg} {self : Name} {G : TailSet} {bs : List MBlock}
    {env : Compiler.Env} {ρ : IEnv} {n n' : Nat} {regs regs' : Regs} {m m' : MemoryState}
    (h : JpOKD R Pg self T call G bs m₀ env ρ n regs m) (hn : n ≤ n') (ha : AgreeBelow n regs regs')
    (he : Extends m m') : JpOKD R Pg self T call G bs m₀ env ρ n' regs' m' := by
  intro j l ps ρ' xs body hj hρ
  obtain ⟨b, hb, hl, hal, hrun⟩ := h j l ps ρ' xs body hj hρ
  exact ⟨b, hb, hl, hal, fun regs₁ m₁ vs rvs ha₁ he₁ =>
    hrun regs₁ m₁ vs rvs (ha.trans (ha₁.mono hn)) (he.trans he₁)⟩

/-- The join points of the enclosing code, seen from the body of a join point. -/
theorem JpOKD.params {Pg : IProg} {self : Name} {G : TailSet} {bs : List MBlock}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState}
    {xs : List FVarId} {vs : List IVal} (h : JpOKD R Pg self T call G bs m₀ env ρ n regs m)
    (hjps : env'.jps = env.jps) (hvs : ∀ v ∈ vs, IVal.FirstClass v) :
    JpOKD R Pg self T call G bs m₀ env' (bindParams ρ xs vs) n regs m := by
  intro j l ps ρ' ys body hj hρ
  rw [hjps] at hj
  exact h j l ps ρ' ys body hj (find?_append_jp _ ρ (zip_fc hvs) hρ)

/-- **A join point whose λpure run does not end**: the code `k` with the join point bound does not
end; the join point's block does not return on arguments on which its body does not end. -/
theorem sim_div_jp_cfg {env : Compiler.Env} {ρ : IEnv} {d : FunDecl .impure} {k : Code .impure}
    {Ek Eb : Compiler.Env → Prop} {ps : List RTy}
    (hK : ∀ l, Ek { env with jps := env.jps.insert d.fvarId (l, ps) })
    (hB : ∀ names : List String,
      Eb { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars })
    (hjobj : JpsTy Δ env) (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps)
    (hΔ : Δ d.fvarId = some ps)
    (ihk : ∀ env', Ek env' → JpsTy Δ env' → ∀ ρ,
      CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env' k) (CPreD R Pg ctx T call m₀ env' ρ k))
    (ihb : ∀ env', Eb env' → JpsTy Δ env' → ∀ ρ,
      CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env' d.value)
        (CPreD R Pg ctx T call m₀ env' ρ d.value)) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env (.jp d k))
      (CPreD R Pg ctx T call m₀ env ρ (.jp d k)) := by
  intro fs ms fs' ms' h
  rw [genCode] at h
  obtain ⟨l, fs1, ms1, hl, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hl; cases hl
  obtain ⟨ps0, fs1', ms1', hpsr, h⟩ := GenM.bind_ok h
  rw [mapM_rty_runT _ _ hps] at hpsr; cases hpsr
  obtain ⟨u, fs2, ms2, hk, h⟩ := GenM.bind_ok h
  obtain ⟨names, fs3, ms3, hn, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  let len := d.params.toList.length
  have hpl : ps.length = len := mapM_rtyOf_length _ _ hps
  let l := "jp" ++ toString fs.next
  let envK : Compiler.Env := { env with jps := env.jps.insert d.fvarId (l, ps) }
  let ρK : IEnv := (d.fvarId, .jp ρ (jpParams d) d.value) :: ρ
  let pnames := (List.range' fs2.next len).map (nm "p")
  let envB : Compiler.Env := { env with vars := foldVars (d.params.toList.zip (pnames.zip ps)) env.vars }
  have hobjK : Ek envK := hK l
  have hjK : JpsTy Δ envK := by
    intro j l' ps' hj
    simp only [envK, Std.HashMap.getElem?_insert] at hj
    split at hj
    · rename_i hdj
      cases hj; simp only [beq_iff_eq] at hdj; rw [← hdj]; exact hΔ
    · exact hjobj j l' ps' hj
  have hobjB : Eb envB := hB pnames
  have hjB : JpsTy Δ envB := hjobj
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk envK hobjK hjK ρK _ _ _ _ hk
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ := ihb envB hobjB hjB ρ _ _ _ _ h
  let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
  have hlenp : pnames.length = len := by simp [pnames]
  refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, ?_⟩
  · simp only at hnK hnB ⊢; omega
  · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
  · simp only at hnK hlK hnB hlB ⊢
    have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
      ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
    have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
    refine this.perm ?_
    have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
    simpa using this
  · intro bs hres regs m hp
    obtain ⟨hvs, hnb, hinv, hext, hdiv, hsok, hjp, hlp⟩ := hp
    have hdivK : ∀ kf, evalCode Pg kf ρK k = .timeout := fun kf => by
      have := hdiv (kf + 1); rw [evalCode] at this; exact this
    have hsokK : ∀ kf, SrcOK R Pg ctx.self kf ρK k := fun kf => by
      have := hsok (kf + 1); simp only [SrcOK] at this; exact this
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    refine hsemK bs hresK regs m ⟨?_, ?_, hinv, hext, hdivK, hsokK, ?_, hlp⟩
    · show VarState R m envK (fcEnv ρK) regs
      rw [fcEnv_cons_jp]; exact hvs
    · exact hnb.mono (Nat.le_succ _)
    · intro j l' ps' ρ' xs body hj hρ
      simp only [envK, Std.HashMap.getElem?_insert] at hj
      by_cases hjd : (d.fvarId == j) = true
      · rw [ite_eq_left hjd] at hj
        cases hj
        simp only [ρK, IEnv.find?_cons, hjd, ite_true, Option.some.injEq, IVal.jp.injEq] at hρ
        obtain ⟨rfl, rfl, rfl⟩ := hρ
        have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by rw [hpl]; simp [jpParams, len], by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs hag hext' hinv' hext₀' hrv hdivb hsrcb regs'' hbind
        have hargl : jpB.args.length = rvs.length := bindInto_length hbind
        have hlr : rvs.length = len := by
          have := hargl
          simp only [jpB, pnames, List.length_zip, List.length_map, List.length_range', hpl] at this
          omega
        have hlv : vs.length = len := by rw [hrv.1]; exact hlr
        obtain ⟨hreg, hagB⟩ := bindInto_names regs' len fs2.next (ps.map RTy.mty) rvs regs''
          (by simp [hpl]) hbind
        obtain ⟨-, newB', termB', moreB', hbB', -, hsemB'⟩ :=
          ihb envB hobjB hjB (bindParams ρ (jpParams d) vs) _ _ _ _ h
        obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbB.symm.trans hbB')
        have hops : jpB.ops.toList = newB := by simp [jpB]
        rw [hops]
        have hag0 : AgreeBelow fs.next regs regs'' :=
          (hag.mono (Nat.le_succ _)).trans (hagB.mono (by simp only at hnK; omega))
        have hfcv := hrv.firstClass
        refine hsemB' bs hresB regs'' m' ⟨?_, ?_, hinv', hext₀', hdivb, hsrcb, ?_, hlp⟩
        · have hvs0 : VarState R m' { vars := env.vars } (fcEnv ρ) regs'' :=
            hvs.mono hnb hext' hag0
          have := varState_paramsT (R := R) (m := m') (regs := regs'') d.params.toList pnames ps vs rvs
            (by simp [pnames, len]) (by rw [hpl]) (by rw [hlv]) (by rw [hlr])
            (fun j hj => by
              have hj' : j < rvs.length := by omega
              have hjv : j < vs.length := by omega
              have hjt : j < ps.length := by omega
              refine ⟨nm "p" (fs2.next + j), rvs[j], ps[j], by
                simp only [pnames, List.getElem?_map]
                rw [List.getElem?_range' (by simpa [len] using hj)]; simp, by simp [hj'], by simp [hjt], ?_,
                vs[j], by simp [hjv], hrv.2.2 j hjv hj' hjt⟩
              rw [hreg j hj]; simp [hj'])
            env.vars (fcEnv ρ) hvs0
          unfold bindParams
          rw [fcEnv_append, fcEnv_of_fc _ (zip_fc hfcv)]
          exact this
        · have := namesBelow_foldVars (n := fs2.next + len) (d.params.toList.zip (pnames.zip ps))
            env.vars (fun e he => by
              have he2 := (List.of_mem_zip (List.of_mem_zip he).2).1
              simp only [pnames, List.mem_map, List.mem_range'_1] at he2
              obtain ⟨c, hc, hce⟩ := he2
              rw [← hce]; exact ⟨"p", c, digitFree_p, by omega, rfl⟩)
            (hnb.mono (by simp only at hnK ⊢; omega))
          exact this
        · exact ((hjp.params (env' := envB) rfl hfcv).mono (by simp only at hnK ⊢; omega) hag0 hext')
      · rw [ite_eq_right hjd] at hj
        simp only [ρK, IEnv.find?_cons, hjd, Bool.false_eq_true, ite_false] at hρ
        exact (hjp.mono (Nat.le_succ _) (AgreeBelow.refl _ _) (Extends.refl _)) j l' ps' ρ' xs body hj hρ

theorem sim_div_case_jp {d : FunDecl .impure} {k : Code .impure} {ps : List RTy}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hΔ : Δ d.fvarId = some ps)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < ps.length), Γ d.params[j].fvarId = some ps[j])
    (ihb : CfgSimD ctx T call R Pg m₀ Δ Γ d.value) (ihk : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.jp d k) := by
  intro env hobj hjo ρ
  refine sim_div_jp_cfg (Ek := EnvTy Γ) (Eb := EnvTy Γ) (fun l => hobj) (fun names => ?_) hjo hps hΔ
    ihk ihb
  refine envTy_foldVars (Γ := Γ) _ env.vars (fun e he => ?_) hobj
  obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
  simp only [List.getElem_zip, List.length_zip] at hjj ⊢
  exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)

/-! ## Self tail calls -/

/-- **A call `f args` that does not end**: the arguments are values and the call is out of fuel at
every fuel. -/
theorem evalLet_fap_divP {P : IProg} {ρ : IEnv} {f : Name} {args : Array (Arg .impure)}
    (h : ∀ n, evalLet P n ρ (.fap f args) = .timeout) :
    ∃ vs, argVals ρ args = .ok vs ∧ ∀ n, callDecl P n f vs = .timeout := by
  have e0 := h 1
  change Res.bind (argVals ρ args) (fun vs => callDecl P 0 f vs) = _ at e0
  cases ha : argVals ρ args with
  | ok vs =>
    refine ⟨vs, rfl, fun n => ?_⟩
    have e := h (n + 1)
    change Res.bind (argVals ρ args) (fun vs => callDecl P n f vs) = _ at e
    rw [ha] at e
    exact e
  | stuck => rw [ha] at e0; cases e0
  | timeout => exact absurd ha (argVals_ne_timeoutP ρ args)

/-- **`let x := v; return x` does not end** only where `v` does not end. -/
theorem evalLet_of_let_return_div {P : IProg} {ρ : IEnv} {d : LetDecl .impure}
    (h : ∀ n, evalCode P n ρ (.let d (.return d.fvarId)) = .timeout) :
    ∀ n, evalLet P n ρ d.value = .timeout := by
  intro n
  cases n with
  | zero => rw [evalLet]
  | succ n =>
    have e := h (n + 2)
    rw [evalCode] at e
    cases hv : evalLet P (n + 1) ρ d.value with
    | timeout => rfl
    | stuck => rw [hv] at e; cases e
    | ok v =>
      rw [hv] at e
      change evalCode P (n + 1) ((d.fvarId, v) :: ρ) (.return d.fvarId) = _ at e
      simp only [evalCode, IEnv.find?_cons, beq_self_eq_true, ite_true] at e
      cases e

/-- **A self tail call whose λpure call does not end**: the arguments, then the branch to the
loop header, whose tail is one of the loop header's tails (`LoopTails`, the guard of the
parametrised coinduction). -/
theorem sim_div_self_cfg {env : Compiler.Env} {ρ : IEnv} {d : LetDecl .impure} {x : FVarId}
    {f : Name} {args : Array (Arg .impure)} {loop : String}
    (hty : ∀ p ∈ args.toList.zip ctx.selfParams, ArgTy env p.1 p.2) (hval : d.value = .fap f args)
    (hf : f = ctx.self) (hx : x = d.fvarId) (hlen : args.size = ctx.selfParams.length)
    (hloop : ctx.loop = some loop) :
    CTripleD ctx T call (LoopTails R Pg ctx m₀)
      ((args.toList.zip ctx.selfParams).mapM (fun (at_ : Arg .impure × RTy) => do
        return (← argAs env at_.1 at_.2, at_.2.mty)) >>= fun vs =>
        terminate (.br loop vs) >>= fun _ => pure ())
      (CPreD R Pg ctx T call m₀ env ρ (.let d (.return x))) := by
  subst hx
  let L := args.toList.zip ctx.selfParams
  have hL2 : L.map (·.2) = ctx.selfParams := List.map_snd_zip (by simp [hlen])
  refine CTripleD.of_forall (ι := Nat × Regs × MemoryState × List IVal)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
      CPreD R Pg ctx T call m₀ env ρ (.let d (.return d.fvarId)) bs n r m ∧ ArgsFC ρ args ∧
      argVals ρ args = .ok i.2.2.2 ∧ (∀ kf, callDecl Pg kf ctx.self i.2.2.2 = .timeout) ∧
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) i.2.2.2) body)) (fun i => ?_) ?_
  · obtain ⟨n₀, regs₀, m₁, vs⟩ := i
    let Φ : List MBlock → Prop := fun bs => LoopOKD ctx bs ∧ HeapInv m₁ ∧
      Extends m₀ m₁ ∧ argVals ρ args = .ok vs ∧ (∀ kf, callDecl Pg kf ctx.self vs = .timeout) ∧
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) vs) body)
    refine CTripleD.bind (Q' := fun bs names n r m =>
        ArgsPostT R m₁ vs n₀ regs₀ (L.map (·.2)) names n r m ∧ Φ bs) (fun bs => ?_) (fun names => ?_)
    · by_cases hφ : VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
          argVals (fcEnv ρ) args = .ok vs ∧ L.map (·.1) = args.toList
      · refine TripleS.conseq (TripleS.frame (Φ bs) (argsList_specTS hφ.1 hφ.2.1 (fcEnv_rhoFC ρ) L vs
          n₀ regs₀ (by rw [hφ.2.2.2]; exact hφ.2.2.1) hty)) ?_ (fun _ _ _ _ h => h)
        rintro n r m ⟨rfl, rfl, rfl, ⟨-, -, hinv, hext, -, -, -, hlp⟩, -, hav, hcd, hsc⟩
        exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩, hlp, hinv, hext, hav, hcd, hsc⟩
      · refine TripleS.conseq (argsList_shapeTS L _ hty) ?_ (fun _ _ _ _ h => h)
        rintro n r m ⟨rfl, rfl, rfl, ⟨hvs, hnb, -, -, -, -⟩, hafc, hav, -⟩
        exact hφ ⟨hvs, hnb, by rw [argVals_fc hafc]; exact hav, List.map_fst_zip (by simp [hlen])⟩
    · rw [bind_pure_unit]
      refine CTripleD.br _ _ fun bs n r m hp => ?_
      obtain ⟨⟨hmeq, hn0, hag, hnl, hnames⟩, hlp, hinv, hext, hav, hcd, hsc⟩ := hp
      subst hmeq
      have hvl : vs.length = names.length := by
        rw [hnl]; simp only [L, List.length_map, List.length_zip, Array.length_toList, hlen]
        have := (argVals_get hav).1
        omega
      obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := r) (R := R) (m := m) names vs (L.map (·.2))
        hvl.symm (by rw [← hnl]; exact hvl.symm) (fun j h1 h2 h3 => (hnames j h1 h2 h3).2.2)
      rw [hL2] at hrl
      obtain ⟨b, hb, hbl⟩ := hlp loop hloop
      obtain ⟨r'', hr''⟩ := bindInto_some r b.args rvs (by
        rw [hbl, ← hlen, ← hrl.1]; exact (argVals_get hav).1.symm)
      exact DivTailG.branch (execOps_nil _ _ _) rfl hm hb hr''
        (.inr ⟨loop, b, hloop, hb, rfl, rfl, r, vs, rvs, hinv, hext, hrl, hcd, hsc, hr''⟩)
  · rintro bs n r m hp
    obtain ⟨-, -, -, -, hdiv, hsok, -⟩ := id hp
    have hl := evalLet_of_let_return_div hdiv
    rw [hval] at hl
    obtain ⟨vs, hav, hcd⟩ := evalLet_fap_divP hl
    subst hf
    refine ⟨(n, r, m, vs), rfl, rfl, rfl, hp, ?_, hav, hcd, fun dd body j hd hb => ?_⟩
    · have := hsok 1
      simp only [SrcOK, hval, LetFC] at this
      exact this.1
    · have := hsok (j + 1)
      simp only [SrcOK] at this
      exact this.2.2.1 args hval trivial vs hav dd body hd hb

theorem CTripleD.bind_read {f : FnCtx → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    (h : CTripleD ctx T call G (f ctx) P) :
    CTripleD ctx T call G ((MonadReader.read : GenM FnCtx) >>= f) P := by
  intro fs ms fs' ms' hr
  exact h fs ms fs' ms' hr

theorem sim_div_case_self (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {s : Name} {ps : List RTy} {args : Array (Arg .impure)} (hsl' : sl = some (s, ps))
    (hval : d.value = .fap s args) (hn : args.size = ps.length)
    (hargs : ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d (.return d.fvarId)) := by
  obtain ⟨callT, -, hfwd, -⟩ := H
  have hsl := (hfwd 0).loop
  intro env hobj _ ρ
  obtain ⟨hs, hlp, hln⟩ := hsl s ps hsl'
  obtain ⟨loop, hloop⟩ := Option.isSome_iff_exists.mp hlp
  rw [genCode]
  refine CTripleD.bind_read ?_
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
      exact sim_div_self_cfg (fun p hp => (hargs p (by rw [← hln]; exact hp)).toEnv hobj) hval hf hx
        hlen hlp'
    · rename_i hcond
      cases hkx
      exfalso; apply hcond
      simp [hs, hn, hln]
  · rename_i hne
    exfalso
    exact hne _ _ _ _ _ (by rw [hval, hloop])

end PureVeir.Proof
