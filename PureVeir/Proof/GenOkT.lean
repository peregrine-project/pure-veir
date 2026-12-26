module

public import PureVeir.Proof.GenOk
public import PureVeir.Proof.SimDeclT

/-!
# Progress of the emitter on typed straight-line code

`genCode_okT`, `compileDeclT_ok`: as `genCode_ok`, `compileDecl_ok` for `StraightT` (scalar
literals, initialisation chains).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx}

theorem genLet_okT {Pg : IProg} {Γ : Ctx} {env : Compiler.Env} {e : LetValue .impure}
    (hΓ : EnvTy Γ env)
    (hctx : ctx.prog = Pg) (he : LetOK Pg e) (hao : LetArgsObj Γ e) (hs : LetScoped env e) :
    GOk ctx (genLet env e .obj) := by
  cases he with
  | lit k hk => simp only [genLet, litOf]; rw [if_pos hk]; exact GOk.boxConst k
  | erased => simp only [genLet]; rw [if_pos (by decide)]; exact GOk.boxConst 0
  | oproj i x =>
    simp only [genLet, coerce]
    exact GOk.bind (GOk.var hs) fun _ => GOk.bind (GOk.loadAt _ _ _) fun _ => GOk.pure _
  | ctor i args h1 h2 h3 h4 =>
    obtain ⟨hsz, hargs⟩ := hs
    have hc : (args.size != i.size) = false := by simp [hsz]
    simp only [genLet, hc, Bool.false_eq_true, ite_false, h4, coerce]
    refine GOk.bind (GOk.allocObj _ _ _) fun p => GOk.bind (GOk.forRange fun k hk => ?_)
      fun _ => GOk.pure _
    exact GOk.bind (GOk.argAs (hΓ.objArg (hao _ (Array.getElem_mem_toList _)))
      (hargs _ (Array.getElem_mem_toList _))) fun _ =>
      GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.pure _
  | ctor0 i args h1 h2 =>
    obtain ⟨hsz, -⟩ := hs
    have hc : (args.size != i.size) = false := by simp [hsz]
    simp only [genLet, hc, Bool.false_eq_true, ite_false, h1, ite_true]
    exact GOk.boxConst _
  | fap f args d hsig hlen =>
    simp only [genLet]
    refine GOk.bind_det (sigOf_run hctx hsig) ?_
    have hlen' : ((d.params.toList.map fun _ => RTy.obj).length != args.size) = false := by
      simp [hlen]
    simp only [hlen', Bool.false_eq_true, ite_false, coerce]
    refine GOk.bind (GOk.mapM_mem _ fun x hx => ?_) fun _ => GOk.bind (GOk.modifyMod _) fun _ =>
      GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
    have h1 := List.of_mem_zip hx
    have ht : x.2 = .obj := by
      have := h1.2; simp only [List.mem_map] at this; obtain ⟨_, -, h⟩ := this; exact h.symm
    rw [ht]
    exact GOk.bind (GOk.argAs (hΓ.objArg (hao _ h1.1)) (hs _ h1.1)) fun _ => GOk.pure _


/-- The variables of typed straight-line code are in scope. -/
inductive CodeScopedT : Compiler.Env → Code .impure → Prop
  | ret (env : Compiler.Env) (x : FVarId) : (env.vars[x]?).isSome → CodeScopedT env (.return x)
  | let (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) :
      LetScoped env d.value →
      (∀ (r : String) (bt : RTy) (env' : Compiler.Env),
        env'.vars = env.vars.insert d.fvarId (r, bt) → CodeScopedT env' k) →
      CodeScopedT env (.let d k)
  | sset (env : Compiler.Env) (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr)
      (k : Code .impure) (h : Purity.impure = .impure) :
      (env.vars[x]?).isSome → (env.vars[y]?).isSome → CodeScopedT env k →
      CodeScopedT env (.sset x n off y ty k h)

theorem GOk.bind_var {α : Type} {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM α}
    (hx : (env.vars[x]?).isSome) (h : ∀ st, env.vars[x]? = some st → GOk ctx (f st)) :
    GOk ctx (env.var x >>= f) := by
  unfold Compiler.Env.var
  split
  · rename_i st hst; rw [pure_bind]; exact h st hst
  · rename_i hn; rw [hn] at hx; cases hx

theorem GOk.ssetGen {Γ : Ctx} {env : Compiler.Env} (hΓ : EnvTy Γ env) {x y : FVarId}
    {n off kk : Nat} {ty : Expr} (hx : (env.vars[x]?).isSome) (hy : (env.vars[y]?).isSome)
    (hΓy : Γ y = some (.u (8 * kk))) (hty : rtyOf ty = .ok (.u (8 * kk))) :
    GOk ctx (ssetGen env x n off y ty) := by
  unfold PureVeir.Proof.ssetGen
  refine GOk.bind (GOk.var hx) fun _ => GOk.bind_var hy fun st hst => ?_
  obtain ⟨sy, t⟩ := st
  have ht : t = .u (8 * kk) := by
    have := hΓ y sy t hst; rw [hΓy] at this; exact (Option.some.inj this).symm
  subst ht
  refine GOk.bind_det (rty_run hty) ?_
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind]
  split
  · exact GOk.bind (GOk.modifyMod _) fun _ => GOk.storeAt _ _ _ _
  · exact GOk.storeAt _ _ _ _

theorem chain_ok {R : RtCtx} {Γ' : Ctx} {env1 : Compiler.Env} {x : FVarId} {i : CtorInfo}
    {k : Code .impure} (hΓ : EnvTy Γ' env1) (hk : CodeScopedT env1 k → GOk ctx (genCode env1 k)) :
    ∀ {keys : List Nat} {c : Code .impure}, SsetChain R Γ' x i keys c k → CodeScopedT env1 c →
      GOk ctx (genCode env1 c)
  | _, _, .nil _ _, hsc => hk hsc
  | _, _, .cons keys n off y ty kk rest _ h hty hkk hΓy _ _ _ _ hrest, hsc => by
    rw [genCode_sset]
    cases hsc with
    | sset _ _ _ _ _ _ _ _ hx hy hrs =>
      exact GOk.bind (GOk.ssetGen hΓ hx hy hΓy hty) fun _ => chain_ok hΓ hk hrest hrs

theorem genCode_okT {Pg : IProg} {R : RtCtx} (hloop : ctx.loop = none)
    (hret : ctx.selfRet = .obj) (hctx : ctx.prog = Pg) :
    ∀ {Γ : Ctx} {c : Code .impure}, StraightT Pg R Γ c → ∀ {env : Compiler.Env}, EnvTy Γ env →
      CodeScopedT env c → GOk ctx (genCode env c)
  | _, _, .ret Γ x hx, env, hΓ, .ret _ _ hxs => by
    rw [genCode]
    unfold Compiler.Env.var
    split
    · rename_i st hst
      rw [pure_bind]
      obtain ⟨v, t⟩ := st
      have := hΓ.objVar hx v t hst; subst this
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      rw [hret]
      simp only [coerce, pure_bind]
      exact GOk.terminate _
    · rename_i hn; rw [hn] at hxs; cases hxs
  | _, _, .letObj Γ d k hv hty hargs hk, env, hΓ, .let _ _ _ hls hks => by
    rw [genCode]
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind]
      refine GOk.bind (genLet_okT hΓ hctx hv hargs hls) fun r => ?_
      split
      all_goals exact genCode_okT hloop hret hctx hk (hΓ.of_vars rfl) (hks r _ _ rfl)
  | _, _, .letLit Γ d k l kk wd hd hl hty hk, env, hΓ, .let _ _ _ hls hks => by
    rw [genCode]
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind, hd]
      have hgen : genLet env (.lit l) (.u wd) = constI wd kk := by
        cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
          obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
      rw [hgen]
      exact GOk.bind (GOk.constI _ _) fun r =>
        genCode_okT hloop hret hctx hk (hΓ.of_vars rfl) (hks r _ _ rfl)
  | _, _, .init Γ d i args c k hd h1 h2 h3 h4 hty hargs hch hk, env, hΓ, .let _ _ _ hls hks => by
    rw [genCode]
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind, hd]
      have hls' := hls; rw [hd] at hls'
      refine GOk.bind (genLet_okT hΓ hctx (.ctor i args h1 h2 h3 h4) hargs hls') fun r => ?_
      exact chain_ok (hΓ.of_vars rfl) (fun hsk => genCode_okT hloop hret hctx hk (hΓ.of_vars rfl) hsk)
        hch (hks r _ _ rfl)

/-- `compileDecl` succeeds on a straight-line declaration with object signature whose variables
    are in scope. -/
theorem compileDeclT_ok {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    {R : RtCtx} (hbody : d.value = .code body) (hS : StraightT Pg R (fun _ => some .obj) body) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hsc : ∀ names : List String, CodeScopedT
      { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ }
      body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') := by
  have hg : GOk { prog := Pg, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none }
      ((((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body)) := by
    refine GOk.bind (GOk.mapM (fun _ => GOk.fresh _) _) fun names => ?_
    refine genCode_okT rfl rfl rfl hS (envTy_all_obj ?_) (hsc names)
    refine objEnv_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
    simp only [List.mem_map] at h1
    obtain ⟨_, -, h⟩ := h1; exact h.symm
  obtain ⟨u, fs', ms'', hok⟩ := hg { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range (d.params.toList.map fun _ => RTy.obj).length)).zip (List.map RTy.mty (d.params.toList.map fun _ => RTy.obj)) } ms
  unfold Compiler.compileDecl
  simp only [hbody, mapM_rtyOf hps, hr, hself, Bool.false_eq_true, ite_false, runFn]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e heq
    split at heq
    · rename_i e' heq'
      exact absurd (hok.symm.trans heq') (by simp)
    · cases heq
  · exact ⟨_, _, rfl⟩

end PureVeir.Proof
