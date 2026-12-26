module

public import PureVeir.Proof.SimDeclCfg
public import PureVeir.Proof.GenOkT
import all Lean.Compiler.LCNF.Basic

/-!
# Progress of the emitter on the fragment of the control-flow simulation development (non-vacuity)

The kernel cannot evaluate the emitter (opaque hashing in `Std.HashMap`, `Name.toString`), so
the success of `compileDecl` on the instances is proved: `GOk` (the straight-line simulation development) for the loops of the
`cases` branch (`casesTail_ok`), for `fvar` with one argument, and `compileDecl_okC` for
declarations whose body is built from `let`s, `cases` and `return`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx}

theorem GOk.forIn'_list {σ α : Type} : ∀ (l : List α) (st : σ)
    (g : (a : α) → a ∈ l → σ → GenM (ForInStep σ)), (∀ a h st, GOk ctx (g a h st)) →
    GOk ctx (forIn' l st g)
  | [], st, g, _ => by simp only [List.forIn'_nil]; exact GOk.pure _
  | a :: l, st, g, hg => by
    simp only [List.forIn'_cons]
    refine GOk.bind (hg a (List.mem_cons_self ..) st) fun r => ?_
    cases r with
    | done b => exact GOk.pure _
    | yield b => exact GOk.forIn'_list l b _ fun a h st => hg a _ st

theorem GOk.forIn_list {σ α : Type} : ∀ (l : List α) (st : σ) (g : α → σ → GenM (ForInStep σ)),
    (∀ a st, GOk ctx (g a st)) → GOk ctx (forIn l st g)
  | [], st, g, _ => by simp only [List.forIn_nil]; exact GOk.pure _
  | a :: l, st, g, hg => by
    simp only [List.forIn_cons]
    refine GOk.bind (hg a st) fun r => ?_
    cases r with
    | done b => exact GOk.pure _
    | yield b => exact GOk.forIn_list l b g hg

theorem GOk.forIn_list_mem {σ α : Type} : ∀ (l : List α) (st : σ) (g : α → σ → GenM (ForInStep σ)),
    (∀ a ∈ l, ∀ st, GOk ctx (g a st)) → GOk ctx (forIn l st g)
  | [], st, g, _ => by simp only [List.forIn_nil]; exact GOk.pure _
  | a :: l, st, g, hg => by
    simp only [List.forIn_cons]
    refine GOk.bind (hg a (List.mem_cons_self ..) st) fun r => ?_
    cases r with
    | done b => exact GOk.pure _
    | yield b => exact GOk.forIn_list_mem l b g fun a ha st => hg a (List.mem_cons_of_mem _ ha) st

theorem GOk.plan_body (cs : Cases .impure) (j : Nat) (hj : j ∈ [:cs.alts.size]) (st : PlanSt) :
    GOk ctx (planBody cs j hj st) := by
  unfold planBody
  generalize cs.alts[j] = x
  cases x with
  | alt n ps c hh => exact absurd hh (by decide)
  | ctorAlt i c hh =>
    simp only
    split
    · exact GOk.bind (GOk.fresh _) fun _ => GOk.pure _
    · exact GOk.pure _
  | default c =>
    simp only
    split
    · exact GOk.pure _
    · exact GOk.pure _

theorem GOk.cases_tail (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), GOk ctx (gen cs.alts[j].getCode)) :
    GOk ctx (casesTail gen cs tag w) := by
  unfold casesTail
  refine GOk.bind ?_ fun s => GOk.bind (GOk.fresh _) fun ld => GOk.bind (GOk.terminate _) fun _ =>
    GOk.bind ?_ fun _ => GOk.bind ?_ fun _ => ?_
  · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
    exact GOk.forIn'_list _ _ _ fun a h st => GOk.plan_body cs a _ st
  · rw [← Array.forIn_toList]
    refine GOk.forIn_list _ _ _ fun x _ => ?_
    obtain ⟨k, l, j⟩ := x
    simp only [altStep]
    refine GOk.bind (fun fs ms => ⟨_, _, _, rfl⟩) fun _ => ?_
    split
    · rename_i h; exact GOk.bind (hgen j h) fun _ => GOk.pure _
    · exact GOk.pure _
  · exact fun fs ms => ⟨_, _, _, rfl⟩
  · split
    · split
      · rename_i j _ h; exact hgen j h
      · exact GOk.pure _
    · exact GOk.terminate _

/-- The variables of a `let` value are in scope (the straight-line simulation `LetScoped`, and `fvar`). -/
def LetScopedC (env : Compiler.Env) : LetValue .impure → Prop
  | .fvar f args => (env.vars[f]?).isSome ∧ ∀ a ∈ args.toList, ArgScoped env a
  | .pap _ args _ => ∀ a ∈ args.toList, ArgScoped env a
  | .uproj _ x _ => (env.vars[x]?).isSome
  | .sproj _ _ x _ => (env.vars[x]?).isSome
  | e => LetScoped env e

/-- The variables of code of `let`s, `cases`, `return`, `unreach`, join points and jumps are in
    scope, for every name the emitter gives to the bound variables and join-point labels; a jump
    targets a join point of the environment with as many object parameters as arguments. -/
inductive CodeScopedC : Compiler.Env → Code .impure → Prop
  | ret (env : Compiler.Env) (x : FVarId) : (env.vars[x]?).isSome → CodeScopedC env (.return x)
  | let (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) :
      LetScopedC env d.value →
      (∀ (r : String) (t : RTy) (env' : Compiler.Env), env'.vars = env.vars.insert d.fvarId (r, t) →
        env'.jps = env.jps →
        CodeScopedC env' k) →
      CodeScopedC env (.let d k)
  | cases (env : Compiler.Env) (cs : Cases .impure) : (env.vars[cs.discr]?).isSome →
      (∀ (j : Nat) (h : j < cs.alts.size), CodeScopedC env cs.alts[j].getCode) →
      CodeScopedC env (.cases cs)
  | unreach (env : Compiler.Env) (e : Expr) : CodeScopedC env (.unreach e)
  | sset (env : Compiler.Env) (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure)
      (h : Purity.impure = .impure) : (env.vars[x]?).isSome → (env.vars[y]?).isSome →
      CodeScopedC env k → CodeScopedC env (.sset x n off y ty k h)
  | uset (env : Compiler.Env) (x : FVarId) (j : Nat) (y : FVarId) (k : Code .impure)
      (h : Purity.impure = .impure) : (env.vars[x]?).isSome → (env.vars[y]?).isSome →
      CodeScopedC env k → CodeScopedC env (.uset x j y k h)
  | jp (env : Compiler.Env) (d : FunDecl .impure) (k : Code .impure) :
      (∀ (ps : List RTy) (l : String) (env' : Compiler.Env),
        d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → env'.vars = env.vars →
        env'.jps = env.jps.insert d.fvarId (l, ps) → CodeScopedC env' k) →
      (∀ (ps : List RTy) (names : List String) (env' : Compiler.Env),
        d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → names.length = d.params.size →
        env'.vars = foldVars (d.params.toList.zip (names.zip ps)) env.vars → env'.jps = env.jps →
        CodeScopedC env' d.value) →
      CodeScopedC env (.jp d k)
  | jmp (env : Compiler.Env) (j : FVarId) (args : Array (Arg .impure)) :
      (∃ l ps, env.jps[j]? = some (l, ps) ∧ ps.length = args.size) →
      (∀ a ∈ args.toList, ArgScoped env a) → CodeScopedC env (.jmp j args)

/-- The syntactic side of `CodeOK` that the emitter's success needs: the chains of `CodeOK.init`
    become `sset` nodes. -/
inductive CodeGenOK (R : RtCtx) (Pg : IProg) (sl : Option (Name × List RTy))
    (Δ : FVarId → Option (List RTy)) (rt : RTy) (Γ : Ctx) :
    Code .impure → Prop
  | ret (x : FVarId) : Γ x = some rt → CodeGenOK R Pg sl Δ rt Γ (.return x)
  | let (d : LetDecl .impure) (k : Code .impure) :
      LetOK2 Pg d.value → LetArgsOK Γ d.value → rtyOf d.type = .ok .obj →
      Γ d.fvarId = some .obj → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.let d k)
  | cases (cs : Cases .impure) : Γ cs.discr = some .obj → cs.typeName ∉ scalarTypeNames →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ (j : Nat) (h : j < cs.alts.size), CodeGenOK R Pg sl Δ rt Γ cs.alts[j].getCode) →
      CodeGenOK R Pg sl Δ rt Γ (.cases cs)
  | jp (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → Δ d.fvarId = some ps →
      (∀ j (h1 : j < d.params.size) (h2 : j < ps.length), Γ d.params[j].fvarId = some ps[j]) →
      CodeGenOK R Pg sl Δ rt Γ d.value → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.jp d k)
  | jmp (j : FVarId) (args : Array (Arg .impure)) :
      (∀ ps, Δ j = some ps → ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) →
      CodeGenOK R Pg sl Δ rt Γ (.jmp j args)
  | unreach (e : Expr) : CodeGenOK R Pg sl Δ rt Γ (.unreach e)
  /-- `let x := fap f ys` at a callee's result representation (`CodeOK.letFapT`). -/
  | letFapT (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (dd : Decl .impure) (ps : List RTy) (rt' : RTy) :
      d.value = .fap f args → FSig Pg f dd ps rt' → args.size = ps.length →
      (∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) → rtyOf d.type = .ok rt' →
      Γ d.fvarId = some rt' → (∀ s pps, sl = some (s, pps) → f ≠ s) →
      CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.let d k)
  /-- A self tail call in loop mode. -/
  | letSelf (d : LetDecl .impure) (s : Name) (ps : List RTy) (args : Array (Arg .impure)) :
      sl = some (s, ps) → d.value = .fap s args → args.size = ps.length →
      (∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) → CodeGenOK R Pg sl Δ rt Γ (.let d (.return d.fvarId))
  /-- `cases` on a scalar of width `w` (a `switch` on the register). -/
  | casesU (cs : Cases .impure) (w : Nat) : Γ cs.discr = some (.u w) →
      cs.typeName ∈ scalarTypeNames →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ (j : Nat) (h : j < cs.alts.size), CodeGenOK R Pg sl Δ rt Γ cs.alts[j].getCode) →
      CodeGenOK R Pg sl Δ rt Γ (.cases cs)
  /-- `uproj i x` at a binder `u64`. -/
  | letUproj (d : LetDecl .impure) (k : Code .impure) (i : Nat) (x : FVarId) :
      d.value = .uproj i x → rtyOf d.type = .ok (.u 64) →
      Γ d.fvarId = some (.u 64) → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.let d k)
  /-- `sproj n off x` at a binder `u8`, `u16`, `u32` or `u64`. -/
  | letSproj (d : LetDecl .impure) (k : Code .impure) (n off : Nat) (x : FVarId) (w : Nat) :
      d.value = .sproj n off x → rtyOf d.type = .ok (.u w) → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) →
      Γ d.fvarId = some (.u w) → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.let d k)
  /-- A fixed-width literal at a scalar binder `uN`. -/
  | letLit (d : LetDecl .impure) (k : Code .impure) (l : LitValue) (kk w : Nat) :
      d.value = .lit l → litUInt l = some (kk, w) → rtyOf d.type = .ok (.u w) →
      Γ d.fvarId = some (.u w) → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.let d k)
  /-- A store of a scalar (in an initialisation chain). -/
  | sset (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr) (kk : Nat) (k : Code .impure)
      (h : Purity.impure = .impure) : rtyOf ty = .ok (.u (8 * kk)) → Γ y = some (.u (8 * kk)) →
      CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.sset x n off y ty k h)
  /-- A store of a `u64` into a `usize` slot (in an initialisation chain). -/
  | uset (x : FVarId) (j : Nat) (y : FVarId) (k : Code .impure) (h : Purity.impure = .impure) :
      Γ y = some (.u 64) → CodeGenOK R Pg sl Δ rt Γ k → CodeGenOK R Pg sl Δ rt Γ (.uset x j y k h)

theorem InitChain.toGen {R : RtCtx} {Pg : IProg} {Γ : Ctx} {x : FVarId} {i : CtorInfo}
    {k : Code .impure} (hk : CodeGenOK R Pg sl Δ rt Γ k) :
    ∀ {keys : List Nat} {c : Code .impure}, InitChain R Γ x i keys c k → CodeGenOK R Pg sl Δ rt Γ c
  | _, _, .nil _ _ => hk
  | _, _, .sset keys n off y ty kk rest _ h hty _ hΓy _ _ _ _ hrest =>
    .sset x n off y ty kk rest h hty hΓy (InitChain.toGen hk hrest)
  | _, _, .uset keys j y rest _ h hΓy _ _ _ hrest =>
    .uset x j y rest h hΓy (InitChain.toGen hk hrest)

theorem CodeOK.toGen {R : RtCtx} {Pg : IProg} {sl : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy} {Γ : Ctx} {c : Code .impure} (hc : CodeOK R Pg sl Δ rt Γ c) :
    CodeGenOK R Pg sl Δ rt Γ c := by
  induction hc with
  | ret x hx => exact .ret x hx
  | «let» d k hv hla hty hΓx _ ih => exact .let d k hv hla hty hΓx ih
  | inc _ _ _ _ _ _ hon => exact Bool.noConfusion hon
  | dec _ _ _ _ _ _ _ hon => exact Bool.noConfusion hon
  | cases cs hΓd hnS hw _ ih => exact .cases cs hΓd hnS (fun j k h => by have := hw j k h; omega) ih
  | jp d k ps hps hΔ hΓp _ _ ihb ihk => exact .jp d k ps hps hΔ hΓp ihb ihk
  | jmp j args ha => exact .jmp j args ha
  | unreach e => exact .unreach e
  | letSelf d s n args h1 h2 h3 h4 => exact .letSelf d s n args h1 h2 h3 h4
  | casesU cs w hΓd hS hw _ ih => exact .casesU cs w hΓd hS hw ih
  | init d c k i args hval h1 h2 h3 h4 hty hΓx hargs hch _ ih =>
    refine .let d c (by rw [hval]; exact .base _ (.ctor i args h1 h2 h3 h4))
      (by rw [hval]; exact hargs) hty hΓx (InitChain.toGen ih hch)
  | letUproj d k i x hval hty hΓx _ ih => exact .letUproj d k i x hval hty hΓx ih
  | letSproj d k n off x w hval hty hw hΓx _ ih => exact .letSproj d k n off x w hval hty hw hΓx ih
  | letLit d k l kk w hval hlit hty hΓx _ ih => exact .letLit d k l kk w hval hlit hty hΓx ih
  | letFapT d k f args dd ps rt' hval hsig hn hargs hty hΓx hfne _ ih =>
    exact .letFapT d k f args dd ps rt' hval hsig hn hargs hty hΓx hfne ih

theorem GOk.genLet2 {Pg : IProg} {Γ : Ctx} {env : Compiler.Env} {e : LetValue .impure} (hobj : EnvTy Γ env)
    (hctx : ctx.prog = Pg) (he : LetOK2 Pg e) (hla : LetArgsOK Γ e) (hs : LetScopedC env e) :
    GOk ctx (genLet env e .obj) := by
  cases he with
  | base e he =>
    cases e with
    | fvar f args => cases he
    | pap f args => cases he
    | uproj i x => cases he
    | sproj n off x => cases he
    | _ => exact genLet_okT hobj hctx he hla.toObj hs
  | fvar f args =>
    obtain ⟨hf, ha⟩ := hs
    cases hN : ctx.applyN
    · refine GOk.of_run_eq (genLet_fvar hN env f args) ?_
      unfold Compiler.Env.var
      split
      · rename_i st hst
        rw [pure_bind]
        obtain ⟨c, t⟩ := st
        have : t = .obj := by have := hobj f c t hst; rw [hla.1] at this; exact (Option.some.inj this).symm
        subst this
        simp only [coerce, pure_bind]
        refine GOk.bind (GOk.forIn_list_mem _ _ _ fun a hmem st => ?_) fun r => GOk.pure _
        exact GOk.bind (GOk.argAs (hobj.objArg (hla.2 a hmem)) (ha a hmem)) fun x =>
          GOk.bind (GOk.fresh _) fun r => GOk.bind (GOk.emit _) fun _ => GOk.pure _
      · rename_i hn; rw [hn] at hf; cases hf
    · refine GOk.of_run_eq (g' := genFvarN env f args .obj)
        (by simp only [genLet, genFvar, hN, ite_true]) ?_
      unfold genFvarN Compiler.Env.var
      split
      · rename_i st hst
        rw [pure_bind]
        obtain ⟨c, t⟩ := st
        have : t = .obj := by have := hobj f c t hst; rw [hla.1] at this; exact (Option.some.inj this).symm
        subst this
        simp only [coerce, pure_bind]
        split
        · exact GOk.pure _
        · refine GOk.bind (GOk.forIn_list_mem _ _ _ fun a hmem st => ?_) fun r =>
            GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
          exact GOk.bind (GOk.argAs (hobj.objArg (hla.2 a hmem)) (ha a hmem)) fun x => GOk.pure _
      · rename_i hn; rw [hn] at hf; cases hf
  | pap f args d hsig hlt =>
    simp only [genLet]
    refine GOk.bind_det (sigOf_run hctx hsig) ?_
    dsimp only
    split
    · rename_i hge; simp at hge; omega
    · have hadd : GOk ctx (addRef f) := by unfold addRef; exact GOk.modifyMod _
      have haddc : GOk ctx (addClo f) := by unfold addClo; exact GOk.modifyMod _
      refine GOk.bind hadd fun _ => GOk.bind haddc fun _ => GOk.bind (GOk.allocObj _ _ _) fun p =>
        GOk.bind (GOk.fresh _) fun fn => GOk.bind (GOk.emit _) fun _ =>
        GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind (GOk.constI _ _) fun c =>
        GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind (GOk.constI _ _) fun c' =>
        GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind ?_ fun _ => ?_
      · rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
        refine GOk.forIn'_list _ _ _ fun k hk _ => ?_
        have hk' : k < args.size := by
          have := Std.Legacy.Range.mem_of_mem_range' hk; exact this.2.1
        exact GOk.bind (GOk.argAs (hobj.objArg (hla _ (by simp))) (hs _ (by simp))) fun _ =>
          GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.pure _
      · simp only [coerce]; exact GOk.pure _

theorem GOk.argAsT {env : Compiler.Env} {a : Arg .impure} {t : RTy} (hty : ArgTy env a t)
    (h : ArgScoped env a) : GOk ctx (PureVeir.Compiler.argAs env a t) := by
  cases a with
  | fvar x =>
    simp only [PureVeir.Compiler.argAs, argOf]
    unfold Compiler.Env.var
    split
    · rename_i st hst
      rw [pure_bind]
      obtain ⟨v, t'⟩ := st
      have := hty.1 x rfl v t' hst; subst this
      rw [coerce_self]; exact GOk.pure _
    · rename_i hn; simp only [ArgScoped, hn] at h; cases h
  | erased =>
    have ht : t = .obj := hty.2 (fun x hx => by cases hx)
    subst ht
    exact GOk.argAs (env := env) (a := .erased) (show ObjArg env .erased from trivial) h
  | type e h' => cases h'

/-- The emitter succeeds on `fap f ys` at the callee's result representation. -/
theorem GOk.genLetFapT {Pg : IProg} {Γ : Ctx} {env : Compiler.Env} {f : Lean.Name}
    {args : Array (Arg .impure)} {dd : Decl .impure} {ps : List RTy} {rt' : RTy}
    (hobj : EnvTy Γ env) (hctx : ctx.prog = Pg) (hsig : FSig Pg f dd ps rt')
    (hlen : args.size = ps.length) (hty : ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2)
    (hs : ∀ a ∈ args.toList, ArgScoped env a) :
    GOk ctx (genLet env (.fap f args) rt') := by
  simp only [genLet]
  refine GOk.bind_det (sigOf_runF hctx hsig) ?_
  have hlen' : (ps.length != args.size) = false := by simp [hlen]
  simp only [hlen', Bool.false_eq_true, ite_false, coerce_self, pure_bind]
  refine GOk.bind (GOk.mapM_mem _ fun x hx => ?_) fun _ => GOk.bind (GOk.modifyMod _) fun _ =>
    GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
  exact GOk.bind (GOk.argAsT ((hty x hx).toEnv hobj) (hs _ (List.of_mem_zip hx).1))
    fun _ => GOk.pure _

theorem genCode_okC {R : RtCtx} {Pg : IProg}
    (hsp : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨ ∀ d, ¬ ObjSig Pg ctx.self d) {rt : RTy} (hret : ctx.selfRet = rt)
    {sl : Option (Name × List RTy)}
    (hsl : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps)
    (hsl0' : sl = none → ctx.loop = none)
    (hctx : ctx.prog = Pg) {Δ : FVarId → Option (List RTy)} {Γ : Ctx} {env : Compiler.Env} {c : Code .impure}
    (hsc : CodeScopedC env c) :
    CodeGenOK R Pg sl Δ rt Γ c → EnvTy Γ env → JpsTy Δ env → GOk ctx (genCode env c) := by
  induction hsc with
  | ret env x hx =>
    intro hc hobj hjty
    cases hc with
    | ret _ hxΓ =>
    rw [genCode]
    unfold Compiler.Env.var
    split
    · rename_i st hst
      rw [pure_bind]
      obtain ⟨v, t⟩ := st
      have := hobj x v t hst; rw [hxΓ] at this; cases this
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have hco : ∀ t' : RTy, coerce v t' t' = (pure v : GenM String) := by
        intro t'; cases t' <;> simp [coerce]
      simp only [hret, hco, pure_bind]
      exact GOk.terminate _
    · rename_i hn; rw [hn] at hx; cases hx
  | unreach env e =>
    intro _ _ _
    rw [genCode]
    exact GOk.terminate _
  | sset env x n off y ty k h hx hy _ ih =>
    intro hc hobj hjty
    cases hc with
    | sset _ _ _ _ _ kk _ _ hty hΓy hk =>
      rw [genCode_sset]
      exact GOk.bind (GOk.ssetGen hobj hx hy hΓy hty) fun _ => ih hk hobj hjty
  | uset env x j y k h hx hy _ ih =>
    intro hc hobj hjty
    cases hc with
    | uset _ _ _ _ _ hΓy hk =>
      rw [genCode_uset]
      refine GOk.bind ?_ fun _ => ih hk hobj hjty
      unfold usetGen
      refine GOk.bind (GOk.var hx) fun _ => GOk.bind_var hy fun st hst => ?_
      obtain ⟨sy, t⟩ := st
      have ht : t = .u 64 := by
        have := hobj y sy t hst; rw [hΓy] at this; exact (Option.some.inj this).symm
      subst ht
      simp only [coerce, beq_self_eq_true, ite_true, pure_bind]
      exact GOk.storeAt _ _ _ _
  | jp env d k _ _ ihk ihb =>
    intro hc hobj hjty
    cases hc with
    | jp _ _ ps hps hΔ hΓp hb hk =>
      rw [genCode]
      refine GOk.bind (GOk.fresh _) fun l => GOk.bind_det (mapM_rty_runT _ _ hps) ?_
      refine GOk.bind (ihk ps l { env with jps := env.jps.insert d.fvarId (l, _) } hps rfl rfl hk hobj
        (fun j l' ps' hj => by
          simp only [Std.HashMap.getElem?_insert] at hj
          split at hj
          · rename_i hdj
            cases hj; simp only [beq_iff_eq] at hdj; rw [← hdj]; exact hΔ
          · exact hjty j l' ps' hj)) fun _ => ?_
      intro fs ms
      rw [run_bind_ok (mapM_fresh_run _ _ fs ms)]
      revert ms
      generalize hnm : (List.range' fs.next d.params.toList.length).map (nm "p") = names
      have hlen : names.length = d.params.size := by rw [← hnm]; simp
      intro ms
      refine GOk.bind (fun fs ms => ⟨_, _, _, startBlock_run _ _ fs ms⟩) (fun _ => ?_) _ ms
      refine ihb ps names { env with vars := foldVars _ env.vars } hps hlen rfl rfl hb ?_ hjty
      refine envTy_foldVars (Γ := Γ) _ env.vars (fun e he => ?_) hobj
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip, List.length_zip] at hjj ⊢
      exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)
  | jmp env j args hj ha =>
    intro hc hobj hjty
    obtain _ | _ | _ | _ | ⟨_, _, hargs⟩ | _ := hc
    obtain ⟨l, ps, hjl, hlen⟩ := hj
    rw [genCode]
    simp only [hjl, hlen, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine GOk.bind (GOk.mapM_mem _ fun x hx => ?_) fun _ => GOk.terminate _
    obtain ⟨a, t⟩ := x
    exact GOk.bind (GOk.argAsT ((hargs ps (hjty j l ps hjl) (a, t) hx).toEnv hobj)
      (ha a (List.of_mem_zip hx).1)) fun _ => GOk.pure _
  | «let» env d k hls hks ih =>
    intro hc hobj hjty
    cases hc with
    | «let» _ _ hv hla hty hΓx hk =>
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have normal : GOk ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
          genCode (match d.value with
            | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps (env.ctors.insert d.fvarId i.name)
            | _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps env.ctors) k) := by
        simp only [rty, hty, pure_bind]
        refine GOk.bind (GOk.genLet2 hobj hctx hv hla hls) fun r => ?_
        split
        all_goals exact ih r .obj _ rfl rfl hk (hobj.insert_same hΓx rfl) hjty
      dsimp only
      split
      · rename_i f args hh x loop heq
        split
        · rename_i hcond
          refine GOk.bind (GOk.mapM_mem _ fun p hp => ?_) fun _ =>
            GOk.bind (GOk.terminate _) fun _ => GOk.pure _
          obtain ⟨a, t⟩ := p
          have hval : d.value = .fap f args := congrArg Prod.fst heq
          have hf : f = ctx.self := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond; exact hcond.1.1
          have hpo : ∀ t ∈ ctx.selfParams, t = .obj :=
            (hsp loop (congrArg (fun q => q.2.2) heq)).resolve_right fun hn => by
              obtain ⟨d', hd'⟩ := hv.fap_sig hval; rw [hf] at hd'; exact hn d' hd'
          have ht := hpo t (List.of_mem_zip hp).2; subst ht
          rw [hval] at hls hla
          exact GOk.bind (GOk.argAs (hobj.objArg (hla a (List.of_mem_zip hp).1)) (hls a (List.of_mem_zip hp).1))
            fun _ => GOk.pure _
        · exact normal
      · exact normal
    | letFapT _ _ f args dd ps rt' hval hsig hn hargs hty hΓx hfne hk =>
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have normal : GOk ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
          genCode (match d.value with
            | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps (env.ctors.insert d.fvarId i.name)
            | _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps env.ctors) k) := by
        simp only [rty, hty, pure_bind]
        rw [hval]
        refine GOk.bind (GOk.genLetFapT hobj hctx hsig hn hargs ?_) fun r => ?_
        · rw [hval] at hls; exact hls
        · split
          all_goals exact ih r rt' _ rfl rfl hk (hobj.insert_same hΓx rfl) hjty
      dsimp only
      split
      · rename_i f' args' hh x loop heq
        have hval' : d.value = .fap f' args' := congrArg Prod.fst heq
        rw [hval] at hval'
        have hff : f = f' := by cases hval'; rfl
        split
        · rename_i hcond
          exfalso
          simp only [Bool.and_eq_true, beq_iff_eq] at hcond
          have hsome : ctx.loop = some loop := congrArg (fun q => q.2.2) heq
          cases hsl1 : sl with
          | none => rw [hsl0' hsl1] at hsome; cases hsome
          | some sp =>
            obtain ⟨s, pps⟩ := sp
            obtain ⟨hs, -, -⟩ := hsl s pps hsl1
            exact hfne s pps hsl1 (by rw [hff, hcond.1.1, hs])
        · exact normal
      · exact normal
    | letSelf _ s ps args hsl' hval hn hargs =>
      obtain ⟨hs, hlp, hln⟩ := hsl s ps hsl'
      obtain ⟨loop0, hloop⟩ := Option.isSome_iff_exists.mp hlp
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      dsimp only
      split
      · rename_i f args' hh x loop heq
        have hval' : d.value = .fap f args' := congrArg Prod.fst heq
        rw [hval] at hval'; cases hval'
        have hx : Code.return (pu := .impure) d.fvarId = .return x := congrArg (fun q => q.2.1) heq
        cases hx
        split
        · refine GOk.bind (GOk.mapM_mem _ fun p hp => ?_) fun _ =>
            GOk.bind (GOk.terminate _) fun _ => GOk.pure _
          obtain ⟨a, t⟩ := p
          rw [hval] at hls
          exact GOk.bind (GOk.argAsT ((hargs (a, t) (by rw [← hln]; exact hp)).toEnv hobj)
            (hls a (List.of_mem_zip hp).1)) fun _ => GOk.pure _
        · rename_i hcond
          exfalso; apply hcond; simp [hs, hn, hln]
      · rename_i hne
        exfalso
        exact hne _ _ _ _ _ (by rw [hval, hloop])
    | letLit _ _ l kk w hval hlit hty hΓx hk =>
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have normal : GOk ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
          genCode (match d.value with
            | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps (env.ctors.insert d.fvarId i.name)
            | _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps env.ctors) k) := by
        simp only [rty, hty, pure_bind]
        have hg : genLet env d.value (.u w) = constI w kk := by
          rw [hval]
          cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hlit <;>
            obtain ⟨rfl, rfl⟩ := hlit <;> simp [genLet, litOf, coerce]
        rw [hg]
        refine GOk.bind (GOk.constI _ _) fun r => ?_
        split
        all_goals exact ih r (.u w) _ rfl rfl hk (hobj.insert_same hΓx rfl) hjty
      dsimp only
      split
      · rename_i f args hh x loop heq
        have := congrArg Prod.fst heq
        rw [hval] at this; cases this
      · exact normal
    | letUproj _ _ i x hval hty hΓx hk =>
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have normal : GOk ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
          genCode (match d.value with
            | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps (env.ctors.insert d.fvarId i.name)
            | _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps env.ctors) k) := by
        simp only [rty, hty, pure_bind]
        have hsx : (env.vars[x]?).isSome := by rw [hval] at hls; exact hls
        have hg : GOk ctx (genLet env d.value (.u 64)) := by
          rw [hval]
          simp only [genLet, coerce, beq_self_eq_true, ite_true]
          exact GOk.bind (GOk.var hsx) fun st => GOk.bind (GOk.loadAt _ _ _) fun r => GOk.pure _
        refine GOk.bind hg fun r => ?_
        split
        all_goals exact ih r (.u 64) _ rfl rfl hk (hobj.insert_same hΓx rfl) hjty
      dsimp only
      split
      · rename_i f args hh x loop heq
        have := congrArg Prod.fst heq
        rw [hval] at this; cases this
      · exact normal
    | letSproj _ _ nn off x w hval hty hw8 hΓx hk =>
      rw [genCode]
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      have normal : GOk ctx (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
          genCode (match d.value with
            | .ctor i _ _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps (env.ctors.insert d.fvarId i.name)
            | _ => Compiler.Env.mk (env.vars.insert d.fvarId (v, bt)) env.jps env.ctors) k) := by
        simp only [rty, hty, pure_bind]
        have hsx : (env.vars[x]?).isSome := by rw [hval] at hls; exact hls
        have hg : GOk ctx (genLet env d.value (.u w)) := by
          rw [hval]
          simp only [genLet]
          refine GOk.bind (GOk.var hsx) fun st => ?_
          obtain ⟨p, t⟩ := st
          dsimp only
          split
          · exact GOk.bind (by unfold addWidth; exact GOk.modifyMod _) fun _ => GOk.loadAt _ _ _
          · exact GOk.loadAt _ _ _
        refine GOk.bind hg fun r => ?_
        split
        all_goals exact ih r (.u w) _ rfl rfl hk (hobj.insert_same hΓx rfl) hjty
      dsimp only
      split
      · rename_i f args hh x loop heq
        have := congrArg Prod.fst heq
        rw [hval] at this; cases this
      · exact normal
  | cases env cs hx halts ih =>
    intro hc hobj hjty
    cases hc with
    | cases _ hΓd hnS hw hcs =>
      rw [genCode_cases]
      unfold Compiler.Env.var
      split
      · rename_i st hst
        rw [pure_bind]
        obtain ⟨p, t⟩ := st
        have : t = .obj := by have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
        subst this
        refine GOk.bind (fun fs ms => ⟨_, _, _, objTag_run ctx p fs ms⟩) fun tg => ?_
        exact GOk.cases_tail _ cs tg 64 fun j h => ih j h (hcs j h) hobj hjty
      · rename_i hn; rw [hn] at hx; cases hx
    | casesU _ w hΓd hS hw hcs =>
      rw [genCode_cases]
      unfold Compiler.Env.var
      split
      · rename_i st hst
        rw [pure_bind]
        obtain ⟨p, t⟩ := st
        have : t = .u w := by have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
        subst this
        exact GOk.cases_tail _ cs p w fun j h => ih j h (hcs j h) hobj hjty
      · rename_i hn; rw [hn] at hx; cases hx

/-- `compileDecl` succeeds on a declaration of `let`s, `cases` and `return`, with object
    signature, without self tail call, whose variables are in scope. -/
theorem compileDecl_okC {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {R : RtCtx} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg none Δ .obj Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hsc : ∀ k : Nat, CodeScopedC
      { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip
        (d.params.toList.map fun _ => RTy.obj))) ∅ } body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') := by
  have hg : GOk { prog := Pg, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none }
      ((((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body)) := by
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
    refine genCode_okC (fun _ _ => .inl fun t ht => by simp only [List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl) rfl
      (fun _ _ h => by cases h) (fun _ => rfl) rfl ?_ hC.toGen ?_ (fun _ _ _ h => by simp at h) _ _
    · have := hsc fs.next
      simpa using this
    · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
      have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
      simp only [List.mem_map] at h1
      obtain ⟨_, -, h⟩ := h1; rw [← h]; exact hΓp _ (List.of_mem_zip he).1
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

/-- `compileDecl` succeeds on a declaration of the fragment with a self tail call (the entry block
    branches to the loop header `^loop`, whose arguments are the names `l…`). -/
theorem compileDecl_okL {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {R : RtCtx} {rt : RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg (some (d.name, d.params.toList.map fun _ => RTy.obj)) Δ rt Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = true)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok rt)
    (hsc : ∀ k : Nat, CodeScopedC
      { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "l")).zip
        (d.params.toList.map fun _ => RTy.obj))) ∅ } body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') := by
  let ps := d.params.toList.map fun _ => RTy.obj
  have hg : GOk { prog := Pg, self := d.name, selfParams := ps, selfRet := rt, loop := some "loop" }
      ((ps.mapM (fun _ => fresh "x")) >>= fun names => (ps.mapM fun _ => fresh "l") >>= fun lnames =>
        terminate (.br "loop" (names.zip (ps.map RTy.mty))) >>= fun _ =>
        startBlock "loop" (lnames.zip (ps.map RTy.mty)) >>= fun _ =>
        genCode { vars := foldVars (d.params.toList.zip (lnames.zip ps)) ∅ } body) := by
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
    rw [run_bind_ok (mapM_fresh_run "l" _ _ ms)]
    refine (GOk.bind (GOk.terminate _) fun _ => GOk.bind (fun fs ms => ⟨_, _, _, startBlock_run _ _ fs ms⟩)
      fun _ => ?_) _ ms
    refine genCode_okC (fun _ _ => .inl fun t ht => by simp only [ps, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl)
      rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, by simp [ps]⟩) (fun h => by cases h) rfl ?_ hC.toGen ?_ (fun _ _ _ h => by simp at h)
    · have := hsc (fs.next + ps.length)
      simpa [ps] using this
    · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
      have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
      simp only [ps, List.mem_map] at h1
      obtain ⟨_, -, h⟩ := h1; rw [← h]; exact hΓp _ (List.of_mem_zip he).1
  obtain ⟨u, fs', ms'', hok⟩ := hg { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps) } ms
  unfold Compiler.compileDecl
  simp only [hbody, mapM_rtyOf hps, hr, hself, ite_true, runFn]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e heq
    split at heq
    · rename_i e' heq'
      exact absurd (hok.symm.trans heq') (by simp)
    · cases heq
  · exact ⟨_, _, rfl⟩

end PureVeir.Proof
