module

public import PureVeir.Proof.SimProg

/-!
# Progress of the emitter on straight-line code

`GOk ctx g`: from every state, the run of the generator `g` succeeds. The emitter's errors are
named (`CompileError`); on straight-line code (`Straight`) whose variables are in scope
(`CodeScoped`) and whose constructors have as many arguments as fields, `genCode` succeeds
(`genCode_ok`), and so does `compileDecl` (`compileDecl_ok`). This discharges the hypothesis
`compileDecl Pg ms d = .ok (fn, ms')` of `compileDecl_correct` for concrete declarations without
evaluating the emitter (whose hash maps use an opaque hash function, which the kernel does not
reduce).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

def GOk {α : Type} (ctx : FnCtx) (g : GenM α) : Prop :=
  ∀ fs ms, ∃ a fs' ms', g ctx fs ms = .ok ((a, fs'), ms')

variable {ctx : FnCtx}

theorem GOk.pure {α : Type} (a : α) : GOk ctx (Pure.pure a : GenM α) :=
  fun fs ms => ⟨a, fs, ms, rfl⟩

theorem GOk.bind {α β : Type} {g : GenM α} {f : α → GenM β} (hg : GOk ctx g)
    (hf : ∀ a, GOk ctx (f a)) : GOk ctx (g >>= f) := by
  intro fs ms
  obtain ⟨a, fs', ms', h⟩ := hg fs ms
  obtain ⟨b, fs'', ms'', h'⟩ := hf a fs' ms'
  exact ⟨b, fs'', ms'', by rw [run_bind_ok h, h']⟩

/-- Two generators that agree on the context are both `GOk` or neither. -/
theorem GOk.of_run_eq {α : Type} {g g' : GenM α} (he : g ctx = g' ctx) (h : GOk ctx g') :
    GOk ctx g := by
  unfold GOk; rw [he]; exact h

theorem GOk.fresh (p : String) : GOk ctx (PureVeir.Compiler.fresh p) :=
  fun fs ms => ⟨_, _, _, rfl⟩

theorem GOk.emit (o : MOp) : GOk ctx (PureVeir.Compiler.emit o) :=
  fun fs ms => ⟨_, _, _, rfl⟩

theorem GOk.terminate (t : MTerm) : GOk ctx (PureVeir.Compiler.terminate t) :=
  fun fs ms => ⟨_, _, _, rfl⟩

theorem GOk.read : GOk ctx (MonadReader.read : GenM FnCtx) :=
  fun fs ms => ⟨_, _, _, rfl⟩

theorem GOk.modifyMod (f : ModState → ModState) : GOk ctx (modifyThe ModState f : GenM Unit) :=
  fun fs ms => ⟨_, _, _, rfl⟩

theorem GOk.var {env : Compiler.Env} {x : FVarId} (h : (env.vars[x]?).isSome) :
    GOk ctx (env.var x) := by
  unfold Compiler.Env.var
  split
  · exact GOk.pure _
  · rename_i hn; rw [hn] at h; cases h

theorem GOk.constI (w : Nat) (v : Int) : GOk ctx (constI w v) := by
  unfold PureVeir.Compiler.constI
  exact GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _

theorem GOk.boxConst (k : Nat) : GOk ctx (boxConst k) := by
  unfold PureVeir.Compiler.boxConst
  exact GOk.bind (GOk.constI (ctx := ctx) _ _) fun _ => GOk.bind (GOk.fresh _) fun _ =>
    GOk.bind (GOk.emit _) fun _ => GOk.pure _

theorem GOk.at_ (p : String) (off : Nat) : GOk ctx (at_ p off) := by
  unfold PureVeir.Compiler.at_
  split
  · exact GOk.pure _
  · exact GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _

theorem GOk.loadAt (ty : MTy) (p : String) (off : Nat) : GOk ctx (loadAt ty p off) := by
  unfold PureVeir.Compiler.loadAt
  exact GOk.bind (GOk.at_ _ _) fun _ => GOk.bind (GOk.fresh _) fun _ =>
    GOk.bind (GOk.emit _) fun _ => GOk.pure _

theorem GOk.storeAt (v : String) (ty : MTy) (p : String) (off : Nat) :
    GOk ctx (storeAt v ty p off) := by
  unfold PureVeir.Compiler.storeAt
  exact GOk.bind (GOk.at_ _ _) fun _ => GOk.emit _

theorem GOk.allocObj (bytes tag other : Nat) : GOk ctx (allocObj bytes tag other) := by
  unfold PureVeir.Compiler.allocObj
  exact GOk.bind (GOk.constI (ctx := ctx) _ _) fun _ => GOk.bind (GOk.fresh _) fun _ =>
    GOk.bind (GOk.emit _) fun _ => GOk.bind (GOk.constI (ctx := ctx) _ _) fun _ =>
      GOk.bind (GOk.emit _) fun _ => GOk.pure _

/-- An argument in scope. -/
def ArgScoped (env : Compiler.Env) : Arg .impure → Prop
  | .fvar x => (env.vars[x]?).isSome
  | _ => True

theorem GOk.argAs {env : Compiler.Env} {a : Arg .impure} (hobj : ObjArg env a)
    (h : ArgScoped env a) : GOk ctx (argAs env a .obj) := by
  cases a with
  | fvar x =>
    simp only [PureVeir.Compiler.argAs, argOf]
    unfold Compiler.Env.var
    split
    · rename_i st hst
      rw [pure_bind]
      obtain ⟨v, t⟩ := st
      have := hobj v t hst; subst this
      simp only [coerce]; exact GOk.pure _
    · rename_i hn; simp only [ArgScoped, hn] at h; cases h
  | erased =>
    simp only [PureVeir.Compiler.argAs, argOf, bind_assoc, pure_bind, coerce, bind_pure]
    exact GOk.boxConst 0
  | type e hp => exact absurd hp (by decide)

theorem GOk.forIn'_range' {f : (k : Nat) → PUnit → GenM (ForInStep PUnit)}
    (hf : ∀ k, GOk ctx (f k PUnit.unit)) :
    ∀ (len s : Nat), GOk ctx (forIn' (List.range' s len) PUnit.unit fun a _ b => f a b)
  | 0, s => by simp only [List.range'_zero, List.forIn'_nil]; exact GOk.pure _
  | len + 1, s => by
    simp only [List.range'_succ, List.forIn'_cons]
    refine GOk.bind (hf s) fun r => ?_
    cases r with
    | done b => exact GOk.pure _
    | yield b => cases b; exact GOk.forIn'_range' hf len (s + 1)


theorem GOk.forRange {n : Nat} {f : (k : Nat) → k ∈ [0:n] → PUnit → GenM (ForInStep PUnit)}
    (hf : ∀ k (hk : k ∈ [0:n]), GOk ctx (f k hk PUnit.unit)) :
    GOk ctx (forIn' [0:n] PUnit.unit f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  suffices h : ∀ (len s : Nat) (g : (k : Nat) → k ∈ List.range' s len → PUnit → GenM (ForInStep PUnit)),
      (∀ k (hk : k ∈ List.range' s len), GOk ctx (g k hk PUnit.unit)) →
      GOk ctx (forIn' (List.range' s len) PUnit.unit g) from
    h _ _ _ fun k hk => hf k _
  intro len
  induction len with
  | zero => intro s g _; simp only [List.range'_zero, List.forIn'_nil]; exact GOk.pure _
  | succ len ih =>
    intro s g hg
    simp only [List.range'_succ, List.forIn'_cons]
    refine GOk.bind (hg s (by simp)) fun r => ?_
    cases r with
    | done b => exact GOk.pure _
    | yield b =>
      cases b
      exact ih (s + 1) _ fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega)

theorem GOk.mapM {α β : Type} {f : α → GenM β} (hf : ∀ a, GOk ctx (f a)) :
    ∀ l : List α, GOk ctx (l.mapM f)
  | [] => GOk.pure _
  | a :: l => by
    rw [List.mapM_cons]
    exact GOk.bind (hf a) fun _ => GOk.bind (GOk.mapM hf l) fun _ => GOk.pure _

theorem GOk.mapM_mem {α β : Type} {f : α → GenM β} :
    ∀ l : List α, (∀ a ∈ l, GOk ctx (f a)) → GOk ctx (l.mapM f)
  | [], _ => GOk.pure _
  | a :: l, h => by
    rw [List.mapM_cons]
    exact GOk.bind (h a (by simp)) fun _ =>
      GOk.bind (GOk.mapM_mem l fun b hb => h b (by simp [hb])) fun _ => GOk.pure _

theorem GOk.bind_det {α β : Type} {g : GenM α} {k : α → GenM β} {a : α}
    (hg : ∀ fs ms, g ctx fs ms = .ok ((a, fs), ms)) (h : GOk ctx (k a)) :
    GOk ctx (g >>= k) := by
  intro fs ms
  obtain ⟨b, fs', ms', h'⟩ := h fs ms
  exact ⟨b, fs', ms', by rw [run_bind_ok (hg fs ms), h']⟩

/-- The variables of a `let` value are in scope, and constructors have as many arguments as
    fields. -/
def LetScoped (env : Compiler.Env) : LetValue .impure → Prop
  | .oproj _ x _ => (env.vars[x]?).isSome
  | .ctor i args _ => args.size = i.size ∧ ∀ a ∈ args.toList, ArgScoped env a
  | .fap _ args _ => ∀ a ∈ args.toList, ArgScoped env a
  | _ => True

theorem genLet_ok {Pg : IProg} {env : Compiler.Env} {e : LetValue .impure} (hobj : ObjEnv env)
    (hctx : ctx.prog = Pg) (he : LetOK Pg e) (hs : LetScoped env e) :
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
    exact GOk.bind (GOk.argAs (hobj.objArg _) (hargs _ (Array.getElem_mem_toList _))) fun _ =>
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
    exact GOk.bind (GOk.argAs (hobj.objArg _) (hs _ h1.1)) fun _ => GOk.pure _


/-- The variables of straight-line code are in scope, for every name the emitter gives to the
    `let`-bound variables. -/
inductive CodeScoped : Compiler.Env → Code .impure → Prop
  | ret (env : Compiler.Env) (x : FVarId) : (env.vars[x]?).isSome → CodeScoped env (.return x)
  | let (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) :
      LetScoped env d.value →
      (∀ (r : String) (env' : Compiler.Env), env'.vars = env.vars.insert d.fvarId (r, .obj) →
        CodeScoped env' k) →
      CodeScoped env (.let d k)

theorem genCode_ok {Pg : IProg} (hloop : ctx.loop = none) (hret : ctx.selfRet = .obj)
    (hctx : ctx.prog = Pg) :
    ∀ {c : Code .impure}, Straight Pg c → ∀ {env : Compiler.Env}, ObjEnv env →
      CodeScoped env c → GOk ctx (genCode env c)
  | _, .ret x, env, hobj, .ret _ _ hx => by
    rw [genCode]
    unfold Compiler.Env.var
    split
    · rename_i st hst
      rw [pure_bind]
      obtain ⟨v, t⟩ := st
      have := hobj x v t hst; subst this
      refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
      rw [hret]
      simp only [coerce, pure_bind]
      exact GOk.terminate _
    · rename_i hn; rw [hn] at hx; cases hx
  | _, .let d k hv hty hk, env, hobj, .let _ _ _ hls hks => by
    rw [genCode]
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind]
      refine GOk.bind (genLet_ok hobj hctx hv hls) fun r => ?_
      split
      all_goals exact genCode_ok hloop hret hctx hk (hobj.of_vars rfl) (hks r _ rfl)


/-- `compileDecl` succeeds on a straight-line declaration with object signature whose variables
    are in scope. -/
theorem compileDecl_ok {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    (hbody : d.value = .code body) (hS : Straight Pg body) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hsc : ∀ names : List String, CodeScoped
      { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ }
      body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d = .ok (fn, ms') := by
  have hg : GOk { prog := Pg, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none }
      ((((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body)) := by
    refine GOk.bind (GOk.mapM (fun _ => GOk.fresh _) _) fun names => ?_
    refine genCode_ok rfl rfl rfl hS ?_ (hsc names)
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
