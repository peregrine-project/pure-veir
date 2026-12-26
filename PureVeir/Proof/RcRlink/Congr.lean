module

public import PureVeir.Proof.RcMain.EmitPass
import all Lean.Compiler.LCNF.Basic

/-!
# The generator reads the program only for the signatures of the names that it calls

`compileDecl_congr`: two programs that have the same signature (`sigOf`) at every name that the body
of a declaration references give the same function and the same module state. The emitter with reset
and reuse compiles in the program of its passes, the theorem of the reuse development in `progR`; the bodies of
the reset and reuse functions differ, their signatures do not.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-- The generator `g` gives the same in the context `ctx` and with the program `Q`. -/
def Same (ctx : FnCtx) (Q : IProg) {α : Type} (g : GenM α) : Prop := g ctx = g { ctx with prog := Q }

variable {ctx : FnCtx} {Q : IProg}

theorem sm_bind {α β : Type} {g : GenM α} {f : α → GenM β} (hg : Same ctx Q g)
    (hf : ∀ a, Same ctx Q (f a)) : Same ctx Q (g >>= f) := by
  unfold Same at *
  show (g ctx >>= fun a => f a ctx) = (g _ >>= fun a => f a _)
  rw [hg]
  congr 1
  funext a
  exact hf a

theorem read_run {α : Type} (f : FnCtx → GenM α) (c : FnCtx) :
    ((MonadReader.read : GenM FnCtx) >>= f) c = f c c := rfl

theorem sm_read {α : Type} {f : FnCtx → GenM α} (e : f { ctx with prog := Q } = f ctx)
    (h : Same ctx Q (f ctx)) : Same ctx Q ((MonadReader.read : GenM FnCtx) >>= f) := by
  unfold Same at *
  rw [read_run, read_run, e, h]

theorem sm_ite {α : Type} {c : Prop} [Decidable c] {g₁ g₂ : GenM α} (h₁ : Same ctx Q g₁)
    (h₂ : Same ctx Q g₂) : Same ctx Q (if c then g₁ else g₂) := by split <;> assumption

theorem sm_forIn {α σ : Type} : ∀ (l : List α) (s : σ) {f : α → σ → GenM (ForInStep σ)},
    (∀ a s, Same ctx Q (f a s)) → Same ctx Q (forIn l s f)
  | [], s, f, _ => by simp only [List.forIn_nil]; exact rfl
  | a :: l, s, f, h => by
    simp only [List.forIn_cons]
    refine sm_bind (h a s) fun r => ?_
    cases r with
    | done b => exact rfl
    | yield b => exact sm_forIn l b h

theorem sm_forIn'_list {α σ : Type} : ∀ (l : List α) (s : σ)
    {f : (a : α) → a ∈ l → σ → GenM (ForInStep σ)}, (∀ a h s, Same ctx Q (f a h s)) →
      Same ctx Q (forIn' l s f)
  | [], s, f, _ => by simp only [List.forIn'_nil]; exact rfl
  | a :: l, s, f, h => by
    simp only [List.forIn'_cons]
    refine sm_bind (h a (by simp) s) fun r => ?_
    cases r with
    | done b => exact rfl
    | yield b => exact sm_forIn'_list l b fun a' h' s' => h a' _ s'

theorem sm_forIn'_range {σ : Type} (n : Nat) (s : σ) {f : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ)}
    (h : ∀ k hk s, Same ctx Q (f k hk s)) : Same ctx Q (forIn' [0:n] s f) := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  exact sm_forIn'_list _ s fun k hk s => h k _ s

theorem sm_forIn_range {σ : Type} (n : Nat) (s : σ) {f : Nat → σ → GenM (ForInStep σ)}
    (h : ∀ k s, Same ctx Q (f k s)) : Same ctx Q (forIn [0:n] s f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact sm_forIn _ s h

theorem sm_forIn_array {α σ : Type} (l : Array α) (s : σ) {f : α → σ → GenM (ForInStep σ)}
    (h : ∀ a s, Same ctx Q (f a s)) : Same ctx Q (forIn l s f) := by
  rw [← Array.forIn_toList]
  exact sm_forIn _ s h

theorem sm_mapM {α β : Type} {f : α → GenM β} (h : ∀ a, Same ctx Q (f a)) :
    ∀ l : List α, Same ctx Q (l.mapM f)
  | [] => by simp only [List.mapM_nil]; exact rfl
  | a :: l => by
    simp only [List.mapM_cons]
    exact sm_bind (h a) fun b => sm_bind (sm_mapM h l) fun bs => rfl

/-! ## The helpers of the generator -/

theorem sm_var (env : Compiler.Env) (x : FVarId) : Same ctx Q (env.var x) := by
  unfold Compiler.Env.var; split <;> exact rfl

/-- One step of a proof of `Same` with the primitives. -/
syntax "sm_step0" : tactic
macro_rules
  | `(tactic| sm_step0) => `(tactic| first
      | with_reducible exact sm_var _ _
      | refine sm_mapM (fun _ => ?_) _
      | refine sm_forIn'_range _ _ (fun _ _ _ => ?_)
      | refine sm_forIn_range _ _ (fun _ _ => ?_)
      | refine sm_forIn _ _ (fun _ _ => ?_)
      | refine sm_bind ?_ fun _ => ?_
      | refine sm_ite ?_ ?_
      | exact rfl
      | dsimp only
      | split)

theorem sm_fresh (p : String) : Same ctx Q (PureVeir.Compiler.fresh p) := rfl
theorem sm_startBlock (l : String) (args : List MArg) : Same ctx Q (startBlock l args) := rfl
theorem sm_constI (w : Nat) (v : Int) : Same ctx Q (constI w v) := rfl
theorem sm_boxConst (k : Nat) : Same ctx Q (boxConst k) := rfl
theorem sm_allocObj (bytes tag other : Nat) : Same ctx Q (allocObj bytes tag other) := by
  unfold allocObj; repeat sm_step0
theorem sm_at_ (p : String) (off : Nat) : Same ctx Q (at_ p off) := by unfold at_; repeat sm_step0
theorem sm_storeAt (v : String) (ty : MTy) (p : String) (off : Nat) : Same ctx Q (storeAt v ty p off) := by
  unfold storeAt; repeat (first | with_reducible exact sm_at_ _ _ | sm_step0)
theorem sm_loadAt (ty : MTy) (p : String) (off : Nat) : Same ctx Q (loadAt ty p off) := by
  unfold loadAt; repeat (first | with_reducible exact sm_at_ _ _ | sm_step0)
theorem sm_coerce (v : String) (src dst : RTy) : Same ctx Q (coerce v src dst) := by
  unfold coerce
  repeat (first
    | with_reducible exact sm_constI _ _ | with_reducible exact sm_allocObj _ _ _
    | with_reducible exact sm_storeAt _ _ _ _ | with_reducible exact sm_loadAt _ _ _ | sm_step0)
theorem sm_argOf (env : Compiler.Env) (a : Arg .impure) : Same ctx Q (argOf env a) := by
  unfold argOf; repeat (first | with_reducible exact sm_boxConst _ | sm_step0)
theorem sm_argAs (env : Compiler.Env) (a : Arg .impure) (t : RTy) : Same ctx Q (argAs env a t) := by
  unfold argAs
  exact sm_bind (sm_argOf env a) fun x => by rcases x with ⟨v, s⟩; exact sm_coerce v s t
theorem sm_rty (ty : Expr) : Same ctx Q (rty ty) := by unfold rty; split <;> exact rfl
theorem sm_litOf (l : LitValue) (bt : RTy) : Same ctx Q (litOf l bt) := by
  cases l <;> cases bt <;> simp only [litOf] <;>
    repeat (first
      | with_reducible exact sm_constI _ _ | with_reducible exact sm_boxConst _
      | with_reducible exact sm_coerce _ _ _ | sm_step0)

/-- One step of a proof of `Same`: a primitive or a helper of the generator. -/
syntax "sm_step" : tactic
macro_rules
  | `(tactic| sm_step) => `(tactic| first
      | with_reducible exact sm_constI _ _
      | with_reducible exact sm_boxConst _
      | with_reducible exact sm_allocObj _ _ _
      | with_reducible exact sm_at_ _ _
      | with_reducible exact sm_storeAt _ _ _ _
      | with_reducible exact sm_loadAt _ _ _
      | with_reducible exact sm_coerce _ _ _
      | with_reducible exact sm_argOf _ _
      | with_reducible exact sm_argAs _ _ _
      | with_reducible exact sm_rty _
      | with_reducible exact sm_litOf _ _
      | sm_step0)

theorem sm_genFvar (env : Compiler.Env) (f : FVarId) (args : Array (Arg .impure)) (bt : RTy) :
    Same ctx Q (genFvar env f args bt) := by
  have h1 : Same ctx Q (genFvarN env f args bt) := by
    unfold genFvarN
    refine sm_bind (sm_var env f) fun ct => ?_
    rcases ct with ⟨c, t⟩
    refine sm_bind (sm_coerce _ _ _) fun c => sm_ite (sm_coerce _ _ _) ?_
    refine sm_bind (sm_forIn _ _ fun a xs => ?_) fun _ => sm_bind rfl fun _ => sm_bind rfl fun _ =>
      sm_coerce _ _ _
    unfold applyArgStep
    exact sm_bind (sm_argAs _ _ _) fun _ => rfl
  have h2 : Same ctx Q (genFvarChain env f args bt) := by
    unfold genFvarChain
    refine sm_bind (sm_var env f) fun ct => ?_
    rcases ct with ⟨c, t⟩
    refine sm_bind (sm_coerce _ _ _) fun c => ?_
    exact sm_bind (sm_forIn_array _ _ fun a c => sm_bind (sm_argAs _ _ _) fun _ => sm_bind rfl fun _ =>
      sm_bind rfl fun _ => rfl) fun _ => sm_coerce _ _ _
  unfold Same genFvar
  dsimp only
  split
  · exact h1
  · exact h2

theorem genLet_same (env : Compiler.Env) (v : LetValue .impure) (bt : RTy)
    (h : ∀ f, .ref f ∈ effL v → Same ctx Q (sigOf f)) : Same ctx Q (genLet env v bt) := by
  cases v with
  | fvar f args => simp only [genLet]; exact sm_genFvar env f args bt
  | fap f args =>
    simp only [genLet]
    refine sm_bind (h f (by simp [effL])) fun s => ?_
    rcases s with ⟨ps, r⟩
    repeat sm_step
  | pap f args =>
    simp only [genLet]
    refine sm_bind (h f (by simp [effL])) fun s => ?_
    rcases s with ⟨ps, r⟩
    repeat sm_step
  | _ => simp only [genLet] <;> repeat sm_step

theorem sm_objTag (p : String) : Same ctx Q (objTag p) := by unfold objTag; repeat sm_step

theorem sm_planBody (cs : Cases .impure) (j : Nat) (hj : j ∈ [:cs.alts.size]) (s : PlanSt) :
    Same ctx Q (planBody cs j hj s) := by unfold planBody; repeat sm_step

theorem sm_casesTail (gen : Code .impure → GenM Unit) (cs : Cases .impure) (tag : String) (w : Nat)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size), Same ctx Q (gen cs.alts[j].getCode)) :
    Same ctx Q (casesTail gen cs tag w) := by
  unfold casesTail
  refine sm_bind (sm_forIn'_range _ _ fun j hj s => sm_planBody cs j hj s) fun st => ?_
  refine sm_bind rfl fun ld => sm_bind rfl fun _ => ?_
  refine sm_bind (sm_forIn_array _ _ fun e s => ?_) fun _ => sm_bind rfl fun _ => ?_
  · unfold altStep
    refine sm_bind rfl fun _ => ?_
    split
    · exact sm_bind (hgen _ _) fun _ => rfl
    · exact rfl
  · split
    · split
      · exact hgen _ _
      · exact rfl
    · exact rfl

/-- **The code of a body depends on the program only by the signatures of its references.** -/
theorem genCode_same (hloop : ctx.loop = none) : ∀ (env : Compiler.Env) (c : Code .impure),
    (∀ f, .ref f ∈ effC c → Same ctx Q (sigOf f)) → Same ctx Q (genCode env c)
  | env, .let d k, h => by
    simp only [effC, List.mem_append] at h
    have ih := fun env => genCode_same hloop env k fun f hf => h f (.inr hf)
    have hl := fun env bt => genLet_same (bt := bt) env d.value fun f hf => h f (.inl hf)
    have key : Same ctx Q (rty d.type >>= fun bt => genLet env d.value bt >>= fun v =>
        genCode (match d.value with
          | .ctor i _ _ => { ({ env with vars := env.vars.insert d.fvarId (v, bt) } : Compiler.Env) with
              ctors := ({ env with vars := env.vars.insert d.fvarId (v, bt) } : Compiler.Env).ctors.insert
                d.fvarId i.name }
          | _ => { env with vars := env.vars.insert d.fvarId (v, bt) }) k) :=
      sm_bind (sm_rty _) fun bt => sm_bind (hl _ _) fun v => ih _
    rw [genCode]
    refine sm_read rfl ?_
    dsimp only
    split
    · rename_i heq
      exact absurd (congrArg (·.2.2) heq) (by simp [hloop])
    · exact key
  | env, .jp d k, h => by
    simp only [effC, List.mem_append] at h
    have ih1 := fun env => genCode_same hloop env k fun f hf => h f (.inl hf)
    have ih2 := fun env => genCode_same hloop env d.value fun f hf => h f (.inr hf)
    rw [genCode]
    exact sm_bind (sm_fresh _) fun l => sm_bind (sm_mapM (fun _ => sm_rty _) _) fun ps =>
      sm_bind (ih1 _) fun _ => sm_bind (sm_mapM (fun _ => sm_fresh _) _) fun names =>
        sm_bind (sm_startBlock _ _) fun _ => ih2 _
  | env, .jmp j args, _ => by
    rw [genCode]
    · repeat sm_step
    all_goals simp
  | env, .cases cs, h => by
    have ih : ∀ (j : Nat) (hj : j < cs.alts.size), Same ctx Q (genCode env cs.alts[j].getCode) :=
      fun j hj => genCode_same hloop env _ fun f hf => h f (mem_effC_cases.2 ⟨j, hj, hf⟩)
    rw [genCode_cases]
    refine sm_bind (sm_var _ _) fun st => ?_
    obtain ⟨x, t⟩ := st
    cases t with
    | u w => exact sm_casesTail _ cs x w ih
    | obj => exact sm_bind (sm_objTag _) fun tg => sm_casesTail _ cs tg 64 ih
  | env, .return x, _ => by
    rw [genCode]
    · refine sm_bind (sm_var _ _) fun st => ?_
      exact (sm_bind (sm_coerce st.1 st.2 ctx.selfRet) fun v => rfl :
        Same ctx Q (coerce st.1 st.2 ctx.selfRet >>= fun v => terminate (.ret (v, ctx.selfRet.mty))))
    all_goals simp
  | env, .unreach _, _ => by
    rw [genCode]
    · exact rfl
    all_goals simp
  | env, .uset x i y k _, h => by
    have ih := genCode_same hloop env k fun f hf => h f (by rw [effC]; exact hf)
    rw [genCode]
    exact sm_bind (sm_var _ _) fun st => sm_bind (sm_var _ _) fun st' => sm_bind (sm_coerce _ _ _) fun _ =>
      sm_bind (sm_storeAt _ _ _ _) fun _ => ih
  | env, .sset x n off y ty k _, h => by
    have ih := genCode_same hloop env k fun f hf => h f (by rw [effC]; exact hf)
    rw [genCode]
    refine sm_bind (sm_var _ _) fun st => sm_bind (sm_var _ _) fun st' => sm_bind (sm_rty _) fun rt => ?_
    have key : ∀ w : Nat, Same ctx Q (coerce st'.1 st'.2 (.u w) >>= fun v =>
        storeAt v (.i w) st.1 (ctorScalarOff n off) >>= fun _ => genCode env k) := fun w =>
      sm_bind (sm_coerce _ _ _) fun _ => sm_bind (sm_storeAt _ _ _ _) fun _ => ih
    dsimp only
    split
    · split
      · exact sm_bind rfl fun _ => key _
      · exact key _
    · exact rfl
  | env, .inc x n cc pp k _, h => by
    have ih := genCode_same hloop env k fun f hf => h f (by rw [effC]; exact hf)
    rw [genCode]
    refine sm_bind (sm_var _ _) fun st => ?_
    dsimp only
    split
    · split
      · exact sm_bind (sm_constI _ _) fun _ => sm_bind rfl fun _ => ih
      · refine sm_bind ?_ fun _ => ih
        repeat sm_step
    · exact ih
  | env, .dec x n cc pp o k _, h => by
    have ih := genCode_same hloop env k fun f hf => h f (by rw [effC]; exact hf)
    rw [genCode]
    refine sm_bind (sm_var _ _) fun st => ?_
    dsimp only
    split
    · refine sm_bind ?_ fun _ => ih
      repeat sm_step
    · exact ih
  | _, .fun _ _ p, _ => nomatch p
  | env, .oset .., _ => by rw [genCode]; exact rfl
  | env, .setTag .., _ => by rw [genCode]; exact rfl
  | env, .del .., _ => by rw [genCode]; exact rfl
termination_by env c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have h1 := Array.sizeOf_getElem cs.alts _ ‹_›
       have h2 := Alt.sizeOf_getCode_lt cs.alts[‹Nat›]
       have h3 := Cases.sizeOf_alts_lt cs
       omega)

/-! ## Declarations -/

/-- The programs `P` and `Q` have the same signature at `f`, as the generator reads it. -/
def SigEq (P Q : IProg) (f : Name) : Prop := ∀ ctx : FnCtx, ctx.prog = P → Same ctx Q (sigOf f)

/-- The signature lookup for a declaration, as a function of the types. -/
def sigRun (l : List (Except CompileError RTy)) (r : Except CompileError RTy) : GenM (List RTy × RTy) :=
  l.mapM sigOf.liftExcept >>= fun ps => sigOf.liftExcept r >>= fun r => pure (ps, r)

theorem sigRun_same (l : List (Except CompileError RTy)) (r : Except CompileError RTy) :
    Same ctx Q (sigRun l r) := by
  have h : ∀ e : Except CompileError RTy, Same ctx Q (sigOf.liftExcept e) := fun e => by
    unfold sigOf.liftExcept; split <;> exact rfl
  exact sm_bind (sm_mapM h l) fun _ => sm_bind (h r) fun _ => rfl

theorem sigOf_decl {c : FnCtx} {f : Name} {d : Decl .impure} {b : Code .impure}
    (h : c.prog.decl? f = some d) (hb : d.value = .code b) :
    sigOf f c = sigRun (d.params.toList.map fun p => rtyOf p.type) (rtyOf d.type) c := by
  unfold sigOf sigRun
  rw [List.mapM_map]
  rw [read_run]
  rw [h]
  dsimp only
  rw [hb]
  rfl

theorem sigOf_prim {c : FnCtx} {f : Name} {s : List RTy × RTy} (h : c.prog.decl? f = none)
    (hs : builtinSig f = some s) : sigOf f c = (pure s : GenM (List RTy × RTy)) c := by
  unfold sigOf
  rw [read_run]
  rw [h]
  dsimp only
  rw [hs]

/-- Both programs declare `f` with code, with the same parameter types and the same result type. -/
theorem sigEq_decl {P : IProg} {f : Name} {d d' : Decl .impure} {b b' : Code .impure}
    (h : P.decl? f = some d) (h' : Q.decl? f = some d') (hb : d.value = .code b) (hb' : d'.value = .code b')
    (hp : d'.params.toList.map (fun p => rtyOf p.type) = d.params.toList.map fun p => rtyOf p.type)
    (ht : rtyOf d'.type = rtyOf d.type) : SigEq P Q f := by
  rintro ctx rfl
  unfold Same
  rw [sigOf_decl h hb, sigOf_decl (c := { ctx with prog := Q }) h' hb', hp, ht]
  exact sigRun_same _ _

/-- Neither program declares `f`, a builtin of the fragment. -/
theorem sigEq_prim {P : IProg} {f : Name} (h : P.decl? f = none) (h' : Q.decl? f = none)
    (hs : (builtinSig f).isSome = true) : SigEq P Q f := by
  rintro ctx rfl
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.1 hs
  unfold Same
  rw [sigOf_prim h hs, sigOf_prim (c := { ctx with prog := Q }) h' hs]
  rfl

theorem runFn_same {g : GenM Unit} (h : Same ctx Q g) (ms : ModState) (params : List MArg) :
    runFn ctx ms params g = runFn { ctx with prog := Q } ms params g := by
  unfold runFn
  show (g ctx _ _ >>= _) = (g _ _ _ >>= _)
  rw [h]

/-- **`compileDecl` depends on the program only by the signatures of the references of the body.** -/
theorem compileDecl_congr {P : IProg} {d : Decl .impure} {b : Code .impure} (hv : d.value = .code b)
    (hself : hasSelfTail d.name b = false) (h : ∀ f, .ref f ∈ effC b → SigEq P Q f) (ms : ModState)
    (N : Bool) : Compiler.compileDecl P ms d N = Compiler.compileDecl Q ms d N := by
  unfold Compiler.compileDecl
  simp only [hv, hself, bind, Except.bind, pure, Except.pure]
  split
  · rfl
  rename_i ps hps
  split
  · rfl
  rename_i r hr
  simp only [Bool.false_eq_true, ite_false]
  rw [runFn_same (Q := Q) (ctx := FnCtx.mk P d.name ps r none N)]
  exact sm_bind (sm_mapM (fun _ => sm_fresh _) ps) fun names =>
    genCode_same (ctx := FnCtx.mk P d.name ps r none N) rfl _ b fun f hf => h f hf _ rfl

end PureVeir.Proof.RcRlink
