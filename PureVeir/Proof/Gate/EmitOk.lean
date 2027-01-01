module

public import PureVeir.Proof.Gate.Jumps
public import PureVeir.Proof.GenOkCfg
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The emitter succeeds on counted code

`genCode_okO`: the emitter has no error on code that passes the ownership check (`OSyn`) if each jump goes to a join point in
scope with the right number of arguments (`arC`). `compileDecl_okO`: the same for a declaration with object parameters. The
errors of the emitter are about names without a value, types, arities and forms of λpure outside the fragment; the
ownership check types the variables, so only the number of arguments of a jump is left.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn JCtx)
open PureVeir.Proof.RcMain.Live.Bor (initK pfT)

variable {ctx : FnCtx} {Pg : IProg} {F : Name → List Bool} {Cs Bs : List Name} {sp : Name → Option Sp}
  {Γ : TEnv} {env : Compiler.Env}

/-- Every typed variable has a register of its type. -/
def EnvG (Γ : TEnv) (env : Compiler.Env) : Prop := ∀ x t, Γ.find x = some t → ∃ s, env.vars[x]? = some (s, t)

/-- Every join point in scope has a label and as many object parameters as `K` says. -/
def JpsG (K : JAr) (env : Compiler.Env) : Prop :=
  ∀ j a, K j = some a → ∃ l ps, env.jps[j]? = some (l, ps) ∧ ps.length = a ∧ ∀ t ∈ ps, t = RTy.obj

theorem JpsG.off {K : JAr} (h : JpsG K env) (xs : List FVarId) : JpsG (K.off xs) env :=
  fun j a hj => h j a (off_some.1 hj).2

theorem EnvG.insert (h : EnvG Γ env) {y : FVarId} {s : String} {t : RTy} {env' : Compiler.Env}
    (he : env'.vars = env.vars.insert y (s, t)) : EnvG ((y, t) :: Γ) env' := by
  intro x u hx
  rw [TEnv.find_cons] at hx
  rw [he, Std.HashMap.getElem?_insert]
  split at hx
  · rename_i hy; cases hx; rw [ite_eq_left hy]; exact ⟨s, rfl⟩
  · rename_i hy; rw [ite_eq_right hy]; exact h x u hx

theorem foldVars_obj (y : FVarId) : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)), (∀ e ∈ l, e.2.2 = RTy.obj) →
    (y ∈ l.map (·.1.fvarId) → ∃ s, (foldVars l M)[y]? = some (s, RTy.obj)) ∧
      (y ∉ l.map (·.1.fvarId) → (foldVars l M)[y]? = M[y]?)
  | [], M, _ => ⟨fun h => (by cases h), fun _ => rfl⟩
  | (p, s, t) :: l, M, h => by
    obtain ⟨h1, h2⟩ := foldVars_obj y l (M.insert p.fvarId (s, t)) fun e he => h e (List.mem_cons_of_mem _ he)
    have h3 : t = .obj := h (p, s, t) List.mem_cons_self
    subst h3
    have h4 : foldVars ((p, s, .obj) :: l) M = foldVars l (M.insert p.fvarId (s, .obj)) := rfl
    rw [h4]
    refine ⟨fun hy => ?_, fun hy => ?_⟩
    · by_cases h5 : y ∈ l.map (·.1.fvarId)
      · exact h1 h5
      · rw [h2 h5]
        have h6 : y = p.fvarId := (List.mem_cons.1 hy).resolve_right h5
        exact ⟨s, by rw [h6]; simp⟩
    · rw [List.map_cons, List.mem_cons, not_or] at hy
      rw [h2 hy.2, Std.HashMap.getElem?_insert, ite_eq_right fun h5 => hy.1 (beq_iff_eq.1 h5).symm]

/-- The parameters of a join point or of a declaration as registers. -/
theorem EnvG.params (h : EnvG Γ env) {ps : Array (Param .impure)} {names : List String} {ts : List RTy}
    (hn : names.length = ps.size) (ht : ts.length = ps.size) (ho : ∀ t ∈ ts, t = RTy.obj) {env' : Compiler.Env}
    (he : env'.vars = foldVars (ps.toList.zip (names.zip ts)) env.vars) :
    EnvG (tParams Γ (ps.toList.map (·.fvarId))) env' := by
  have hf := fun y => foldVars_obj y (ps.toList.zip (names.zip ts)) env.vars fun e he =>
    ho _ (List.of_mem_zip (List.of_mem_zip he).2).2
  have hm : (ps.toList.zip (names.zip ts)).map (·.1.fvarId) = ps.toList.map (·.fvarId) := by
    have h1 : (ps.toList.zip (names.zip ts)).map Prod.fst = ps.toList :=
      List.map_fst_zip (by simp only [List.length_zip, Array.length_toList]; omega)
    conv => rhs; rw [← h1, List.map_map]
    rfl
  intro x t hx
  rw [tParams_find] at hx
  have := hf x
  rw [hm] at this
  rw [he]
  split at hx
  · rename_i h1; cases hx; exact this.1 h1
  · rename_i h1; rw [this.2 h1]; exact h x t hx

/-! ## Values -/

theorem GOk.varG (h : EnvG Γ env) {x : FVarId} {t : RTy} (hx : Γ.find x = some t) {β : Type} {f : String × RTy → GenM β}
    (hf : ∀ s, GOk ctx (f (s, t))) : GOk ctx (env.var x >>= f) := by
  obtain ⟨s, hs⟩ := h x t hx
  unfold Compiler.Env.var
  rw [hs]
  dsimp only
  rw [pure_bind]
  exact hf s

theorem GOk.argG (h : EnvG Γ env) {x : FVarId} {t : RTy} (hx : Γ.find x = some t) :
    GOk ctx (PureVeir.Compiler.argAs env (.fvar x) t) := by
  unfold PureVeir.Compiler.argAs argOf
  refine GOk.varG h hx fun s => ?_
  dsimp only
  rw [coerce_self]
  exact GOk.pure _

theorem sigOf_ok (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) {f : Name} {d : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : FSig Pg f d ps rt) (fs : FnState) (ms : ModState) : sigOf f ctx fs ms = .ok (((ps, rt), fs), ms) := by
  refine sigOf_runF (Pg := ctx.prog) (d := d) rfl ?_ fs ms
  rcases h with h | h
  · exact .inl ⟨(hQ f).trans h.1, h.2⟩
  · exact .inr ⟨(hQ f).trans h.1, h.2⟩

theorem genLet_fap (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hE : EnvG Γ env) {f : Name} {args : Array (Arg .impure)}
    {d : Decl .impure} {xs : List FVarId} {ps : List RTy} {rt : RTy} (hs : FSig Pg f d ps rt)
    (ha : args.toList = xs.map Arg.fvar) (hx : xs.map Γ.find = ps.map some) : GOk ctx (genLet env (.fap f args) rt) := by
  have hl : ps.length = args.size := by
    have h1 := congrArg List.length ha
    have h2 := congrArg List.length hx
    simp only [Array.length_toList, List.length_map] at h1 h2
    omega
  simp only [genLet]
  refine GOk.bind_det (sigOf_ok hQ hs) ?_
  simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false, coerce_self]
  refine GOk.bind (GOk.mapM_mem _ fun p hp => ?_) fun _ => GOk.bind (GOk.modifyMod _) fun _ =>
    GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
  obtain ⟨i, hi, hp⟩ := List.getElem_of_mem hp
  rw [List.getElem_zip] at hp
  simp only [List.length_zip] at hi
  obtain ⟨a, t⟩ := p
  obtain ⟨h1, h2⟩ := Prod.mk.inj hp
  have h3 : i < xs.length := by have := congrArg List.length hx; simp only [List.length_map] at this; omega
  have h4 : a = .fvar xs[i] := by rw [← h1]; simp only [ha, List.getElem_map]
  have h5 : Γ.find xs[i] = some t := by
    have := congrArg (·[i]?) hx
    simp only [List.getElem?_map, List.getElem?_eq_getElem h3, List.getElem?_eq_getElem (show i < ps.length by omega),
      Option.map_some, Option.some.injEq] at this
    rw [this, h2]
  dsimp only
  rw [h4]
  exact GOk.bind (GOk.argG hE h5) fun _ => GOk.pure _

/-- Object arguments. -/
theorem argsG {args : Array (Arg .impure)} {xs : List FVarId} (hE : EnvG Γ env) (ha : args.toList = xs.map Arg.fvar)
    (hx : ∀ x ∈ xs, Γ.find x = some .obj) : ∀ a ∈ args.toList, GOk ctx (PureVeir.Compiler.argAs env a .obj) := by
  intro a h
  rw [ha] at h
  obtain ⟨x, h1, rfl⟩ := List.mem_map.1 h
  exact GOk.argG hE (hx x h1)

theorem genLet_okO (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false) (hE : EnvG Γ env)
    {pf : Name → Option (List Bool)} {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) :
    GOk ctx (genLet env v t) := by
  cases h with
  | oproj i x hx =>
    simp only [genLet, coerce_self]
    exact GOk.varG hE hx fun s => GOk.bind (GOk.loadAt _ _ _) fun _ => GOk.pure _
  | ctor ci args xs ha hx hl _ _ hp hu hs =>
    have hsz : args.size = ci.size := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    have h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
      have : (ci.size == 0) = false := by simp; omega
      simp [this]
    simp only [genLet, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, h0, coerce_self]
    refine GOk.bind (GOk.allocObj _ _ _) fun p => GOk.bind (GOk.forRange fun k hk => ?_) fun _ => GOk.pure _
    exact GOk.bind (argsG hE ha hx _ (by simp)) fun _ => GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.pure _
  | ctor0 ci args ha hz hu hs _ =>
    have hsz : args.size = 0 := by simpa using congrArg List.length ha
    simp only [genLet, hsz, hz, hu, hs, bne_self_eq_false, Bool.false_eq_true, ite_false, beq_self_eq_true, Bool.and_self,
      ite_true]
    exact GOk.boxConst _
  | erased => exact GOk.boxConst 0
  | lit n hn => simp only [genLet, litOf, hn, ite_true]; exact GOk.boxConst n
  | slit l n w hl =>
    have hg : genLet env (.lit l) (.u w) = constI w n := by
      cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
        obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
    rw [hg]; exact GOk.constI _ _
  | call f args xs fd ps fl ha hx hs hp hl =>
    refine genLet_fap hQ hE (.inl hs) ha ?_
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | prim f args xs ps rt ha _ hx _ hs =>
    exact genLet_fap (d := default) hQ hE (.inr hs) ha hx
  | pap g args xs fd ps ha hx _ hs hl =>
    have hsz : ¬ args.size ≥ ps.length := by
      have := congrArg List.length ha; simp only [Array.length_toList, List.length_map] at this; omega
    simp only [genLet]
    refine GOk.bind_det (sigOf_ok hQ (.inl hs)) ?_
    dsimp only
    rw [ite_eq_right hsz]
    simp only [coerce_self]
    refine GOk.bind (GOk.modifyMod _) fun _ => GOk.bind (GOk.modifyMod _) fun _ =>
      GOk.bind (GOk.allocObj _ _ _) fun p => GOk.bind (GOk.fresh _) fun fn => GOk.bind (GOk.emit _) fun _ =>
      GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind (GOk.constI _ _) fun c =>
      GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind (GOk.constI _ _) fun c' =>
      GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.bind (GOk.forRange fun k hk => ?_) fun _ => GOk.pure _
    exact GOk.bind (argsG hE ha hx _ (by simp)) fun _ => GOk.bind (GOk.storeAt _ _ _ _) fun _ => GOk.pure _
  | app h x hh hx =>
    refine GOk.of_run_eq (genLet_fvar hN env h #[.fvar x]) ?_
    refine GOk.varG hE hh fun s => ?_
    dsimp only
    simp only [coerce_self, pure_bind]
    refine GOk.bind (GOk.forIn_list_mem _ _ _ fun a ha st => ?_) fun r => GOk.pure _
    exact GOk.bind (argsG (xs := [x]) hE rfl (by simpa using hx) a ha) fun _ => GOk.bind (GOk.fresh _) fun r =>
      GOk.bind (GOk.emit _) fun _ => GOk.pure _

/-! ## Code -/

theorem GOk.times {n : Nat} {g : GenM (ForInStep PUnit)} (hg : GOk ctx g) :
    GOk ctx (forIn [0:n] PUnit.unit fun _ _ => g) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact GOk.forIn_list _ _ _ fun _ _ => hg

theorem genCode_inc_ok (hE : EnvG Γ env) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat} {cc pp : Bool}
    {k : Code .impure} {h : Purity.impure = .impure} (hk : GOk ctx (genCode env k)) :
    GOk ctx (genCode env (.inc x n cc pp k h)) := by
  rw [genCode]
  refine GOk.varG hE hx fun s => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  split
  · exact GOk.bind (GOk.constI _ _) fun _ => GOk.bind (GOk.emit _) fun _ => hk
  · exact GOk.bind (GOk.times (GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _)) fun _ => hk

theorem genCode_dec_ok (hE : EnvG Γ env) {x : FVarId} (hx : Γ.find x = some .obj) {n : Nat} {cc pp : Bool} {o : Option Nat}
    {k : Code .impure} {h : Purity.impure = .impure} (hk : GOk ctx (genCode env k)) :
    GOk ctx (genCode env (.dec x n cc pp o k h)) := by
  rw [genCode]
  refine GOk.varG hE hx fun s => ?_
  dsimp only
  rw [ite_eq_left (show (RTy.obj == RTy.obj) = true from rfl)]
  exact GOk.bind (GOk.times (GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _)) fun _ => hk

theorem genCode_let_ok (hl : ctx.loop = none) {d : LetDecl .impure} {k : Code .impure} {t : RTy}
    (ht : rtyOf d.type = .ok t) (hv : GOk ctx (genLet env d.value t))
    (hk : ∀ (r : String) (env' : Compiler.Env), env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps →
      GOk ctx (genCode env' k)) : GOk ctx (genCode env (.let d k)) := by
  rw [genCode]
  refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
  simp only [hl]
  split
  · rename_i heq; simp at heq
  · simp only [rty, ht, pure_bind]
    refine GOk.bind hv fun r => ?_
    split
    all_goals exact hk r _ rfl rfl

theorem arC_initK {K : JAr} {v : LetValue .impure} {y : FVarId} {k : Code .impure} (h : arC K (initK v y k) = true) :
    arC K k = true := by
  unfold initK at h
  split at h
  · rw [RC.mkInit, arC] at h; exact h
  · exact h

theorem genCode_initK_ok (hE : EnvG Γ env) {v : LetValue .impure} {y : FVarId} {k : Code .impure} (t : RTy)
    (hy : Γ.find y = some t) (ht : ∀ w, RC.initHdr v = some w → t = .obj) (hk : GOk ctx (genCode env k)) :
    GOk ctx (genCode env (initK v y k)) := by
  unfold initK
  split
  · rename_i w hw; rw [ht w hw] at hy; exact genCode_inc_ok hE hy hk
  · exact hk

theorem initHdr_obj {pf : Name → Option (List Bool)} {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) (w : Nat)
    (hw : RC.initHdr v = some w) : t = .obj := by
  cases h <;> first | rfl | (simp [RC.initHdr] at hw)

/-- **The emitter succeeds on code that passes the ownership check**, if the jumps have the right number of arguments. -/
theorem genCode_okO (hQ : ∀ f, ctx.prog.decl? f = Pg.decl? f) (hN : ctx.applyN = false) (hl : ctx.loop = none)
    (hr : ctx.selfRet = .obj) {Y : List FVarId} {K : JCtx} {O V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat} {c : Code .impure} (h : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c) :
    ∀ {A : JAr} {env : Compiler.Env}, arC A c = true → EnvG Γ env → JpsG A env → GOk ctx (genCode env c) := by
  induction h with
  | ret K Γ V Z σ δ x hx =>
    intro A env _ hE _
    rw [genCode]
    refine GOk.varG hE hx fun s => ?_
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hr, coerce_self, pure_bind]
    exact GOk.terminate _
  | inc K Γ O V W Z σ δ x N cc pp k hh hx _ _ _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    exact genCode_inc_ok hE hx (ih hA hE hJ)
  | dec K Γ O O' V W Z σ δ x N cc pp o k hh hx _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    exact genCode_dec_ok hE hx (ih hA hE hJ)
  | decTok K Γ O V W W' Z σ δ x n cc pp o k hh hx _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    exact genCode_dec_ok hE hx (ih hA hE hJ)
  | «let» K Γ O V O' V' W Z σ δ a d k t _ hv ht _ _ _ _ _ _ _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    refine genCode_let_ok hl ht (genLet_okO hQ hN hE hv) fun r env' h1 h2 => ?_
    have hE' : EnvG ((d.fvarId, t) :: Γ) env' := hE.insert h1
    refine genCode_initK_ok hE' t (by rw [TEnv.find_cons]; simp) (initHdr_obj hv) (ih (arC_initK hA) hE' ?_)
    unfold JpsG; rw [h2]; exact hJ.off _
  | reset K Γ O V O' zs W Z σ δ n M d k f x fd hv _ hs ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    refine genCode_let_ok hl ht ?_ fun r env' h1 h2 => ih hA (hE.insert h1) (by unfold JpsG; rw [h2]; exact hJ.off _)
    rw [hv]
    exact genLet_fap (xs := [x]) hQ hE (.inl hs) rfl (by simp [hx])
  | reuse K Γ O V O' ys W W' Z σ δ tg n d k f args w fd ps hv _ hs hp hy ha ht hx _ _ _ _ _ _ _ _ _ _ ih =>
    intro A env hA hE hJ
    rw [arC] at hA
    refine genCode_let_ok hl ht ?_ fun r env' h1 h2 => ih hA (hE.insert h1) (by unfold JpsG; rw [h2]; exact hJ.off _)
    rw [hv]
    refine genLet_fap hQ hE (.inl hs) ha (List.ext_getElem (by simp [hy]) fun i h1 h2 => ?_)
    rw [List.getElem_map, List.getElem_map, hx _ (List.getElem_mem _), hp _ (List.getElem_mem _)]
  | casesO K Γ O V W Z σ δ cs hx _ _ _ ih =>
    intro A env hA hE hJ
    rw [genCode_cases]
    refine GOk.varG hE hx fun s => ?_
    dsimp only
    refine GOk.bind (fun fs ms => ⟨_, _, _, objTag_run ctx s fs ms⟩) fun tg => ?_
    exact GOk.cases_tail _ cs tg 64 fun j h => ih _ (by simp) (arC_cases.1 hA _ (by simp)) hE hJ
  | casesS K Γ O V W Z σ δ cs w hx _ _ ih =>
    intro A env hA hE hJ
    rw [genCode_cases]
    refine GOk.varG hE hx fun s => ?_
    exact GOk.cases_tail _ cs s w fun j h => ih _ (by simp) (arC_cases.1 hA _ (by simp)) hE hJ
  | jp K Γ O V own W Wj Z σ δ c d k ps hps ho _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro A env hA hE hJ
    obtain ⟨h1, h2⟩ := arC_jp.1 hA
    have hlp : ps.length = d.params.size := by
      have := mapM_rtyOf_length _ _ hps
      simpa using this
    rw [genCode]
    refine GOk.bind (GOk.fresh _) fun l => GOk.bind_det (mapM_rty_runT _ _ hps) ?_
    refine GOk.bind (ihk h2 (env := { env with jps := env.jps.insert d.fvarId (l, ps) }) hE fun j a hj => ?_) fun _ => ?_
    · rw [Std.HashMap.getElem?_insert]
      rcases on_some.1 hj with ⟨rfl, rfl⟩ | ⟨h3, h4⟩
      · exact ⟨l, ps, by simp, hlp, ho⟩
      · rw [ite_eq_right fun h5 => h3 (beq_iff_eq.1 h5).symm]; exact hJ j a h4
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run _ _ fs ms)]
    revert ms
    generalize hnm : (List.range' fs.next d.params.toList.length).map (nm "p") = names
    have hlen : names.length = d.params.size := by rw [← hnm]; simp
    intro ms
    refine GOk.bind (fun fs ms => ⟨_, _, _, startBlock_run _ _ fs ms⟩) (fun _ => ?_) _ ms
    exact ihb h1 (hE.params hlen hlp ho rfl) (hJ.off _)
  | jmp K Γ O V W Z σ δ j args xs ha hx =>
    intro A env hA hE hJ
    rw [arC, decide_eq_true_eq] at hA
    obtain ⟨l, ps, h1, h2, h3⟩ := hJ j _ hA
    rw [genCode]
    simp only [h1, h2, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine GOk.bind (GOk.mapM_mem _ fun p hp => ?_) fun _ => GOk.terminate _
    obtain ⟨a, t⟩ := p
    have h4 := List.of_mem_zip hp
    dsimp only
    rw [h3 t h4.2]
    exact GOk.bind (argsG hE ha hx a h4.1) fun _ => GOk.pure _

/-! ## Declarations -/

/-- `compileDecl` succeeds on a declaration with object parameters if `genCode` does on its body. -/
theorem compileDecl_of_code {Q : IProg} {d : Decl .impure} {b : Code .impure} {ts : List RTy}
    (hb : d.value = .code b) (hts : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts) (ho : ∀ t ∈ ts, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hs : hasSelfTail d.name b = false)
    (h : ∀ env, EnvG (tParams [] (declParams d)) env →
      GOk { prog := Q, self := d.name, selfParams := ts, selfRet := .obj, loop := none } (genCode env b)) (ms : ModState) :
    ∃ fn ms', Compiler.compileDecl Q ms d = .ok (fn, ms') := by
  have hlt : ts.length = d.params.size := by have := mapM_rtyOf_length _ _ hts; simpa using this
  have hg : GOk { prog := Q, self := d.name, selfParams := ts, selfRet := .obj, loop := none }
      ((ts.mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip ts)) ∅ } b) := by
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
    refine h _ ?_ _ _
    exact EnvG.params (Γ := []) (env := {}) (fun x t hx => by cases hx) (by simp [hlt]) hlt ho rfl
  obtain ⟨u, fs', ms'', hok⟩ := hg
    { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range ts.length)).zip (List.map RTy.mty ts) } ms
  unfold Compiler.compileDecl
  simp only [hb, hts, hr, hs, Bool.false_eq_true, ite_false, runFn]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e heq
    split at heq
    · rename_i e' heq'
      exact absurd (hok.symm.trans heq') (by simp)
    · cases heq
  · exact ⟨_, _, rfl⟩

/-- **`compileDecl` succeeds on a declaration whose body passes the ownership check**, at every state of the module. -/
theorem compileDecl_okO {Q : IProg} (hQ : ∀ f, Q.decl? f = Pg.decl? f) {d : Decl .impure} {b : Code .impure} {ts : List RTy}
    (hb : d.value = .code b) (hts : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ts) (ho : ∀ t ∈ ts, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hs : hasSelfTail d.name b = false) {Y : List FVarId} {O V : List FVarId}
    {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)} {σ δ : Nat}
    (h : OSyn Pg F Cs Bs sp Y [] (tParams [] (declParams d)) O V W Z σ δ b) (hA : arC .nil b = true) (ms : ModState) :
    ∃ fn ms', Compiler.compileDecl Q ms d = .ok (fn, ms') :=
  compileDecl_of_code hb hts ho hr hs (fun _ hE => genCode_okO hQ rfl rfl rfl h hA hE fun j a hj => by cases hj) ms

end PureVeir.Proof.RcMain.Gate
