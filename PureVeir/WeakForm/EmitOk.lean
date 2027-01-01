import PureVeir.Proof.RcMain.ProgCheckP
import PureVeir.Proof.GenOkCfg

/-!
# A computed check for the success of the emitter

The kernel cannot run the emitter (its hash maps use an opaque hash), so `compB ds`, the success of the emitter on every declaration after
the pass for the counts, is a hypothesis of the theorems on the counted knot. Here it follows from a check that the kernel runs.

* `emitB`: the variables and join points of a body are in scope, the values are those of the fragment, all at the type of objects; `inc` and
  `dec` are allowed.
* `genCode_emitB`: on such a body the emitter succeeds.
* `compB_of_emitB`: the check on each declaration after the pass gives `compB`.

This file is not a `module`, since the proofs need the bodies of the definitions.
-/

namespace PureVeir.WeakForm.EmitOk

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (progC compC compB)

/-! ## The check -/

/-- The type of objects. -/
def objB (t : Lean.Expr) : Bool := match rtyOf t with | .ok .obj => true | _ => false

/-- The number of parameters of the declaration `f`, if it has code and its signature is one of objects. -/
def sigB (P : IProg) (f : Name) : Option Nat :=
  match P.decl? f with
  | some d => match d.value with
    | .code _ => if d.params.toList.all (fun p => objB p.type) && objB d.type then some d.params.size else none
    | _ => none
  | none => none

/-- An argument in scope. -/
def argB (s : List FVarId) : Arg .impure → Bool
  | .fvar x => s.contains x
  | _ => true

/-- The values of `let`. -/
def letB (P : IProg) (s : List FVarId) : LetValue .impure → Bool
  | .oproj _ x _ => s.contains x
  | .ctor i args _ => decide (args.size = i.size) && args.toList.all (argB s) &&
      (if i.size == 0 && i.usize == 0 && i.ssize == 0 then decide (i.cidx < 2 ^ 63)
       else decide (i.cidx < 256) && decide (i.size < 256) && decide (ctorBytes i.size i.usize i.ssize < 2 ^ 64))
  | .fvar f args => s.contains f && args.toList.all (argB s)
  | .pap f args _ => (match sigB P f with | some n => decide (args.size < n) | none => false) && args.toList.all (argB s)
  | .fap f args _ => (match sigB P f with | some n => decide (args.size = n) | none => false) && args.toList.all (argB s)
  | .erased => true
  | .lit (.nat k) => decide (k < 2 ^ 63)
  | _ => false

/-- **The check of a body** with the variables `s` and the join points `js` (with their numbers of parameters) in scope. -/
def emitB (P : IProg) : List FVarId → List (FVarId × Nat) → Code .impure → Bool
  | s, _, .return x => s.contains x
  | s, js, .let d k => letB P s d.value && objB d.type && emitB P (d.fvarId :: s) js k
  | s, js, .cases cs => s.contains cs.discr && cs.alts.attach.toList.all fun ⟨a, _⟩ => emitB P s js a.getCode
  | s, js, .jp d k => d.params.toList.all (fun p => objB p.type) && emitB P s ((d.fvarId, d.params.size) :: js) k &&
      emitB P (d.params.toList.map (·.fvarId) ++ s) js d.value
  | s, js, .jmp j args => decide (js.lookup j = some args.size) && args.toList.all (argB s)
  | s, js, .inc x _ _ _ k _ => s.contains x && emitB P s js k
  | s, js, .dec x _ _ _ _ k _ => s.contains x && emitB P s js k
  | _, _, .unreach _ => true
  | _, _, _ => false
termination_by _ _ c => sizeOf c
decreasing_by
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  all_goals simp_wf
  all_goals omega

/-- The check of a declaration. -/
def emitDeclB (P : IProg) (d : Decl .impure) : Bool :=
  match d.value with
  | .code b => d.params.toList.all (fun p => objB p.type) && objB d.type && !hasSelfTail d.name b &&
      emitB P (d.params.toList.map (·.fvarId)) [] b
  | _ => false

/-! ## The check is sound -/

theorem objB_sound {t : Lean.Expr} (h : objB t = true) : rtyOf t = .ok .obj := by
  unfold objB at h
  split at h
  · assumption
  · cases h

theorem sigB_sound {P : IProg} {f : Name} {n : Nat} (h : sigB P f = some n) : ∃ d, ObjSig P f d ∧ d.params.size = n := by
  unfold sigB at h
  split at h
  · rename_i d hd
    split at h
    · rename_i b hb
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, List.all_eq_true] at hc
        exact ⟨d, ⟨hd, ⟨b, hb⟩, fun p hp => objB_sound (hc.1 p hp), objB_sound hc.2⟩, Option.some.inj h⟩
      · cases h
    · cases h
  · cases h

/-- The variables `s` are in scope. -/
def Vars (s : List FVarId) (env : Compiler.Env) : Prop := ∀ x ∈ s, (env.vars[x]?).isSome

/-- The join points `js` are in scope, with parameters that are objects. -/
def Jps (js : List (FVarId × Nat)) (env : Compiler.Env) : Prop :=
  ∀ j n, js.lookup j = some n → ∃ l, env.jps[j]? = some (l, List.replicate n RTy.obj)

theorem Vars.insert {s : List FVarId} {env env' : Compiler.Env} (h : Vars s env) {x : FVarId} {v : String × RTy}
    (he : env'.vars = env.vars.insert x v) : Vars (x :: s) env' := by
  intro y hy
  rw [he, Std.HashMap.getElem?_insert]
  split
  · rfl
  · rename_i hne
    rcases List.mem_cons.1 hy with rfl | hy
    · simp at hne
    · exact h y hy

theorem vars_fold : ∀ (l : List (Param .impure × (String × RTy))) (M : Std.HashMap FVarId (String × RTy)) (x : FVarId),
    (x ∈ l.map (·.1.fvarId) ∨ (M[x]?).isSome) → ((foldVars l M)[x]?).isSome
  | [], M, x, h => by simpa [foldVars] using h
  | e :: l, M, x, h => by
    have := vars_fold l (M.insert e.1.fvarId e.2) x (by
      rw [Std.HashMap.getElem?_insert]
      split
      · exact .inr rfl
      · rename_i hne
        rcases h with h | h
        · rcases List.mem_cons.1 h with h | h
          · simp [h] at hne
          · exact .inl h
        · exact .inr h)
    simpa [foldVars] using this

theorem objEnv_fold : ∀ (l : List (Param .impure × (String × RTy))) (M : Std.HashMap FVarId (String × RTy)),
    (∀ e ∈ l, e.2.2 = .obj) → EnvTy (fun _ => some .obj) { vars := M } →
    EnvTy (fun _ => some .obj) { vars := foldVars l M } :=
  fun l M h h0 => envTy_foldVars l M (fun e he => by rw [h e he]) h0

theorem argB_sound {s : List FVarId} {env : Compiler.Env} (hv : Vars s env) {a : Arg .impure} (h : argB s a = true) :
    ArgScoped env a := by
  cases a with
  | fvar x => exact hv x (by simpa [argB] using h)
  | _ => trivial

theorem letB_sound {P : IProg} {s : List FVarId} {env : Compiler.Env} (hv : Vars s env) {e : LetValue .impure}
    (h : letB P s e = true) : LetOK2 P e ∧ LetScopedC env e := by
  have hargs : ∀ {args : Array (Arg .impure)}, args.toList.all (argB s) = true → ∀ a ∈ args.toList, ArgScoped env a :=
    fun h a ha => argB_sound hv (List.all_eq_true.1 h a ha)
  unfold letB at h
  split at h
  · exact ⟨.base _ (.oproj _ _), hv _ (by simpa using h)⟩
  · rename_i i args _
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨.base _ ?_, h.1.1, hargs h.1.2⟩
    have h2 := h.2
    split at h2
    · rename_i hc; exact .ctor0 i args (by simpa [and_assoc] using hc) (by simpa using h2)
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      exact .ctor i args h2.1.1 h2.1.2 h2.2 (by simpa using hc)
  · simp only [Bool.and_eq_true] at h
    exact ⟨.fvar _ _, hv _ (by simpa using h.1), hargs h.2⟩
  · rename_i f args _
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    split at h1
    · rename_i n hn
      obtain ⟨d, hd, hs⟩ := sigB_sound hn
      exact ⟨.pap f args d hd (by rw [hs]; simpa using h1), hargs h.2⟩
    · cases h1
  · rename_i f args _
    simp only [Bool.and_eq_true] at h
    have h1 := h.1
    split at h1
    · rename_i n hn
      obtain ⟨d, hd, hs⟩ := sigB_sound hn
      exact ⟨.base _ (.fap f args d hd (by rw [hs]; simpa using h1)), hargs h.2⟩
    · cases h1
  · exact ⟨.base _ .erased, trivial⟩
  · exact ⟨.base _ (.lit _ (by simpa using h)), trivial⟩
  · cases h

variable {ctx : FnCtx}

/-- **The emitter succeeds on a body that passes the check.** -/
theorem genCode_emitB {P : IProg} (hloop : ctx.loop = none) (hret : ctx.selfRet = .obj) (hctx : ctx.prog = P) :
    ∀ (s : List FVarId) (js : List (FVarId × Nat)) (c : Code .impure) (env : Compiler.Env), emitB P s js c = true →
      Vars s env → Jps js env → EnvTy (fun _ => some .obj) env → GOk ctx (genCode env c)
  | s, js, .return x, env, h, hv, _, ho => by
    rw [emitB] at h
    rw [genCode]
    refine GOk.bind_var (hv x (by simpa using h)) fun st hst => ?_
    obtain ⟨v, t⟩ := st
    have := Option.some.inj (ho x v t hst); subst this
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    rw [hret]
    simp only [coerce, pure_bind]
    exact GOk.terminate _
  | s, js, .let d k, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨hl, hs⟩ := letB_sound hv h1
    rw [genCode]
    refine GOk.bind_det (a := ctx) (fun _ _ => rfl) ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, objB_sound h2, pure_bind]
      refine GOk.bind (GOk.genLet2 ho hctx hl (LetArgsOK.allObj _) hs) fun r => ?_
      split
      all_goals exact genCode_emitB hloop hret hctx _ js k _ h3 (hv.insert rfl) hj (ho.insert_same rfl rfl)
  | s, js, .cases cs, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    have hall : ∀ a ∈ cs.alts, GOk ctx (genCode env a.getCode) := fun a ha =>
      genCode_emitB hloop hret hctx s js a.getCode env (List.all_eq_true.1 h2 ⟨a, ha⟩ (by simpa using ha)) hv hj ho
    rw [genCode_cases]
    refine GOk.bind_var (hv _ (by simpa using h1)) fun st hst => ?_
    obtain ⟨p, t⟩ := st
    have := Option.some.inj (ho _ p t hst); subst this
    refine GOk.bind (fun fs ms => ⟨_, _, _, objTag_run ctx p fs ms⟩) fun tg => ?_
    exact GOk.cases_tail _ cs tg 64 fun j h => hall _ (Array.getElem_mem h)
  | s, js, .jp d k, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hps := mapM_rtyOf fun p hp => objB_sound (List.all_eq_true.1 h1 p hp)
    have hrep : (d.params.toList.map fun _ => RTy.obj) = List.replicate d.params.size RTy.obj := by simp [List.map_const']
    rw [genCode]
    refine GOk.bind (GOk.fresh _) fun l => GOk.bind_det (mapM_rty_runT _ _ hps) ?_
    refine GOk.bind (genCode_emitB hloop hret hctx s _ k _ h2 hv ?_ ho) fun _ => ?_
    · intro j n hjn
      simp only [Std.HashMap.getElem?_insert]
      rw [List.lookup_cons] at hjn
      by_cases hjd : j = d.fvarId
      · subst hjd
        simp only [beq_self_eq_true] at hjn ⊢
        cases hjn
        exact ⟨l, by simp only [ite_true, hrep]⟩
      · rw [beq_eq_false_iff_ne.2 hjd] at hjn
        rw [if_neg (by simpa using fun e : d.fvarId = j => hjd e.symm)]
        exact hj j n hjn
    · intro fs ms
      rw [run_bind_ok (mapM_fresh_run _ _ fs ms)]
      revert ms
      generalize hnm : (List.range' fs.next d.params.toList.length).map (nm "p") = names
      have hlen : names.length = d.params.size := by rw [← hnm]; simp
      intro ms
      refine GOk.bind (fun fs ms => ⟨_, _, _, startBlock_run _ _ fs ms⟩) (fun _ => ?_) _ ms
      refine genCode_emitB hloop hret hctx _ js d.value _ h3 (fun x hx => ?_) hj ?_
      · refine vars_fold _ _ x ?_
        rcases List.mem_append.1 hx with hx | hx
        · left
          have : ((d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))).map (·.1)) = d.params.toList :=
            List.map_fst_zip (by simp [hlen])
          rw [show (fun e : Param .impure × (String × RTy) => e.1.fvarId) = (·.fvarId) ∘ (·.1) from rfl, ← List.map_map, this]
          exact hx
        · exact .inr (hv x hx)
      · refine objEnv_fold _ _ (fun e he => ?_) ho
        have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
        simp only [List.mem_map] at h1
        obtain ⟨_, -, h⟩ := h1; exact h.symm
  | s, js, .jmp j args, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨l, hl⟩ := hj j _ h.1
    rw [genCode]
    simp only [hl, List.length_replicate, bne_self_eq_false, Bool.false_eq_true, ite_false]
    refine GOk.bind (GOk.mapM_mem _ fun x hx => ?_) fun _ => GOk.terminate _
    obtain ⟨a, t⟩ := x
    have hm := List.of_mem_zip hx
    have ht := List.eq_of_mem_replicate hm.2; subst ht
    exact GOk.bind (GOk.argAs (ho.objArg fun _ _ => rfl) (argB_sound hv (List.all_eq_true.1 h.2 a hm.1))) fun _ => GOk.pure _
  | s, js, .inc x n cc pp k hh, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true] at h
    have hk := genCode_emitB hloop hret hctx s js k env h.2 hv hj ho
    rw [genCode]
    refine GOk.bind_var (hv x (by simpa using h.1)) fun st hst => ?_
    obtain ⟨p, t⟩ := st
    have := Option.some.inj (ho x p t hst); subst this
    dsimp only
    split
    · split
      · exact GOk.bind (GOk.constI _ _) fun _ => GOk.bind (GOk.emit _) fun _ => hk
      · refine GOk.bind ?_ fun _ => hk
        rw [Std.Legacy.Range.forIn_eq_forIn_range']
        exact GOk.forIn_list _ _ _ fun _ _ => GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
    · exact hk
  | s, js, .dec x n o cc pp k hh, env, h, hv, hj, ho => by
    rw [emitB] at h
    simp only [Bool.and_eq_true] at h
    have hk := genCode_emitB hloop hret hctx s js k env h.2 hv hj ho
    rw [genCode]
    refine GOk.bind_var (hv x (by simpa using h.1)) fun st hst => ?_
    obtain ⟨p, t⟩ := st
    have := Option.some.inj (ho x p t hst); subst this
    dsimp only
    split
    · refine GOk.bind ?_ fun _ => hk
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact GOk.forIn_list _ _ _ fun _ _ => GOk.bind (GOk.fresh _) fun _ => GOk.bind (GOk.emit _) fun _ => GOk.pure _
    · exact hk
  | _, _, .unreach _, _, _, _, _, _ => by
    rw [genCode]
    exact GOk.terminate _
  | _, _, .fun .., _, h, _, _, _ | _, _, .oset .., _, h, _, _, _ | _, _, .setTag .., _, h, _, _, _ | _, _, .del .., _, h, _, _, _
  | _, _, .uset .., _, h, _, _, _ | _, _, .sset .., _, h, _, _, _ => by
    simp [emitB] at h
termination_by _ _ c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

/-- The emitter succeeds on a declaration that passes the check. -/
theorem compileDecl_emitB {P : IProg} {d : Decl .impure} (ms : ModState) (h : emitDeclB P d = true) :
    ∃ fn ms', Compiler.compileDecl P ms d false = .ok (fn, ms') := by
  unfold emitDeclB at h
  split at h
  · rename_i body hbody
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨h1, h2⟩, hself⟩, h3⟩ := h
    have hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj := fun p hp => objB_sound (List.all_eq_true.1 h1 p hp)
    have hr := objB_sound h2
    have hg : GOk { prog := P, self := d.name, selfParams := d.params.toList.map fun _ => RTy.obj, selfRet := .obj, loop := none }
        ((((d.params.toList.map fun _ => RTy.obj).mapM (fun _ => fresh "x")) >>= fun names =>
          genCode { vars := foldVars (d.params.toList.zip (names.zip (d.params.toList.map fun _ => RTy.obj))) ∅ } body)) := by
      intro fs ms
      rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
      refine genCode_emitB rfl rfl rfl _ [] body _ h3 (fun x hx => ?_) (fun _ _ h => by cases h) ?_ _ _
      · refine vars_fold _ _ x (.inl ?_)
        rw [show (fun e : Param .impure × (String × RTy) => e.1.fvarId) = (·.fvarId) ∘ (·.1) from rfl, ← List.map_map,
          List.map_fst_zip (by simp)]
        exact hx
      · refine objEnv_fold _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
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
  · cases h

/-- **The success of the emitter from a check that the kernel runs**: `emitDeclB` on each declaration after the pass for the counts. -/
theorem compB_of_emitB {ds : List (Decl .impure)}
    (h : ds.all (fun d => emitDeclB (RC.rcProg (progC ds) true) (RC.rcDecl (progC ds) d true)) = true) : compB ds = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  obtain ⟨fn, ms', he⟩ := compileDecl_emitB {} (List.all_eq_true.1 h d hd)
  unfold compC
  rw [he]
  rfl

end PureVeir.WeakForm.EmitOk
