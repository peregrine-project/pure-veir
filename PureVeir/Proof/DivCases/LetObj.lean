module

public import PureVeir.Proof.DivCases.LetTerm
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` at an object binder in the divergence simulation

The case `let` of `CodeOKB` (values of `LetOK2`) by the kind of the value:

* the values that end on every environment (a `Nat` literal, `◾`, an object projection, a
  constructor without fields): their strong triples (`sim_lit_natS`, `sim_erasedS`,
  `sim_oprojS`, `sim_ctor_nullaryS`, as pure-veir's forward triples with `TripleS`), then
  `sim_div_let_term`;
* a call of an object declaration: `sim_div_fap_normal` with the signature `SigT.of_obj`, or the
  branch to the loop header for a self tail call in loop mode (`sim_div_self_cfg`);
* a constructor with fields, an application of a variable (`fvar`), a partial application (`pap`):
  hypotheses of `sim_div_case_let_of` (the allocation and the application are not done here).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Strong triples -/

theorem TripleS.throwM_bind {α β : Type} {e : String} {f : α → GenM β}
    {P : Nat → Regs → MemoryState → Prop} {Q : β → Nat → Regs → MemoryState → Prop} :
    TripleS ctx T call (throwM e >>= f) P Q := by
  intro fs ms a fs' ms' h; cases h

/-- `let x := n` (a `Nat` literal below `2^63`) at an object binder. -/
theorem sim_lit_natS {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {k : Nat} (hk : k < 2 ^ 63) :
    TripleS ctx T call (genLet env (.lit (.nat k)) .obj)
      (SemPre R Pg kf ρ env (.lit (.nat k)) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet, litOf]
  rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
  refine TripleS.conseq (boxConst_specS (boxWord_lt hk) _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_lit hsrc]
  exact letPost_box hinv (boxWord_lt hk) (rv_box hk)

/-- `let x := ◾` at an object binder. -/
theorem sim_erasedS {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} :
    TripleS ctx T call (genLet env .erased .obj) (SemPre R Pg kf ρ env .erased w n₀ regs₀ m₀)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  rw [ite_eq_left_iff.mpr (fun h => absurd (by decide) h)]
  refine TripleS.conseq (boxConst_specS (k := 0) (by decide) _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_erased hsrc]
  refine letPost_box hinv (by decide) ?_
  show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
  rw [ptrAt_address (by decide), RObj]

/-- `let y := oproj i x` at an object binder. -/
theorem sim_oprojS {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : Nat} {x : FVarId}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa) :
    TripleS ctx T call (genLet env (.oproj i x) .obj)
      (SemPre R Pg kf ρ env (.oproj i x) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet, coerce]
  refine TripleS.conseq (TripleS.bind (TripleS.var env x _) fun st =>
    TripleS.bind (loadAt_specS (by unfold ctorObjOff; omega) _) fun r => TripleS.pure r _) ?_
    (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩ st hst
  obtain ⟨ci, objs, sc, hx, hw⟩ := evalLet_oproj hsrc
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx trivial
  obtain ⟨P', rfl, q, hq, hqr⟩ := field_of_rv hrel hw
  rw [hs] at hst; cases hst
  refine ⟨P', hr, ?_⟩
  obtain ⟨hql, hal⟩ := hq.lt
  rw [gepPtr_eq (by omega)]
  refine ⟨_, llvmLoad_ptr_of_wordAt hq (by unfold ctorObjOff; omega) hT, by omega,
    oldName_new digitFree_v, ?_, Extends.refl _, hinv, _, Regs.set_same _ _ _, rv_of_ptr hql hqr⟩
  exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
    (AgreeBelow.set digitFree_v (by omega) _)

/-- `let x := c` for a constructor `c` without fields, at an object binder. -/
theorem sim_ctor_nullaryS {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)}
    (h0 : (i.size == 0 && i.usize == 0 && i.ssize == 0) = true) (hc : i.cidx < 2 ^ 63) :
    TripleS ctx T call (genLet env (.ctor i args) .obj)
      (SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc' : (args.size != i.size) = false := by simp [hsz']
    simp only [hc', Bool.false_eq_true, ite_false, h0, ite_true]
    refine TripleS.conseq (boxConst_specS (boxWord_lt hc) _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
    obtain ⟨vs, -, hvl, rfl⟩ := evalLet_ctor hsrc
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
    have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hvs
    refine letPost_box hinv (boxWord_lt hc) ?_
    show RObj R m (.ctor i [] []) (ptrAt (boxWord i.cidx)).address.toNat
    rw [ptrAt_address (boxWord_lt hc), RObj_ctorN]
    exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
  · have hc' : (args.size != i.size) = true := by simp [hsz']
    simp only [hc', ite_true]
    exact TripleS.throwM_bind

/-! ## Values that end -/

variable {rcOn : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := e; k` that does not end, `e` not a call and ending on every environment**: the
strong triple of `e`, then the continuation (`sim_div_let_term`). -/
theorem sim_div_case_let_term {d : LetDecl .impure} {k : Code .impure} {bt : RTy}
    (hnf : ∀ f args h, d.value ≠ .fap f args h) (hty : rtyOf d.type = .ok bt)
    (hΓx : Γ d.fvarId = some bt)
    (hlet : ∀ (env : Compiler.Env) (ρ : IEnv) kf v n₀ regs₀ m₁, EnvTy Γ env →
      TripleS ctx T call (genLet env d.value bt)
        (fun n r m => LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧ NamesBelow env n ∧
          Extends m₀ m ∧ SemPre R Pg kf (fcEnv ρ) env d.value v n₀ regs₀ m₁ n r m)
        (LetPost R n₀ regs₀ m₁ bt v))
    (hend : ∀ ρ : IEnv, ¬ ∀ n, evalLet Pg n ρ d.value = .timeout)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) : CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.1 (hnf _ _ _)
  · simp only [rty, hty, pure_bind]
    exact sim_div_let_term hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => hlet env ρ kf v n₀ regs₀ m₁ hobj)
      (hend ρ) ih

theorem evalLet_ne_div_of_one {ρ : IEnv} {e : LetValue .impure} (h : evalLet Pg 1 ρ e ≠ .timeout) :
    ¬ ∀ n, evalLet Pg n ρ e = .timeout := fun h' => h (h' 1)

/-- **`let x := e` at an object binder, `e` a `Nat` literal, `◾`, an object projection or a
constructor without fields.** -/
theorem sim_div_case_letBase (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} (he : LetOK Pg d.value)
    (hnf : ∀ f args h, d.value ≠ .fap f args h)
    (hnc : ∀ i args, d.value = .ctor i args → (i.size == 0 && i.usize == 0 && i.ssize == 0) = true)
    (hty : rtyOf d.type = .ok .obj) (hΓx : Γ d.fvarId = some .obj)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) : CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨pa, hT⟩ : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa := by
    obtain ⟨_, -, hfwd, -⟩ := H; exact (hfwd 0).ptr
  refine sim_div_case_let_term hnf hty hΓx (fun env ρ kf v n₀ regs₀ m₁ _ => ?_) (fun ρ => ?_) ih
  · generalize hval : d.value = e at he ⊢
    cases he with
    | lit kk hk => exact TripleS.conseq (sim_lit_natS hk) (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ _ h => h)
    | erased => exact TripleS.conseq sim_erasedS (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ _ h => h)
    | oproj i x => exact TripleS.conseq (sim_oprojS hT) (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ _ h => h)
    | ctor i args h1 h2 h3 h4 => exact absurd (hnc i args hval) (by rw [h4]; decide)
    | ctor0 i args h1 h2 =>
      exact TripleS.conseq (sim_ctor_nullaryS h1 h2) (fun _ _ _ h => h.2.2.2.2) (fun _ _ _ _ h => h)
    | fap f args dd hsig hlen => exact absurd hval (hnf _ _ _)
  · apply evalLet_ne_div_of_one
    generalize hval : d.value = e at he ⊢
    cases he with
    | lit kk hk => simp [evalLet]
    | erased => simp [evalLet]
    | oproj i x =>
      simp only [evalLet]
      split
      · rename_i objs _ _
        cases objs[i]? <;> simp [Res.ofOption]
      · simp
    | ctor i args h1 h2 h3 h4 =>
      intro h; simp only [evalLet] at h; rcases res_bind_timeoutP.1 h with h | ⟨_, -, h⟩
      · exact argVals_ne_timeoutP _ _ h
      · split at h <;> cases h
    | ctor0 i args h1 h2 =>
      intro h; simp only [evalLet] at h; rcases res_bind_timeoutP.1 h with h | ⟨_, -, h⟩
      · exact argVals_ne_timeoutP _ _ h
      · split at h <;> cases h
    | fap f args dd hsig hlen => exact absurd hval (hnf _ _ _)

/-! ## Calls of object declarations -/

/-- **`let x := f args` at an object binder, `f` an object declaration**: in loop mode a self tail
call `let x := f ys; return x` is the branch to the loop header (`sim_div_self_cfg`); otherwise
the call (`sim_div_fap_normal`). -/
theorem sim_div_case_letFapObj (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {dd : Decl .impure}
    (hval : d.value = .fap f args) (hsig : ObjSig Pg f dd) (hlen : args.size = dd.params.size)
    (hla : ∀ a ∈ args.toList, ArgObjΓ Γ a) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  have hsp : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨
      ∀ d, ¬ ObjSig Pg ctx.self d := by
    obtain ⟨_, -, hfwd, -⟩ := H; exact (hfwd 0).selfParams
  intro env hobj hjo ρ
  have hps : (dd.params.toList.map fun _ => RTy.obj).length = args.size := by simp [hlen]
  have normal := sim_div_fap_normal (ρ := ρ) H hval (.inl (SigT.of_obj hsig)) hps.symm
    (fun p hp => by
      obtain ⟨h1, h2⟩ := List.of_mem_zip hp
      obtain ⟨_, -, he⟩ := List.mem_map.mp h2
      rw [← he]; exact ArgTy.of_obj (hobj.objArg (hla _ h1))) hty hΓx hobj hjo ih
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨hval', hkx, hlp⟩ := heq
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      obtain ⟨⟨hf, hx⟩, hlen'⟩ := hcond
      subst hkx
      rw [hval] at hval'
      cases hval'
      have hpo : ∀ t ∈ ctx.selfParams, t = .obj := (hsp loop hlp).resolve_right fun hn => by
        rw [hf] at hsig; exact hn dd hsig
      exact sim_div_self_cfg (fun p hp => by
        rw [hpo _ (List.of_mem_zip hp).2]
        exact ArgTy.of_obj (hobj.objArg (hla _ (List.of_mem_zip hp).1))) hval hf hx hlen' hlp
    · exact normal
  · exact normal

/-! ## The case `let` -/

/-- **The case `let` of the divergence simulation, from the cases of a constructor with fields, an
application of a variable and a partial application.** -/
theorem sim_div_case_let_of (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {k : Code .impure} (hv : LetOK2 Pg d.value) (hla : LetArgsOK Γ d.value)
    (hty : rtyOf d.type = .ok .obj) (hΓx : Γ d.fvarId = some .obj)
    (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k)
    (hctor : ∀ i args, d.value = .ctor i args → i.cidx < 256 → i.size < 256 →
      ctorBytes i.size i.usize i.ssize < 2 ^ 64 →
      (i.size == 0 && i.usize == 0 && i.ssize == 0) = false →
      CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k))
    (hfvar : ∀ f args, d.value = .fvar f args → CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k))
    (hpap : ∀ f args dd, d.value = .pap f args → ObjSig Pg f dd → args.size < dd.params.size →
      CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k)) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  generalize hval : d.value = e at hv hla
  cases hv with
  | base e he =>
    cases he with
    | ctor i args h1 h2 h3 h4 => exact hctor i args hval h1 h2 h3 h4
    | fap f args dd hsig hlen => exact sim_div_case_letFapObj H hval hsig hlen hla hty hΓx ih
    | lit kk hk =>
      exact sim_div_case_letBase H (hval ▸ LetOK.lit kk hk) (by rw [hval]; simp)
        (by rw [hval]; simp) hty hΓx ih
    | erased =>
      exact sim_div_case_letBase H (hval ▸ LetOK.erased) (by rw [hval]; simp)
        (by rw [hval]; simp) hty hΓx ih
    | oproj i x =>
      exact sim_div_case_letBase H (hval ▸ LetOK.oproj i x) (by rw [hval]; simp)
        (by rw [hval]; simp) hty hΓx ih
    | ctor0 i args h1 h2 =>
      exact sim_div_case_letBase H (hval ▸ LetOK.ctor0 i args h1 h2) (by rw [hval]; simp)
        (fun i' args' he => by rw [hval] at he; cases he; exact h1) hty hΓx ih
  | fvar f args => exact hfvar f args hval
  | pap f args dd hsig hlt => exact hpap f args dd hval hsig hlt

end PureVeir.Proof
