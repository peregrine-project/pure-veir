module

public import PureVeir.Proof.DivCases.FvarD
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` of an application of a variable under the wrapper protocol

Under `FnCtx.applyN = true`, `let x := fvar f args` (`k ≥ 1` arguments) is one call of
`pg_apply_w<k>`. pure-veir's `sim_apargs` and `sim_fvarN` as strong triples against an oracle below
`callT` (`sim_apargsS`, `sim_fvarNS`), the counterpart for an application that does not end
(`sim_fvarNS_div`, from `CfgHypD`'s clause `ApplyDivN`), and the case lemma `sim_div_case_letFvarN`;
`sim_div_case_letFvar` puts the two protocols together.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem sim_apargsS {R : RtCtx} {ρ : IEnv} {env : Compiler.Env} {vs : List IVal} {n₀ : Nat}
    {regs₀ : Regs} {m₀ : MemoryState} {C : Pointer} (X : Prop) :
    ∀ (as : List (Arg .impure)) (xs : Array MArg), (∀ a ∈ as, ObjArg env a) →
    TripleS ctx T call (forIn as xs (applyArgStep env))
      (fun n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C as xs n regs m ∧ X)
      (fun xs' n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C [] xs' n regs m ∧ X)
  | [], xs, _ => by
    simp only [List.forIn_nil]
    exact TripleS.pure xs (fun xs' n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C [] xs' n regs m ∧ X)
  | a :: as, xs, hargs => by
    simp only [List.forIn_cons, applyArgStep, bind_assoc, pure_bind]
    refine TripleS.conseq (TripleS.bind (argAs_specS (hargs a (List.mem_cons_self ..))
      (fun x n regs m => ApArgsInv R ρ env vs n₀ regs₀ m₀ C as (xs.push (x, .ptr)) n regs m ∧ X)) fun x =>
        sim_apargsS X as (xs.push (x, .ptr)) fun b hb => hargs b (List.mem_cons_of_mem _ hb)) ?_
      (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, hold, ps, done, rest, hmap, hdone, hrest, happ⟩, hX⟩
    simp only [List.mapM_cons] at hrest
    cases hxa : argVal ρ a with
    | stuck => rw [hxa] at hrest; cases hrest
    | timeout => rw [hxa] at hrest; cases hrest
    | ok xv =>
    rw [hxa] at hrest
    cases hrest' : as.mapM (argVal ρ) with
    | stuck => rw [hrest'] at hrest; cases hrest
    | timeout => rw [hrest'] at hrest; cases hrest
    | ok rest' =>
    rw [hrest'] at hrest; cases hrest
    constructor
    · intro y hy s hs
      subst hy
      have hyv : ρ.find? y = some xv := argVal_fvar hxa
      obtain ⟨s', t', rx, hs', hrx, hrelx⟩ := hvs0 y _ hyv (hfc y _ hyv)
      rw [hs] at hs'; cases hs'
      obtain ⟨Xp, rfl⟩ := rv_obj_addr hrelx
      have hsold : OldName n₀ s := hnb y s .obj hs
      have hrs : regs s = some (.addr (.val Xp)) := by rw [hag s hsold]; exact hrx
      refine ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, ?_, ps ++ [Xp], done ++ [xv], rest', ?_, ?_, hrest', ?_⟩, hX⟩
      · intro b hb
        rw [Array.toList_push, List.mem_append] at hb
        rcases hb with hb | hb
        · exact hold b hb
        · simp at hb; subst hb; exact hsold.mono hn₀
      · rw [mapM_push_some hmap hrs]; simp
      · exact RObjs.concat hrelx hdone
      · simpa using happ
    · intro hnot
      have hxe : xv = .erased := by
        cases a with
        | fvar y => exact absurd rfl (hnot y)
        | erased => simpa [argVal] using hxa.symm
        | type e h => cases h
      subst hxe
      have hag2 : AgreeBelow n regs ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
          (.addr (.val (ptrAt (boxWord 0))))) :=
        (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      refine ⟨⟨rfl, by omega, hag.trans (hag2.mono hn₀), hvs0, hnb, hfc, ?_, ps ++ [ptrAt (boxWord 0)],
        done ++ [.erased], rest', ?_, ?_, hrest', ?_⟩, hX⟩
      · intro b hb
        rw [Array.toList_push, List.mem_append] at hb
        rcases hb with hb | hb
        · exact (hold b hb).mono (by omega)
        · simp at hb; subst hb; exact oldName_new digitFree_v
      · rw [mapM_push_some (rv := .addr (.val (ptrAt (boxWord 0))))
          ((mapM_regs_agree hag2 _ hold).trans hmap) (Regs.set_same _ _ _)]
        simp
      · refine RObjs.concat ?_ hdone
        show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
        rw [ptrAt_address (by decide)]; rfl
      · simpa using happ

theorem sim_fvarNS {callT : CallOracle} {m₀ : MemoryState}
    (hle : ∀ s vs m, Extends m₀ m → call s vs m = .ub none ∨ call s vs m = callT s vs m)
    {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = true) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hap : ∀ k, k < kf → ApplyNSpec R Pg callT k) :
    TripleS ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ FvarChain Pg ρ f args)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  refine TripleS.of_run_eq (genLet_fvarN hN env f args) ?_
  unfold genFvarN
  refine TripleS.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  cases hE : args.isEmpty
  · -- one call of the wrapper
    simp only [Bool.false_eq_true, ite_false]
    -- the closure pointer and the argument values, determined by the start state
    let VS : List IVal := match argVals ρ args with | .ok vs => vs | _ => []
    let CC : Pointer := match regs₀ c with | some (.addr (.val P)) => P | _ => ptrAt 0
    let X : Prop := HeapInv m₀ ∧ evalLet Pg kf ρ (.fvar f args) = .ok w ∧ FvarChain Pg ρ f args ∧
      env.vars[f]? = some (c, .obj)
    let Q2 : Array MArg → String → Nat → Regs → MemoryState → Prop := fun xs r n regs m =>
      CallFails call (.call r .ptr (applyWrapName args.size) xs.toList) (regs, m) ∨
        ∃ s', execOp T call (.call r .ptr (applyWrapName args.size) xs.toList) (regs, m) = .ok s' ∧
          LetPost R n₀ regs₀ m₀ .obj w r n s'.1 s'.2
    refine TripleS.conseq (TripleS.bind (sim_apargsS (R := R) (ρ := ρ) (env := env) (n₀ := n₀)
        (regs₀ := regs₀) (m₀ := m₀) (vs := VS) (C := CC) X args.toList #[(c, .ptr)] hargs)
      fun xs => TripleS.conseq (TripleS.bind (TripleS.fresh (p := "v") (Q2 xs)) fun r =>
        TripleS.bind (TripleS.emit (.call r .ptr (applyWrapName args.size) xs.toList)
          (fun _ => LetPost R n₀ regs₀ m₀ .obj w r)) fun _ =>
          TripleS.pure r (LetPost R n₀ regs₀ m₀ .obj w)) ?key (fun _ _ _ _ h => h)) ?pre
      (fun _ _ _ _ h => h)
    case pre =>
      rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, hch⟩
      obtain ⟨kf', vs, v, rfl, hav, hf, happ⟩ := evalLet_fvar_inv hsrc
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
      rw [hct] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hVS : VS = vs := by simp only [VS, hav]
      have hCC : CC = P := by simp only [CC, hrc]
      refine ⟨⟨rfl, Nat.le_refl _, AgreeBelow.refl _ _, hvs, hnb, hfc, ?_, [], [], VS, ?_, trivial,
        ?_, rfl⟩, hinv, hsrc, hch, hct⟩
      · intro a ha; simp at ha; subst ha; exact hnb f c .obj hct
      · simp [hrc, hCC]
      · rw [hVS]; exact hav
    case key =>
      rintro n regs m ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, hold, ps, done, rest, hmap, hdone, hrest, happ⟩,
        hinv, hsrc, hch, hcv⟩
      simp only [List.mapM_nil] at hrest; cases hrest
      simp only [List.append_nil] at happ; subst happ
      obtain ⟨kf', vs, v, rfl, hav, hf, happv⟩ := evalLet_fvar_inv hsrc
      have hVS : VS = vs := by simp only [VS, hav]
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs0 f _ hf (hfc f _ hf)
      rw [hcv] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hCC : CC = P := by simp only [CC, hrc]
      rw [hCC] at hmap
      rw [hVS] at hdone
      obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
        cases kf' with
        | zero => simp [applyVal] at happv
        | succ k => exact ⟨k, rfl⟩
      have hlen : vs.length = args.size := argVals_length hav
      have hne : vs ≠ [] := by
        intro h0; rw [h0] at hlen
        have h0' : args.size = 0 := by simp at hlen; omega
        simp [Array.isEmpty, h0'] at hE
      simp only [Q2]
      have hargsv : (((P :: ps).map fun p => RuntimeValue.addr (.val p))).toArray = applyNArgs P ps := rfl
      rcases hle (sym (applyWrapName args.size)) (applyNArgs P ps) m (Extends.refl _) with e | e
      · exact .inl ⟨_, hmap, by rw [hargsv, e]; exact .inl rfl⟩
      have hspec := hap k (by omega) m v vs w P ps hinv hrelc hdone hne (hch v vs hf hav) happv
      rw [hlen] at hspec
      rcases hspec with ⟨o, hfl⟩ | ⟨⟨m', rs⟩, hok, hext', hinv', rv, hrv, hrel⟩
      · exact .inl ⟨_, hmap, by rw [hargsv, e, hfl]; exact .inr ⟨o, rfl⟩⟩
      simp only at hrv; subst hrv
      refine .inr ⟨(regs.set ("v" ++ toString n) rv, m'), ?_, by omega, oldName_new digitFree_v, ?_,
        hext', hinv', rv,
        Regs.set_same _ _ _, hrel⟩
      · simp only [execOp, hmap]
        rw [hargsv, e, hok]
        rfl
      · exact hag.trans (AgreeBelow.set digitFree_v (by omega) _)
  · -- no argument: the closure itself
    simp only [ite_true]
    refine TripleS.conseq (TripleS.pure c (LetPost R n₀ regs₀ m₀ .obj w)) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, -⟩
    obtain ⟨kf', vs, v, rfl, hav, hf, happ⟩ := evalLet_fvar_inv hsrc
    have hvs0 : vs = [] := by
      have := argVals_length hav
      simp only [Array.isEmpty_iff_size_eq_zero] at hE
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hvs0
    obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
      cases kf' with
      | zero => simp [applyVal] at happ
      | succ k => exact ⟨k, rfl⟩
    rw [applyVal_nil] at happ; cases happ
    obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
    rw [hct] at hsc; cases hsc
    exact ⟨Nat.le_refl _, hnb f c .obj hct, AgreeBelow.refl _ _, Extends.refl _, hinv, rc, hrc, hrelc⟩

/-- `let x := fvar f args` (the wrapper protocol) whose λpure application does not end: the call
of the wrapper diverges or fails (`ApplyDivN`). -/
theorem sim_fvarNS_div {R : RtCtx} {Pg : IProg} {ρ : IEnv} {env : Compiler.Env}
    {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = true) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hdiv : ApplyDivNX R Pg call m₀) :
    TripleS ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧ HeapInv m ∧
        (∀ j, evalLet Pg j ρ (.fvar f args) = .timeout) ∧ NamesBelow env n₀ ∧ RhoFC ρ)
      (fun _ _ _ _ => False) := by
  refine TripleS.of_run_eq (genLet_fvarN hN env f args) ?_
  unfold genFvarN
  refine TripleS.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  cases hE : args.isEmpty
  · simp only [Bool.false_eq_true, ite_false]
    let VS : List IVal := match argVals ρ args with | .ok vs => vs | _ => []
    let CC : Pointer := match regs₀ c with | some (.addr (.val P)) => P | _ => ptrAt 0
    let X : Prop := HeapInv m₀ ∧ (∀ j, evalLet Pg j ρ (.fvar f args) = .timeout) ∧
      env.vars[f]? = some (c, .obj)
    let Q2 : Array MArg → String → Nat → Regs → MemoryState → Prop := fun xs r _ regs m =>
      CallFails call (.call r .ptr (applyWrapName args.size) xs.toList) (regs, m) ∨
        ∃ s', execOp T call (.call r .ptr (applyWrapName args.size) xs.toList) (regs, m) = .ok s' ∧
          False
    refine TripleS.conseq (TripleS.bind (sim_apargsS (R := R) (ρ := ρ) (env := env) (n₀ := n₀)
        (regs₀ := regs₀) (m₀ := m₀) (vs := VS) (C := CC) X args.toList #[(c, .ptr)] hargs)
      fun xs => TripleS.conseq (TripleS.bind (TripleS.fresh (p := "v") (Q2 xs)) fun r =>
        TripleS.bind (TripleS.emit (.call r .ptr (applyWrapName args.size) xs.toList)
          (fun _ _ _ _ => False)) fun _ =>
          TripleS.pure r (fun _ _ _ _ => False)) ?key (fun _ _ _ _ h => h)) ?pre
      (fun _ _ _ _ h => h)
    case pre =>
      rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hdv, hnb, hfc⟩
      obtain ⟨vs, v, hav, hf, happ⟩ := evalLet_fvar_divP hdv
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
      rw [hct] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hVS : VS = vs := by simp only [VS, hav]
      have hCC : CC = P := by simp only [CC, hrc]
      refine ⟨⟨rfl, Nat.le_refl _, AgreeBelow.refl _ _, hvs, hnb, hfc, ?_, [], [], VS, ?_, trivial,
        ?_, rfl⟩, hinv, hdv, hct⟩
      · intro a ha; simp at ha; subst ha; exact hnb f c .obj hct
      · simp [hrc, hCC]
      · rw [hVS]; exact hav
    case key =>
      rintro n regs m ⟨⟨rfl, hn₀, hag, hvs0, hnb, hfc, hold, ps, done, rest, hmap, hdone, hrest, happ⟩,
        hinv, hdv, hcv⟩
      simp only [List.mapM_nil] at hrest; cases hrest
      simp only [List.append_nil] at happ; subst happ
      obtain ⟨vs, v, hav, hf, happv⟩ := evalLet_fvar_divP hdv
      have hVS : VS = vs := by simp only [VS, hav]
      obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs0 f _ hf (hfc f _ hf)
      rw [hcv] at hsc; cases hsc
      obtain ⟨P, rfl⟩ := rv_obj_addr hrelc
      have hCC : CC = P := by simp only [CC, hrc]
      rw [hCC] at hmap
      rw [hVS] at hdone
      have hlen : vs.length = args.size := argVals_length hav
      have hne : vs ≠ [] := by
        intro h0; rw [h0] at hlen
        have h0' : args.size = 0 := by simp at hlen; omega
        simp [Array.isEmpty, h0'] at hE
      have hargsv : (((P :: ps).map fun p => RuntimeValue.addr (.val p))).toArray = applyNArgs P ps := rfl
      have hd := hdiv m v vs P ps (Extends.refl _) hinv hrelc hdone hne happv
      rw [hlen] at hd
      exact .inl ⟨_, hmap, by rw [hargsv]; exact hd⟩
  · simp only [ite_true]
    refine TripleS.conseq (TripleS.pure c (fun _ _ _ _ => False)) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hdv, hnb, hfc⟩
    obtain ⟨vs, v, hav, hf, happ⟩ := evalLet_fvar_divP hdv
    have hvs0 : vs = [] := by
      have := argVals_length hav
      simp only [Array.isEmpty_iff_size_eq_zero] at hE
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hvs0
    have := happ 1
    rw [applyVal_nil] at this; cases this

/-! ## The case lemmas -/

variable {rcOn : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := fvar f args` at an object binder that does not end, under the wrapper
protocol.** -/
theorem sim_div_case_letFvarN (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) (hN : ctx.applyN = true)
    {d : LetDecl .impure} {k : Code .impure} {f : FVarId} {args : Array (Arg .impure)}
    (hval : d.value = .fvar f args) (hla : LetArgsOK Γ d.value) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, hle, hfwd, -, -, had⟩ := H
  have hdiv : ApplyDivMX true R Pg call m₀ := by rw [hN] at had; exact had
  have hap : ∀ k, ApplyNSpec R Pg callT k := fun k => by
    have := (hfwd (k + 1)).ap k (by omega); rw [hN] at this; exact this
  intro env hobj hjo ρ
  have hla' := hla; rw [hval] at hla'
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine sim_div_let_call hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_) (fun n₀ regs₀ m₁ => ?_) ih
    · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
        sim_fvarNS (ctx := ctx) (T := T) (call := call) (m₀ := m₂)
          (fun s vs m h => hle s vs m (.inr (hE.trans h))) (R := R) (Pg := Pg) (kf := kf)
          (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (f := f)
          (args := args) hN (hobj.objVar hla'.1) (fun a ha => hobj.objArg (hla'.2 a ha))
          (fun j _ => hap j)
      have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨hlfc, hfv, hnb, hext, hsem⟩
      rw [hval] at hlfc hfv
      refine ⟨⟨hsem, hsem.1 ▸ hnb, fcEnv_rhoFC ρ, ?_⟩, hsem.2.2.1 ▸ hext⟩
      intro u us hu hus
      rw [fcEnv_agree hlfc.1] at hu
      rw [argVals_fc hlfc.2] at hus
      exact hfv u us hu hus
    · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
        sim_fvarNS_div (ctx := ctx) (T := T) (call := call) (R := R) (Pg := Pg)
          (ρ := fcEnv ρ) (env := env) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₂) (f := f) (args := args) hN
          (hobj.objVar hla'.1) (fun a ha => hobj.objArg (hla'.2 a ha)) (hdiv.mono hE)
      have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hlfc, -, hvs, hnb, hinv, hext, hd⟩
      refine ⟨⟨rfl, rfl, rfl, hvs, hinv, fun j => ?_, hnb, fcEnv_rhoFC ρ⟩, hext⟩
      rw [evalLet_fc hlfc]; exact hd j

/-- **`let x := fvar f args` at an object binder that does not end**, under either protocol. -/
theorem sim_div_case_letFvar (H : CfgHypD rcOn ctx T call R Pg sl rt m₀)
    {d : LetDecl .impure} {k : Code .impure} {f : FVarId} {args : Array (Arg .impure)}
    (hval : d.value = .fvar f args) (hla : LetArgsOK Γ d.value) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  cases hN : ctx.applyN
  · exact sim_div_case_letFvar1 H hN hval hla hty hΓx ih
  · exact sim_div_case_letFvarN H hN hval hla hty hΓx ih

end PureVeir.Proof
