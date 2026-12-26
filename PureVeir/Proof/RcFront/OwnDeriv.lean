module

public import PureVeir.Proof.RcFront.OwnN
public import PureVeir.Proof.RcFront.KnotB
public import PureVeir.Proof.RcFree.Src
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Checked code that evaluates is in the fragment, with number objects

The text of `RcBorrow/OwnDeriv.lean` for `OSynN` and for the fragment `RCFragJ` of `RcFront/Join.lean`. New are the
readable arguments of a builtin (`frag_readL`) and the tag of a number at `cases` (`altForTag_tagM`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcBig (tagNB)
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK JCtx ctxK argsVars_eq lbC_le initK_inv
  rdB_mono Dom)

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}
  [NumM] [LiveB]

/-- Some syntactic lemmas of `RcBorrow/OwnDeriv.lean` have this parameter, which they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

/-- What the derivation needs of the runtime context, the oracle and the counted program `Pg`: the
    specifications of the callees, of `pg_apply_1` and of the builtins, and that calls,
    applications and builtins return values of the fragment. -/
structure SpecB (R : RtCtx) (Pg : IProg) (F : Name → List Bool) (call : Veir.CallOracle)
    (Cs Bs : List Name) (ar : Name → Nat) : Prop where
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecCB R Pg call f (F f) (costF Pg f) (PreE Pg Cs ar f)
  app : ApplySpecC R Pg call (PapBudget ar (costF Pg)) (PapPre Cs ar (PreE Pg Cs ar))
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  clo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 2 ^ 16
  val : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CValP Cs ar v) →
    callDecl Pg n f vs = .ok w → CValP Cs ar w
  valA : ∀ n v x w, CValP Cs ar v → CValP Cs ar x → applyVal Pg n v [x] = .ok w → CValP Cs ar w
  valP : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → ∀ n vs w, callDecl Pg n f vs = .ok w → ∃ m, w = .num m
  clos : ∀ g ∈ Cs, Pg.arity? g = some (ar g) ∧ ∀ fd ps, SigT Pg g fd ps .obj → ar g = ps.length

/-- A readable variable is owned or accessible, after an `access` when it is borrowed. -/
theorem frag_read {R : RtCtx} {call : Veir.CallOracle} {Js : List JpC} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {B : Nat} {c : Code .impure} {x : FVarId} (h : rdB Y O V x = true)
    {q : String} {v : IVal} (hq : env.vars[x]? = some (q, .obj)) (hv : ρ.find? x = some v)
    (hfc : IVal.FirstClass v)
    (hc : ∀ V', (∀ z ∈ V, z ∈ V') → (∀ z ∈ V', z ∈ V ∨ z = x) → (x ∈ O ∨ x ∈ V') →
      RCFragJ R Pg call Y Js env ρ O V' B c) : RCFragJ R Pg call Y Js env ρ O V B c := by
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inl h)
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inr h)
  · exact .access Js env ρ O V B c x q v h hq hv hfc (hc (x :: V) (fun _ h => List.mem_cons_of_mem _ h)
      (fun z hz => (List.mem_cons.1 hz).symm) (.inr List.mem_cons_self))

/-- `frag_read` for each object variable of a list. -/
theorem frag_readL {R : RtCtx} {call : Veir.CallOracle} {K : JCtx} {Js : List JpC} {Γ : TEnv} {env : Compiler.Env}
    {ρ : IEnv} {O : List FVarId} {B : Nat} {c : Code .impure} (hinv : InvP Pg Cs ar (ctxK K) Js Γ env ρ ρ)
    (hdm : Dom Γ ρ) : ∀ (zs V : List FVarId), (∀ z ∈ zs, Γ.find z = some .obj → rdB Y O V z = true) →
      (∀ V', (∀ z ∈ V, z ∈ V') → (∀ z ∈ V', z ∈ V ∨ Γ.find z = some .obj) →
        (∀ z ∈ zs, Γ.find z = some .obj → z ∈ O ∨ z ∈ V') → RCFragJ R Pg call Y Js env ρ O V' B c) →
      RCFragJ R Pg call Y Js env ρ O V B c
  | [], V, _, hc => hc V (fun _ h => h) (fun _ h => .inl h) fun _ h => by cases h
  | z :: zs, V, h, hc => by
    by_cases hz : Γ.find z = some .obj
    · obtain ⟨q, hq⟩ := hinv.some hz
      obtain ⟨v, hv⟩ := hdm z (by rw [hz]; simp)
      refine frag_read (h z List.mem_cons_self hz) hq hv (hinv.look hv hz).2.2 fun V₁ h1 h2 h3 => ?_
      refine frag_readL hinv hdm zs V₁ (fun x hx hxo => rdB_mono h1 (h x (List.mem_cons_of_mem _ hx) hxo))
        fun V₂ h4 h5 h6 => hc V₂ (fun x hx => h4 x (h1 x hx)) (fun x hx => ?_) fun x hx hxo => ?_
      · rcases h5 x hx with h7 | h7
        · rcases h2 x h7 with h8 | rfl
          · exact .inl h8
          · exact .inr hz
        · exact .inr h7
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact h3.imp id fun h => h4 _ h
        · exact h6 x hx hxo
    · refine frag_readL hinv hdm zs V (fun x hx hxo => h x (List.mem_cons_of_mem _ hx) hxo)
        fun V₂ h4 h5 h6 => hc V₂ h4 h5 fun x hx hxo => ?_
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd hxo hz
      · exact h6 x hx hxo

/-- The value of a `let` of the fragment has its type (`letOK_val` for the counted program). -/
theorem letOK_valB {R : RtCtx} {call : Veir.CallOracle} (hS : SpecB R Pg F call Cs Bs ar) {n : Nat}
    {Γ : TEnv} {ρ : IEnv} {v : LetValue .impure} {t : RTy} {w : IVal} {pf : Name → Option (List Bool)}
    (hargs : ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      (∀ x ∈ xs, Γ.find x = some .obj) → ∀ v ∈ vs, CValP Cs ar v)
    (hl : LetOK Pg pf Cs Bs Γ v t) (he : evalLet Pg (n + 1) ρ v = .ok w) : VTy Cs ar t w := by
  cases hl with
  | oproj i x hx =>
    simp only [evalLet] at he
    split at he
    · rename_i ci objs sc hr
      have hcv := hargs (xs := [x]) (.cons hr .nil) (by simpa using hx) _ List.mem_cons_self
      cases hcv with
      | ctor _ _ _ _ hobjs =>
        cases h : objs[i]? with
        | none => rw [h] at he; cases he
        | some u => rw [h] at he; cases he; exact hobjs _ (List.mem_of_getElem? h)
    · cases he
  | ctor ci args xs ha hx hsz hlt =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    split at he
    · cases he; exact .ctor ci vs [] hlt (hargs (argVals_fvars_inv hvs) hx)
    · cases he
  | ctor0 ci args ha hsz _ _ hlt =>
    simp only [evalLet, argVals, ha, List.mapM_nil] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    cases hvs
    split at he
    · cases he; exact .ctor ci [] [] hlt (fun _ h => by cases h)
    · cases he
  | erased => simp only [evalLet] at he; cases he; exact .erased
  | lit m hm => simp only [evalLet, litVal] at he; cases he; exact .num m
  | slit l m wd hl =>
    simp only [evalLet] at he
    rw [(litUInt_spec hl).2] at he; cases he; exact ⟨m, rfl⟩
  | call f args xs fd ps fl ha hx hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    exact hS.val n f fd ps vs w hs (hargs (argVals_fvars_inv hvs) hx) he
  | prim f args xs ps rt ha _ hx hf hs =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    obtain ⟨m, rfl⟩ := hS.valP f hf ps t hs n vs w he
    cases t with
    | obj => exact .num m
    | u wd => exact ⟨m, rfl⟩
  | pap g args xs fd ps ha hx hg hs hlt =>
    simp only [evalLet, argVals, ha] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hr := argVals_fvars_inv hvs
    obtain ⟨har, hsg⟩ := hS.clos g hg
    rw [har] at he
    simp only at he
    split at he
    · rename_i h; cases he; exact .pap g vs hg h (hargs hr hx)
    · cases he
  | app h x hh hx =>
    simp only [evalLet, argVals] at he
    obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
    have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
    cases hr with
    | cons hr1 hr2 =>
      cases hr2
      split at he
      · rename_i vh hvh
        exact hS.valA n _ _ w (hargs (xs := [h]) (.cons hvh .nil) (by simpa using hh) _ List.mem_cons_self)
          (hargs (xs := [x]) (.cons hr1 .nil) (by simpa using hx) _ List.mem_cons_self) he
      · cases he

/-- **Checked code that evaluates is in the counted fragment**, with the budget of its evaluation,
    for every list `V₁` of readable variables in scope that contains `V`. -/
theorem frag_of_own {R : RtCtx} {call : Veir.CallOracle} (hS : SpecB R Pg F call Cs Bs ar)
    {K : JCtx} {Γ : TEnv} {O V : List FVarId} {σ δ : Nat} {c : Code .impure}
    (hd : OSynN Pg F Cs Bs Y K Γ O V σ δ c) :
    ∀ (n : Nat) (w : IVal) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (V₁ : List FVarId),
      (∀ z ∈ V, z ∈ V₁) → (∀ z ∈ V₁, Γ.find z ≠ none) →
      InvP Pg Cs ar (ctxK K) Js Γ env ρ ρ → Dom Γ ρ → evalCode Pg n ρ c = .ok w →
      costCode Pg n ρ c + σ ≤ B + δ → RCFragJ R Pg call Y Js env ρ O V₁ B c := by
  induction hd with
  | ret K Γ V σ δ x hx =>
    intro n w Js env ρ B V₁ _ _ hinv _ he _
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      cases hr : ρ.find? x with
      | none => rw [hr] at he; cases he
      | some v =>
        obtain ⟨-, -, hfc⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        exact .ret Js env ρ V₁ B x q v hq hr hfc
  | inc K Γ O V σ δ x N cc pp k h hx hrd hm hN _ ih =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCode] at hB
      have hlb := lbC_le k n ρ w he
      obtain ⟨q, hq⟩ := hinv.some hx
      obtain ⟨v, hv⟩ := hdm x (by rw [hx]; simp)
      have hfc := (hinv.look hv hx).2.2
      refine frag_read (rdB_mono hV hrd) hq hv hfc fun V₂ h1 h2 hacc => ?_
      refine .inc Js env ρ O V₂ B x N cc pp k h q hq hacc (by omega) hm ?_
      refine ih n w Js env ρ (B - N) V₂ (fun z hz => h1 z (hV z hz)) (fun z hz => ?_) hinv hdm he (by omega)
      rcases h2 z hz with h | rfl
      · exact hV1 z h
      · rw [hx]; simp
  | dec K Γ O O' V σ δ x N cc pp o k h hx hO _ ih =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCode] at hB
      obtain ⟨q, hq⟩ := hinv.some hx
      refine .perm Js env ρ _ _ V₁ B _ hO (.dec Js env ρ O' V₁ [] B x N cc pp o k h q hq
        (fun _ h => by cases h) ?_)
      exact ih n w Js env ρ (B + N) [] (fun _ h => by cases h) (fun _ h => by cases h) hinv hdm he (by omega)
  | «let» K Γ O V O' V' σ δ a d k t hv hty hy hyO hyV hrdA hst hδ _ ih =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    obtain ⟨n, v, hl, hk, hcost, -⟩ := let_inv he
    obtain ⟨n₁, hk1, hcost1⟩ := initK_inv hk
    have hvt : VTy Cs ar t v := letOK_valB hS (fun hr ho => (hinv.argsO hr ho).2) hv hl
    rw [hcost, ← hcost1] at hB
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Nat) (V₂ : List FVarId),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → (∀ z ∈ V', z ∈ V₂) →
        (∀ z ∈ V₂, z = d.fvarId ∨ Γ.find z ≠ none) →
        costCode Pg n₁ ((d.fvarId, v) :: ρ) k + (σ + a) ≤ B' + δ →
        RCFragJ R Pg call Y Js env' ((d.fvarId, v) :: ρ) O' V₂ B' k :=
      fun r env' B' V₂ h1 h2 h3 h4 hB' =>
        ih n₁ w Js env' _ B' V₂ h3 (fun z hz => by
          rw [TEnv.find_cons]
          split
          · simp
          · rename_i hne
            rcases h4 z hz with rfl | h
            · simp at hne
            · exact h) (hinv.insert hy hvt h1 h2) (hdm.cons _ _ _) hk1 hB'
    generalize costCode Pg n₁ ((d.fvarId, v) :: ρ) k = Ck at hB next
    generalize hdv : d.value = dv at hv hl hst hrdA ⊢
    cases hv with
    | oproj i x hx =>
      have hc1 : costLet Pg (n + 1) ρ d = 1 := by simp only [costLet, hdv]
      simp only [stepO] at hst
      split at hst
      · rename_i hc
        cases hst
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
        simp only [evalLet] at hl
        split at hl
        · rename_i ci objs sc hr
          obtain ⟨hcv, -, hfc⟩ := hinv.look hr hx
          obtain ⟨q, hq⟩ := hinv.some hx
          cases hcv with
          | ctor _ _ _ hlt hobjs =>
            have hw : objs[i]? = some v := by
              cases h : objs[i]? with
              | none => rw [h] at hl; cases hl
              | some u => rw [h] at hl; cases hl; rfl
            refine frag_read (rdB_mono hV hc.1) hq hr hfc fun V₂ h1 h2 hacc => ?_
            have hy2 : d.fvarId ∉ V₂ := fun h => by
              rcases h2 _ h with h | h
              · exact hyV1 h
              · rw [h, hx] at hy; cases hy
            refine .oproj Js env ρ O V₂ B d k i x q ci objs sc v hdv hty hq hr hlt hw hvt.firstClass hacc
              hyO hy2 (fun hyY => ?_) fun r => next r _ _ _ rfl rfl ?_ ?_ (by omega)
            · rcases hc.2 with h | h
              · simp [hyY] at h
              · exact h
            · intro z hz
              rcases List.mem_cons.1 hz with rfl | hz
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (h1 z (hV z hz))
            · intro z hz
              rcases List.mem_cons.1 hz with rfl | hz
              · exact .inl rfl
              · rcases h2 z hz with h | rfl
                · exact .inr (hV1 z h)
                · exact .inr (by rw [hx]; simp)
        · cases hl
      · cases hst
    | ctor ci args xs ha hx hsz hlt h256 hpos hus hss =>
      have hc1 : costLet Pg (n + 1) ρ d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      have hne : (ci.size == 0) = false := by simp; omega
      simp only [stepO, hne, argsVars_eq ha] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at hst
        obtain ⟨O₁, hO₁, hst⟩ := hst
        cases hst
        have hp := takeL_sound hO₁
        simp only [evalLet, argVals, ha] at hl
        obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
        split at hl
        · cases hl
          obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
          have ei : initK (.ctor ci args) d.fvarId k = RC.mkInit d.fvarId
              (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k := by
            simp only [initK, RC.initHdr, hne, Bool.false_and, Bool.false_eq_true, ite_false]
          rw [ei]
          exact .perm Js env ρ _ _ V₁ B _ hp (.ctor Js env ρ xs O₁ V₁ B d k ci args vs hdv hty ha hr
            (fun x h => hinv.some (hx x h)) hsz hlt h256 hpos hus hss
            (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) hyV1 (by simpa using hyY) (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega))
        · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : costLet Pg (n + 1) ρ d = 1 := by simp only [costLet, hdv, hsz0]
      have hne : (ci.size == 0) = true := by simp [hsz]
      simp only [stepO, hne, ite_true] at hst
      split at hst
      · cases hst
      · rename_i hyY
        cases hst
        simp only [evalLet, argVals, ha, List.mapM_nil] at hl
        obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
        cases hvs
        split at hl
        · cases hl
          have ei : initK (.ctor ci args) d.fvarId k = k := by simp [initK, RC.initHdr, hsz, hus, hss]
          rw [ei]
          exact .ctor0 Js env ρ O V₁ B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
            (by omega) hyO hyV1 (by simpa using hyY) (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
        · cases hl
    | erased =>
      have hc1 : costLet Pg (n + 1) ρ d = 1 := by simp only [costLet, hdv]
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        cases hst
        simp only [evalLet] at hl; cases hl
        exact .erased Js env ρ O V₁ B d k hdv hty hyO hyV1 (by simpa using hyY) (by omega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | lit m hm =>
      have hc1 : costLet Pg (n + 1) ρ d = 1 := by simp only [costLet, hdv, hty]
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [ite_true] at hst
        cases hst
        simp only [evalLet, litVal] at hl; cases hl
        exact .lit Js env ρ O V₁ B d k m hdv hm hty hyO hyV1 (by simpa using hyY) (by omega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | slit l m wd hlit =>
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [reduceCtorEq, ite_false] at hst
        cases hst
        simp only [evalLet] at hl
        rw [(litUInt_spec hlit).2] at hl; cases hl
        exact .slit Js env ρ O V₁ B d k l m wd hdv hlit hty hyO hyV1 (by simpa using hyY)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      have hsz' := args_size_eq ha
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hc1 : costLet Pg (n + 1) ρ d = args.size + costF Pg f vs := by
        simp only [costLet, hdv, argVals, ha, hvs]
        rw [costCall_eq_costF Pg (by rw [hl]; simp)]
      simp only [stepO, hs.1, argsVars_eq ha] at hst
      split at hst
      · cases hst
      · rename_i hyY
        split at hst
        · rename_i O₁ hO₁
          split at hst
          · rename_i hc
            cases hst
            simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
            have hp := takeL_sound hO₁
            have hyO₁ : d.fvarId ∉ O₁ := fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))
            have ei : initK (.fap f args) d.fvarId k = k := rfl
            rw [ei]
            refine .perm Js env ρ _ _ V₁ B _ hp (.callB Js env ρ xs O₁ V₁ [] B (costF Pg f) (PreE Pg Cs ar f)
              (B - costF Pg f vs) d k f args vs fd ps (F f) hdv hty ha hr (fun x h => hinv.some (hx x h)) hs
              hps hlen (by omega) (fun x h => ?_) (hS.calls f fd ps hs) ⟨⟨n, v, hl⟩, hvc⟩
              (fun _ h => by cases h) hyO₁ (fun h => by cases h) (by simpa using hyY) (by omega) ?_)
            · have := hc.2 x h
              simpa [rdB] using this
            · rintro r w' - ⟨m, hc⟩
              obtain rfl := callDecl_det hl hc
              exact next r _ _ _ rfl rfl (fun _ h => h) (fun _ h => by cases h) (by omega)
          · cases hst
        · cases hst
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hc1 : args.size ≤ costLet Pg (n + 1) ρ d := by
        simp only [costLet, hdv, argVals, ha, hvs]; omega
      have ei : initK (.fap f args) d.fvarId k = k := rfl
      rw [ei]
      have hrdA := hrdA f args rfl hs.1
      rw [argsVars_eq ha] at hrdA
      have hob : ∀ x q, env.vars[x]? = some (q, .obj) → Γ.find x = some .obj := fun x q h => by
        rw [← hinv.ty x, h]; rfl
      simp only [stepO, hs.1] at hst
      split at hst
      · cases hst
      · rename_i hyY
        refine frag_readL hinv hdm xs V₁ (fun x hx hxo => rdB_mono hV (hrdA x hx hxo)) fun V₂ h1 h2 h3 => ?_
        have hy2 : d.fvarId ∉ V₂ := fun h => by
          rcases h2 _ h with h | h
          · exact hyV1 h
          · rw [h] at hy; cases hy
        have hV2 : ∀ z ∈ V₂, z = d.fvarId ∨ Γ.find z ≠ none := fun z hz => by
          rcases h2 z hz with h | h
          · exact .inr (hV1 z h)
          · exact .inr (by rw [h]; simp)
        have hacc : ∀ x ∈ xs, ∀ q, env.vars[x]? = some (q, .obj) → x ∈ O ∨ x ∈ V₂ :=
          fun x hx q hq => h3 x hx (hob x q hq)
        cases t with
        | obj =>
          simp only [ite_true] at hst
          cases hst
          exact .primO Js env ρ O V₂ B d k f args xs vs ps v hdv hty ha hq hr hacc hs (hS.prims f hf ps _ hs)
            ⟨n, hl⟩ hyO hy2 (by simpa using hyY) (by omega)
            fun r => next r _ _ _ rfl rfl (fun z hz => h1 z (hV z hz)) hV2 (by omega)
        | u wd =>
          simp only [reduceCtorEq, ite_false] at hst
          cases hst
          exact .primS Js env ρ O V₂ B d k f args xs vs ps wd v hdv hty ha hq hr hacc hs (hS.prims f hf ps _ hs)
            ⟨n, hl⟩ hyO hy2 (by simpa using hyY)
            fun r => next r _ _ _ rfl rfl (fun z hz => h1 z (hV z hz)) hV2 (by omega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      have hc1 : costLet Pg (n + 1) ρ d = args.size + 1 := by simp only [costLet, hdv]
      have hsz' := args_size_eq ha
      simp only [stepO, argsVars_eq ha] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [Option.map_eq_some_iff] at hst
        obtain ⟨O₁, hO₁, hst⟩ := hst
        cases hst
        have hp := takeL_sound hO₁
        simp only [evalLet, argVals, ha] at hl
        obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
        obtain ⟨hr, -⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
        obtain ⟨har, hsg⟩ := hS.clos g hg
        obtain ⟨h1, h2, h3⟩ := hS.clo g hg
        have hap := hsg fd ps hs
        rw [har] at hl
        simp only at hl
        split at hl
        · cases hl
          have ei : initK (.pap g args) d.fvarId k = RC.mkInit d.fvarId
              (RC.initWord cloTag 0 (cloObjOff args.size)) k := rfl
          rw [ei]
          exact .perm Js env ρ _ _ V₁ B _ hp (.pap Js env ρ xs O₁ V₁ B d k g fd ps .obj args vs hdv hty hs h1
            (by rw [h2, hap]) (by omega) ha hr (fun x h => hinv.some (hx x h)) hlt
            (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) hyV1 (by simpa using hyY) (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega))
        · cases hl
    | app h x hh hx =>
      have ha : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
      simp only [stepO, argsVars_eq ha] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [Option.map_eq_some_iff] at hst
        obtain ⟨O₁, hO₁, hst⟩ := hst
        cases hst
        have hp := takeL_sound hO₁
        have hl0 := hl
        simp only [evalLet, argVals] at hl
        obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
        have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
        cases hr with
        | cons hr1 hr2 =>
          rename_i vx vs'
          cases hr2
          split at hl
          · rename_i vh hvh
            obtain ⟨hcx, -, hfx⟩ := hinv.look hr1 hx
            obtain ⟨hch, -, hfh⟩ := hinv.look hvh hh
            have hc1 : costLet Pg (n + 1) ρ d = 2 + costApply1 Pg n vh vx := by
              simp only [costLet, hdv, argVals, hvs, hvh]
            have hbp : costApply1 Pg n vh vx = PapBudget ar (costF Pg) vh vx ∧
                PapPre Cs ar (PreE Pg Cs ar) vh vx := by
              cases n with
              | zero => simp [applyVal] at hl
              | succ n =>
                cases hch with
                | pap g us hg hlt hus =>
                  obtain ⟨har, -⟩ := hS.clos g hg
                  have hall : ∀ u ∈ us ++ [vx], CValP Cs ar u := by
                    intro u hu
                    rcases List.mem_append.1 hu with hu | hu
                    · exact hus u hu
                    · simp only [List.mem_singleton] at hu; subst hu; exact hcx
                  rcases applyVal_pap1 har hlt hl with ⟨hlt', -⟩ | ⟨heq, hc⟩
                  · refine ⟨by simp [costApply1, PapBudget, har, hlt'], g, hg, us, rfl, hlt, ?_⟩
                    intro h; omega
                  · refine ⟨?_, g, hg, us, rfl, hlt, fun _ => ⟨⟨n, v, hc⟩, hall⟩⟩
                    have hn : ¬ us.length + 1 < ar g := by omega
                    simp only [costApply1, PapBudget, har, hn, ite_false]
                    rw [List.take_of_length_le (by simp [heq]),
                      costCall_eq_costF Pg (by rw [hc]; simp)]
                    omega
                | ctor => simp [applyVal] at hl
                | num => simp [applyVal] at hl
                | erased => simp [applyVal] at hl
            have ei : initK (.fvar h #[.fvar x]) d.fvarId k = k := rfl
            rw [ei]
            refine .perm Js env ρ _ _ V₁ B _ hp (.appR Js env ρ O₁ V₁ [] B _ _
              (B - PapBudget ar (costF Pg) vh vx) d k h x vh vx hdv hty
              (hinv.some hh) (hinv.some hx) hvh hfh hr1 hfx hS.app hbp.2 (fun _ h => by cases h)
              (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) (fun h => by cases h)
              (by simpa using hyY) (by omega) ?_)
            rintro r w' - ⟨m, hc⟩
            obtain rfl := applyVal_det hl hc
            exact next r _ _ _ rfl rfl (fun _ h => h) (fun _ h => by cases h) (by omega)
          · cases hl
  | casesO K Γ O V σ δ cs hx hrd htags hnb _ ih =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρ.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨hcv, -, hfc⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCode, ht, hc] at hB
            refine frag_read (rdB_mono hV hrd) hq hr hfc fun V₂ h1 h2 hacc => ?_
            have hk := ih a ha n w Js env ρ B V₂ (fun z hz => h1 z (hV z hz)) (fun z hz => by
              rcases h2 z hz with h | rfl
              · exact hV1 z h
              · rw [hx]; simp) hinv hdm (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            cases hcv with
            | ctor ci os sc hlt _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesT Js env ρ O V₂ B cs q ci os sc code hq hr htags hc hacc hk
            | num m =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesN Js env ρ O V₂ B cs q m code hq hr htags hc
                (by rw [altForTag_tagM fun _ => hnb]; exact hc) hacc hk
            | pap g us => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS K Γ O V σ δ cs wd hx htags _ ih =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      split at he
      · rename_i tg ht
        split at he
        · rename_i code hc
          cases hr : ρ.find? cs.discr with
          | none => rw [hr] at ht; cases ht
          | some v =>
            obtain ⟨⟨m, rfl⟩, -, -⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCode, ht, hc] at hB
            have hk := ih a ha n w Js env ρ B V₁ hV hV1 hinv hdm (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            exact .scasesT Js env ρ O V₁ B cs q wd m code hq hr htags hc hk
        · cases he
      · cases he
  | jp K Γ O V own σ δ d k ps hps hpo hnd hpn hj hond hoΓ hYp _ _ ihb ihk =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCode] at hB
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .jp Js env ρ O V₁ B d k ps own (fun vs => costB Pg (bindParams ρ (jpParams d) vs) d.value)
        (PreJ Pg Cs ar ρ (jpParams d) d.value) hps hpo hnd (fun z hz hzp => ?_) hYp (fun l => ?_) ?_
      · have := hpn z hzp; rw [hoΓ z hz] at this; cases this
      · exact ihk n w _ _ _ B V₁ hV hV1
          (hinv.jp (fl := []) hj hpo (by rw [hpl]; simp [jpParams]) (fun _ h => by cases h) hond
            (fun z hz => hinv.some (hoΓ z hz)) fun vs hvs => ⟨hvs, Nat.le_refl _⟩) (hdm.jp _ _) he hB
      · intro names vs hn hpre
        obtain ⟨hcv, hlen, m, u, hm⟩ := hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        exact ihb m u Js _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
          (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) (hdm.params hlen) hm
          (Nat.le_of_eq (costCode_eq_costB Pg (ρ := bindParams ρ (jpParams d) vs) (by rw [hm]; simp)))
  | jmp K Γ O V σ δ j args xs ha hx hO hδ =>
    intro n w Js env ρ B V₁ hV hV1 hinv hdm he hB
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode, argVals, ha] at he
      obtain ⟨vs, hvs, he⟩ := bind_ok_inv he
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      split at he
      · rename_i ρ₁ ps b hj
        split at he
        · rename_i hl
          obtain ⟨-, s, hs, hok⟩ := hinv.jps j ρ₁ ps b hj
          have hl' : ps.length = vs.length := by simpa using hl
          simp only [costCode, argVals, ha, hvs, hj, hl, ite_true] at hB
          rw [costCode_eq_costB Pg (by rw [he]; simp)] at hB
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', n, w, he⟩
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = vs.length := listRel_length hr
          have hsz' := args_size_eq ha
          rw [hok.jpFV] at hO
          exact .perm Js env ρ _ _ V₁ B _ hO (.jmp Js env ρ V₁ B s j args xs vs ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs]; exact hl') hpre (by omega)
            hok.henv hok.own hok.sub)
        · cases he
      · cases he

end PureVeir.Proof.RcMain.Free.Bor
