module

public import PureVeir.Proof.ArrFront.Typ
public import PureVeir.Proof.RcFrontR.OwnDeriv
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Checked code that evaluates is in the fragment with tokens, with arrays

The text of `RcFrontR/OwnDeriv.lean` for a run of the counted program `Pe` over opaque arrays. The derivation is about the
program `Pg` over λpure arrays (`PhiP Pe Pg`), with the images `phi v` of the values of the run. An array function is a call
as any other: its contract (`SpecA.calls`) says what it consumes.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu.ArrS

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK argsVars_eq mem_selT
  argVals_length rdB_mono Dom)

attribute [local instance] rankAny

/-- Some syntactic lemmas of `RcReuse/OwnDeriv.lean` have this parameter, which they do not use. -/
local instance liveOwnA : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {Cs Bs : List Name} {ar : Name → Nat} {Pe Pg : IProg} {F : Name → List Bool} {Y : List FVarId}
  {sp : Name → Option Sp} {pc : Name → List IVal → Nat}

theorem _root_.PureVeir.Proof.RcMain.ArrF.PhiP.sigT(h : PhiP Pe Pg) {f : Name} {fd : Decl .impure} {ps : List RTy} {rt : RTy} (hs : SigT Pe f fd ps rt) :
    SigT Pg f fd ps rt := ⟨(h.decl f).trans hs.1, hs.2⟩

theorem _root_.PureVeir.Proof.RcMain.ArrF.PhiP.primSig(h : PhiP Pe Pg) {f : Name} {ps : List RTy} {rt : RTy} (hs : PrimSig Pe f ps rt) :
    PrimSig Pg f ps rt := ⟨(h.decl f).trans hs.1, hs.2⟩

theorem sok_of_invA {C : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρ : IEnv}
    (h : InvA pc Pe Cs ar C Js Γ env ρ) (hY : ∀ y ∈ Y, ∀ t, Γ.find y = some t → t = .obj) : SOK Y env (phiE ρ) := by
  refine ⟨fun z v hz hfc => ?_, fun y hy s t he => ?_⟩
  · rw [phiE_find] at hz
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 hz
    obtain ⟨t, -, ht⟩ := h.val z u hu (phi_firstClass.1 hfc)
    exact ht.sval
  · refine hY y hy t ?_
    rw [← h.ty y, he]; rfl

theorem prim_readA {C : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρ : IEnv} {O V V₁ : List FVarId}
    (h : InvA pc Pe Cs ar C Js Γ env ρ) (hV : ∀ z ∈ V, z ∈ V₁) {xs : List FVarId} {ps : List RTy}
    (hr : ∀ x ∈ xs, (rdB Y O V x || !decide (Γ.find x = some .obj)) = true)
    (hx : xs.map Γ.find = ps.map some) :
    ∀ x ∈ xs, x ∈ O ∨ x ∈ V₁ ∨ x ∈ Y ∨ ∃ q t, env.vars[x]? = some (q, t) ∧ t ≠ .obj := by
  intro x hxs
  have h1 := hr x hxs
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not] at h1
  rcases h1 with ((h1 | h1) | h1) | h1
  · exact .inl h1
  · exact .inr (.inl (hV _ h1))
  · exact .inr (.inr (.inl h1))
  · have h2 : Γ.find x ∈ ps.map some := hx ▸ List.mem_map_of_mem hxs
    obtain ⟨t, -, ht⟩ := List.mem_map.1 h2
    obtain ⟨q, hq⟩ := h.some ht.symm
    exact .inr (.inr (.inr ⟨q, t, hq, fun e => h1 (by rw [← ht, e])⟩))

variable [NumM] [LiveB] [CntBound]

/-- What the derivation needs of the runtime context, the oracle and the counted programs. -/
structure SpecA (pc : Name → List IVal → Nat) (R : RtCtx) (Pe Pg : IProg) (F : Name → List Bool)
    (call : Veir.CallOracle) (Cs Bs : List Name) (sp : Name → Option Sp) (ar : Name → Nat) : Prop where
  calls : ∀ f fd ps, SigT Pe f fd ps .obj → sp f = none →
    CallSpecCB R Pg call f (F f) (BfA pc Pe Cs ar f) (PreA Pe Cs ar f)
  resets : ∀ f n M, sp f = some (.reset n M) → ResetSpecC call f n M
  reuses : ∀ f t n, sp f = some (.reuse t n) → ReuseSpecC R call f t n
  app : ApplySpecC R Pg call (PapBudget ar (BfA pc Pe Cs ar)) (PapPre Cs ar (PreA Pe Cs ar))
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  clo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 2 ^ 16
  typ : TypA Pe F Cs Bs sp ar
  phi : PhiP Pe Pg
  plain : ∀ ci : CtorInfo, seqCtor ci.name = false → CtorPlain R ci

/-- **Checked code that evaluates over opaque arrays is in the counted fragment**, with the budget of its evaluation, for
    every list `V₁` of readable variables in scope that contains `V`. -/
theorem frag_of_ownA {R : RtCtx} {call : Veir.CallOracle} (hS : SpecA pc R Pe Pg F call Cs Bs sp ar)
    {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}
    {σ δ : Nat} {c : Code .impure} (hd : OSyn Pe F Cs Bs sp Y K Γ O V W Z σ δ c) : altRB c = true → nmkB c = true →
    ∀ (n : Nat) (w : IVal) (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (V₁ : List FVarId),
      (∀ z ∈ V, z ∈ V₁) → (∀ z ∈ V₁, Γ.find z ≠ none) → (∀ y ∈ Y, ∀ t, Γ.find y = some t → t = .obj) →
      InvA pc Pe Cs ar K Js Γ env ρ → Dom Γ ρ → evalCode Pe n ρ c = .ok w →
      costCodeA pc Pe n ρ c + σ ≤ B + δ → RCFragJ R Pg call Y Js env (phiE ρ) O V₁ W Z B c := by
  induction hd with
  | ret K Γ V Z σ δ x hx =>
    intro _ _ n w Js env ρ B V₁ _ _ _ hinv _ he _
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      cases hr : ρ.find? x with
      | none => rw [hr] at he; cases he
      | some v =>
        obtain ⟨-, hr', hfc⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        exact .dropZ Js env _ [] Z _ V₁ B _ (.ret Js env _ V₁ B x q _ hq hr' hfc)
  | inc K Γ O V W Z σ δ x N cc pp k h hx hrd hm hN _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ih := ih (altRB_inc hnb) (nmkB_inc hmk)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCodeA] at hB
      have hlb := lbC_leA (pc := pc) k n ρ w he
      obtain ⟨q, hq⟩ := hinv.some hx
      obtain ⟨v, hv⟩ := hdm x (by rw [hx]; simp)
      obtain ⟨-, hv', hfc⟩ := hinv.look hv hx
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      refine frag_read (rdB_mono hV hrd) hq hv' hfc fun V₂ h1 h2 hacc => ?_
      refine .inc Js env _ W O V₂ B x N cc pp k h q hq hacc (by omega) hm ?_
      refine ih n w Js env ρ (B - N) V₂ (fun z hz => h1 z (hV z hz)) (fun z hz => ?_) hYΓ hinv hdm he (by omega)
      rcases h2 z hz with h | rfl
      · exact hV1 z h
      · rw [hx]; simp
  | dec K Γ O O' V W Z σ δ x N cc pp o k h hx hO _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ih := ih (altRB_dec hnb) (nmkB_dec hmk)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCodeA] at hB
      obtain ⟨q, hq⟩ := hinv.some hx
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      refine .perm Js env _ _ _ _ _ V₁ B _ hO (.dec Js env _ W O' V₁ [] B x N cc pp o k h q hq
        (fun _ h => by cases h) ?_)
      exact ih n w Js env ρ (B + N) [] (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hdm he (by omega)
  | decTok K Γ O V W W' Z σ δ x n₀ cc pp o k h hx hW _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ih := ih (altRB_dec hnb) (nmkB_dec hmk)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCodeA] at hB
      obtain ⟨q, hq⟩ := hinv.some hx
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      refine .permW Js env _ _ _ O V₁ B _ hW (.decTok Js env _ W' O V₁ [] B n₀ x cc pp o k h q hq
        (fun _ h => by cases h) ?_)
      exact ih n w Js env ρ B [] (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hdm he hB
  | reset K Γ O V O' zs W Z σ δ n₀ M d k f x fd hdv hsp hs hty hx hy hyO hyV hyY hyW hO hzs hn0 hδ _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ih := ih (altRB_let hnb) (nmkB_let hmk).2
    obtain ⟨n, v, hl, hk, hcost, -⟩ := letA_inv (pc := pc) he
    rw [hcost] at hB
    have hsok := sok_of_invA hinv hYΓ
    rw [hdv] at hl
    simp only [evalLet] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : 1 ≤ costLetA pc Pe (n + 1) ρ d := by
      simp only [costLetA, hdv, hvs]
      show 1 ≤ 1 + _
      omega
    obtain ⟨rfl, v₀, rfl, hv₀⟩ := hS.typ.spv.reset f n₀ M hsp _ _ _ hl
    have hr := argVals_fvars_inv (xs := [x]) (by simpa [argVals] using hvs)
    cases hr with
    | cons hrx _ =>
      obtain ⟨hcv, hrx', hfc⟩ := hinv.look hrx hx
      obtain ⟨q, hq⟩ := hinv.some hx
      obtain ⟨hra, hpl⟩ := CValA.rarg hcv hv₀
      have hl' := phi_call hS.phi hl
      simp only [List.map_cons, List.map_nil, phi_erased] at hl'
      have hzx : d.fvarId ∉ zs := fun h => by
        obtain ⟨i, -, -, hzV⟩ := listRel_mem_right' hzs h
        exact hyV hzV
      refine .perm Js env _ _ _ _ _ V₁ B _ hO (.reset Js env _ W Z O' V₁ [] zs B (B - zs.length) n₀ M d k f x fd
        q _ .erased hdv hty (hS.phi.sigT hs) (hS.resets f n₀ M hsp) hq hrx' hra (fun ci os e => hS.plain ci (hpl ci os e))
        (listRel_imp_mem hzs fun z _ i h => ⟨h.1, hV z h.2⟩) hsok (fun _ h => by cases h)
        (fun h => hyO (hO.mem_iff.2 (List.mem_cons_of_mem _ h))) hzx hyY hyW (by omega) ⟨n, hl'⟩ fun r => ?_)
      have := ih _ w Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (B - zs.length) [] (fun _ h => by cases h)
        (fun _ h => by cases h)
        (fun y hyy t ht => by
          rw [TEnv.find_cons] at ht
          split at ht
          · cases ht; rfl
          · exact hYΓ y hyy t ht)
        (hinv.insert (t := .obj) hy .erased rfl rfl) (hdm.cons _ _ _) hk (by omega)
      rwa [phiE_cons, phi_erased] at this
  | reuse K Γ O V O' ys W W' Z σ δ t n₀ d k f args x fd ps hdv hsp hs hps hlen ha hty hx hyn hy hyO hyV hyY hyW
      hW hO hδ _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ih := ih (altRB_let hnb) (nmkB_let hmk).2
    obtain ⟨n, v, hl, hk, hcost, -⟩ := letA_inv (pc := pc) he
    rw [hcost] at hB
    have hsok := sok_of_invA hinv hYΓ
    have hsz' : args.size = n₀ + 1 := by rw [args_size_eq ha]; simp [hyn]
    rw [hdv] at hl
    simp only [evalLet, argVals, ha] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : n₀ + 1 ≤ costLetA pc Pe (n + 1) ρ d := by
      simp only [costLetA, hdv, argVals, ha, hvs, hsz']
      omega
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    have hrel := argVals_fvars_inv hvs
    cases hrel with
    | cons hrx0 hry0 =>
      rename_i vw us
      obtain ⟨hr, hvc⟩ := hinv.argsO (.cons hrx0 hry0) hx
      rw [List.map_cons] at hr
      cases hr with
      | cons hrx hry =>
        obtain ⟨ht, hval⟩ := hS.typ.spv.reuse f t n₀ hsp
        have hv := hval _ _ _ _ hl
        subst hv
        have hl' := phi_call hS.phi hl
        simp only [List.map_cons, phi_ctor] at hl'
        have hvt : VTyA Cs ar .obj (.ctor (RCB.reuseCI t n₀) us []) :=
          .ctor _ _ (reuseCI_ne _ _) ht rfl rfl fun o ho => hvc o (List.mem_cons_of_mem _ ho)
        refine .dropZ Js env _ W Z O V₁ B _ ?_
        refine .permW Js env _ _ _ O V₁ B _ hW (.perm Js env _ _ _ _ _ V₁ B _ hO (.reuse Js env _ W' ys O' V₁ B n₀ t
          d k f args x (phi vw) (us.map phi) fd ps (RCB.reuseCI t n₀) hdv hty ha (hS.phi.sigT hs) hps hlen
          (hS.reuses f t n₀ hsp) hrx.1 hrx.2 hry
          (fun z hz => hinv.some (hx z hz)) hyn rfl rfl rfl rfl (hS.plain _ (reuseCI_ne _ _)) hsok
          (fun h => hyO (hO.mem_iff.2 (List.mem_append_right _ h))) hyV1 hyY
          (fun h => hyW ((hW.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ h))) (by omega) ⟨n, hl'⟩ fun r => ?_))
        have := ih _ w Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, .ctor (RCB.reuseCI t n₀) us []) :: ρ) (B - 1) V₁ hV (fun z hz => by
            rw [TEnv.find_cons]
            split
            · simp
            · exact hV1 z hz)
          (fun y hyy t ht => by
            rw [TEnv.find_cons] at ht
            split at ht
            · cases ht; rfl
            · exact hYΓ y hyy t ht)
          (hinv.insert (t := .obj) hy hvt rfl rfl) (hdm.cons _ _ _) hk (by omega)
        rwa [phiE_cons, phi_ctor] at this
  | «let» K Γ O V O' V' W Z σ δ a d k t hsp hv hty hy hyO hyV hyW hrdV hst hδ _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    obtain ⟨hmv, hmk⟩ := nmkB_let hmk
    replace ih := ih (altRB_initK hnb) (nmkB_initK hmk)
    obtain ⟨n, v, hl, hk, hcost, -⟩ := letA_inv (pc := pc) he
    obtain ⟨n₁, -, hk1, hcost1⟩ := initKA_inv (pc := pc) hk
    have hsok := sok_of_invA hinv hYΓ
    have hvt : VTyA Cs ar t v := letOK_valA hS.typ (cval_ownA hS.typ n).2.1 (cval_ownA hS.typ n).2.2
      (fun hr ho => (hinv.argsO hr ho).2) hv hsp hmv hl
    rw [hcost, ← hcost1] at hB
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    have hdY := stepO_ty hv hst
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Nat) (V₂ : List FVarId),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → (∀ z ∈ V', z ∈ V₂) →
        (∀ z ∈ V₂, z = d.fvarId ∨ Γ.find z ≠ none) →
        costCodeA pc Pe n₁ ((d.fvarId, v) :: ρ) k + (σ + a) ≤ B' + δ →
        RCFragJ R Pg call Y Js env' ((d.fvarId, phi v) :: phiE ρ) O' V₂ W (stepZ Y O Z d.fvarId d.value) B' k :=
      fun r env' B' V₂ h1 h2 h3 h4 hB' => by
        have := ih n₁ w Js env' ((d.fvarId, v) :: ρ) B' V₂ h3 (fun z hz => by
          rw [TEnv.find_cons]
          split
          · simp
          · rename_i hne
            rcases h4 z hz with rfl | h
            · simp at hne
            · exact h) (fun y hyy t' ht => by
              rw [TEnv.find_cons] at ht
              split at ht
              · rename_i he
                have he : d.fvarId = y := by simpa using he
                cases ht; exact hdY (he ▸ hyy)
              · exact hYΓ y hyy t' ht) (hinv.insert hy hvt h1 h2) (hdm.cons _ _ _) hk1 hB'
        rwa [phiE_cons] at this
    clear hdY
    generalize costCodeA pc Pe n₁ ((d.fvarId, v) :: ρ) k = Ck at hB next
    generalize hdv : d.value = dv at hv hl hst hsp hrdV next hmv ⊢
    have hfv : IVal.FirstClass (phi v) := phi_firstClass.2 hvt.firstClass
    cases hv with
    | oproj i x hx =>
      have hc1 : costLetA pc Pe (n + 1) ρ d = 1 := by simp only [costLetA, hdv]
      simp only [stepO] at hst
      split at hst
      · rename_i hc
        cases hst
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hc
        simp only [evalLet] at hl
        split at hl
        · rename_i ci objs sc hr
          obtain ⟨hcv, hr', hfc⟩ := hinv.look hr hx
          obtain ⟨q, hq⟩ := hinv.some hx
          cases hcv with
          | ctor _ _ hnm hlt _ _ hobjs =>
            rw [phi_ctor] at hr' hfc
            have hpl := hS.plain ci hnm
            have hw : (objs.map phi)[i]? = some (phi v) := by
              rw [List.getElem?_map]
              cases h : objs[i]? with
              | none => rw [h] at hl; cases hl
              | some u => rw [h] at hl; cases hl; rfl
            by_cases hz : (O.contains x && !Y.contains d.fvarId &&
                Z.all (fun t => t.1 != d.fvarId && t.2.1 != d.fvarId)) = true
            · simp only [stepZ, hz, ite_true] at next
              simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.all_eq_true,
                bne_iff_ne] at hz
              obtain ⟨⟨hxO, hyY⟩, hzz⟩ := hz
              refine .oprojZ Js env _ W Z O V₁ B d k i x q ci _ [] _ hdv hty hq hr' hlt hpl hw hfv hxO
                hyO hyV1 (by simpa using hyY) hyW hzz fun r => next r _ _ _ rfl rfl ?_ ?_ (by omega)
              · intro z hz
                rcases List.mem_cons.1 hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hV z hz)
              · intro z hz
                rcases List.mem_cons.1 hz with rfl | hz
                · exact .inl rfl
                · exact .inr (hV1 z hz)
            simp only [stepZ, hz] at next
            refine .dropZ Js env _ W Z O V₁ B _ ?_
            refine frag_read (rdB_mono hV hc.1) hq hr' hfc fun V₂ h1 h2 hacc => ?_
            have hy2 : d.fvarId ∉ V₂ := fun h => by
              rcases h2 _ h with h | h
              · exact hyV1 h
              · rw [h, hx] at hy; cases hy
            refine .oproj Js env _ W O V₂ B d k i x q ci _ [] _ hdv hty hq hr' hlt hpl hw hfv hacc
              hyO hy2 (fun hyY => ?_) hyW fun r => next r _ _ _ rfl rfl ?_ ?_ (by omega)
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
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hc1 : costLetA pc Pe (n + 1) ρ d = args.size + 1 := by simp only [costLetA, hdv]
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
          rw [phi_ctor] at next
          exact .perm Js env _ _ _ _ _ V₁ B _ hp (.ctor Js env _ W xs O₁ V₁ B d k ci args _ hdv hty ha hr
            (fun x h => hinv.some (hx x h)) hsz hlt h256 hpos hus hss (hS.plain ci (by simpa [nmkV] using hmv))
            (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) hyV1 (by simpa using hyY) hyW (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega))
        · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : costLetA pc Pe (n + 1) ρ d = 1 := by simp only [costLetA, hdv, hsz0]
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
          rw [phi_ctor] at next
          exact .ctor0 Js env _ W O V₁ B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
            (by omega) (hS.plain ci (by simpa [nmkV] using hmv)) hyO hyV1 (by simpa using hyY) hyW (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
        · cases hl
    | erased =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hc1 : costLetA pc Pe (n + 1) ρ d = 1 := by simp only [costLetA, hdv]
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        cases hst
        simp only [evalLet] at hl; cases hl
        rw [phi_erased] at next
        exact .erased Js env _ W O V₁ B d k hdv hty hyO hyV1 (by simpa using hyY) hyW (by omega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | lit m hm =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hc1 : costLetA pc Pe (n + 1) ρ d = 1 := by simp only [costLetA, hdv]
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [ite_true] at hst
        cases hst
        simp only [evalLet, litVal] at hl; cases hl
        rw [phi_num] at next
        exact .lit Js env _ W O V₁ B d k m hdv hm hty hyO hyV1 (by simpa using hyY) hyW (by omega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | slit l m wd hlit =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [reduceCtorEq, ite_false] at hst
        cases hst
        simp only [evalLet] at hl
        rw [(litUInt_spec hlit).2] at hl; cases hl
        rw [phi_num] at next
        exact .slit Js env _ W O V₁ B d k l m wd hdv hlit hty hyO hyV1 (by simpa using hyY) hyW
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hsz' := args_size_eq ha
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hpre : PreEA Pe Cs ar f vs := ⟨⟨n, v, hl⟩, hvc⟩
      have hc1 : costLetA pc Pe (n + 1) ρ d = args.size + costFA pc Pe f vs := by
        simp only [costLetA, hdv, argVals, ha, hvs]
        rw [costCallA_eq pc Pe hl]
      have hc2 := BfA_le (pc := pc) hpre
      have hvl : vs.length = xs.length := (listRel_length (argVals_fvars_inv hvs)).symm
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
            refine .perm Js env _ _ _ _ _ V₁ B _ hp (.callB Js env _ W xs O₁ V₁ [] B (BfA pc Pe Cs ar f)
              (PreA Pe Cs ar f) (B - BfA pc Pe Cs ar f (vs.map phi)) d k f args _ fd ps (F f) hdv hty ha hr
              (fun x h => hinv.some (hx x h)) (hS.phi.sigT hs)
              hps hlen (by omega) (fun x h => ?_) hsok (hS.calls f fd ps hs hsp) ⟨vs, rfl, hpre⟩
              (fun _ h => by cases h) hyO₁ (fun h => by cases h) (by simpa using hyY) hyW (by omega) ?_)
            · have := hc.2 x h
              simpa [rdB] using this
            · rintro r w' - ⟨m, hc⟩
              obtain rfl := callDecl_det (phi_call hS.phi hl) hc
              exact next r _ _ _ rfl rfl (fun _ h => h) (fun _ h => by cases h) (by omega)
          · cases hst
        · cases hst
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hrd' := prim_readA hinv hV (by simpa only [rdV, argsVars_eq ha, hs.1, Option.isSome_none, Bool.false_or, List.all_eq_true] using hrdV) hx
      have hc1 : args.size ≤ costLetA pc Pe (n + 1) ρ d := by
        simp only [costLetA, hdv, argVals, ha, hvs]; omega
      have ei : initK (.fap f args) d.fvarId k = k := rfl
      rw [ei]
      simp only [stepO, hs.1] at hst
      have hs' := hS.phi.primSig hs
      split at hst
      · cases hst
      · rename_i hyY
        cases t with
        | obj =>
          simp only [ite_true] at hst
          cases hst
          exact .primO Js env _ W O V₁ B d k f args xs _ ps _ hdv hty ha hq hr hrd' hs' (hS.prims f hf ps _ hs')
            ⟨n, phi_call hS.phi hl⟩ hyO hyV1 (by simpa using hyY) hyW (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
        | u wd =>
          simp only [reduceCtorEq, ite_false] at hst
          cases hst
          exact .primS Js env _ W O V₁ B d k f args xs _ ps wd _ hdv hty ha hq hr hrd' hs' (hS.prims f hf ps _ hs')
            ⟨n, phi_call hS.phi hl⟩ hyO hyV1 (by simpa using hyY) hyW
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have hc1 : costLetA pc Pe (n + 1) ρ d = args.size + 1 := by simp only [costLetA, hdv]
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
        obtain ⟨-, -, har, hsg⟩ := hS.typ.clos g hg
        obtain ⟨h1, h2, h3⟩ := hS.clo g hg
        have hap := hsg fd ps hs
        rw [har] at hl
        simp only at hl
        split at hl
        · cases hl
          have ei : initK (.pap g args) d.fvarId k = RC.mkInit d.fvarId
              (RC.initWord cloTag 0 (cloObjOff args.size)) k := rfl
          rw [ei]
          rw [phi_pap (hS.typ.ne hg)] at next
          exact .perm Js env _ _ _ _ _ V₁ B _ hp (.pap Js env _ W xs O₁ V₁ B d k g fd ps .obj args _ hdv hty
            (hS.phi.sigT hs) h1
            (by rw [h2, hap]) (by omega) ha hr (fun x h => hinv.some (hx x h)) hlt
            (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) hyV1 (by simpa using hyY) hyW (by omega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by omega))
        · cases hl
    | app h x hh hx =>
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      have ha : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
      simp only [stepO, argsVars_eq ha] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [Option.map_eq_some_iff] at hst
        obtain ⟨O₁, hO₁, hst⟩ := hst
        cases hst
        have hp := takeL_sound hO₁
        simp only [evalLet, argVals] at hl
        obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
        have hr := argVals_fvars_inv (xs := [x]) (by simpa using hvs)
        cases hr with
        | cons hr1 hr2 =>
          rename_i vx vs'
          cases hr2
          split at hl
          · rename_i vh hvh
            obtain ⟨hcx, hr1', hfx⟩ := hinv.look hr1 hx
            obtain ⟨hch, hvh', hfh⟩ := hinv.look hvh hh
            have hc1 : costLetA pc Pe (n + 1) ρ d = 2 + costApply1A pc Pe n vh vx := by
              simp only [costLetA, hdv, argVals, hvs, hvh]
            have hbp : PapBudget ar (BfA pc Pe Cs ar) (phi vh) (phi vx) ≤ costApply1A pc Pe n vh vx ∧
                PapPre Cs ar (PreA Pe Cs ar) (phi vh) (phi vx) := by
              cases n with
              | zero => simp [applyVal] at hl
              | succ n =>
                cases hch with
                | pap g us hg hgn hlt hus =>
                  obtain ⟨-, -, har, -⟩ := hS.typ.clos g hg
                  rw [phi_pap hgn]
                  have hall : ∀ u ∈ us ++ [vx], CValA Cs ar u := by
                    intro u hu
                    rcases List.mem_append.1 hu with hu | hu
                    · exact hus u hu
                    · simp only [List.mem_singleton] at hu; subst hu; exact hcx
                  have hmap : us.map phi ++ [phi vx] = (us ++ [vx]).map phi := by simp
                  rcases applyVal_pap1 har hlt hl with ⟨hlt', -⟩ | ⟨heq, hc⟩
                  · refine ⟨by simp [costApply1A, PapBudget, har, hlt'], g, hg, _, rfl, by simpa using hlt, ?_⟩
                    intro h; simp only [List.length_map] at h; omega
                  · have hpre : PreEA Pe Cs ar g (us ++ [vx]) := ⟨⟨n, v, hc⟩, hall⟩
                    refine ⟨?_, g, hg, _, rfl, by simpa using hlt, fun _ => hmap ▸ ⟨_, rfl, hpre⟩⟩
                    have hn : ¬ us.length + 1 < ar g := by omega
                    simp only [costApply1A, PapBudget, har, hn, ite_false, List.length_map, hmap]
                    rw [List.take_of_length_le (by simp [heq]), costCallA_eq pc Pe hc]
                    have := BfA_le (pc := pc) hpre
                    omega
                | arr us => simp [applyVal, hS.typ.arr _ opN_arr] at hl
                | byt bs => simp [applyVal, hS.typ.arr _ opN_byt] at hl
                | ctor => simp [applyVal] at hl
                | num => simp [applyVal] at hl
                | erased => simp [applyVal] at hl
            have ei : initK (.fvar h #[.fvar x]) d.fvarId k = k := rfl
            rw [ei]
            refine .perm Js env _ _ _ _ _ V₁ B _ hp (.appR Js env _ W O₁ V₁ [] B _ _
              (B - PapBudget ar (BfA pc Pe Cs ar) (phi vh) (phi vx)) d k h x _ _ hdv hty
              (hinv.some hh) (hinv.some hx) hvh' hfh hr1' hfx hS.app hbp.2 hsok (fun _ h => by cases h)
              (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) (fun h => by cases h)
              (by simpa using hyY) hyW (by omega) ?_)
            rintro r w' - ⟨m, hc⟩
            obtain rfl := applyVal_det (phi_apply hS.phi hl) hc
            exact next r _ _ _ rfl rfl (fun _ h => h) (fun _ h => by cases h) (by omega)
          · cases hl
  | casesO K Γ O V W Z σ δ cs hx hrd htags _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    obtain ⟨hnt, hna⟩ := altRB_cases hnb
    have hma := nmkB_cases hmk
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
            obtain ⟨hcv, hr', hfc⟩ := hinv.look hr hx
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCodeA, ht, hc] at hB
            refine .dropZ Js env _ W Z O V₁ B _ ?_
            refine frag_read (rdB_mono hV hrd) hq hr' hfc fun V₂ h1 h2 hacc => ?_
            have hk := ih a ha (hna a ha) (hma a ha) n w Js env ρ B V₂ (fun z hz => h1 z (hV z hz)) (fun z hz => by
              rcases h2 z hz with h | rfl
              · exact hV1 z h
              · rw [hx]; simp) hYΓ hinv hdm (by rw [hac]; exact he) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            cases hcv with
            | ctor ci os hnm hlt _ _ _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              rw [phi_ctor] at hr'
              exact .casesT Js env _ W O V₂ B cs q ci _ [] code hq hr' hlt (hS.plain ci hnm) htags hc hacc hk
            | num m =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              rw [phi_num] at hr'
              exact .casesN Js env _ W O V₂ B cs q m code hq hr' htags hc
                (by rw [altForTag_tagM fun _ => hnt]; exact hc) hacc hk
            | pap g us => simp [tagOf] at ht
            | arr us => simp [tagOf] at ht
            | byt bs => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS K Γ O V W Z σ δ cs wd hx htags _ ih =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    obtain ⟨-, hna⟩ := altRB_cases hnb
    have hma := nmkB_cases hmk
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
            obtain ⟨⟨m, rfl⟩, hr', -⟩ := hinv.look hr hx
            rw [phi_num] at hr'
            obtain ⟨q, hq⟩ := hinv.some hx
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            simp only [costCodeA, ht, hc] at hB
            have hk := ih a ha (hna a ha) (hma a ha) n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm (by rw [hac]; exact he)
              (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            refine .dropZ Js env _ W Z O V₁ B _ ?_
            exact .scasesT Js env _ W O V₁ B cs q wd m code hq hr' htags hc hk
        · cases he
      · cases he
  | jp K Γ O V own W Wj Z σ δ cr d k ps hps hpo hnd hpn hj hond hoΓ hWΓ hYp _ _ ihb ihk =>
    intro hnb hmk n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
    replace ihb := ihb (altRB_jp hnb).1 (nmkB_jp hmk).1
    replace ihk := ihk (altRB_jp hnb).2 (nmkB_jp hmk).2
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [costCodeA] at hB
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .dropZ Js env _ W Z O V₁ B _ ?_
      refine .jp Js env _ W O V₁ B d k ps own Wj (fun us => BjA pc Pe Cs ar ρ (jpParams d) d.value us + cr)
        (PreJP Pe Cs ar ρ (jpParams d) d.value) hps hpo hnd (fun z hz hzp => ?_) (fun w hw hwp => ?_) hYp
        (fun l => ?_) ?_
      · have := hpn z hzp; rw [hoΓ z hz] at this; cases this
      · have := hpn _ hwp; rw [hWΓ w hw] at this; cases this
      · have := ihk n w _ _ _ B V₁ hV hV1 hYΓ
          (hinv.jp (l := l) (fl := List.replicate cr true)
            (Bj := fun us => BjA pc Pe Cs ar ρ (jpParams d) d.value us + cr)
            (Pre := PreJP Pe Cs ar ρ (jpParams d) d.value) hj hpo (by rw [hpl]; simp [jpParams])
            (fun _ h => List.eq_of_mem_replicate h) hond
            (fun z hz => hinv.some (hoΓ z hz)) (fun w hw => hinv.some (hWΓ w hw)) fun vs hvs => ⟨⟨vs, rfl, hvs⟩, by
              rw [List.length_replicate]; exact Nat.add_le_add_right (minB_le ⟨vs, rfl, hvs, rfl⟩) _⟩)
          (hdm.jp _ _) he hB
        rwa [phiE_cons, phi_jp] at this
      · intro names us hn hpre
        obtain ⟨vs, rfl, ⟨hcv, hlen, m, u, hm⟩, hbj⟩ := BjA_mem (pc := pc) hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        rw [← phiE_bind]
        exact ihb m u Js _ _ _ [] (fun _ h => h) (fun _ h => by cases h) (hYΓ_params hYp hYΓ)
          (InvA.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) (hdm.params hlen) hm
          (Nat.le_of_eq (congrArg (· + cr) ((costCodeA_eq pc Pe (ρ := bindParams ρ (jpParams d) vs) hm).trans hbj)))
  | jmp K Γ O V W Z σ δ j args xs ha hx hO hδ hW =>
    intro _ _ n w Js env ρ B V₁ hV hV1 hYΓ hinv hdm he hB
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
          simp only [costCodeA, argVals, ha, hvs, hj, hl, ite_true] at hB
          rw [costCodeA_eq pc Pe he] at hB
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', n, w, he⟩
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = (vs.map phi).length := listRel_length hr
          have hvl : (vs.map phi).length = vs.length := by simp
          have hsz' := args_size_eq ha
          rw [hok.jpFV] at hO
          rw [hok.jpW] at hW
          refine .dropZ Js env _ W Z O V₁ B _ ?_
          exact .permW Js env _ _ _ O V₁ B _ hW <| .perm Js env _ _ _ _ _ V₁ B _ hO (.jmp Js env _ V₁ B s j args xs _ ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs, hvl]; exact hl') hpre (by omega)
            hok.henv hok.own hok.ownW hok.sub)
        · cases he
      · cases he

end PureVeir.Proof.RcMain.Free.Reu.ArrS
