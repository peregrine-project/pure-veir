module

public import PureVeir.Proof.RcFrontRT.Src
public import PureVeir.Proof.RcFrontR.OwnDeriv
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Checked code that evaluates is in the fragment with tokens, with bytes and a bound on the fuel

The text of `RcFrontR/OwnDeriv.lean` with the changes of `RcFrontT/OwnDeriv.lean`: the evaluation has a fuel of at most `N`
and less than `2 ^ 64` bytes, so no closure is made or applied; the budget has bytes. A reuse pays the bytes of a new
object from the extra bytes of its call (`SpecR.bytes`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (TEnv LetOK tParams tParams_find bind_ok_inv)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.Reu (altRB altRB_let altRB_inc altRB_dec altRB_cases altRB_jp altRB_initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp OSyn JCtx stepZ spOf rdV CValP VTy TypR SpV letOK_valR cval_own stepO_ty
  hYΓ_params)
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK argsVars_eq rdB_mono Dom)

attribute [local instance] rankAny

/-- Some syntactic lemmas of `RcReuse/OwnDeriv.lean` have this parameter, which they do not use. -/
local instance liveOwn : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}
  {sp : Name → Option Sp} {N : Nat} [XtraB]

section
variable [NumM] [LiveB] [LimB]

/-- What the derivation needs of the runtime context, the oracle and the counted program `Pg`: the specifications of the
    callees for calls that return with a fuel below `N`, of the reset and reuse functions and of the builtins; that a reuse
    counts the bytes of a new object; and the values of the program. -/
structure SpecR (R : RtCtx) (Pg : IProg) (F : Name → List Bool) (call : Veir.CallOracle)
    (Cs Bs : List Name) (sp : Name → Option Sp) (ar : Name → Nat) (N : Nat) : Prop where
  calls : ∀ f fd ps, SigT Pg f fd ps .obj → sp f = none →
    CallSpecCB R Pg call f (F f) (budF Pg f) (PreE Pg Cs ar N f)
  resets : ∀ f n M, sp f = some (.reset n M) → ResetSpecC call f n M
  reuses : ∀ f t n, sp f = some (.reuse t n) → ReuseSpecC R call f t n
  bytes : ∀ f t n, sp f = some (.reuse t n) → ∀ vs, cell (ctorBytes n 0 0) ≤ XtraB.x f vs
  prims : ∀ f ∈ Bs, ∀ ps rt, PrimSig Pg f ps rt → PrimSpecC R Pg call f ps rt
  typ : TypR Pg F Cs Bs sp ar

end

/-- A checked `inc` or `dec` keeps the bound: the lower bound `lbC` of the references is met. -/
theorem lbC_leB (k : Code .impure) (n : Nat) (ρ : IEnv) (w : IVal) (h : evalCode Pg n ρ k = .ok w) :
    lbC k ≤ (budC Pg n ρ k).r := PureVeir.Proof.RcMain.Live.Bor.lbC_le k n ρ w h

/-- The initialisation of a header changes neither the evaluation nor its cost. -/
theorem initK_invB {v : LetValue .impure} {y : FVarId} {k : Code .impure} {n : Nat} {ρ : IEnv} {w : IVal}
    (h : evalCode Pg n ρ (initK v y k) = .ok w) :
    ∃ n', n' ≤ n ∧ evalCode Pg n' ρ k = .ok w ∧ budC Pg n' ρ k = budC Pg n ρ (initK v y k) := by
  unfold initK at h ⊢
  split at h
  · cases n with
    | zero => simp [evalCode] at h
    | succ n =>
      simp only [RC.mkInit, evalCode] at h
      exact ⟨n, Nat.le_succ n, h, by simp only [RC.mkInit, budC, costCode, needCode]⟩
  · exact ⟨n, Nat.le_refl n, h, rfl⟩

theorem sok_of_invP {C : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρ ρd : IEnv}
    (h : InvP Pg Cs ar N C Js Γ env ρ ρd) (hY : ∀ y ∈ Y, ∀ t, Γ.find y = some t → t = .obj) : SOK Y env ρd := by
  refine ⟨fun z v hz hfc => ?_, fun y hy s t he => ?_⟩
  · obtain ⟨t, -, ht⟩ := h.val z v (h.bwd z v hz hfc) hfc
    exact ht.sval
  · refine hY y hy t ?_
    rw [← h.ty y, he]; rfl

theorem prim_read {C : JCtx} {Js : List JpR} {Γ : TEnv} {env : Compiler.Env} {ρ ρd : IEnv} {O V V₁ : List FVarId}
    (h : InvP Pg Cs ar N C Js Γ env ρ ρd) (hV : ∀ z ∈ V, z ∈ V₁) {xs : List FVarId} {ps : List RTy}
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

variable [NumM] [LiveB] [LimB]

omit [XtraB] in
/-- A readable variable is owned or accessible, after an `access` when it is borrowed. -/
theorem frag_read {R : RtCtx} {call : Veir.CallOracle} {Js : List JpR} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {B : Bud} {c : Code .impure} {x : FVarId}
    (h : rdB Y O V x = true)
    {q : String} {v : IVal} (hq : env.vars[x]? = some (q, .obj)) (hv : ρ.find? x = some v)
    (hfc : IVal.FirstClass v)
    (hc : ∀ V', (∀ z ∈ V, z ∈ V') → (∀ z ∈ V', z ∈ V ∨ z = x) → (x ∈ O ∨ x ∈ V') →
      RCFragJ R Pg call Y Js env ρ O V' W [] B c) : RCFragJ R Pg call Y Js env ρ O V W [] B c := by
  simp only [rdB, Bool.or_eq_true, List.contains_iff_mem] at h
  rcases h with (h | h) | h
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inl h)
  · exact hc V (fun _ h => h) (fun _ h => .inl h) (.inr h)
  · exact .access Js env ρ W O V B c x q v h hq hv hfc (hc (x :: V) (fun _ h => List.mem_cons_of_mem _ h)
      (fun z hz => (List.mem_cons.1 hz).symm) (.inr List.mem_cons_self))

/-- **Checked code that evaluates is in the counted fragment**, with the budget of its evaluation,
    for every list `V₁` of readable variables in scope that contains `V`. -/
theorem frag_of_own {R : RtCtx} {call : Veir.CallOracle} (hS : SpecR R Pg F call Cs Bs sp ar N)
    {K : JCtx} {Γ : TEnv} {O V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}
    {σ δ : Nat} {c : Code .impure} (hd : OSyn Pg F Cs Bs sp Y K Γ O V W Z σ δ c) : altRB c = true →
    ∀ (n : Nat) (w : IVal) (Js : List JpR) (env : Compiler.Env) (ρ : IEnv) (B : Bud) (V₁ : List FVarId),
      n ≤ N → (∀ z ∈ V, z ∈ V₁) → (∀ z ∈ V₁, Γ.find z ≠ none) → (∀ y ∈ Y, ∀ t, Γ.find y = some t → t = .obj) →
      InvP Pg Cs ar N K Js Γ env ρ ρ → Dom Γ ρ → evalCode Pg n ρ c = .ok w →
      (budC Pg n ρ c).b < 2 ^ 64 → budC Pg n ρ c + σ ≤ B + δ → RCFragJ R Pg call Y Js env ρ O V₁ W Z B c := by
  induction hd with
  | ret K Γ V Z σ δ x hx =>
    intro _ n w Js env ρ B V₁ _ _ _ _ hinv _ he _ _
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      cases hr : ρ.find? x with
      | none => rw [hr] at he; cases he
      | some v =>
        obtain ⟨-, -, hfc⟩ := hinv.look hr hx
        obtain ⟨q, hq⟩ := hinv.some hx
        exact .dropZ Js env ρ [] Z _ V₁ B _ (.ret Js env ρ V₁ B x q v hq hr hfc)
  | inc K Γ O V W Z σ δ x N' cc pp k h hx hrd hm hN _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_inc hnb)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      have e : budC Pg (n + 1) ρ (.inc x N' cc pp k h) = budC Pg n ρ k := by simp only [budC, costCode, needCode]
      rw [e] at hB hbl
      have hlb := lbC_leB k n ρ w he
      obtain ⟨q, hq⟩ := hinv.some hx
      obtain ⟨v, hv⟩ := hdm x (by rw [hx]; simp)
      have hfc := (hinv.look hv hx).2.2
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      refine frag_read (rdB_mono hV hrd) hq hv hfc fun V₂ h1 h2 hacc => ?_
      refine .inc Js env ρ W O V₂ B x N' cc pp k h q hq hacc (by bomega) hm ?_
      refine ih n w Js env ρ (B - N') V₂ (by omega) (fun z hz => h1 z (hV z hz)) (fun z hz => ?_) hYΓ hinv hdm he hbl
        (by bomega)
      rcases h2 z hz with h | rfl
      · exact hV1 z h
      · rw [hx]; simp
  | dec K Γ O O' V W Z σ δ x N' cc pp o k h hx hO _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_dec hnb)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      have e : budC Pg (n + 1) ρ (.dec x N' cc pp o k h) = budC Pg n ρ k := by simp only [budC, costCode, needCode]
      rw [e] at hB hbl
      obtain ⟨q, hq⟩ := hinv.some hx
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      refine .perm Js env ρ _ _ _ _ V₁ B _ hO (.dec Js env ρ W O' V₁ [] B x N' cc pp o k h q hq
        (fun _ h => by cases h) ?_)
      exact ih n w Js env ρ (B + N') [] (by omega) (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hdm he hbl
        (by bomega)
  | decTok K Γ O V W W' Z σ δ x n₀ cc pp o k h hx hW _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_dec hnb)
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      have e : budC Pg (n + 1) ρ (.dec x 1 cc pp o k h) = budC Pg n ρ k := by simp only [budC, costCode, needCode]
      rw [e] at hB hbl
      obtain ⟨q, hq⟩ := hinv.some hx
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      refine .permW Js env ρ _ _ O V₁ B _ hW (.decTok Js env ρ W' O V₁ [] B n₀ x cc pp o k h q hq
        (fun _ h => by cases h) ?_)
      exact ih n w Js env ρ B [] (by omega) (fun _ h => by cases h) (fun _ h => by cases h) hYΓ hinv hdm he hbl hB
  | reset K Γ O V O' zs W Z σ δ n₀ M d k f x fd hdv hsp hs hty hx hy hyO hyV hyY hyW hO hzs hn0 hδ _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_let hnb)
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invB he
    rw [hcost] at hB hbl
    have hKlt : (budC Pg (n + 1) ((d.fvarId, v) :: ρ) k).b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbl
    have hsok := sok_of_invP hinv hYΓ
    rw [hdv] at hl
    simp only [evalLet] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : 1 ≤ (budL Pg (n + 1) ρ d).r := by
      simp only [budL, costLet, hdv, hvs]
      show 1 ≤ 1 + _
      omega
    obtain ⟨rfl, v₀, rfl, hv₀⟩ := hS.typ.spv.reset f n₀ M hsp _ _ _ hl
    have hr := argVals_fvars_inv (xs := [x]) (by simpa [argVals] using hvs)
    cases hr with
    | cons hrx _ =>
      obtain ⟨hcv, -, hfc⟩ := hinv.look hrx hx
      obtain ⟨q, hq⟩ := hinv.some hx
      have hra : RArg n₀ M v₀ := RcMain.Live.Reu.CValP.rarg hcv hv₀
      have hzx : d.fvarId ∉ zs := fun h => by
        obtain ⟨i, -, -, hzV⟩ := listRel_mem_right' hzs h
        exact hyV hzV
      refine .perm Js env ρ _ _ _ _ V₁ B _ hO (.reset Js env ρ W Z O' V₁ [] zs B (B - (⟨zs.length, 0⟩ : Bud)) n₀ M
        d k f x fd q v₀ .erased hdv hty hs (hS.resets f n₀ M hsp) hq hrx hra
        (listRel_imp_mem hzs fun z _ i h => ⟨h.1, hV z h.2⟩) hsok (fun _ h => by cases h)
        (fun h => hyO (hO.mem_iff.2 (List.mem_cons_of_mem _ h))) hzx hyY hyW (by bomega) ⟨n, hl⟩ fun r => ?_)
      exact ih _ w Js _ _ (B - (⟨zs.length, 0⟩ : Bud)) [] (by omega) (fun _ h => by cases h) (fun _ h => by cases h)
        (fun y hyy t ht => by
          rw [TEnv.find_cons] at ht
          split at ht
          · cases ht; rfl
          · exact hYΓ y hyy t ht)
        (hinv.insert (t := .obj) hy .erased rfl rfl) (hdm.cons _ _ _) hk hKlt (by bomega)
  | reuse K Γ O V O' ys W W' Z σ δ t n₀ d k f args x fd ps hdv hsp hs hps hlen ha hty hx hyn hy hyO hyV hyY hyW
      hW hO hδ _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_let hnb)
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invB he
    rw [hcost] at hB hbl
    have hKlt : (budC Pg (n + 1) ((d.fvarId, v) :: ρ) k).b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbl
    have hsok := sok_of_invP hinv hYΓ
    have hsz' : args.size = n₀ + 1 := by rw [args_size_eq ha]; simp [hyn]
    rw [hdv] at hl
    simp only [evalLet, argVals, ha] at hl
    obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
    have hc1 : (⟨n₀ + 1, cell (ctorBytes n₀ 0 0)⟩ : Bud) ≤ budL Pg (n + 1) ρ d := by
      refine ⟨?_, ?_⟩
      · simp only [budL, costLet, hdv, argVals, ha, hvs, hsz']
        omega
      · simp only [budL, needLet, hdv, argVals, ha, hvs]
        rw [needCall_eq_needN Pg (by rw [hl]; simp)]
        exact Nat.le_trans (hS.bytes f t n₀ hsp vs) (xtra_le_needN Pg hl)
    have hcc : ctorCost (RCB.reuseCI t n₀) = (⟨1, cell (ctorBytes n₀ 0 0)⟩ : Bud) := rfl
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
    cases hr with
    | cons hrx hry =>
      rename_i vw us
      obtain ⟨ht, hval⟩ := hS.typ.spv.reuse f t n₀ hsp
      have hv := hval _ _ _ _ hl
      subst hv
      have hvt : VTy Cs ar .obj (.ctor (RCB.reuseCI t n₀) us []) :=
        .ctor _ _ ht rfl rfl fun o ho => hvc o (List.mem_cons_of_mem _ ho)
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      refine .permW Js env ρ _ _ O V₁ B _ hW (.perm Js env ρ _ _ _ _ V₁ B _ hO (.reuse Js env ρ W' ys O' V₁ B n₀ t
        d k f args x vw us fd ps (RCB.reuseCI t n₀) hdv hty ha hs hps hlen (hS.reuses f t n₀ hsp) hrx.1 hrx.2 hry
        (fun z hz => hinv.some (hx z hz)) hyn rfl rfl rfl rfl hsok
        (fun h => hyO (hO.mem_iff.2 (List.mem_append_right _ h))) hyV1 hyY
        (fun h => hyW ((hW.map Prod.fst).mem_iff.2 (List.mem_cons_of_mem _ h))) (by rw [hcc]; bomega) ⟨n, hl⟩
        fun r => ?_))
      refine ih _ w Js _ _ (B - ctorCost (RCB.reuseCI t n₀)) V₁ (by omega) hV (fun z hz => ?_)
          (fun y hyy t ht => by
            rw [TEnv.find_cons] at ht
            split at ht
            · cases ht; rfl
            · exact hYΓ y hyy t ht)
          (hinv.insert (t := .obj) hy hvt rfl rfl) (hdm.cons _ _ _) hk hKlt (by rw [hcc]; bomega)
      rw [TEnv.find_cons]
      split
      · simp
      · exact hV1 z hz
  | «let» K Γ O V O' V' W Z σ δ a d k t hsp hv hty hy hyO hyV hyW hrdV hst hδ _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ih := ih (altRB_initK hnb)
    obtain ⟨n, v, hl, hk, hcost, rfl⟩ := let_invB he
    obtain ⟨n₁, hn₁, hk1, hcost1⟩ := initK_invB hk
    have hsok := sok_of_invP hinv hYΓ
    have hvt : VTy Cs ar t v := letOK_valR hS.typ (cval_own hS.typ n).2.1 (cval_own hS.typ n).2.2
      (fun hr ho => (hinv.argsO hr ho).2) hv hsp hl
    rw [hcost, ← hcost1] at hB hbl
    have hKlt : (budC Pg n₁ ((d.fvarId, v) :: ρ) k).b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hbl
    have hyV1 : d.fvarId ∉ V₁ := fun h => hV1 _ h hy
    have hdY := stepO_ty hv hst
    have next : ∀ (r : String) (env' : Compiler.Env) (B' : Bud) (V₂ : List FVarId),
        env'.vars = env.vars.insert d.fvarId (r, t) → env'.jps = env.jps → (∀ z ∈ V', z ∈ V₂) →
        (∀ z ∈ V₂, z = d.fvarId ∨ Γ.find z ≠ none) →
        budC Pg n₁ ((d.fvarId, v) :: ρ) k + ((σ + a : Nat) : Bud) ≤ B' + δ →
        RCFragJ R Pg call Y Js env' ((d.fvarId, v) :: ρ) O' V₂ W (stepZ Y O Z d.fvarId d.value) B' k :=
      fun r env' B' V₂ h1 h2 h3 h4 hB' =>
        ih n₁ w Js env' _ B' V₂ (by omega) h3 (fun z hz => by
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
              · exact hYΓ y hyy t' ht) (hinv.insert hy hvt h1 h2) (hdm.cons _ _ _) hk1 hKlt hB'
    clear hdY
    generalize budC Pg n₁ ((d.fvarId, v) :: ρ) k = Ck at hB hbl next
    generalize hdv : d.value = dv at hv hl hst hsp hrdV next ⊢
    cases hv with
    | oproj i x hx =>
      have hc1 : budL Pg (n + 1) ρ d = 1 := by simp only [budL, costLet, needLet, hdv]; rfl
      rw [hc1] at hB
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
          | ctor _ _ hlt _ _ hobjs =>
            have hw : objs[i]? = some v := by
              cases h : objs[i]? with
              | none => rw [h] at hl; cases hl
              | some u => rw [h] at hl; cases hl; rfl
            by_cases hz : (O.contains x && !Y.contains d.fvarId &&
                Z.all (fun t => t.1 != d.fvarId && t.2.1 != d.fvarId)) = true
            · simp only [stepZ, hz, ite_true] at next
              simp only [Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true', List.all_eq_true,
                bne_iff_ne] at hz
              obtain ⟨⟨hxO, hyY⟩, hzz⟩ := hz
              refine .oprojZ Js env ρ W Z O V₁ B d k i x q ci objs [] v hdv hty hq hr hlt hw hvt.firstClass hxO
                hyO hyV1 (by simpa using hyY) hyW hzz fun r => next r _ _ _ rfl rfl ?_ ?_ (by bomega)
              · intro z hz
                rcases List.mem_cons.1 hz with rfl | hz
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (hV z hz)
              · intro z hz
                rcases List.mem_cons.1 hz with rfl | hz
                · exact .inl rfl
                · exact .inr (hV1 z hz)
            simp only [stepZ, hz] at next
            refine .dropZ Js env ρ W Z O V₁ B _ ?_
            refine frag_read (rdB_mono hV hc.1) hq hr hfc fun V₂ h1 h2 hacc => ?_
            have hy2 : d.fvarId ∉ V₂ := fun h => by
              rcases h2 _ h with h | h
              · exact hyV1 h
              · rw [h, hx] at hy; cases hy
            refine .oproj Js env ρ W O V₂ B d k i x q ci objs [] v hdv hty hq hr hlt hw hvt.firstClass hacc
              hyO hy2 (fun hyY => ?_) hyW fun r => next r _ _ _ rfl rfl ?_ ?_ (by bomega)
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
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hc1 : budL Pg (n + 1) ρ d = args.size + ctorCost ci := by
        simp only [budL, costLet, needLet, hdv, ctorB, ite_eq_right (show ¬ ci.size = 0 by omega), ctorCost]
        simp [Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB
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
          exact .perm Js env ρ _ _ _ _ V₁ B _ hp (.ctor Js env ρ W xs O₁ V₁ B d k ci args vs hdv hty ha hr
            (fun x h => hinv.some (hx x h)) hsz hlt h256 hpos hus hss
            (fun h => hyO (hp.mem_iff.2 (List.mem_append_right _ h))) hyV1 (by simpa using hyY) hyW (by bomega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega))
        · cases hl
    | ctor0 ci args ha hsz hus hss hlt =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hsz0 : args.size = 0 := by rw [← Array.length_toList, ha]; rfl
      have hc1 : budL Pg (n + 1) ρ d = 1 := by simp only [budL, costLet, needLet, hdv, hsz0, ctorB, hsz]; rfl
      rw [hc1] at hB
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
          exact .ctor0 Js env ρ W O V₁ B d k ci args hdv hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
            (by omega) hyO hyV1 (by simpa using hyY) hyW (by bomega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
        · cases hl
    | erased =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hc1 : budL Pg (n + 1) ρ d = 1 := by simp only [budL, costLet, needLet, hdv]; rfl
      rw [hc1] at hB
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        cases hst
        simp only [evalLet] at hl; cases hl
        exact .erased Js env ρ W O V₁ B d k hdv hty hyO hyV1 (by simpa using hyY) hyW (by bomega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
    | lit m hm =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hc1 : budL Pg (n + 1) ρ d = 1 := by simp only [budL, costLet, needLet, hdv, hty]; rfl
      rw [hc1] at hB
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [ite_true] at hst
        cases hst
        simp only [evalLet, litVal] at hl; cases hl
        exact .lit Js env ρ W O V₁ B d k m hdv hm hty hyO hyV1 (by simpa using hyY) hyW (by bomega)
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
    | slit l m wd hlit =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      simp only [stepO] at hst
      split at hst
      · cases hst
      · rename_i hyY
        simp only [reduceCtorEq, ite_false] at hst
        cases hst
        simp only [evalLet] at hl
        rw [(litUInt_spec hlit).2] at hl; cases hl
        exact .slit Js env ρ W O V₁ B d k l m wd hdv hlit hty hyO hyV1 (by simpa using hyY) hyW
          fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
    | call f args xs fd ps fl ha hx hs hps hlen hfl hflt =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hsz' := args_size_eq ha
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hvc⟩ := hinv.argsO (argVals_fvars_inv hvs) hx
      have hc1 : budL Pg (n + 1) ρ d = args.size + budF Pg f vs := by
        simp only [budL, budF, costLet, needLet, hdv, argVals, ha, hvs]
        rw [costCall_eq_costF Pg (by rw [hl]; simp), needCall_eq_needN Pg (by rw [hl]; simp)]
        simp [Bud.eq_iff, Bud.add_r, Bud.add_b]
      rw [hc1] at hB hbl
      have hnl : needN Pg f vs < 2 ^ 64 := by
        have : (budF Pg f vs).b = needN Pg f vs := rfl
        simp only [Bud.add_b, this] at hbl; omega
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
            refine .perm Js env ρ _ _ _ _ V₁ B _ hp (.callB Js env ρ W xs O₁ V₁ [] B (budF Pg f) (PreE Pg Cs ar N f)
              (B - budF Pg f vs) d k f args vs fd ps (F f) hdv hty ha hr (fun x h => hinv.some (hx x h)) hs
              hps hlen (by omega) (fun x h => ?_) hsok (hS.calls f fd ps hs hsp) ⟨⟨n, v, by omega, hl⟩, hvc, hnl⟩
              (fun _ h => by cases h) hyO₁ (fun h => by cases h) (by simpa using hyY) hyW (by bomega) ?_)
            · have := hc.2 x h
              simpa [rdB] using this
            · rintro r w' - ⟨m, hc⟩
              obtain rfl := callDecl_det hl hc
              exact next r _ _ _ rfl rfl (fun _ h => h) (fun _ h => by cases h) (by bomega)
          · cases hst
        · cases hst
    | prim f args xs ps rt ha hpos hx hf hs hpn =>
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      have hl0 := hl
      simp only [evalLet, argVals, ha] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      obtain ⟨hr, hq⟩ := hinv.args (argVals_fvars_inv hvs) hx
      have hrd' := prim_read hinv hV (by simpa only [rdV, argsVars_eq ha, hs.1, Option.isSome_none, Bool.false_or, List.all_eq_true] using hrdV) hx
      have hnb1 : primB f vs ≤ needCall Pg n f vs := by
        cases n with
        | zero => simp [callDecl] at hl
        | succ n => simp only [needCall, hs.1]; exact Nat.le_add_left _ _
      have hc1 : (⟨args.size, primB f vs⟩ : Bud) ≤ budL Pg (n + 1) ρ d := by
        refine ⟨?_, ?_⟩
        · simp only [budL, costLet, hdv, argVals, ha, hvs]; omega
        · simp only [budL, needLet, hdv, argVals, ha, hvs]; exact hnb1
      have ei : initK (.fap f args) d.fvarId k = k := rfl
      rw [ei]
      simp only [stepO, hs.1] at hst
      split at hst
      · cases hst
      · rename_i hyY
        cases t with
        | obj =>
          simp only [ite_true] at hst
          cases hst
          exact .primO Js env ρ W O V₁ B d k f args xs vs ps v hdv hty ha hq hr hrd' hs (hS.prims f hf ps _ hs)
            ⟨n, hl⟩ hyO hyV1 (by simpa using hyY) hyW (by bomega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
        | u wd =>
          simp only [reduceCtorEq, ite_false] at hst
          cases hst
          exact .primS Js env ρ W O V₁ B d k f args xs vs ps wd v hdv hty ha hq hr hrd' hs (hS.prims f hf ps _ hs)
            ⟨n, hl⟩ hyO hyV1 (by simpa using hyY) hyW (by bomega)
            fun r => next r _ _ _ rfl rfl hV (fun z hz => .inr (hV1 z hz)) (by bomega)
    | pap g args xs fd ps ha hx hg hs hlt =>
      have hc1 : (budL Pg (n + 1) ρ d).b = 2 ^ 64 := by simp only [budL, needLet, hdv]
      simp only [Bud.add_b, hc1] at hbl; omega
    | app h x hh hx =>
      have hc1 : (budL Pg (n + 1) ρ d).b = 2 ^ 64 := by simp only [budL, needLet, hdv]
      simp only [Bud.add_b, hc1] at hbl; omega
  | casesO K Γ O V W Z σ δ cs hx hrd htags _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    obtain ⟨hnt, hna⟩ := altRB_cases hnb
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
            simp only [budC, costCode, needCode, ht, hc] at hB hbl
            refine .dropZ Js env ρ W Z O V₁ B _ ?_
            refine frag_read (rdB_mono hV hrd) hq hr hfc fun V₂ h1 h2 hacc => ?_
            have hk := ih a ha (hna a ha) n w Js env ρ B V₂ (by omega) (fun z hz => h1 z (hV z hz)) (fun z hz => by
              rcases h2 z hz with h | rfl
              · exact hV1 z h
              · rw [hx]; simp) hYΓ hinv hdm (by rw [hac]; exact he) (by rw [hac]; exact hbl) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            cases hcv with
            | ctor ci os hlt _ _ _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesT Js env ρ W O V₂ B cs q ci os [] code hq hr hlt htags hc hacc hk
            | num m =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              exact .casesN Js env ρ W O V₂ B cs q m code hq hr htags hc
                (by rw [altForTag_tagM fun _ => hnt]; exact hc) hacc hk
            | pap g us => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he
  | casesS K Γ O V W Z σ δ cs wd hx htags _ ih =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    obtain ⟨-, hna⟩ := altRB_cases hnb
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
            simp only [budC, costCode, needCode, ht, hc] at hB hbl
            have hk := ih a ha (hna a ha) n w Js env ρ B V₁ (by omega) hV hV1 hYΓ hinv hdm (by rw [hac]; exact he)
              (by rw [hac]; exact hbl) (by rw [hac]; exact hB)
            rw [hac] at hk
            rw [hr] at ht
            simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
            subst ht
            refine .dropZ Js env ρ W Z O V₁ B _ ?_
            exact .scasesT Js env ρ W O V₁ B cs q wd m code hq hr htags hc hk
        · cases he
      · cases he
  | jp K Γ O V own W Wj Z σ δ cr d k ps hps hpo hnd hpn hj hond hoΓ hWΓ hYp _ _ ihb ihk =>
    intro hnb n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
    replace ihb := ihb (altRB_jp hnb).1
    replace ihk := ihk (altRB_jp hnb).2
    cases n with
    | zero => simp [evalCode] at he
    | succ n =>
      simp only [evalCode] at he
      simp only [budC, costCode, needCode] at hB hbl
      have hpl : ps.length = d.params.size := by
        have := mapM_rtyOf_length _ _ hps; simpa using this
      refine .dropZ Js env ρ W Z O V₁ B _ ?_
      refine .jp Js env ρ W O V₁ B d k ps own Wj (fun vs => budB Pg (bindParams ρ (jpParams d) vs) d.value + (cr : Bud))
        (PreJ Pg Cs ar N ρ (jpParams d) d.value) hps hpo hnd (fun z hz hzp => ?_) (fun w hw hwp => ?_) hYp
        (fun l => ?_) ?_
      · have := hpn z hzp; rw [hoΓ z hz] at this; cases this
      · have := hpn _ hwp; rw [hWΓ w hw] at this; cases this
      · exact ihk n w _ _ _ B V₁ (by omega) hV hV1 hYΓ
          (hinv.jp (fl := List.replicate cr true) hj hpo (by rw [hpl]; simp [jpParams])
            (fun _ h => List.eq_of_mem_replicate h) hond (fun z hz => hinv.some (hoΓ z hz)) (fun w hw => hinv.some (hWΓ w hw)) fun vs hvs =>
              ⟨hvs, by rw [List.length_replicate]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩⟩) (hdm.jp _ _) he hbl hB
      · intro names vs hn hpre
        obtain ⟨hcv, hlen, ⟨m, u, hmN, hm⟩, hbm⟩ := hpre
        have hl' : vs.length = d.params.toList.length := by rw [← hlen]; simp [jpParams]
        have hbe := budC_eq_budB Pg (ρ := bindParams ρ (jpParams d) vs) (c := d.value) (n := m) (by rw [hm]; simp)
        exact ihb m u Js _ _ _ [] hmN (fun _ h => h) (fun _ h => by cases h) (hYΓ_params hYp hYΓ)
          (InvP.params d.params.toList names ps vs hinv (by simpa using hn) (by simpa using hpl) hl' hnd
            hpn hpo hcv) (hdm.params hlen) hm (hbe.symm ▸ hbm)
          (by rw [hbe]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩)
  | jmp K Γ O V W Z σ δ j args xs ha hx hO hδ hW =>
    intro _ n w Js env ρ B V₁ hnN hV hV1 hYΓ hinv hdm he hbl hB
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
          have hbe := budC_eq_budB Pg (n := n) (by rw [he]; simp)
          simp only [budC, costCode, needCode, argVals, ha, hvs, hj, hl, ite_true] at hB hbl
          simp only [budC] at hbe
          obtain ⟨hpre, hbj⟩ := hok.pre vs ⟨hvc, hl', ⟨n, w, by omega, he⟩, by rw [← hbe]; exact hbl⟩
          rw [← hbe] at hbj
          obtain ⟨ts, hts, hto, htl⟩ := hok.label
          have hxl : xs.length = vs.length := listRel_length hr
          have hsz' := args_size_eq ha
          rw [hok.jpFV] at hO
          rw [hok.jpW] at hW
          refine .dropZ Js env ρ W Z O V₁ B _ ?_
          exact .permW Js env ρ _ _ O V₁ B _ hW <| .perm Js env ρ _ _ _ _ V₁ B _ hO (.jmp Js env ρ V₁ B s j args xs vs ts hs hts hto (by omega) ha
            (fun x h => hinv.some (hx x h)) hr hok.find (by rw [hok.hxs]; exact hl') hpre (by bomega)
            hok.henv hok.own hok.ownW hok.sub)
        · cases he
      · cases he

end PureVeir.Proof.RcRet.Tok
