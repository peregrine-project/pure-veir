module

public import PureVeir.Proof.Gate.Judg
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The reset/reuse pass gives typed code with token variables

`dsynR_rrCode`: `RCB.rrCode` maps code of the fragment `DSynP` to `DSynR`. The conditions on names: no
variable of the source has the name of a token variable (`tokN`).

The judgment is used here without borrowed variables (`Y = []`); `PureVeir.Proof.Gate.Infer` adds them.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (pfT)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf)

variable {Pg : IProg} {io : FVarId → Bool} {Cs Bs : List Name} {sp : Name → Option Sp} {tk : FVarId → Bool}
  {JT JT' : JTok} {Γ Γ' : TEnv} {T T' U : List (FVarId × Nat)} {rrd : RCB.RMode} {jr : Bool}

theorem tokN_inj {x y : FVarId} (h : tokN x = tokN y) : x = y := by
  unfold tokN at h
  simp only [FVarId.mk.injEq] at h
  have := (Name.str.inj h).1
  cases x; cases y; simp_all

/-! ## Binders -/

/-- The variables that code binds. -/
def binds : Code .impure → List FVarId
  | .let d k => d.fvarId :: binds k
  | .jp d k => d.fvarId :: (jpParams d ++ (binds d.value ++ binds k))
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => binds a.getCode
  | .inc _ _ _ _ k _ | .dec _ _ _ _ _ k _ => binds k
  | _ => []
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  all_goals simp_wf <;> omega

theorem mem_binds_cases {cs : Cases .impure} {z : FVarId} :
    z ∈ binds (.cases cs) ↔ ∃ a ∈ cs.alts.toList, z ∈ binds a.getCode := by
  rw [binds]
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, -, hz⟩ := List.mem_flatMap.1 h
    exact ⟨a, Array.mem_toList_iff.2 ha, hz⟩
  · rintro ⟨a, ha, hz⟩
    exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩,
      Array.mem_toList_iff.2 (Array.mem_attach _ _), hz⟩

/-- The variables that hold values: `binds` without the names of join points. -/
def vb : Code .impure → List FVarId
  | .let d k => d.fvarId :: vb k
  | .jp d k => jpParams d ++ (vb d.value ++ vb k)
  | .cases cs => cs.alts.attach.toList.flatMap fun ⟨a, _⟩ => vb a.getCode
  | _ => []
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega

theorem mem_vb_cases {cs : Cases .impure} {z : FVarId} :
    z ∈ vb (.cases cs) ↔ ∃ a ∈ cs.alts.toList, z ∈ vb a.getCode := by
  rw [vb]
  constructor
  · intro h
    obtain ⟨⟨a, ha⟩, -, hz⟩ := List.mem_flatMap.1 h
    exact ⟨a, Array.mem_toList_iff.2 ha, hz⟩
  · rintro ⟨a, ha, hz⟩
    exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩,
      Array.mem_toList_iff.2 (Array.mem_attach _ _), hz⟩

/-! ## More variables in scope -/

/-- `Γ'` is `Γ` with the variable `w` added. -/
structure Ext (w : FVarId) (Γ Γ' : TEnv) : Prop where
  up : ∀ x t, Γ.find x = some t → Γ'.find x = some t
  no : ∀ x, Γ.find x = none → x ≠ w → Γ'.find x = none

theorem Ext.cons {w : FVarId} (h : Ext w Γ Γ') (y : FVarId) (t : RTy) : Ext w ((y, t) :: Γ) ((y, t) :: Γ') := by
  constructor
  · intro x u hx
    rw [TEnv.find_cons] at hx ⊢
    split
    · rename_i e; rw [if_pos e] at hx; exact hx
    · rename_i e; rw [if_neg e] at hx; exact h.up x u hx
  · intro x hx hw
    rw [TEnv.find_cons] at hx ⊢
    split
    · rename_i e; rw [if_pos e] at hx; exact hx
    · rename_i e; rw [if_neg e] at hx; exact h.no x hx hw

theorem Ext.params {w : FVarId} (h : Ext w Γ Γ') (ps : List FVarId) : Ext w (tParams Γ ps) (tParams Γ' ps) := by
  constructor
  · intro x u hx
    rw [tParams_find] at hx ⊢
    split
    · rename_i e; rw [if_pos e] at hx; exact hx
    · rename_i e; rw [if_neg e] at hx; exact h.up x u hx
  · intro x hx hw
    rw [tParams_find] at hx ⊢
    split
    · rename_i e; rw [if_pos e] at hx; exact hx
    · rename_i e; rw [if_neg e] at hx; exact h.no x hx hw

theorem Ext.new {w : FVarId} (hw : Γ.find w = none) (t : RTy) : Ext w Γ ((w, t) :: Γ) := by
  constructor
  · intro x u hx
    rw [TEnv.find_cons]
    have : (w == x) = false := by
      simp only [beq_eq_false_iff_ne]; rintro rfl; rw [hw] at hx; cases hx
    rw [this]; exact hx
  · intro x hx hne
    rw [TEnv.find_cons]
    have : (w == x) = false := by simp only [beq_eq_false_iff_ne]; exact fun e => hne e.symm
    rw [this]; exact hx

theorem map_find_up (hΓ : ∀ x t, Γ.find x = some t → Γ'.find x = some t) :
    ∀ (xs : List FVarId) (ps : List RTy), xs.map Γ.find = ps.map some → xs.map Γ'.find = ps.map some
  | [], ps, h => by simpa using h
  | x :: xs, [], h => by simp at h
  | x :: xs, p :: ps, h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨hΓ _ _ h.1, map_find_up hΓ xs ps h.2⟩

/-- `LetOK` in a larger scope and another program with the same signatures. -/
theorem LetOK.trans {P Q : IProg} {Cs Bs Cs' Bs' : List Name} {v : LetValue .impure} {t : RTy}
    (h : LetOK P (pfT P) Cs Bs Γ v t) (hΓ : ∀ x t, Γ.find x = some t → Γ'.find x = some t)
    (hs : ∀ f args, v = .fap f args ∨ v = .pap f args → ∀ fd ps, SigT P f fd ps .obj → ∃ fd', SigT Q f fd' ps .obj)
    (hp : ∀ f args, v = .fap f args → P.decl? f = none → f ∈ Bs → Q.decl? f = none ∧ f ∈ Bs')
    (hC : ∀ f args, v = .pap f args → f ∈ Cs → f ∈ Cs') : LetOK Q (pfT Q) Cs' Bs' Γ' v t := by
  cases h with
  | oproj i x hx => exact .oproj i x (hΓ _ _ hx)
  | ctor ci args xs ha hx h1 h2 h3 h4 h5 h6 => exact .ctor ci args xs ha (fun x h => hΓ _ _ (hx x h)) h1 h2 h3 h4 h5 h6
  | ctor0 ci args h1 h2 h3 h4 h5 => exact .ctor0 ci args h1 h2 h3 h4 h5
  | erased => exact .erased
  | lit n hn => exact .lit n hn
  | slit l n w hl => exact .slit l n w hl
  | call f args xs fd ps fl ha hx hsg hps hl hf hfl =>
    obtain ⟨fd', hs'⟩ := hs f args (.inl rfl) fd ps hsg
    exact .call f args xs fd' ps [] ha (fun x h => hΓ _ _ (hx x h)) hs' hps hl
      (by unfold pfT; rw [hs'.1]; rfl) (by simp)
  | prim f args xs ps _ ha hpos hx hf hsg hpf =>
    obtain ⟨h1, h2⟩ := hp f args rfl hsg.1 hf
    exact .prim f args xs ps _ ha hpos (map_find_up hΓ xs ps hx) h2 ⟨h1, hsg.2⟩ (by unfold pfT; rw [h1]; rfl)
  | pap g args xs fd ps ha hx hg hsg hl =>
    obtain ⟨fd', hs'⟩ := hs g args (.inr rfl) fd ps hsg
    exact .pap g args xs fd' ps ha (fun x h => hΓ _ _ (hx x h)) (hC g args rfl hg) hs' hl
  | app h x hh hx => exact .app h x (hΓ _ _ hh) (hΓ _ _ hx)

theorem LetOK.up {v : LetValue .impure} {t : RTy} (h : LetOK Pg (pfT Pg) Cs Bs Γ v t)
    (hΓ : ∀ x t, Γ.find x = some t → Γ'.find x = some t) : LetOK Pg (pfT Pg) Cs Bs Γ' v t :=
  LetOK.trans h hΓ (fun _ _ _ fd _ h => ⟨fd, h⟩) (fun _ _ _ h1 h2 => ⟨h1, h2⟩) fun _ _ _ h => h

theorem YOK_nil (y : FVarId) (v : LetValue .impure) : YOK [] y v := by
  unfold YOK; split <;> simp

local notation "DR" => DSynR Pg io Cs Bs sp tk [] []

/-- **Typed code stays typed** with a new variable `w` in scope and more token variables. -/
theorem DSynR.weak {c : Code .impure} (hd : DR JT Γ T c) : ∀ {Γ' : TEnv} {T' U : List (FVarId × Nat)} {w : FVarId},
    Ext w Γ Γ' → w ∉ binds c → T'.Perm (U ++ T) → DR JT Γ' T' c := by
  induction hd with
  | ret Γ T x hx ht hp => intro Γ' T' U w hE _ _; exact .ret _ _ _ (hE.up _ _ hx) ht hp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY _ ih =>
    intro Γ' T' U w hE hw hT
    rw [binds, List.mem_cons, not_or] at hw
    exact .let _ _ _ _ t hsp (LetOK.up hv hE.up) hty (hE.no _ hy (Ne.symm hw.1)) hio hyt hvt hyY (ih (hE.cons _ _) hw.2 hT)
  | reset Γ T d k f x n fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hn _ ih =>
    intro Γ' T' U w hE hw hT
    rw [binds, List.mem_cons, not_or] at hw
    exact .reset _ _ _ _ f x n fd hval hsp hs hty (hE.up _ _ hx) hxt (hE.no _ hy (Ne.symm hw.1)) hio hyt hyn hyY hn
      (ih (U := U) (hE.cons _ _) hw.2 ((hT.cons _).trans List.perm_middle.symm))
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY _ ih =>
    intro Γ' T' U w hE hw hT
    rw [binds, List.mem_cons, not_or] at hw
    exact .reuse _ _ (U ++ T₁) _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty (fun x h => hE.up _ _ (hx x h)) hyst
      ((hT.trans (hT₁.append_left _)).trans List.perm_middle) (hE.no _ hy (Ne.symm hw.1)) hio hyt hyY
      (ih (hE.cons _ _) hw.2 (.refl _))
  | casesO Γ T cs hx hxt ht _ ih =>
    intro Γ' T' U w hE hw hT
    exact .casesO _ _ _ (hE.up _ _ hx) hxt ht fun a ha => ih a ha hE (fun h => hw (mem_binds_cases.2 ⟨a, ha, h⟩)) hT
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro Γ' T' U w hE hw hT
    exact .casesS _ _ _ u (hE.up _ _ hx) hxt ht fun a ha => ih a ha hE (fun h => hw (mem_binds_cases.2 ⟨a, ha, h⟩)) hT
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT _ _ ihb ihk =>
    intro Γ' T' U w hE hw hT
    rw [binds] at hw
    simp only [List.mem_cons, List.mem_append, not_or] at hw
    exact .jp _ _ _ _ ps hps hpo hnd hpio (fun p hp => hE.no _ (hpn p hp) fun e => hw.2.1 (e ▸ hp)) hpt hpY hjt
      (hE.no _ hj (Ne.symm hw.1)) hu (hsT.trans (.right hT)) (ihb (U := []) (hE.params _) hw.2.2.1 (.refl _))
      (ihk hE hw.2.2.2 hT)
  | jmp Γ T j args xs ha hx ht hs =>
    intro Γ' T' U w hE _ hT; exact .jmp _ _ _ _ xs ha (fun x h => hE.up _ _ (hx x h)) ht (hs.trans (.right hT))

/-- Another program with the same signatures, and other flags of the objects, for what the code uses. -/
theorem DSynR.trans {Qg : IProg} {io' : FVarId → Bool} {Cs' Bs' : List Name} {sp' : Name → Option Sp}
    {c : Code .impure} (hd : DR JT Γ T c) : (∀ y ∈ vb c, io' y = io y) →
    (∀ f ∈ RCB.callees c, sp' f = sp f ∧ (∀ fd ps, SigT Pg f fd ps .obj → ∃ fd', SigT Qg f fd' ps .obj) ∧
      (Pg.decl? f = none → f ∈ Bs → Qg.decl? f = none ∧ f ∈ Bs')) →
    (∀ f ∈ RCB.papNames c, f ∈ Cs → f ∈ Cs') → DSynR Qg io' Cs' Bs' sp' tk [] [] JT Γ T c := by
  induction hd with
  | ret Γ T x hx ht hp => intro _ _ _; exact .ret _ _ _ hx ht hp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY _ ih =>
    intro hb hf hC
    rw [RCB.callees] at hf
    rw [RCB.papNames] at hC
    refine .let _ _ _ _ t ?_ (LetOK.trans hv (fun _ _ h => h) (fun f args h fd ps hs => ?_) (fun f args h h1 h2 => ?_)
      fun f args h h1 => ?_) hty hy ((hb _ (by rw [vb]; exact List.mem_cons_self)).trans hio) hyt hvt hyY
      (ih (fun y h => hb y (by rw [vb]; exact List.mem_cons_of_mem _ h))
        (fun f h => hf f (List.mem_append_right _ h)) fun f h => hC f (List.mem_append_right _ h))
    · rw [← hsp]
      cases hv' : d.value with
      | fap f args _ => exact (hf f (List.mem_append_left _ (by rw [hv']; exact List.mem_singleton.2 rfl))).1
      | _ => rfl
    · refine (hf f (List.mem_append_left _ ?_)).2.1 fd ps hs
      rcases h with h | h <;> rw [h] <;> exact List.mem_singleton.2 rfl
    · exact (hf f (List.mem_append_left _ (by rw [h]; exact List.mem_singleton.2 rfl))).2.2 h1 h2
    · exact hC f (List.mem_append_left _ (by rw [h]; exact List.mem_singleton.2 rfl)) h1
  | reset Γ T d k f x n fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hn _ ih =>
    intro hb hf hC
    rw [RCB.callees] at hf
    rw [RCB.papNames] at hC
    obtain ⟨h1, h2, -⟩ := hf f (List.mem_append_left _ (by rw [hval]; exact List.mem_singleton.2 rfl))
    obtain ⟨fd', hs'⟩ := h2 fd _ hs
    exact .reset _ _ _ _ f x n fd' hval (h1.trans hsp) hs' hty hx hxt hy
      ((hb _ (by rw [vb]; exact List.mem_cons_self)).trans hio) hyt hyn hyY hn
      (ih (fun y h => hb y (by rw [vb]; exact List.mem_cons_of_mem _ h))
        (fun f h => hf f (List.mem_append_right _ h)) fun f h => hC f (List.mem_append_right _ h))
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY _ ih =>
    intro hb hf hC
    rw [RCB.callees] at hf
    rw [RCB.papNames] at hC
    obtain ⟨h1, h2, -⟩ := hf f (List.mem_append_left _ (by rw [hval]; exact List.mem_singleton.2 rfl))
    obtain ⟨fd', hs'⟩ := h2 fd _ hs
    exact .reuse _ _ T₁ _ _ f args w₀ ys t fd' ps hval (h1.trans hsp) hs' hps hl ha hty hx hyst hT₁ hy
      ((hb _ (by rw [vb]; exact List.mem_cons_self)).trans hio) hyt hyY
      (ih (fun y h => hb y (by rw [vb]; exact List.mem_cons_of_mem _ h))
        (fun f h => hf f (List.mem_append_right _ h)) fun f h => hC f (List.mem_append_right _ h))
  | casesO Γ T cs hx hxt ht _ ih =>
    intro hb hf hC
    refine .casesO _ _ _ hx hxt ht fun a ha => ih a ha (fun y h => hb y (mem_vb_cases.2 ⟨a, ha, h⟩))
      (fun f h => hf f ?_) fun f h => hC f ?_
    · rw [RCB.callees]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩
    · rw [RCB.papNames]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro hb hf hC
    refine .casesS _ _ _ u hx hxt ht fun a ha => ih a ha (fun y h => hb y (mem_vb_cases.2 ⟨a, ha, h⟩))
      (fun f h => hf f ?_) fun f h => hC f ?_
    · rw [RCB.callees]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩
    · rw [RCB.papNames]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT _ _ ihb ihk =>
    intro hb hf hC
    rw [vb] at hb
    rw [RCB.callees] at hf
    rw [RCB.papNames] at hC
    exact .jp _ _ _ _ ps hps hpo hnd
      (fun p hp => (hb p (List.mem_append_left _ hp)).trans (hpio p hp)) hpn hpt hpY hjt hj hu hsT
      (ihb (fun y h => hb y (List.mem_append_right _ (List.mem_append_left _ h)))
        (fun f h => hf f (List.mem_append_left _ h)) fun f h => hC f (List.mem_append_left _ h))
      (ihk (fun y h => hb y (List.mem_append_right _ (List.mem_append_right _ h)))
        (fun f h => hf f (List.mem_append_right _ h)) fun f h => hC f (List.mem_append_right _ h))
  | jmp Γ T j args xs ha hx ht hs => intro _ _ _; exact .jmp _ _ _ _ xs ha hx ht hs

/-- The same for the source fragment. -/
theorem DSynP.trans {P Q : IProg} {io io' : FVarId → Bool} {c : Code .impure} (hd : DSynP P io (pfT P) Cs Bs Γ c) :
    (∀ y ∈ vb c, io' y = io y) → (∀ f fd ps, SigT P f fd ps .obj → ∃ fd', SigT Q f fd' ps .obj) →
    (∀ f, P.decl? f = none → f ∈ Bs → Q.decl? f = none) → DSynP Q io' (pfT Q) Cs Bs Γ c := by
  intro hb hf hn
  induction hd with
  | ret Γ x hx => exact .ret _ _ hx
  | «let» Γ d k t hv hty hy hio _ ih =>
    rw [vb] at hb
    exact .let _ _ _ t (LetOK.trans hv (fun _ _ h => h) (fun f _ _ fd ps hs => hf f fd ps hs)
      (fun f _ _ h1 h2 => ⟨hn f h1 h2, h2⟩) fun _ _ _ h => h) hty hy ((hb _ List.mem_cons_self).trans hio)
      (ih fun y h => hb y (List.mem_cons_of_mem _ h))
  | casesO Γ cs hx ht _ ih => exact .casesO _ _ hx ht fun a ha => ih a ha fun y h => hb y (mem_vb_cases.2 ⟨a, ha, h⟩)
  | casesS Γ cs w hx ht _ ih =>
    exact .casesS _ _ w hx ht fun a ha => ih a ha fun y h => hb y (mem_vb_cases.2 ⟨a, ha, h⟩)
  | jp Γ d k ps hps hpo hnd hpio hpn hj hu _ _ ihb ihk =>
    rw [vb] at hb
    exact .jp _ _ _ ps hps hpo hnd (fun p hp => (hb p (List.mem_append_left _ hp)).trans (hpio p hp)) hpn hj hu
      (ihb fun y h => hb y (List.mem_append_right _ (List.mem_append_left _ h)))
      (ihk fun y h => hb y (List.mem_append_right _ (List.mem_append_right _ h)))
  | jmp Γ j args xs ha hx => exact .jmp _ _ _ xs ha hx

/-- A called name of the source is a declaration with code or a builtin of the fragment. -/
theorem DSynP.called {P : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {c : Code .impure}
    (hd : DSynP P io pf Cs Bs Γ c) :
    ∀ f ∈ RCB.callees c, (∃ fd ps, SigT P f fd ps .obj) ∨ (P.decl? f = none ∧ f ∈ Bs) := by
  induction hd with
  | ret Γ x hx => intro f hf; simp [RCB.callees] at hf
  | «let» Γ d k t hv hty hy hio _ ih =>
    intro f hf
    rw [RCB.callees] at hf
    rcases List.mem_append.1 hf with hf | hf
    · generalize d.value = v at hv hf
      cases hv <;> first | (cases hf; done) | rw [List.mem_singleton.1 hf]
      · exact .inl ⟨_, _, ‹SigT _ _ _ _ _›⟩
      · exact .inr ⟨(‹PrimSig _ _ _ _› : PrimSig _ _ _ _).1, ‹_›⟩
      · exact .inl ⟨_, _, ‹SigT _ _ _ _ _›⟩
    · exact ih f hf
  | casesO Γ cs hx ht _ ih | casesS Γ cs w hx ht _ ih =>
    intro f hf
    rw [RCB.callees] at hf
    obtain ⟨⟨a, ha⟩, -, hf⟩ := List.mem_flatMap.1 hf
    exact ih a (Array.mem_toList_iff.2 ha) f hf
  | jp Γ d k ps hps hpo hnd hpio hpn hj hu _ _ ihb ihk =>
    intro f hf
    rw [RCB.callees] at hf
    exact (List.mem_append.1 hf).elim (ihb f) (ihk f)
  | jmp Γ j args xs ha hx => intro f hf; simp [RCB.callees] at hf

/-! ## Jumps are kept -/

theorem usesJ_cases {j : FVarId} {cs : Cases .impure} :
    usesJ j (.cases cs) = cs.alts.toList.any fun a => usesJ j a.getCode := by
  rw [usesJ, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨a, ha⟩, -, h⟩; exact ⟨a, Array.mem_toList_iff.2 ha, h⟩
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩

/-- `cases` with the code of the alternatives mapped. -/
def mapAlts (G : Alt .impure → Code .impure) (cs : Cases .impure) : Cases .impure :=
  cs.updateAlts (cs.alts.map fun a => RC.altWith a (G a))

theorem mapAlts_attach (G : Alt .impure → Code .impure) (cs : Cases .impure) :
    cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (G a)) = mapAlts G cs := by
  unfold mapAlts
  congr 1
  apply Array.ext
  · simp
  · intro i h1 h2; simp

theorem mapAlts_discr (G : Alt .impure → Code .impure) (cs : Cases .impure) : (mapAlts G cs).discr = cs.discr := by
  cases cs; rfl

theorem mem_mapAlts {G : Alt .impure → Code .impure} {cs : Cases .impure} {a' : Alt .impure} :
    a' ∈ (mapAlts G cs).alts.toList ↔ ∃ a ∈ cs.alts.toList, RC.altWith a (G a) = a' := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.toList_map, List.mem_map]

theorem mapAlts_tag (G : Alt .impure → Code .impure) (cs : Cases .impure) (j : Nat) :
    ((mapAlts G cs).alts[j]?.bind ctorTag?) = (cs.alts[j]?.bind ctorTag?) := by
  unfold mapAlts
  rw [RCPass.updateAlts_alts, Array.getElem?_map]
  cases cs.alts[j]? with
  | none => rfl
  | some a => exact Free.Bor.ctorTag_altWith a _

theorem usesJ_mapAlts {j : FVarId} {G : Alt .impure → Code .impure} {cs : Cases .impure}
    (h : ∀ a ∈ cs.alts.toList, usesJ j (G a) = usesJ j a.getCode) :
    usesJ j (.cases (mapAlts G cs)) = usesJ j (.cases cs) := by
  rw [usesJ_cases, usesJ_cases, Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨a', ha', hu⟩
    obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
    rw [RCPass.altWith_getCode, h a ha] at hu; exact ⟨a, ha, hu⟩
  · rintro ⟨a, ha, hu⟩
    exact ⟨_, mem_mapAlts.2 ⟨a, ha, rfl⟩, by rw [RCPass.altWith_getCode, h a ha]; exact hu⟩

/-- Typed `cases` with typed new alternatives. -/
theorem DSynR.mapO {cs : Cases .impure} {G : Alt .impure → Code .impure} (hx : Γ.find cs.discr = some .obj)
    (hxt : tk cs.discr = false) (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (h : ∀ a ∈ cs.alts.toList, DR JT Γ T (G a)) : DR JT Γ T (.cases (mapAlts G cs)) := by
  refine .casesO _ _ _ (by rw [mapAlts_discr]; exact hx) (by rw [mapAlts_discr]; exact hxt)
    (fun j k hk => ht j k (by rw [← mapAlts_tag G]; exact hk)) fun a' ha' => ?_
  obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
  rw [RCPass.altWith_getCode]; exact h a ha

theorem DSynR.mapS {cs : Cases .impure} {G : Alt .impure → Code .impure} {u : Nat}
    (hx : Γ.find cs.discr = some (.u u)) (hxt : tk cs.discr = false)
    (ht : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ u)
    (h : ∀ a ∈ cs.alts.toList, DR JT Γ T (G a)) : DR JT Γ T (.cases (mapAlts G cs)) := by
  refine .casesS _ _ _ u (by rw [mapAlts_discr]; exact hx) (by rw [mapAlts_discr]; exact hxt)
    (fun j k hk => ht j k (by rw [← mapAlts_tag G]; exact hk)) fun a' ha' => ?_
  obtain ⟨a, ha, rfl⟩ := mem_mapAlts.1 ha'
  rw [RCPass.altWith_getCode]; exact h a ha

/-! ## `funWith` -/

theorem funWith_fvarId (d : FunDecl .impure) (b : Code .impure) : (RC.funWith d b).fvarId = d.fvarId := by
  cases d; rfl

theorem funWith_params (d : FunDecl .impure) (b : Code .impure) : (RC.funWith d b).params = d.params := by
  cases d; rfl

theorem jpParams_funWith (d : FunDecl .impure) (b : Code .impure) : jpParams (RC.funWith d b) = jpParams d := by
  cases d; rfl

/-- A typed join point with another body. -/
theorem DSynR.jpWith {d : FunDecl .impure} {k b : Code .impure} {ps : List RTy} {Tb : List (FVarId × Nat)}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hpio : ∀ p ∈ jpParams d, io p = true) (hpn : ∀ p ∈ jpParams d, Γ.find p = none)
    (hpt : ∀ p ∈ jpParams d, tk p = false) (hjt : tk d.fvarId = false) (hj : Γ.find d.fvarId = none)
    (hu : usesJ d.fvarId k = true) (hsT : SubT Tb T) (hb : DR JT (tParams Γ (jpParams d)) Tb b)
    (hk : DR (upJ JT d.fvarId Tb) Γ T k) : DR JT Γ T (.jp (RC.funWith d b) k) :=
  .jp _ _ _ _ ps (by rw [funWith_params]; exact hps) hpo (by rw [jpParams_funWith]; exact hnd)
    (by rw [jpParams_funWith]; exact hpio) (by rw [jpParams_funWith]; exact hpn) (by rw [jpParams_funWith]; exact hpt)
    (by simp) (by rw [funWith_fvarId]; exact hjt) (by rw [funWith_fvarId]; exact hj)
    (by rw [funWith_fvarId]; exact hu) hsT (by rw [jpParams_funWith, RCPass.funWith_value]; exact hb)
    (by rw [funWith_fvarId]; exact hk)

/-! ## The join points that code jumps to -/

theorem jmpsTo_cases (B : List FVarId) (cs : Cases .impure) :
    RCB.jmpsTo B (.cases cs) = cs.alts.toList.any fun a => RCB.jmpsTo B a.getCode := by
  rw [RCB.jmpsTo, Bool.eq_iff_iff, Array.any_eq_true', List.any_eq_true]
  constructor
  · rintro ⟨⟨a, ha⟩, -, h⟩; exact ⟨a, Array.mem_toList_iff.2 ha, h⟩
  · rintro ⟨a, ha, h⟩; exact ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_attach _ _, h⟩

/-- The typing depends on `JT` only at the join points that the code jumps to. -/
theorem DSynR.jt {c : Code .impure} (hd : DR JT Γ T c) : ∀ {JT' : JTok} {B : List FVarId}, RCB.jmpsTo B c = false →
    (∀ j, B.contains j = false → JT' j = JT j) → DR JT' Γ T c := by
  induction hd with
  | ret Γ T x hx ht hp => intro _ _ _ _; exact .ret _ _ _ hx ht hp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY _ ih =>
    intro JT' B hB hJ
    rw [RCB.jmpsTo] at hB
    exact .let _ _ _ _ t hsp hv hty hy hio hyt hvt hyY (ih hB hJ)
  | reset Γ T d k f x n fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hn _ ih =>
    intro JT' B hB hJ
    rw [RCB.jmpsTo] at hB
    exact .reset _ _ _ _ f x n fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hn (ih hB hJ)
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY _ ih =>
    intro JT' B hB hJ
    rw [RCB.jmpsTo] at hB
    exact .reuse _ _ T₁ _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY (ih hB hJ)
  | casesO Γ T cs hx hxt ht _ ih =>
    intro JT' B hB hJ
    rw [jmpsTo_cases, List.any_eq_false] at hB
    exact .casesO _ _ _ hx hxt ht fun a ha => ih a ha (by simpa using hB a ha) hJ
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro JT' B hB hJ
    rw [jmpsTo_cases, List.any_eq_false] at hB
    exact .casesS _ _ _ u hx hxt ht fun a ha => ih a ha (by simpa using hB a ha) hJ
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT _ _ ihb ihk =>
    intro JT' B hB hJ
    rw [RCB.jmpsTo, Bool.or_eq_false_iff] at hB
    refine .jp _ _ _ _ ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT (ihb hB.1 hJ) (ihk hB.2 fun j hj => ?_)
    unfold upJ; rw [hJ j hj]
  | jmp Γ T j args xs ha hx ht hs =>
    intro JT' B hB hJ
    rw [RCB.jmpsTo] at hB
    exact .jmp _ _ _ _ xs ha hx ht (by rw [hJ j hB]; exact hs)

/-! ## `rrS` -/

theorem rrS_cases (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) (cs : Cases .impure) :
    (RCB.rrS jr w n B (.cases cs)).1 = .cases (mapAlts (fun a => (RCB.rrS jr w n B a.getCode).1) cs) := by
  rw [RCB.rrS]
  simp only [Array.map_map]
  rw [← mapAlts_attach]
  rfl

theorem rrS_any (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) (cs : Cases .impure) :
    (RCB.rrS jr w n B (.cases cs)).2 = cs.alts.toList.any fun a => (RCB.rrS jr w n B a.getCode).2 := by
  rw [RCB.rrS]
  rw [Bool.eq_iff_iff]; simp

/-- The body of a join point is treated by the pass, or it stays as it is (without `jr`). -/
theorem rrS_jp (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) (d : FunDecl .impure) (k : Code .impure) :
    ∃ b : Code .impure × Bool, (jr = true ∧ b = RCB.rrS jr w n B d.value ∨ jr = false ∧ b = (d.value, false)) ∧
      RCB.rrS jr w n B (.jp d k) =
        (.jp (RC.funWith d b.1) (RCB.rrS jr w n (RCB.needJ (b.2 || RCB.jmpsTo B d.value) d.fvarId B) k).1,
          b.2 || (RCB.rrS jr w n (RCB.needJ (b.2 || RCB.jmpsTo B d.value) d.fvarId B) k).2) := by
  refine ⟨if jr then RCB.rrS jr w n B d.value else (d.value, false), ?_, by rw [RCB.rrS]⟩
  cases jr with
  | true => exact .inl ⟨rfl, rfl⟩
  | false => exact .inr ⟨rfl, rfl⟩

theorem rrS_let (jr : Bool) (w : FVarId) (n : Nat) (B : List FVarId) (d : LetDecl .impure) (k : Code .impure) :
    RCB.rrS jr w n B (.let d k) = (.let d (RCB.rrS jr w n B k).1, (RCB.rrS jr w n B k).2) ∨
    ∃ ci args, d.value = .ctor ci args ∧ ci.size = n ∧ ci.cidx < 245 ∧ RCB.jmpsTo B k = false ∧
      RCB.rrS jr w n B (.let d k) =
        (.let { d with value := .fap (RCB.reuseName ci.cidx n) (#[.fvar w] ++ args) } k, true) := by
  rw [RCB.rrS]
  split
  · rename_i ci args _ hv
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact .inr ⟨ci, args, hv, h.1.1.1.1, h.1.2, h.2, rfl⟩
    · exact .inl rfl
  · exact .inl rfl

/-- `cases` with the same alternatives. -/
theorem mapAlts_self {G : Alt .impure → Code .impure} {cs : Cases .impure}
    (h : ∀ a ∈ cs.alts.toList, G a = a.getCode) : mapAlts G cs = cs := by
  have e : (cs.alts.map fun a => RC.altWith a (G a)) = cs.alts := by
    apply Array.ext
    · simp
    · intro i h1 h2
      have hm : cs.alts[i] ∈ cs.alts.toList := by simp
      simp only [Array.getElem_map]
      rw [h _ hm]
      cases cs.alts[i] <;> rfl
  unfold mapAlts
  rw [e]; cases cs; rfl

/-- Without a replaced constructor the code is the same. -/
theorem rrS_same (jr : Bool) (w : FVarId) (n : Nat) : ∀ (B : List FVarId) (c : Code .impure), (RCB.rrS jr w n B c).2 = false →
    (RCB.rrS jr w n B c).1 = c
  | B, .let d k => by
    intro h
    rcases rrS_let jr w n B d k with e | ⟨ci, args, -, -, -, -, e⟩
    · rw [e] at h ⊢
      dsimp only at h ⊢
      rw [rrS_same jr w n B k h]
    · rw [e] at h; cases h
  | B, .jp d k => by
    intro h
    obtain ⟨b, hb, e⟩ := rrS_jp jr w n B d k
    rw [e] at h ⊢
    simp only [Bool.or_eq_false_iff] at h
    dsimp only
    have e1 : b.1 = d.value := by
      rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact rrS_same jr w n B d.value h.1
      · rfl
    rw [e1, rrS_same jr w n _ k h.2]
    cases d; rfl
  | B, .cases cs => by
    intro h
    rw [rrS_any, List.any_eq_false] at h
    rw [rrS_cases, mapAlts_self fun a ha => rrS_same jr w n B a.getCode (by simpa using h a ha)]
  | _, .jmp _ _ => by rw [RCB.rrS] <;> simp
  | _, .return _ => by rw [RCB.rrS] <;> simp
  | _, .unreach _ => by rw [RCB.rrS] <;> simp
  | _, .uset .. => by rw [RCB.rrS] <;> simp
  | _, .sset .. => by rw [RCB.rrS] <;> simp
  | _, .inc .. => by rw [RCB.rrS] <;> simp
  | _, .dec .. => by rw [RCB.rrS] <;> simp
  | _, .oset .. => by rw [RCB.rrS] <;> simp
  | _, .setTag .. => by rw [RCB.rrS] <;> simp
  | _, .del .. => by rw [RCB.rrS] <;> simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

theorem usesJ_rrS (jr : Bool) (j w : FVarId) (n : Nat) : ∀ (B : List FVarId) (c : Code .impure),
    usesJ j (RCB.rrS jr w n B c).1 = usesJ j c
  | B, .let d k => by
    rcases rrS_let jr w n B d k with h | ⟨ci, args, -, -, -, -, h⟩
    · rw [h, usesJ, usesJ, usesJ_rrS jr j w n B k]
    · rw [h, usesJ, usesJ]
  | B, .jp d k => by
    obtain ⟨b, hb, e⟩ := rrS_jp jr w n B d k
    have e1 : usesJ j b.1 = usesJ j d.value := by
      rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact usesJ_rrS jr j w n B d.value
      · rfl
    rw [e]
    dsimp only
    rw [usesJ, usesJ, funWith_fvarId, RCPass.funWith_value, e1, usesJ_rrS jr j w n _ k]
  | B, .cases cs => by
    rw [rrS_cases]
    exact usesJ_mapAlts fun a ha => usesJ_rrS jr j w n B a.getCode
  | _, .jmp _ _ => by rw [RCB.rrS] <;> simp
  | _, .return _ => by rw [RCB.rrS] <;> simp
  | _, .unreach _ => by rw [RCB.rrS] <;> simp
  | _, .uset .. => by rw [RCB.rrS] <;> simp
  | _, .sset .. => by rw [RCB.rrS] <;> simp
  | _, .inc .. => by rw [RCB.rrS] <;> simp
  | _, .dec .. => by rw [RCB.rrS] <;> simp
  | _, .oset .. => by rw [RCB.rrS] <;> simp
  | _, .setTag .. => by rw [RCB.rrS] <;> simp
  | _, .del .. => by rw [RCB.rrS] <;> simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- The program has the functions of reset and reuse; with `rrd` a reuse is an ordinary function. -/
structure RROK (Pg : IProg) (sp : Name → Option Sp) (tk : FVarId → Bool) (io : FVarId → Bool) (rrd : Bool) : Prop where
  reset : rrd = false → ∀ n, 0 < n → sp (RCB.resetName n) = some (.reset n 0) ∧
    ∃ fd, SigT Pg (RCB.resetName n) fd [.obj] .obj
  resetI : ∀ f n, sp f = some (.reset n 0) → f = RCB.resetName n
  reuse : ∀ t n, t < 245 → 0 < n → n < 256 →
    sp (RCB.reuseName t n) = (if rrd then none else some (.reuse t n)) ∧
    ∃ fd, SigT Pg (RCB.reuseName t n) fd (List.replicate (n + 1) .obj) .obj
  tk : ∀ z, tk (tokN z) = true
  io : ∀ z, io (tokN z) = true

/-- `JT` with the token `p` added to the join points `B`. -/
def addJ (JT : JTok) (B : List FVarId) (p : FVarId × Nat) : JTok := fun j => if B.contains j then p :: JT j else JT j

theorem addJ_nil (JT : JTok) (p : FVarId × Nat) : addJ JT [] p = JT := by
  funext j; simp [addJ]

/-- The declaration of a join point whose body needs the token. -/
theorem addJ_need (JT : JTok) (B : List FVarId) (p : FVarId × Nat) (i : FVarId) (Tb : List (FVarId × Nat)) (b : Bool) :
    addJ (upJ JT i Tb) (RCB.needJ b i B) p = upJ (addJ JT B p) i (if b then p :: Tb else Tb) := by
  funext j
  unfold addJ upJ RCB.needJ
  by_cases h : j = i
  · subst h; cases b <;> simp
  · cases b <;> simp [h]

/-- **The first constructor of each path takes the token `w`**; the bodies of the join points `B` get it too. -/
theorem dsynR_rrS (hR : RROK Pg sp tk io false) {w : FVarId} {n : Nat} (hw : tk w = true) (hn : 0 < n)
    {c : Code .impure} (hd : DR JT Γ T c) : ∀ {Γ' : TEnv} {T' : List (FVarId × Nat)} {B : List FVarId},
    (jr = false → B = []) → Ext w Γ Γ' → Γ'.find w = some .obj → w ∉ binds c → T'.Perm ((w, n) :: T) →
      DR (addJ JT B (w, n)) Γ' T' (RCB.rrS jr w n B c).1 := by
  have hfind : ∀ {Γ' : TEnv} {y : FVarId} {t : RTy}, Γ'.find w = some .obj → y ≠ w →
      TEnv.find ((y, t) :: Γ') w = some .obj := by
    intro Γ' y t h hne
    rw [TEnv.find_cons]
    have : (y == w) = false := by simpa using hne
    rw [this]; exact h
  induction hd with
  | ret Γ T x hx ht hp => intro Γ' T' B hN hE _ hb hT; rw [RCB.rrS]; exact .ret _ _ _ (hE.up _ _ hx) ht hp; all_goals simp
  | jmp Γ T j args xs ha hx ht hs =>
    intro Γ' T' B hN hE _ hb hT
    rw [RCB.rrS]
    · refine .jmp _ _ _ _ xs ha (fun x h => hE.up _ _ (hx x h)) ht ?_
      unfold addJ
      split
      · exact (hs.cons (w, n)).trans ⟨[], by simpa using hT⟩
      · exact hs.trans (.right (U := [(w, n)]) hT)
    all_goals simp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY hk ih =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [binds, List.mem_cons, not_or] at hb
    have hne : d.fvarId ≠ w := Ne.symm hb.1
    rcases rrS_let jr w n B d k with h | ⟨ci, args, hval, hsz, htag, hB, h⟩
    · rw [h]
      exact .let _ _ _ _ t hsp (LetOK.up hv hE.up) hty (hE.no _ hy hne) hio hyt hvt hyY
        (ih hN (hE.cons _ _) (hfind hwΓ hne) hb.2 hT)
    · rw [h]
      rw [hval] at hv hvt
      cases hv with
      | ctor0 _ _ _ hz => omega
      | ctor _ _ xs ha hx hl h1 h2 h3 h4 h5 =>
        have hxl : xs.length = n := by omega
        obtain ⟨g1, fd, g2⟩ := hR.reuse ci.cidx n htag hn (by omega)
        subst hxl
        refine .reuse _ _ T { d with value := _ } _ _ (#[.fvar w] ++ args) w xs ci.cidx fd _ rfl g1 g2
          (fun t ht => List.eq_of_mem_replicate ht) (by simp) (by simp [ha]) hty (fun x h => ?_)
          (fun x h => hvt x (by simp only [RC.letVars, argsVars_fvars ha]; exact h)) hT (hE.no _ hy hne) ?_ hyt (by simp)
          ((hk.jt hB fun j hj => by unfold addJ; rw [hj]; rfl).weak (U := []) (hE.cons _ _) hb.2 (.refl _))
        · rcases List.mem_cons.1 h with rfl | h
          · exact hwΓ
          · exact hE.up _ _ (hx x h)
        · rw [show ({ d with value := _ } : LetDecl .impure).fvarId = d.fvarId from rfl, hio]; rfl
  | reset Γ T d k f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm _ ih =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [binds, List.mem_cons, not_or] at hb
    have hne : d.fvarId ≠ w := Ne.symm hb.1
    rcases rrS_let jr w n B d k with h | ⟨ci, args, hv, -⟩
    · rw [h]
      exact .reset _ _ _ _ f x m fd hval hsp hs hty (hE.up _ _ hx) hxt (hE.no _ hy hne) hio hyt hyn hyY hm
        (ih hN (hE.cons _ _) (hfind hwΓ hne) hb.2 ((hT.cons _).trans (.swap ..)))
    · rw [hval] at hv; cases hv
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY _ ih =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [binds, List.mem_cons, not_or] at hb
    have hne : d.fvarId ≠ w := Ne.symm hb.1
    rcases rrS_let jr w n B d k with h | ⟨ci, args, hv, -⟩
    · rw [h]
      exact .reuse _ _ ((w, n) :: T₁) _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty
        (fun x h => hE.up _ _ (hx x h)) hyst ((hT.trans (hT₁.cons _)).trans (.swap ..)) (hE.no _ hy hne) hio hyt hyY
        (ih hN (hE.cons _ _) (hfind hwΓ hne) hb.2 (.refl _))
    · rw [hval] at hv; cases hv
  | casesO Γ T cs hx hxt ht _ ih =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [rrS_cases]
    exact DSynR.mapO (hE.up _ _ hx) hxt ht fun a ha => ih a ha hN hE hwΓ (fun h => hb (mem_binds_cases.2 ⟨a, ha, h⟩)) hT
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [rrS_cases]
    exact DSynR.mapS (hE.up _ _ hx) hxt ht fun a ha => ih a ha hN hE hwΓ (fun h => hb (mem_binds_cases.2 ⟨a, ha, h⟩)) hT
  | @jp JT Γ T Tb d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT hdb _ ihb ihk =>
    intro Γ' T' B hN hE hwΓ hb hT
    rw [binds] at hb
    simp only [List.mem_cons, List.mem_append, not_or] at hb
    obtain ⟨b, hb', e⟩ := rrS_jp jr w n B d k
    rw [e]
    dsimp only
    have hN' : jr = false → RCB.needJ (b.2 || RCB.jmpsTo B d.value) d.fvarId B = [] := by
      intro h
      rcases hb' with ⟨h', -⟩ | ⟨-, rfl⟩
      · rw [h] at h'; cases h'
      · rw [hN h, RCB.jmpsTo_nil]; rfl
    have hk := ihk (B := RCB.needJ (b.2 || RCB.jmpsTo B d.value) d.fvarId B) hN' hE hwΓ hb.2.2.2 hT
    rw [addJ_need] at hk
    refine DSynR.jpWith hps hpo hnd hpio (fun p hp => hE.no _ (hpn p hp) fun e => hb.2.1 (e ▸ hp)) hpt hjt
      (hE.no _ hj (Ne.symm hb.1)) (by rw [usesJ_rrS]; exact hu) ?_ ?_ hk
    · split
      · exact (hsT.cons (w, n)).trans ⟨[], by simpa using hT⟩
      · exact hsT.trans (.right (U := [(w, n)]) hT)
    · have hw1 : (tParams Γ' (jpParams d)).find w = some .obj := by rw [tParams_find, if_neg hb.2.1]; exact hwΓ
      split
      · rename_i h
        rcases hb' with ⟨-, rfl⟩ | ⟨h', rfl⟩
        · exact ihb hN (hE.params _) hw1 hb.2.2.1 (.refl _)
        · rw [hN h', RCB.jmpsTo_nil] at h; cases h
      · rename_i h
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at h
        have e1 : b.1 = d.value := by
          rcases hb' with ⟨-, rfl⟩ | ⟨-, rfl⟩
          · exact rrS_same jr w n B d.value h.1
          · rfl
        rw [e1]
        exact (hdb.jt h.2 fun j hj => by unfold addJ; rw [hj]; rfl).weak (U := []) (hE.params _) hb.2.2.1 (.refl _)

/-- **The first constructor of each path takes the object `z` itself** (`rrd`). -/
theorem dsynR_rrSd (hR : RROK Pg sp tk io true) {z : FVarId} {n : Nat} (hz : tk z = false) (hn : 0 < n)
    {c : Code .impure} (hd : DR JT Γ T c) : ∀ {B : List FVarId}, Γ.find z = some .obj → DR JT Γ T (RCB.rrS jr z n B c).1 := by
  have hup : ∀ {Γ : TEnv} {y : FVarId} {t : RTy}, Γ.find z = some .obj → Γ.find y = none →
      TEnv.find ((y, t) :: Γ) z = some .obj := fun h hy => (Ext.new hy _).up _ _ h
  induction hd with
  | ret Γ T x hx ht hp => intro _ _; rw [RCB.rrS]; exact .ret _ _ _ hx ht hp; all_goals simp
  | jmp Γ T j args xs ha hx ht hs => intro _ _; rw [RCB.rrS]; exact .jmp _ _ _ _ xs ha hx ht hs; all_goals simp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY hk ih =>
    intro B hzΓ
    rcases rrS_let jr z n B d k with h | ⟨ci, args, hval, hsz, htag, -, h⟩
    · rw [h]; exact .let _ _ _ _ t hsp hv hty hy hio hyt hvt hyY (ih (hup hzΓ hy))
    · rw [h]
      rw [hval] at hv hvt
      cases hv with
      | ctor0 _ _ _ hz => omega
      | ctor _ _ xs ha hx hl h1 h2 h3 h4 h5 =>
        have hxl : xs.length = n := by omega
        obtain ⟨g1, fd, g2⟩ := hR.reuse ci.cidx n htag hn (by omega)
        have ha' : (#[.fvar z] ++ args : Array (Arg .impure)).toList = (z :: xs).map Arg.fvar := by simp [ha]
        refine .let _ _ { d with value := _ } _ .obj g1
          (.call _ (#[.fvar z] ++ args) (z :: xs) fd _ [] ha' (fun x h => ?_) g2 (fun t ht => List.eq_of_mem_replicate ht)
            (by simp [hxl]) (by unfold pfT; rw [g2.1]; rfl) (by simp)) hty hy hio hyt (fun x h => ?_) (by simp [YOK]) hk
        · rcases List.mem_cons.1 h with rfl | h
          · exact hzΓ
          · exact hx x h
        · rw [show ({ d with value := _ } : LetDecl .impure).value = _ from rfl, letVars_reuse ha'] at h
          rcases List.mem_cons.1 h with rfl | h
          · exact hz
          · exact hvt x (by simp only [RC.letVars, argsVars_fvars ha]; exact h)
  | reset Γ T d k f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm _ ih =>
    intro B hzΓ
    rcases rrS_let jr z n B d k with h | ⟨ci, args, hv, -⟩
    · rw [h]; exact .reset _ _ _ _ f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm (ih (hup hzΓ hy))
    · rw [hval] at hv; cases hv
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY _ ih =>
    intro B hzΓ
    rcases rrS_let jr z n B d k with h | ⟨ci, args, hv, -⟩
    · rw [h]
      exact .reuse _ _ T₁ _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY (ih (hup hzΓ hy))
    · rw [hval] at hv; cases hv
  | casesO Γ T cs hx hxt ht _ ih =>
    intro B hzΓ; rw [rrS_cases]; exact DSynR.mapO hx hxt ht fun a ha => ih a ha hzΓ
  | casesS Γ T cs u hx hxt ht _ ih =>
    intro B hzΓ; rw [rrS_cases]; exact DSynR.mapS hx hxt ht fun a ha => ih a ha hzΓ
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT hdb _ ihb ihk =>
    intro B hzΓ
    obtain ⟨b, hb, e⟩ := rrS_jp jr z n B d k
    rw [e]
    refine DSynR.jpWith hps hpo hnd hpio hpn hpt hjt hj (by rw [usesJ_rrS]; exact hu) hsT ?_ (ihk hzΓ)
    rcases hb with ⟨-, rfl⟩ | ⟨-, rfl⟩
    case inr => exact hdb
    refine ihb ?_
    rw [tParams_find, if_neg fun h => by rw [hpn z h] at hzΓ; cases hzΓ]; exact hzΓ

/-! ## `tryReset` and `rrD` -/

theorem usesJ_tryReset (j z : FVarId) (n : Nat) (c : Code .impure) :
    usesJ j (RCB.tryReset false z n c rrd) = usesJ j c := by
  unfold RCB.tryReset
  split
  · exact usesJ_rrS _ j z n _ c
  · dsimp only
    split
    · simp only [Bool.false_eq_true, ite_false]
      rw [usesJ]; exact usesJ_rrS _ j _ n _ c
    · rfl

/-- **The reset is inserted** where `z` is in scope and its token variable is new. -/
theorem dsynR_tryReset (hR : RROK Pg sp tk io rrd) {z : FVarId} {n : Nat} (hz : tk z = false) (hn : 0 < n)
    {c : Code .impure} (hd : DR JT Γ T c) (hzΓ : Γ.find z = some .obj) (hw : Γ.find (tokN z) = none)
    (hb : tokN z ∉ binds c) : DR JT Γ T (RCB.tryReset false z n c rrd) := by
  unfold RCB.tryReset
  split
  · rename_i h; rw [h] at hR; exact dsynR_rrSd hR hz hn hd hzΓ
  · rename_i h
    rw [Bool.not_eq_true] at h
    rw [h] at hR
    dsimp only
    split
    · obtain ⟨g1, fd, g2⟩ := hR.reset rfl n hn
      have h := dsynR_rrS (jr := rrd.jp) hR (hR.tk z) hn hd (B := []) (fun _ => rfl) (Ext.new hw .obj) (by rw [TEnv.find_cons]; simp) hb (.refl _)
      rw [addJ_nil] at h
      exact .reset _ _ _ _ _ z n fd rfl g1 g2 rfl hzΓ hz hw (hR.io z) (hR.tk z) rfl (by simp) hn h
    · exact hd

/-- A token variable is bound by a reset, which reads the variable. -/
theorem fv_of_bindTok (htk : ∀ z, tk (tokN z) = true) {z : FVarId} {c : Code .impure} (hd : DR JT Γ T c) :
    Γ.find z ≠ none → tokN z ∈ binds c → ∀ J : FVarId → List FVarId, z ∈ RC.fv J c := by
  have hup : ∀ {Γ : TEnv} {y : FVarId} {t : RTy}, Γ.find z ≠ none → TEnv.find ((y, t) :: Γ) z ≠ none := by
    intro Γ y t h; rw [TEnv.find_cons]; split
    · simp
    · exact h
  have hne : ∀ {Γ : TEnv} {y : FVarId}, Γ.find z ≠ none → Γ.find y = none → z ≠ y := fun h h' e => h (e ▸ h')
  induction hd with
  | ret Γ T x | jmp Γ T j args xs =>
    intro _ h
    rw [binds] at h
    · cases h
    all_goals simp
  | «let» Γ T d k t _ _ _ hy _ hyt _ _ _ ih =>
    intro hzΓ h J
    rw [binds] at h
    rcases List.mem_cons.1 h with h | h
    · rw [← h, htk] at hyt; cases hyt
    · exact mem_fv_let.2 (.inr ⟨ih (hup hzΓ) h J, hne hzΓ hy⟩)
  | reset Γ T d k f x n fd hval _ _ _ _ _ hy _ _ hyn _ _ _ ih =>
    intro hzΓ h J
    rw [binds] at h
    rcases List.mem_cons.1 h with h | h
    · refine mem_fv_let.2 (.inl ?_)
      rw [hyn] at h
      rw [tokN_inj h, hval]
      exact (letVars_reuse (f := f) (args := #[.fvar x]) (xs := [x]) rfl) ▸ List.mem_singleton.2 rfl
    · exact mem_fv_let.2 (.inr ⟨ih (hup hzΓ) h J, hne hzΓ hy⟩)
  | reuse Γ T T' d k f args w ys t fd ps _ _ _ _ _ _ _ _ _ _ hy _ hyt _ _ ih =>
    intro hzΓ h J
    rw [binds] at h
    rcases List.mem_cons.1 h with h | h
    · rw [← h, htk] at hyt; cases hyt
    · exact mem_fv_let.2 (.inr ⟨ih (hup hzΓ) h J, hne hzΓ hy⟩)
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs w _ _ _ _ ih =>
    intro hzΓ h J
    obtain ⟨a, ha, h⟩ := mem_binds_cases.1 h
    exact mem_fv_cases.2 (.inr ⟨a, ha, ih a ha hzΓ h J⟩)
  | jp Γ T d k ps _ _ _ _ hpn hpt _ hjt hj hu _ _ hdk ihb ihk =>
    intro hzΓ h J
    rw [binds] at h
    rw [fv_jp]
    have hzp : z ∉ jpParams d := fun e => hzΓ (hpn z e)
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h | h
    · rw [← h, htk] at hjt; cases hjt
    · have := hpt _ h; rw [htk] at this; cases this
    · refine fv_usesR hdk _ d.fvarId z hu ?_ hzΓ
      rw [if_pos (by simp)]
      refine mem_bodyFV.2 ⟨ihb ?_ h J, hzp⟩
      rw [tParams_find]; simp [hzp, hzΓ]
    · exact ihk hzΓ h _

theorem usesJ_rrD (j z : FVarId) (n : Nat) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    usesJ j (RCB.rrD false z n J rrd c) = usesJ j c
  | J, .let d k => by
    rw [RCB.rrD]
    split
    · rfl
    · split
      · rw [usesJ, usesJ, usesJ_rrD j z n J k]
      · exact usesJ_tryReset j z n _
  | J, .jp d k => by
    rw [RCB.rrD]
    dsimp only
    split
    · split
      · rw [usesJ, usesJ, funWith_fvarId, RCPass.funWith_value, usesJ_rrD j z n J d.value, usesJ_rrD j z n _ k]
      · rfl
    · split
      · rw [usesJ, usesJ, usesJ_rrD j z n _ k]
      · exact usesJ_tryReset j z n _
  | J, .cases cs => by
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n J rrd a.getCode]
      exact usesJ_mapAlts fun a ha => usesJ_rrD j z n J a.getCode
    · exact usesJ_tryReset j z n _
  | J, .jmp _ _ => by grind [RCB.rrD, usesJ_tryReset]
  | J, .return _ => by grind [RCB.rrD, usesJ_tryReset]
  | J, .unreach _ => by grind [RCB.rrD, usesJ_tryReset]
  | J, .uset .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .sset .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .inc .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .dec .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .oset .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .setTag .. => by grind [RCB.rrD, usesJ_tryReset]
  | J, .del .. => by grind [RCB.rrD, usesJ_tryReset]
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- **`rrD` keeps typed code typed.** -/
theorem dsynR_rrD (hR : RROK Pg sp tk io rrd) {z : FVarId} {n : Nat} (hz : tk z = false) (hn : 0 < n)
    {c : Code .impure} (hd : DR JT Γ T c) : ∀ (J : FVarId → List FVarId), Γ.find z = some .obj →
    Γ.find (tokN z) = none → DR JT Γ T (RCB.rrD false z n J rrd c) := by
  have hup : ∀ {Γ : TEnv} {y : FVarId} {t : RTy}, Γ.find z = some .obj → Γ.find y = none →
      TEnv.find ((y, t) :: Γ) z = some .obj := fun h hy => (Ext.new hy _).up _ _ h
  have hno : ∀ {Γ : TEnv} {y : FVarId} {t : RTy}, Γ.find (tokN z) = none → y ≠ tokN z →
      TEnv.find ((y, t) :: Γ) (tokN z) = none := by
    intro Γ y t h hne
    rw [TEnv.find_cons]
    have : (y == tokN z) = false := by simpa using hne
    rw [this]; exact h
  have tok : ∀ {y : FVarId}, tk y = false → y ≠ tokN z := by
    rintro y h rfl; rw [hR.tk] at h; cases h
  have tr : ∀ {JT : JTok} {Γ : TEnv} {T : List (FVarId × Nat)} {c : Code .impure} {J : FVarId → List FVarId}, DR JT Γ T c →
      Γ.find z = some .obj → Γ.find (tokN z) = none → z ∉ RC.fv J c → DR JT Γ T (RCB.tryReset false z n c rrd) :=
    fun hd h1 h2 h3 => dsynR_tryReset hR hz hn hd h1 h2 fun h =>
      h3 (fv_of_bindTok hR.tk hd (by rw [h1]; simp) h _)
  induction hd with
  | ret Γ T x hx ht hp =>
    intro J h1 h2
    rw [RCB.rrD]
    · split
      · exact .ret _ _ _ hx ht hp
      · rename_i h; exact tr (.ret _ _ _ hx ht hp) h1 h2 (by simpa using h)
    all_goals simp
  | jmp Γ T j args xs ha hx ht hs =>
    intro J h1 h2
    rw [RCB.rrD]
    · split
      · exact .jmp _ _ _ _ xs ha hx ht hs
      · rename_i h; exact tr (.jmp _ _ _ _ xs ha hx ht hs) h1 h2 (by simpa using h)
    all_goals simp
  | «let» Γ T d k t hsp hv hty hy hio hyt hvt hyY hk ih =>
    intro J h1 h2
    have hd := DSynR.let _ _ _ _ t hsp hv hty hy hio hyt hvt hyY hk
    rw [RCB.rrD]
    split
    · exact hd
    · split
      · exact .let _ _ _ _ t hsp hv hty hy hio hyt hvt hyY (ih J (hup h1 hy) (hno h2 (tok hyt)))
      · rename_i h
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at h
        exact tr hd h1 h2 fun h' => (mem_fv_let.1 h').elim h.1 fun h' => h.2 h'.1
  | reset Γ T d k f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm hk ih =>
    intro J h1 h2
    have hd := DSynR.reset _ _ _ _ f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm hk
    rw [RCB.rrD]
    split
    · exact hd
    · rename_i htake
      have hne : d.fvarId ≠ tokN z := by
        intro e
        rw [hyn] at e
        refine htake ?_
        rw [hval, hR.resetI f m hsp, tokN_inj e]
        simp only [RCB.takes, RCB.resetName]
        change (z == z) = true
        simp
      split
      · exact .reset _ _ _ _ f x m fd hval hsp hs hty hx hxt hy hio hyt hyn hyY hm (ih J (hup h1 hy) (hno h2 hne))
      · rename_i h
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at h
        exact tr hd h1 h2 fun h' => (mem_fv_let.1 h').elim h.1 fun h' => h.2 h'.1
  | reuse Γ T T₁ d k f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY hk ih =>
    intro J h1 h2
    have hd :=
      DSynR.reuse _ _ T₁ _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY hk
    rw [RCB.rrD]
    split
    · exact hd
    · split
      · exact .reuse _ _ T₁ _ _ f args w₀ ys t fd ps hval hsp hs hps hl ha hty hx hyst hT₁ hy hio hyt hyY
          (ih J (hup h1 hy) (hno h2 (tok hyt)))
      · rename_i h
        simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at h
        exact tr hd h1 h2 fun h' => (mem_fv_let.1 h').elim h.1 fun h' => h.2 h'.1
  | casesO Γ T cs hx hxt ht hk ih =>
    intro J h1 h2
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n J rrd a.getCode]
      exact DSynR.mapO hx hxt ht fun a ha => ih a ha J h1 h2
    · rename_i h
      exact tr (.casesO _ _ _ hx hxt ht hk) h1 h2 (by simpa using fun h' => h (Bool.or_eq_true_iff.2 (.inr h')))
  | casesS Γ T cs u hx hxt ht hk ih =>
    intro J h1 h2
    rw [RCB.rrD]
    split
    · rw [mapAlts_attach fun a => RCB.rrD false z n J rrd a.getCode]
      exact DSynR.mapS hx hxt ht fun a ha => ih a ha J h1 h2
    · rename_i h
      exact tr (.casesS _ _ _ u hx hxt ht hk) h1 h2 (by simpa using fun h' => h (Bool.or_eq_true_iff.2 (.inr h')))
  | jp Γ T d k ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT hdb hdk ihb ihk =>
    intro J h1 h2
    have hzp : z ∉ jpParams d := fun h => by rw [hpn z h] at h1; cases h1
    have hwp : tokN z ∉ jpParams d := fun h => by have := hpt _ h; rw [hR.tk] at this; cases this
    rw [RCB.rrD]
    dsimp only
    split
    · split
      · exact DSynR.jpWith hps hpo hnd hpio hpn hpt hjt hj (by rw [usesJ_rrD]; exact hu) hsT
          (ihb _ (by rw [tParams_find, if_neg hzp]; exact h1) (by rw [tParams_find, if_neg hwp]; exact h2)) (ihk _ h1 h2)
      · exact .jp _ _ _ _ ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT hdb hdk
    · split
      · exact .jp _ _ _ _ ps hps hpo hnd hpio hpn hpt hpY hjt hj (by rw [usesJ_rrD]; exact hu) hsT hdb (ihk _ h1 h2)
      · rename_i h
        replace h := fun h' => h (Bool.or_eq_true_iff.2 (.inr h'))
        refine tr (J := J) (.jp _ _ _ _ ps hps hpo hnd hpio hpn hpt hpY hjt hj hu hsT hdb hdk) h1 h2 fun h' => h ?_
        rw [fv_jp] at h'
        exact List.contains_iff_mem.2 h'

/-! ## `rrCode` -/

/-- The code of an alternative after the pass. -/
def rrAlt (isObj : FVarId → Bool) (J : FVarId → List FVarId) (rrd : RCB.RMode) (x : FVarId) (a : Alt .impure) :
    Code .impure :=
  let c := RCB.rrCode false isObj J rrd a.getCode
  match RCB.altObjSize a with
  | some n => if isObj x then RCB.rrD false x n J rrd c else c
  | none => c

theorem rrCode_cases (isObj : FVarId → Bool) (J : FVarId → List FVarId) (cs : Cases .impure) :
    RCB.rrCode false isObj J rrd (.cases cs) = .cases (mapAlts (rrAlt isObj J rrd cs.discr) cs) := by
  rw [RCB.rrCode, ← mapAlts_attach]
  rfl

theorem usesJ_rrCode (isObj : FVarId → Bool) (j : FVarId) : ∀ (J : FVarId → List FVarId) (c : Code .impure),
    usesJ j (RCB.rrCode false isObj J rrd c) = usesJ j c
  | J, .let d k => by rw [RCB.rrCode, usesJ, usesJ, usesJ_rrCode isObj j J k]
  | J, .jp d k => by
    rw [RCB.rrCode]
    dsimp only
    have e1 : ∀ b, (RC.funWith d b).fvarId = d.fvarId := fun b => by cases d; rfl
    have e2 : ∀ b, (RC.funWith d b).value = b := fun b => by cases d; rfl
    rw [usesJ, usesJ, e1, e2, usesJ_rrCode isObj j J d.value, usesJ_rrCode isObj j _ k]
  | J, .cases cs => by
    rw [rrCode_cases]
    refine usesJ_mapAlts fun a ha => ?_
    unfold rrAlt
    dsimp only
    split
    · split
      · rw [usesJ_rrD, usesJ_rrCode isObj j J a.getCode]
      · exact usesJ_rrCode isObj j J a.getCode
    · exact usesJ_rrCode isObj j J a.getCode
  | J, .uset x i y k h => by rw [RCB.rrCode, usesJ, usesJ] <;> simp
  | J, .sset x i off y ty k h => by rw [RCB.rrCode, usesJ, usesJ] <;> simp
  | J, .jmp _ _ => by rw [RCB.rrCode] <;> simp
  | J, .return _ => by rw [RCB.rrCode] <;> simp
  | J, .unreach _ => by rw [RCB.rrCode] <;> simp
  | J, .inc .. => by rw [RCB.rrCode] <;> simp
  | J, .dec .. => by rw [RCB.rrCode] <;> simp
  | J, .oset .. => by rw [RCB.rrCode] <;> simp
  | J, .setTag .. => by rw [RCB.rrCode] <;> simp
  | J, .del .. => by rw [RCB.rrCode] <;> simp
  | _, .fun _ _ h => by cases h
termination_by _ c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf; omega)
    | (simp_wf; cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem (Array.mem_toList_iff.1 ha); have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)

/-- The variables of a typed value are in scope. -/
theorem LetOK.scope {pf : Name → Option (List Bool)} {v : LetValue .impure} {t : RTy}
    (h : LetOK Pg pf Cs Bs Γ v t) : ∀ x ∈ RC.letVars v, Γ.find x ≠ none := by
  have some_ne : ∀ {x : FVarId} {t : RTy}, Γ.find x = some t → Γ.find x ≠ none := fun h => by rw [h]; simp
  intro x hx
  cases h with
  | oproj i y hy => rw [RC.letVars, List.mem_singleton] at hx; exact some_ne (hx ▸ hy)
  | ctor ci args xs ha h => exact some_ne (h x (argsVars_fvar ha hx))
  | ctor0 ci args ha =>
    simp only [RC.letVars, RC.argsVars, ha, List.flatMap_nil] at hx; cases hx
  | erased => simp [RC.letVars] at hx
  | lit n => simp [RC.letVars] at hx
  | slit l => simp [RC.letVars] at hx
  | call f args xs fd ps fl ha h => exact some_ne (h x (argsVars_fvar ha hx))
  | prim f args xs ps _ ha _ h => exact mem_of_map_find h x (argsVars_fvar ha hx)
  | pap g args xs fd ps ha h => exact some_ne (h x (argsVars_fvar ha hx))
  | app g y hg hy =>
    simp only [RC.letVars, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact some_ne hg
    · exact some_ne ((List.mem_singleton.1 (argsVars_fvar (xs := [y]) rfl hx)) ▸ hy)

/-- **The reset/reuse pass maps the source fragment to typed code with token variables.** -/
theorem dsynR_rrCode (hR : RROK Pg sp tk io rrd) {isObj : FVarId → Bool} {c : Code .impure}
    (hd : DSynP Pg io (pfT Pg) Cs Bs Γ c) : ∀ (J : FVarId → List FVarId),
    (∀ x, Γ.find x ≠ none → tk x = false) → (∀ x w, Γ.find x = some (.u w) → isObj x = false) →
    (∀ y ∈ binds c, tk y = false ∧ (io y = false → isObj y = false)) → (∀ f ∈ RCB.callees c, sp f = none) →
    DR (fun _ => []) Γ [] (RCB.rrCode false isObj J rrd c) := by
  have some_ne : ∀ {Γ : TEnv} {x : FVarId} {t : RTy}, Γ.find x = some t → Γ.find x ≠ none :=
    fun h => by rw [h]; simp
  have hno : ∀ {Γ : TEnv}, (∀ x, Γ.find x ≠ none → tk x = false) → ∀ z, Γ.find (tokN z) = none := by
    intro Γ h z
    cases hf : Γ.find (tokN z) with
    | none => rfl
    | some t => have := h _ (some_ne hf); rw [hR.tk] at this; cases this
  induction hd with
  | ret Γ x hx => intro J h1 _ _ _; rw [RCB.rrCode]; exact .ret _ _ _ hx (h1 x (some_ne hx)) (by simp); all_goals simp
  | jmp Γ j args xs ha hx =>
    intro J h1 _ _ _; rw [RCB.rrCode]; exact .jmp _ _ _ _ xs ha hx (fun x h => h1 x (some_ne (hx x h))) (.refl _); all_goals simp
  | «let» Γ d k t hv hty hy hio _ ih =>
    intro J h1 h2 h3 h4
    rw [binds] at h3
    rw [RCB.callees] at h4
    obtain ⟨ht, ho⟩ := h3 _ List.mem_cons_self
    rw [RCB.rrCode]
    refine .let _ _ _ _ t ?_ hv hty hy hio ht (fun x hx => h1 x (LetOK.scope hv x hx)) (YOK_nil _ _)
      (ih J (fun x hx => ?_) (fun x w hx => ?_) (fun y h => h3 y (List.mem_cons_of_mem _ h))
        fun f h => h4 f (List.mem_append_right _ h))
    · cases hv' : d.value with
      | fap f args _ => exact h4 f (List.mem_append_left _ (by rw [hv']; exact List.mem_singleton.2 rfl))
      | _ => rfl
    · by_cases e : d.fvarId = x
      · exact e ▸ ht
      · refine h1 x fun h => hx ?_
        rw [TEnv.find_cons, if_neg (by simpa using e)]; exact h
    · rw [TEnv.find_cons] at hx
      split at hx
      · rename_i e
        obtain rfl : t = .u w := by simpa using hx
        rw [← show d.fvarId = x by simpa using e]
        exact ho (by rw [hio]; rfl)
      · exact h2 x w hx
  | casesO Γ cs hx ht _ ih =>
    intro J h1 h2 h3 h4
    rw [rrCode_cases]
    refine DSynR.mapO hx (h1 _ (some_ne hx)) ht fun a ha => ?_
    have hk := ih a ha J h1 h2 (fun y h => h3 y (mem_binds_cases.2 ⟨a, ha, h⟩)) fun f h => h4 f (by
      rw [RCB.callees]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩)
    unfold rrAlt
    dsimp only
    split
    · rename_i n hn
      split
      · refine dsynR_rrD hR (h1 _ (some_ne hx)) ?_ hk J hx (hno h1 _)
        unfold RCB.altObjSize at hn
        split at hn
        · split at hn
          · rename_i h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            cases hn; exact h.1.1.1
          · cases hn
        · cases hn
      · exact hk
    · exact hk
  | casesS Γ cs w hx ht _ ih =>
    intro J h1 h2 h3 h4
    rw [rrCode_cases]
    refine DSynR.mapS hx (h1 _ (some_ne hx)) ht fun a ha => ?_
    have hk := ih a ha J h1 h2 (fun y h => h3 y (mem_binds_cases.2 ⟨a, ha, h⟩)) fun f h => h4 f (by
      rw [RCB.callees]
      exact List.mem_flatMap.2 ⟨⟨a, Array.mem_toList_iff.1 ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), h⟩)
    unfold rrAlt
    dsimp only
    split
    · rw [h2 _ w hx]; exact hk
    · exact hk
  | jp Γ d k ps hps hpo hnd hpio hpn hj hu _ _ ihb ihk =>
    intro J h1 h2 h3 h4
    rw [binds] at h3
    rw [RCB.callees] at h4
    have hpt : ∀ p ∈ jpParams d, tk p = false := fun p hp =>
      (h3 p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))).1
    rw [RCB.rrCode]
    dsimp only
    have hup : upJ (fun _ => []) d.fvarId [] = fun _ => [] := by funext j; simp [upJ]
    refine DSynR.jpWith (Tb := []) hps hpo hnd hpio hpn hpt (h3 _ List.mem_cons_self).1 hj
      (by rw [usesJ_rrCode]; exact hu) (.refl _) ?_ (hup.symm ▸ ihk _ h1 h2
        (fun y h => h3 y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h))))
        fun f h => h4 f (List.mem_append_right _ h))
    refine ihb J (fun x hx => ?_) (fun x w hx => ?_)
      (fun y h => h3 y (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h))))
      fun f h => h4 f (List.mem_append_left _ h)
    · by_cases e : x ∈ jpParams d
      · exact hpt x e
      · refine h1 x fun h => hx ?_
        rw [tParams_find, if_neg (by simpa using e)]; exact h
    · rw [tParams_find] at hx
      split at hx
      · cases hx
      · exact h2 x w hx

end PureVeir.Proof.RcMain.Gate
