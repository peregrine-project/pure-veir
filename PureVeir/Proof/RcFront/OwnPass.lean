module

public import PureVeir.Proof.RcFront.OwnN
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The output of the pass is in `OSynN`

The invariant, in step with the pass `RCB.rcCodeB C Δ c`: each variable of `Δ` is in the list `O` of the check, each
variable of `C.bor` is in the list `Y` of borrowed variables, and each live object variable of `c` is in `Δ` or in
`C.bor`. So each object argument of a builtin is readable, since it is live before the call.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcBig (tagNB altNB altNB_let altNB_jp altNB_cases tagsNB tagsNB_sound)
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK JCtx ctxK OSyn ownB ownB_sound
  flagsB)

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId}

theorem mem_of_count {x : FVarId} {l : List FVarId} (h : 1 ≤ List.count x l) : x ∈ l :=
  List.count_pos_iff.1 h

theorem count_of_mem {x : FVarId} {l : List FVarId} (h : x ∈ l) : 1 ≤ List.count x l :=
  List.count_pos_iff.2 h

/-- The increments of the pass before a `let`. -/
def preB (Δ Lk bu bor cons : List FVarId) (x : FVarId) : Option (FVarId × Nat) :=
  if Δ.contains x then
    some (x, RC.count cons x + (if Lk.contains x || bu.contains x then 1 else 0) - 1)
  else if bor.contains x then some (x, RC.count cons x) else none

theorem preB_eq (Δ Lk bu bor cons : List FVarId) : ∀ x p, preB Δ Lk bu bor cons x = some p → p.1 = x := by
  intro x p h
  unfold preB at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h

/-- **The output of the pass at a `let`**, when the code after it is checked by `hk`. -/
theorem osynN_let {C : RC.Ctx} {K : JCtx} {Γ : TEnv} {O V : List FVarId} {σ δ : Nat} {d : LetDecl .impure}
    {t : RTy} {Δ Lk bu bor : List FVarId} {isProj yOwned : Bool} {kk : Code .impure} {D : FVarId → Bool}
    (hi : C.init = true) (hio : C.isObj d.fvarId = (t == .obj)) (hty : rtyOf d.type = .ok t)
    (hΓ : ∀ x, Γ.find x = some .obj → C.isObj x = true)
    (hp : ∀ f fd, Pg.decl? f = some fd → C.params f = some (F f)) (hp0 : ∀ f, Pg.decl? f = none → C.params f = none)
    (hbor : ∀ x ∈ bor, x ∈ Y)
    (hrd : ∀ x ∈ RC.letVars d.value, Γ.find x = some .obj → x ∈ Δ ∨ x ∈ bor)
    (hΔ : ∀ x ∈ Δ, x ∈ O) (hpr : isProj = false → ∀ i x, d.value ≠ .oproj i x)
    (hyo : yOwned = true → C.isObj d.fvarId = true ∧ Lk.contains d.fvarId = true)
    (h : ownB Pg F Cs Bs Y K Γ O V σ δ
      (RC.incs ((RC.consumed C d.value).eraseDups.filterMap (preB Δ Lk bu bor (RC.consumed C d.value)))
        (.let d (RC.initAfter C d.fvarId d.value
          (if C.isObj d.fvarId && !Lk.contains d.fvarId && !isProj then
            RC.mkDec d.fvarId (RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)
          else if isProj && yOwned then
            RC.mkInc d.fvarId 1 (RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)
          else RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)))) = true)
    (hk : ∀ O₁ V₁ σ₁ δ₁, (∀ x ∈ (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [d.fvarId] else []), x ∈ O₁) →
      ownB Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O₁ V₁ σ₁ δ₁ kk = true →
      OSynN Pg F Cs Bs Y K ((d.fvarId, t) :: Γ) O₁ V₁ σ₁ δ₁ kk) :
    OSynN Pg F Cs Bs Y K Γ O V σ δ
      (RC.incs ((RC.consumed C d.value).eraseDups.filterMap (preB Δ Lk bu bor (RC.consumed C d.value)))
        (.let d (RC.initAfter C d.fvarId d.value
          (if C.isObj d.fvarId && !Lk.contains d.fvarId && !isProj then
            RC.mkDec d.fvarId (RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)
          else if isProj && yOwned then
            RC.mkInc d.fvarId 1 (RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)
          else RC.decs (Δ.filter fun x => !(Lk.contains x) && D x) kk)))) := by
  refine osynN_incs _ O δ h fun O₁ δ₁ hc h1 => ?_
  obtain ⟨t', O', V', a, k', hv, hty', hyΓ, hyO, hyV, hst, hδ, hk', h2⟩ := ownB_let h1
  obtain rfl : t' = t := by rw [hty] at hty'; cases hty'; rfl
  rw [initAfter_eq hi hio hv] at hk' ⊢
  have e := initK_inj hk'
  subst e
  have hO1 : ∀ x ∈ Δ, x ∈ O₁ := fun x hx => mem_of_count (by
    have := count_of_mem (hΔ x hx); rw [hc x]; omega)
  have hyΔ : d.fvarId ∉ Δ := fun h => hyO (hO1 _ h)
  refine .let K Γ O₁ V O' V' σ δ₁ a d _ t' hv hty hyΓ hyO hyV ?_ hst hδ ?_
  · intro f args hfa _ x hx hxo
    have := hrd x (by rw [hfa]; exact hx) hxo
    simp only [rdB, Bool.or_eq_true, List.contains_iff_mem]
    rcases this with h | h
    · exact .inl (.inl (hO1 x h))
    · exact .inr (hbor x h)
  · have keep : ∀ x ∈ Δ, x ∈ Lk → x ∈ O' := by
      intro x hx hl
      have hne : x ≠ d.fvarId := fun e => hyΔ (e ▸ hx)
      have h3 := stepO_count hΓ hp hp0 hv hst hne
      have h4 := hc x
      have h5 := count_of_mem (hΔ x hx)
      rw [count_incsList_filterMapB x _ (preB_eq _ _ _ _ _) (nodup_eraseDups' _)] at h4
      have ec : RC.count (RC.consumed C d.value) x = List.count x (RC.consumed C d.value) := rfl
      by_cases hxc : x ∈ RC.consumed C d.value
      · have hxc' : x ∈ (RC.consumed C d.value).eraseDups := List.mem_eraseDups.2 hxc
        have e1 : preB Δ Lk bu bor (RC.consumed C d.value) x =
            some (x, List.count x (RC.consumed C d.value) + 1 - 1) := by
          simp only [preB, List.contains_iff_mem.2 hx, List.contains_iff_mem.2 hl, Bool.true_or, ite_true, ec]
        rw [if_pos hxc', e1] at h4
        simp only [Option.map_some, Option.getD_some] at h4
        exact mem_of_count (by omega)
      · have h6 : List.count x (RC.consumed C d.value) = 0 := List.count_eq_zero.2 hxc
        exact mem_of_count (by omega)
    have hdead : ∀ x, x ∈ Lk → x ∉ Δ.filter fun x => !(Lk.contains x) && D x := by
      intro x hl hx
      have := (List.mem_filter.1 hx).2
      simp [hl] at this
    have hmem : ∀ x, x ∈ (Δ.filter fun x => Lk.contains x) ++ (if yOwned then [d.fvarId] else []) →
        (x ∈ Δ ∧ x ∈ Lk ∧ x ≠ d.fvarId) ∨ (x = d.fvarId ∧ yOwned = true) := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
        exact .inl ⟨h1, List.contains_iff_mem.1 h2, fun e => hyΔ (e ▸ h1)⟩
      · split at hx
        · exact .inr ⟨List.mem_singleton.1 hx, ‹_›⟩
        · cases hx
    by_cases c1 : (C.isObj d.fvarId && !Lk.contains d.fvarId && !isProj) = true
    · rw [if_pos c1] at h2 ⊢
      refine osynN_decs (d.fvarId :: Δ.filter fun x => !(Lk.contains x) && D x) O' V' _ h2
        fun O₂ V₂ σ₂ hc2 h3 => hk _ _ _ _ (fun x hx => ?_) h3
      rcases hmem x hx with ⟨h4, h5, h6⟩ | ⟨rfl, h4⟩
      · refine mem_of_count ?_
        rw [hc2 x (by simp only [List.mem_cons, not_or]; exact ⟨h6, hdead x h5⟩)]
        exact count_of_mem (keep x h4 h5)
      · rw [(hyo h4).2] at c1; simp at c1
    · rw [if_neg c1] at h2 ⊢
      by_cases c2 : (isProj && yOwned) = true
      · rw [if_pos c2] at h2 ⊢
        refine osynN_incs [(d.fvarId, 1)] O' _ h2 fun O₂ δ₂ hc2 h3 =>
          osynN_decs _ O₂ V' _ h3 fun O₃ V₃ σ₃ hc3 h4 => hk _ _ _ _ (fun x hx => ?_) h4
        rcases hmem x hx with ⟨h5, h6, h7⟩ | ⟨rfl, h5⟩
        · refine mem_of_count ?_
          rw [hc3 x (hdead x h6), hc2 x]
          have := count_of_mem (keep x h5 h6); omega
        · refine mem_of_count ?_
          rw [hc3 _ (fun h => hyΔ (List.mem_filter.1 h).1), hc2]
          simp [incsList]
      · rw [if_neg c2] at h2 ⊢
        refine osynN_decs _ O' V' _ h2 fun O₃ V₃ σ₃ hc3 h4 => hk _ _ _ _ (fun x hx => ?_) h4
        rcases hmem x hx with ⟨h5, h6, h7⟩ | ⟨rfl, h5⟩
        · refine mem_of_count ?_
          rw [hc3 x (hdead x h6)]
          exact count_of_mem (keep x h5 h6)
        · refine mem_of_count ?_
          rw [hc3 _ (fun h => hyΔ (List.mem_filter.1 h).1)]
          have hnp : isProj = false := by
            cases isProj with
            | false => rfl
            | true => simp [h5] at c2
          have hto : t' = .obj := by
            have := (hyo h5).1
            rw [hio] at this
            cases t' with
            | obj => rfl
            | u w =>
              have h0 : (RTy.u w == RTy.obj) = false := rfl
              rw [h0] at this; cases this
          exact count_of_mem (stepO_res hv hst hto (hpr hnp))

/-- The output of the pass at a `let`, with the two tests on the value named. -/
theorem rcCodeB_let (C : RCB.CtxB) (Δ : List FVarId) (d : LetDecl .impure) (k : Code .impure) :
    ∃ isProj yBor : Bool, (isProj = false → ∀ i x, d.value ≠ .oproj i x) ∧
      (yBor = true → C.isObj d.fvarId = true ∧ ∃ i x, d.value = .oproj i x ∧ x ∈ C.bor) ∧
      RCB.rcCodeB C Δ (.let d k) =
        RC.incs ((RC.consumed C.toCtx d.value).eraseDups.filterMap
          (preB Δ (RC.live C.toCtx k) (RCB.borUses C d.value) C.bor (RC.consumed C.toCtx d.value)))
          (.let d (RC.initAfter C.toCtx d.fvarId d.value
            (if C.isObj d.fvarId && !(RC.live C.toCtx k).contains d.fvarId && !isProj then
              RC.mkDec d.fvarId (RC.decs (Δ.filter fun x => !((RC.live C.toCtx k).contains x) &&
                (!((RC.consumed C.toCtx d.value).eraseDups.contains x) || (RCB.borUses C d.value).contains x))
                (RCB.rcCodeB (if yBor then { C with bor := d.fvarId :: C.bor } else C)
                  ((Δ.filter fun x => (RC.live C.toCtx k).contains x) ++
                    (if C.isObj d.fvarId && (RC.live C.toCtx k).contains d.fvarId && !yBor then [d.fvarId] else [])) k))
            else if isProj && (C.isObj d.fvarId && (RC.live C.toCtx k).contains d.fvarId && !yBor) then
              RC.mkInc d.fvarId 1 (RC.decs (Δ.filter fun x => !((RC.live C.toCtx k).contains x) &&
                (!((RC.consumed C.toCtx d.value).eraseDups.contains x) || (RCB.borUses C d.value).contains x))
                (RCB.rcCodeB (if yBor then { C with bor := d.fvarId :: C.bor } else C)
                  ((Δ.filter fun x => (RC.live C.toCtx k).contains x) ++
                    (if C.isObj d.fvarId && (RC.live C.toCtx k).contains d.fvarId && !yBor then [d.fvarId] else [])) k))
            else RC.decs (Δ.filter fun x => !((RC.live C.toCtx k).contains x) &&
                (!((RC.consumed C.toCtx d.value).eraseDups.contains x) || (RCB.borUses C d.value).contains x))
                (RCB.rcCodeB (if yBor then { C with bor := d.fvarId :: C.bor } else C)
                  ((Δ.filter fun x => (RC.live C.toCtx k).contains x) ++
                    (if C.isObj d.fvarId && (RC.live C.toCtx k).contains d.fvarId && !yBor then [d.fvarId] else [])) k)))) := by
  refine ⟨match d.value with | .oproj .. => true | _ => false,
    C.projB && C.isObj d.fvarId && match d.value with
      | .oproj _ x _ => C.bor.contains x
      | _ => false, ?_, ?_, ?_⟩
  · intro h i x e
    rw [e] at h; cases h
  · intro h
    simp only [Bool.and_eq_true] at h
    refine ⟨h.1.2, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i i x _ hv
      exact ⟨i, x, hv, List.contains_iff_mem.1 h2⟩
    · cases h2
  · rw [RCB.rcCodeB] <;> rfl

theorem jpFV_cons (C : RC.Ctx) (i j : FVarId) (fl : List Bool) (own : List FVarId) :
    ({ C with jps := (i, fl, own) :: C.jps } : RC.Ctx).jpFV j = if i == j then own else C.jpFV j := by
  unfold RC.Ctx.jpFV
  simp only [List.find?_cons]
  cases i == j <;> rfl

theorem ctorTag_altWith (a : Alt .impure) (c : Code .impure) : ctorTag? (RC.altWith a c) = ctorTag? a := by
  cases a <;> rfl

theorem tagNB_altWith (a : Alt .impure) (c : Code .impure) : tagNB (RC.altWith a c) = tagNB a := by
  unfold tagNB; rw [ctorTag_altWith]

/-- The end of a block: no builtin is called there. -/
theorem osynN_settle {C : RCB.CtxB} {Δ need : List FVarId} {K : JCtx} {Γ : TEnv} {O V : List FVarId} {σ δ : Nat}
    {k : Code .impure} (hk : ∀ O V σ δ, ownB Pg F Cs Bs Y K Γ O V σ δ k = true → OSynN Pg F Cs Bs Y K Γ O V σ δ k)
    (h : ownB Pg F Cs Bs Y K Γ O V σ δ (RCB.settleB C Δ need k) = true) :
    OSynN Pg F Cs Bs Y K Γ O V σ δ (RCB.settleB C Δ need k) := by
  unfold RCB.settleB at h ⊢
  exact osynN_decs _ _ _ _ h fun _ _ _ _ h1 => osynN_incs _ _ _ h1 fun _ _ _ h2 =>
    osynN_incs _ _ _ h2 fun _ _ _ h3 => hk _ _ _ _ h3

/-- **The output of the pass on code of the fragment is in `OSynN`, when it passes the ownership check.** -/
theorem osynN_pass {Ps : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)} {Γ : TEnv} {c : Code .impure}
    (hd : DSynP Ps io pf Cs Bs Γ c) :
    ∀ (C : RCB.CtxB) (Δ : List FVarId) (K : JCtx) (O V : List FVarId) (σ δ : Nat), C.isObj = io → C.init = true →
      (∀ f fd, Pg.decl? f = some fd → C.params f = some (F f)) → (∀ f, Pg.decl? f = none → C.params f = none) →
      (∀ x, Γ.find x = some .obj → io x = true) → (∀ x ∈ C.bor, x ∈ Y) →
      (∀ e ∈ RCB.projs c, e.2 ∈ Y → e.1 ∈ Y) → altNB c = true →
      (∀ x ∈ RC.live C.toCtx c, Γ.find x = some .obj → x ∈ Δ ∨ x ∈ C.bor) → (∀ x ∈ Δ, x ∈ O) →
      (∀ j, ∀ x ∈ C.jpFV j, x ∈ (ctxK K).jpFV j) →
      ownB Pg F Cs Bs Y K Γ O V σ δ (RCB.rcCodeB C Δ c) = true →
      OSynN Pg F Cs Bs Y K Γ O V σ δ (RCB.rcCodeB C Δ c) := by
  induction hd with
  | ret Γ x hx =>
    intro C Δ K O V σ δ _ _ _ _ _ _ _ _ _ _ _ h
    rw [RCB.rcCodeB] at h ⊢
    refine osynN_settle (fun O V σ δ h => ?_) h
    have := ownB_sound _ _ _ _ _ _ _ h
    cases this
    exact .ret _ _ _ _ _ _ hx
  | jmp Γ j args xs ha hx =>
    intro C Δ K O V σ δ _ _ _ _ _ _ _ _ _ _ _ h
    rw [RCB.rcCodeB] at h ⊢
    refine osynN_settle (fun O V σ δ h => ?_) h
    have := ownB_sound _ _ _ _ _ _ _ h
    cases this with
    | jmp _ _ _ _ _ _ _ _ xs h1 h2 h3 h4 => exact .jmp _ _ _ _ _ _ _ _ xs h1 h2 h3 h4
  | «let» Γ d k t hv hty hy hio _ ih =>
    intro C Δ K O V σ δ hC hi hp hp0 hΓ hbor hpj hnb hlive hΔ hJ h
    obtain ⟨isProj, yBor, h1, h2, h3⟩ := rcCodeB_let C Δ d k
    rw [h3] at h ⊢
    have eC : (if yBor then { C with bor := d.fvarId :: C.bor } else C : RCB.CtxB).toCtx = C.toCtx := by
      split <;> rfl
    have eb : ∀ x ∈ C.bor, x ∈ (if yBor then { C with bor := d.fvarId :: C.bor } else C : RCB.CtxB).bor := by
      intro x hx; split
      · exact List.mem_cons_of_mem _ hx
      · exact hx
    rw [RCB.projs] at hpj
    refine osynN_let (t := t) hi (by rw [hC]; exact hio) hty (fun x hx => by rw [hC]; exact hΓ x hx) hp hp0 hbor
      (fun x hx hxo => hlive x (live_letVars_mem hx) hxo) hΔ h1 (fun h => ?_) h fun O₁ V₁ σ₁ δ₁ hO h4 => ?_
    · simp only [Bool.and_eq_true] at h; exact h.1
    · refine ih _ _ K O₁ V₁ σ₁ δ₁ (by rw [eC]; exact hC) (by rw [eC]; exact hi) (by rw [eC]; exact hp)
        (by rw [eC]; exact hp0) (fun x hx => ?_) (fun x hx => ?_)
        (fun e he => hpj e (List.mem_append_right _ he)) (altNB_let hnb) (fun x hx hxo => ?_) hO
        (by rw [eC]; exact hJ) h4
      · rw [TEnv.find_cons] at hx
        split at hx
        · rename_i he
          have : d.fvarId = x := by simpa using he
          subst this
          cases hx
          rw [hio]; rfl
        · exact hΓ x hx
      · split at hx
        · rename_i hyb
          rcases List.mem_cons.1 hx with rfl | hx
          · obtain ⟨-, i, z, hz, hzb⟩ := h2 hyb
            refine hpj (d.fvarId, z) (List.mem_append_left _ ?_) (hbor z hzb)
            rw [hz]; exact List.mem_cons_self
          · exact hbor x hx
        · exact hbor x hx
      · rw [eC] at hx
        rw [TEnv.find_cons] at hxo
        split at hxo
        · rename_i he
          have : d.fvarId = x := by simpa using he
          subst this
          cases hxo
          have h5 : C.isObj d.fvarId = true := by rw [hC, hio]; rfl
          cases yBor with
          | true => exact .inr List.mem_cons_self
          | false =>
            refine .inl (List.mem_append_right _ ?_)
            rw [h5, List.contains_iff_mem.2 hx]
            exact List.mem_cons_self
        · rename_i he
          have hne : x ≠ d.fvarId := fun e => he (by simp [e])
          rcases hlive x (live_let_mem hx hne) hxo with h6 | h6
          · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨h6, List.contains_iff_mem.2 hx⟩))
          · exact .inr (eb x h6)
  | casesO Γ cs hx htg hall ih =>
    intro C Δ K O V σ δ hC hi hp hp0 hΓ hbor hpj hnb hlive hΔ hJ h
    obtain ⟨hnb1, hnb2⟩ := altNB_cases hnb
    rw [RCB.rcCodeB] at h ⊢
    have ed : ∀ x, (cs.updateAlts x).discr = cs.discr := fun x => by cases cs; rfl
    rw [ownB, ed] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [hx, RCPass.updateAlts_alts] at h1
    simp only [Bool.and_eq_true] at h1
    refine .casesO K Γ O V σ δ _ (by rw [ed]; exact hx) (by rw [ed]; exact h1.1)
      (by rw [RCPass.updateAlts_alts]; exact tagsB_sound h1.2) ?_ ?_
    · rw [RCPass.updateAlts_alts, List.all_eq_true]
      intro a' ha'
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
      change tagNB (RC.altWith a _) = true
      rw [tagNB_altWith]
      exact List.all_eq_true.1 hnb1 a (Array.mem_toList_iff.2 ha)
    · rw [RCPass.updateAlts_alts]
      intro a' ha'
      have h3 := List.all_eq_true.1 h2 ⟨a', by
        rw [RCPass.updateAlts_alts]; exact Array.mem_toList_iff.1 ha'⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _))
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
      change ownB Pg F Cs Bs Y K Γ O V σ δ (RC.altWith a _).getCode = true at h3
      change OSynN Pg F Cs Bs Y K Γ O V σ δ (RC.altWith a _).getCode
      rw [RCPass.altWith_getCode] at h3 ⊢
      have ha2 := Array.mem_toList_iff.2 ha
      refine osynN_decs _ _ _ _ h3 fun O₁ V₁ σ₁ hc h4 => ih a ha2 C _ K O₁ V₁ σ₁ δ hC hi hp hp0 hΓ hbor
        (fun e he => hpj e ?_) (hnb2 a ha2) (fun x hx hxo => ?_) (fun x hx => ?_) hJ h4
      · rw [RCB.projs]; exact List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), he⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
        rcases hlive x (live_cases_alt hj hx) hxo with h5 | h5
        · exact .inl (List.mem_filter.2 ⟨h5, List.contains_iff_mem.2 hx⟩)
        · exact .inr h5
      · obtain ⟨h5, h6⟩ := List.mem_filter.1 hx
        refine mem_of_count ?_
        rw [hc x (fun h => by have := (List.mem_filter.1 h).2; rw [h6] at this; cases this)]
        exact count_of_mem (hΔ x h5)
  | casesS Γ cs w hx htg hall ih =>
    intro C Δ K O V σ δ hC hi hp hp0 hΓ hbor hpj hnb hlive hΔ hJ h
    obtain ⟨hnb1, hnb2⟩ := altNB_cases hnb
    rw [RCB.rcCodeB] at h ⊢
    have ed : ∀ x, (cs.updateAlts x).discr = cs.discr := fun x => by cases cs; rfl
    rw [ownB, ed] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨h1, h2⟩ := h
    rw [hx, RCPass.updateAlts_alts] at h1
    refine .casesS K Γ O V σ δ _ w (by rw [ed]; exact hx)
      (by rw [RCPass.updateAlts_alts]; exact tagsB_sound h1) ?_
    · rw [RCPass.updateAlts_alts]
      intro a' ha'
      have h3 := List.all_eq_true.1 h2 ⟨a', by
        rw [RCPass.updateAlts_alts]; exact Array.mem_toList_iff.1 ha'⟩ (Array.mem_toList_iff.2 (Array.mem_attach _ _))
      obtain ⟨⟨a, ha⟩, -, rfl⟩ := Array.mem_map.1 (Array.mem_toList_iff.1 ha')
      change ownB Pg F Cs Bs Y K Γ O V σ δ (RC.altWith a _).getCode = true at h3
      change OSynN Pg F Cs Bs Y K Γ O V σ δ (RC.altWith a _).getCode
      rw [RCPass.altWith_getCode] at h3 ⊢
      have ha2 := Array.mem_toList_iff.2 ha
      refine osynN_decs _ _ _ _ h3 fun O₁ V₁ σ₁ hc h4 => ih a ha2 C _ K O₁ V₁ σ₁ δ hC hi hp hp0 hΓ hbor
        (fun e he => hpj e ?_) (hnb2 a ha2) (fun x hx hxo => ?_) (fun x hx => ?_) hJ h4
      · rw [RCB.projs]; exact List.mem_flatMap.2 ⟨⟨a, ha⟩, Array.mem_toList_iff.2 (Array.mem_attach _ _), he⟩
      · obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ha
        rcases hlive x (live_cases_alt hj hx) hxo with h5 | h5
        · exact .inl (List.mem_filter.2 ⟨h5, List.contains_iff_mem.2 hx⟩)
        · exact .inr h5
      · obtain ⟨h5, h6⟩ := List.mem_filter.1 hx
        refine mem_of_count ?_
        rw [hc x (fun h => by have := (List.mem_filter.1 h).2; rw [h6] at this; cases this)]
        exact count_of_mem (hΔ x h5)
  | jp Γ d k ps hps hpo hnd hpio hpn hj hu hb hkd ihb ihk =>
    intro C Δ K O V σ δ hC hi hp hp0 hΓ hbor hpj hnb hlive hΔ hJ h
    obtain ⟨hnb1, hnb2⟩ := altNB_jp hnb
    rw [RCB.projs] at hpj
    rw [RCB.rcCodeB] at h ⊢
    -- the parts of the pass
    obtain ⟨own, hown⟩ : ∃ own, own = Δ.filter fun x => ((RC.live C.toCtx d.value).filter fun x =>
      !(d.params.toList.any (·.fvarId == x))).contains x := ⟨_, rfl⟩
    obtain ⟨body, hbody⟩ : ∃ body, body = RC.decs ((RC.objParams C.toCtx d.params).filter fun x =>
        !((RC.live C.toCtx d.value).contains x))
      (RCB.rcCodeB C (own ++ (RC.objParams C.toCtx d.params).filter fun x =>
        (RC.live C.toCtx d.value).contains x) d.value) := ⟨_, rfl⟩
    dsimp only at h ⊢
    rw [← hown, ← hbody] at h ⊢
    have e1 : (RC.funWith d body).fvarId = d.fvarId := by cases d; rfl
    have e2 : (RC.funWith d body).params = d.params := by cases d; rfl
    have e3 : jpParams (RC.funWith d body) = jpParams d := by unfold jpParams; rw [e2]
    have hownm : ∀ x, x ∈ own ↔ x ∈ Δ ∧ x ∈ RC.live C.toCtx d.value ∧ x ∉ jpParams d := by
      intro x
      rw [hown, List.mem_filter, List.contains_iff_mem, List.mem_filter, ← any_fvarId_iff]
      simp
    rw [ownB, e1, e2, e3, RCPass.funWith_value] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩, g9⟩ := h
    -- the owned variables of the pass are those of the check
    generalize hoo : (O.filter fun x => (RC.fv (ctxK K).jpFV body).contains x &&
        !(jpParams d).contains x) = ownO at g5 g6 g8 g9
    have hsub : ∀ x ∈ own, x ∈ ownO := by
      intro x hx
      rw [← hoo]
      obtain ⟨h1, h2, h3⟩ := (hownm x).1 hx
      refine List.mem_filter.2 ⟨hΔ x h1, ?_⟩
      have h4 : x ∈ RC.fv (ctxK K).jpFV body := by
        refine fv_erase body _ x ?_
        rw [hbody, RCPass.eraseRC_decs, RCBorrowPass.eraseRC_rcCodeB, eraseRC_dsynP hb]
        exact fv_mono d.value _ _ hJ x h2
      simp [h4, h3]
    refine .jp K Γ O V _ σ δ _ _ ps (by rw [e2]; exact hps) hpo (by rw [e3]; exact hnd) (by rw [e3]; exact hpn)
      (by rw [e1]; exact hj) (nodupB_sound g5) (all_find g6) (by rw [e3]; simpa using g7) ?_ ?_
    · rw [e3, RCPass.funWith_value]
      rw [hbody] at g8
      refine hbody ▸ osynN_decs _ _ _ _ g8 fun O₁ V₁ σ₁ hc h4 => ihb C _ K O₁ V₁ σ₁ 0 hC hi hp hp0
        (fun x hx => ?_) hbor (fun e he => hpj e (List.mem_append_left _ he)) hnb1 (fun x hx hxo => ?_)
        (fun x hx => ?_) hJ h4
      · rw [tParams_find] at hx
        split at hx
        · exact hpio x ‹_›
        · exact hΓ x hx
      · rw [tParams_find] at hxo
        split at hxo
        · rename_i hxp
          refine .inl (List.mem_append_right _ (List.mem_filter.2 ⟨?_, List.contains_iff_mem.2 hx⟩))
          obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxp
          refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
          rw [hC, hpio _ hxp]; rfl
        · rename_i hxp
          have h5 : x ∈ RC.live C.toCtx (.jp d k) := by
            unfold RC.live
            rw [RC.fv]
            refine fv_usesJ hkd _ d.fvarId x hu ?_ (by rw [hxo]; simp)
            rw [if_pos (by simp)]
            refine List.mem_filter.2 ⟨hx, ?_⟩
            rw [← any_fvarId_iff] at hxp
            simpa using hxp
          rcases hlive x h5 hxo with h6 | h6
          · exact .inl (List.mem_append_left _ ((hownm x).2 ⟨h6, hx, hxp⟩))
          · exact .inr h6
      · have hl : x ∈ RC.live C.toCtx d.value := by
          rcases List.mem_append.1 hx with hx | hx
          · exact ((hownm x).1 hx).2.1
          · exact List.contains_iff_mem.1 (List.mem_filter.1 hx).2
        refine mem_of_count ?_
        rw [hc x (fun h => by have := (List.mem_filter.1 h).2; simp [hl] at this)]
        refine count_of_mem ?_
        rcases List.mem_append.1 hx with hx | hx
        · exact List.mem_append_right _ (hsub x hx)
        · obtain ⟨p, hp, h5⟩ := List.mem_filterMap.1 (List.mem_filter.1 hx).1
          refine List.mem_append_left _ (List.mem_map.2 ⟨p, hp, ?_⟩)
          split at h5
          · cases h5; rfl
          · cases h5
    · rw [e1]
      refine ihk _ Δ _ O V σ δ hC hi hp hp0 hΓ hbor (fun e he => hpj e (List.mem_append_right _ he)) hnb2
        (fun x hx hxo => ?_) hΔ (fun j x hx => ?_) g9
      · refine hlive x ?_ hxo
        unfold RC.live at hx ⊢
        rw [RC.fv]
        refine fv_mono k _ _ (fun j z hz => ?_) x hx
        rw [jpFV_cons] at hz
        by_cases hjd : d.fvarId = j
        · subst hjd
          rw [if_pos (by simp)] at hz ⊢
          obtain ⟨-, h2, h3⟩ := (hownm z).1 hz
          refine List.mem_filter.2 ⟨h2, ?_⟩
          rw [← any_fvarId_iff] at h3
          simpa using h3
        · rw [if_neg (by simpa using hjd)] at hz
          rw [if_neg (by simpa using fun h => hjd h.symm)]
          exact hz
      · rw [jpFV_cons] at hx
        have e4 : (ctxK ((d.fvarId, [], ownO) :: K)).jpFV j =
            if d.fvarId == j then ownO else (ctxK K).jpFV j :=
          jpFV_cons (ctxK K) _ _ _ _
        rw [e4]
        split at hx
        · rename_i hjd; rw [if_pos hjd]; exact hsub x hx
        · rename_i hjd; rw [if_neg hjd]; exact hJ j x hx

end PureVeir.Proof.RcMain.Free.Bor
