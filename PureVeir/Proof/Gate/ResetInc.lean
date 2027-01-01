module

public import PureVeir.Proof.Gate.Mask
public import PureVeir.Proof.Gate.Pass
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# A reset of a borrowed variable comes directly after its increment

`rb_pass`: the output of the counting pass satisfies `RB`, the condition of `rm_rmCode`. So the masked resets
are made for owned variables only.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ ownB)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {io tk : FVarId → Bool}
  {Y Yp : List FVarId} {sp : Name → Option Sp} {JT : JTok} {Γ : TEnv} {T : List (FVarId × Nat)}

theorem rb_incs {k : Code .impure} (h : ∀ p, RB Y p k) : ∀ (l : List (FVarId × Nat)) (p : Option FVarId),
    RB Y p (RC.incs l k)
  | [], p => h p
  | (x, n) :: l, p => by
    simp only [RC.incs]
    split
    · exact rb_incs h l p
    · unfold RC.mkInc; rw [RB]; exact rb_incs h l _

theorem rb_decs {k : Code .impure} (h : ∀ p, RB Y p k) : ∀ (l : List FVarId) (p : Option FVarId),
    RB Y p (RC.decs l k)
  | [], p => h p
  | x :: l, p => by
    simp only [RC.decs]
    unfold RC.mkDec; rw [RB]; exact rb_decs h l _

theorem rb_initAfter {C : RC.Ctx} {y : FVarId} {v : LetValue .impure} {k : Code .impure} (h : ∀ p, RB Y p k)
    (p : Option FVarId) : RB Y p (RC.initAfter C y v k) := by
  unfold RC.initAfter
  split
  · split
    · unfold RC.mkInit; rw [RB]; exact h _
    · exact h p
  · exact h p

theorem rb_postV {C : RCB.CtxB} {dead : List FVarId} {y : FVarId} {v : LetValue .impure} {lv : Bool}
    {kk : Code .impure} (h : ∀ p, RB Y p kk) (p : Option FVarId) : RB Y p (postV C dead y v lv kk) := by
  unfold postV
  split
  · unfold RC.mkDec; rw [RB]; exact rb_decs h _ _
  · split
    · unfold RC.mkInc; rw [RB]; exact rb_decs h _ _
    · exact rb_decs h _ _

theorem rb_settle {C : RCB.CtxB} {Δ need : List FVarId} {k : Code .impure} (h : ∀ p, RB Y p k)
    (p : Option FVarId) : RB Y p (RCB.settleB C Δ need k) := by
  unfold RCB.settleB
  exact rb_decs (rb_incs (rb_incs h _) _) _ _

/-- The context of the pass knows the borrowed variables in scope. -/
structure RBC (Pg : IProg) (F : Name → List Bool) (io : FVarId → Bool) (Y : List FVarId) (C : RCB.CtxB) (Γ : TEnv) :
    Prop where
  isObj : C.isObj = io
  projB : C.projB = true
  par : ∀ f fd, Pg.decl? f = some fd → C.params f = some (F f)
  io : ∀ x, Γ.find x = some .obj → io x = true
  bor : ∀ x ∈ Y, Γ.find x ≠ none → x ∈ C.bor

theorem RBC.cons {C : RCB.CtxB} (h : RBC Pg F io Y C Γ) {y : FVarId} {t : RTy} {v : LetValue .impure}
    (hio : io y = (t == .obj)) (hy : y ∈ Y → yBorV C y v = true) : RBC Pg F io Y (ctxV C y v) ((y, t) :: Γ) := by
  have hb : ∀ x ∈ C.bor, x ∈ (ctxV C y v).bor := by
    intro x hx; unfold ctxV; split
    · exact List.mem_cons_of_mem _ hx
    · exact hx
  refine ⟨by rw [ctxV_toCtx]; exact h.isObj, ?_, by rw [ctxV_toCtx]; exact h.par, fun x hx => ?_, fun x hx hf => ?_⟩
  · unfold ctxV; split <;> exact h.projB
  · rw [TEnv.find_cons] at hx
    split at hx
    · rename_i e
      obtain rfl : y = x := by simpa using e
      cases hx
      rw [hio]; rfl
    · exact h.io x hx
  · by_cases e : y = x
    · subst e
      unfold ctxV; rw [hy hx]; exact List.mem_cons_self
    · refine hb x (h.bor x hx fun h1 => hf ?_)
      rw [TEnv.find_cons, if_neg (by simpa using e)]; exact h1

/-- **The output of the pass** increments a borrowed variable directly before its reset. -/
theorem rb_pass (hF : FOK Pg F sp) (hR : ∀ n, sp (RCB.resetName n) = some (.reset n 0)) {c : Code .impure}
    (hd : DSynR Pg io Cs Bs sp tk Y Yp JT Γ T c) : ∀ (C : RCB.CtxB) (Δ : List FVarId) (p : Option FVarId),
    RBC Pg F io Y C Γ → (∀ x ∈ Δ, x ∉ Y) → RB Y p (RCB.rcCodeB C Δ c) := by
  -- a `let` whose value is no reset of a borrowed variable without its increment
  have step : ∀ {Γ : TEnv} {d : LetDecl .impure} {k : Code .impure} {t : RTy},
      io d.fvarId = (t == .obj) →
      (∀ C : RCB.CtxB, RBC Pg F io Y C Γ → d.fvarId ∈ Y → yBorV C d.fvarId d.value = true) →
      (∀ (C : RCB.CtxB) (Δ : List FVarId), RBC Pg F io Y C Γ → (∀ x ∈ Δ, x ∉ Y) → ∀ kk, (∀ p, RB Y p kk) → ∀ p,
        RB Y p (RC.incs (preB Δ C.bor (RC.consumed C.toCtx d.value) (RCB.borUses C d.value) (RC.live C.toCtx k))
          (.let d kk))) →
      (∀ (C : RCB.CtxB) (Δ : List FVarId) (p : Option FVarId), RBC Pg F io Y C ((d.fvarId, t) :: Γ) →
        (∀ x ∈ Δ, x ∉ Y) → RB Y p (RCB.rcCodeB C Δ k)) →
      ∀ (C : RCB.CtxB) (Δ : List FVarId) (p : Option FVarId), RBC Pg F io Y C Γ → (∀ x ∈ Δ, x ∉ Y) →
        RB Y p (RCB.rcCodeB C Δ (.let d k)) := by
    intro Γ d k t hio hy hpre ih C Δ p hC hΔ
    rw [rcCodeB_letV]
    refine hpre C Δ hC hΔ _ (rb_initAfter (rb_postV fun p => ih _ _ p (hC.cons hio (hy C hC)) fun x hx => ?_)) p
    rcases List.mem_append.1 hx with hx | hx
    · exact hΔ x (List.mem_filter.1 hx).1
    · split at hx
      · rename_i h
        rw [List.mem_singleton.1 hx]
        intro h1
        rw [hy C hC h1] at h; simp at h
      · cases hx
  have plain : ∀ {d : LetDecl .impure}, (∀ n args, d.value ≠ .fap (RCB.resetName n) args) →
      ∀ (l : List (FVarId × Nat)) kk, (∀ p, RB Y p kk) → ∀ p, RB Y p (RC.incs l (.let d kk)) := by
    intro d hd l kk hk p
    refine rb_incs (fun p => ?_) l p
    rw [RB]
    exact ⟨fun n args x h => absurd h (hd n args), hk none⟩
  have cas : ∀ {Γ : TEnv} {cs : Cases .impure},
      (∀ a ∈ cs.alts.toList, ∀ (C : RCB.CtxB) (Δ : List FVarId) (p : Option FVarId), RBC Pg F io Y C Γ →
        (∀ x ∈ Δ, x ∉ Y) → RB Y p (RCB.rcCodeB C Δ a.getCode)) →
      ∀ (C : RCB.CtxB) (Δ : List FVarId) (p : Option FVarId), RBC Pg F io Y C Γ → (∀ x ∈ Δ, x ∉ Y) →
        RB Y p (RCB.rcCodeB C Δ (.cases cs)) := by
    intro Γ cs ih C Δ p hC hΔ
    rw [rcCodeB_cases, RB]
    rintro ⟨a', ha'⟩
    rw [RCPass.updateAlts_alts] at ha'
    obtain ⟨a, ha, rfl⟩ := Array.mem_map.1 ha'
    dsimp only
    rw [RCPass.altWith_getCode]
    exact rb_decs (fun p => ih a (Array.mem_toList_iff.2 ha) C _ p hC fun x hx => hΔ x (List.mem_filter.1 hx).1) _ _
  induction hd with
  | ret Γ T x =>
    intro C Δ p _ _; rw [RCB.rcCodeB]; exact rb_settle (fun p => by rw [RB] <;> simp) p
  | jmp Γ T j args xs =>
    intro C Δ p _ _; rw [RCB.rcCodeB]; exact rb_settle (fun p => by rw [RB] <;> simp) p
  | «let» Γ T d k t hsp hv hty hy hio _ _ hyY _ ih =>
    refine step hio (fun C hC h => ?_) (fun C Δ _ _ kk hk p => plain (fun n args h => ?_) _ kk hk p) ih
    · unfold YOK at hyY
      split at hyY
      · rename_i i x hh hv'
        rw [hv'] at hv ⊢
        cases hv with
        | oproj _ _ hx =>
          have hyo : C.isObj d.fvarId = true := by rw [hC.isObj, hio]; rfl
          unfold yBorV
          simp only [hC.projB, hyo, Bool.true_and]
          exact List.contains_iff_mem.2 (hC.bor x (hyY.1 h) (by rw [hx]; simp))
      · exact absurd h hyY
    · rw [h] at hsp
      have : sp (RCB.resetName n) = none := hsp
      rw [hR] at this; cases this
  | reset Γ T d k f x n fd hval hsp hs _ hx _ hy hio _ _ hyY _ _ ih =>
    refine step (t := .obj) (by rw [hio]; rfl) (fun C hC h => absurd h hyY) (fun C Δ hC hΔ kk hk p => ?_) ih
    have e1 : RC.consumed C.toCtx d.value = [x] := by
      rw [hval]
      simp only [RC.consumed, hC.par f fd hs.1]
      exact ownedArgs_fvars (hF.sp f _ hsp) (xs := [x]) rfl (by simpa [hC.isObj] using hC.io x hx)
    by_cases hxY : x ∈ Y
    · have h1 : x ∉ Δ := fun h => hΔ x h hxY
      have h2 := hC.bor x hxY (by rw [hx]; simp)
      have e2 : preB Δ C.bor (RC.consumed C.toCtx d.value) (RCB.borUses C d.value) (RC.live C.toCtx k) = [(x, 1)] := by
        rw [e1]
        simp [preB, h1, h2, RC.count, List.eraseDups_cons]
      rw [e2]
      show RB Y p (RC.mkInc x 1 (.let d kk))
      unfold RC.mkInc
      rw [RB, RB]
      refine ⟨fun m args z h ha _ => ?_, hk none⟩
      rw [hval] at h
      cases h
      obtain rfl : x = z := by simpa using ha
      rfl
    · refine rb_incs (fun p => ?_) _ p
      rw [RB]
      refine ⟨fun m args z h ha hz => ?_, hk none⟩
      rw [hval] at h
      cases h
      obtain rfl : x = z := by simpa using ha
      exact absurd hz hxY
  | reuse Γ T T' d k f args w ys t fd ps hval hsp _ _ _ _ _ _ _ _ _ hio _ hyY _ ih =>
    refine step (t := .obj) (by rw [hio]; rfl) (fun C hC h => absurd h hyY)
      (fun C Δ _ _ kk hk p => plain (fun n args h => ?_) _ kk hk p) ih
    rw [hval] at h
    cases h
    rw [hR] at hsp; cases hsp
  | casesO Γ T cs _ _ _ _ ih | casesS Γ T cs w _ _ _ _ ih => exact cas ih
  | jp Γ T d k ps _ _ _ hpio hpn _ hpY _ _ _ _ _ _ ihb ihk =>
    intro C Δ p hC hΔ
    rw [RCB.rcCodeB]
    dsimp only
    rw [RB, RCPass.funWith_value]
    refine ⟨rb_decs (fun p => ihb C _ p ⟨hC.isObj, hC.projB, hC.par, fun x hx => ?_, fun x hx hf => ?_⟩ fun x hx => ?_) _ _,
      ihk _ _ none ⟨hC.isObj, hC.projB, hC.par, hC.io, hC.bor⟩ hΔ⟩
    · rw [tParams_find] at hx
      split at hx
      · rename_i e; exact hpio x (by simpa using e)
      · exact hC.io x hx
    · refine hC.bor x hx fun h => hf ?_
      rw [tParams_find, if_neg (by simpa using fun h => hpY x h hx)]; exact h
    · rcases List.mem_append.1 hx with hx | hx
      · exact hΔ x (List.mem_filter.1 hx).1
      · obtain ⟨q, hq, h3⟩ := List.mem_filterMap.1 (List.mem_filter.1 hx).1
        split at h3
        · cases h3; exact hpY _ (List.mem_map.2 ⟨q, hq, rfl⟩)
        · cases h3

end PureVeir.Proof.RcMain.Gate
