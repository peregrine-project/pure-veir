module

public import PureVeir.Proof.RcFront.OwnPass
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The declarations of a checked program are in `OSynN`

`osynN_decl`: from the checks `rcFragB` and `ownProgB` of a declaration and the check on tags, the body that the pass
gives is in `OSynN`. No check is new.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcBig (tagNB altNB)
open PureVeir.Proof.RcMain.Live.Bor (ownB flagsB)

variable {Cs Bs : List Name}

/-! ## The borrowed variables are closed under projection -/

theorem filter_length_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, q x = true → p x = true) →
    ∀ x ∈ l, p x = true → q x = false → (l.filter q).length < (l.filter p).length
  | [], _, x, hx, _, _ => by cases hx
  | y :: l, h, x, hx, h1, h2 => by
    have hle : ∀ (l : List α), (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length := by
      intro l
      induction l with
      | nil => intro _; exact Nat.le_refl _
      | cons z l ih =>
        intro h
        have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
        simp only [List.filter_cons]
        by_cases hq : q z = true
        · rw [if_pos hq, if_pos (h z List.mem_cons_self hq)]; simpa using this
        · rw [if_neg hq]; split
          · simp only [List.length_cons]; omega
          · exact this
    simp only [List.filter_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · rw [if_pos h1, if_neg (by simp [h2])]
      have := hle l fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons]; omega
    · have := filter_length_lt (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx h1 h2
      by_cases hq : q y = true
      · rw [if_pos hq, if_pos (h y List.mem_cons_self hq)]; simpa using this
      · rw [if_neg hq]; split
        · simp only [List.length_cons]; omega
        · exact this

theorem closeFwd_sub {E : List (FVarId × FVarId)} : ∀ (n : Nat) (B : List FVarId), ∀ x ∈ B,
    x ∈ RCB.closeFwd E n B
  | 0, _, _, h => h
  | n + 1, B, x, h => by
    simp only [RCB.closeFwd]
    split
    · exact h
    · exact closeFwd_sub n _ x (List.mem_append_left _ h)

theorem closeFwd_closed {E : List (FVarId × FVarId)} : ∀ (n : Nat) (B : List FVarId),
    (E.filter fun e => !B.contains e.1).length < n →
    ∀ e ∈ E, e.2 ∈ RCB.closeFwd E n B → e.1 ∈ RCB.closeFwd E n B
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, B, h, e, he, h2 => by
    simp only [RCB.closeFwd] at h2 ⊢
    split at h2
    · rename_i hl
      rw [if_pos hl]
      have h0 : (E.filter fun (z, x) => B.contains x && !B.contains z) = [] := by
        have : (B ++ (E.filter fun (z, x) => B.contains x && !B.contains z).map (·.1)).length = B.length := by
          simpa using hl
        rw [List.length_append, List.length_map] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      by_cases h3 : e.1 ∈ B
      · exact h3
      · have : e ∈ E.filter fun (z, x) => B.contains x && !B.contains z :=
          List.mem_filter.2 ⟨he, by simp [h2, h3]⟩
        rw [h0] at this; cases this
    · rename_i hl
      rw [if_neg hl]
      refine closeFwd_closed n _ ?_ e he h2
      obtain ⟨e', he'⟩ : ∃ e', e' ∈ E.filter fun (z, x) => B.contains x && !B.contains z := by
        cases h4 : E.filter fun (z, x) => B.contains x && !B.contains z with
        | nil => rw [h4] at hl; simp at hl
        | cons a l => exact ⟨a, List.mem_cons_self⟩
      obtain ⟨h5, h6⟩ := List.mem_filter.1 he'
      simp only [Bool.and_eq_true] at h6
      refine Nat.lt_of_lt_of_le (filter_length_lt (p := fun e => !B.contains e.1) (fun x _ hx => ?_) e' h5 h6.2 ?_)
        (Nat.le_of_lt_succ h)
      · simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append, not_or] at hx ⊢
        exact hx.1
      · have : e'.1 ∈ B ++ (E.filter fun (z, x) => B.contains x && !B.contains z).map (·.1) :=
          List.mem_append_right _ (List.mem_map.2 ⟨e', he', rfl⟩)
        show (!List.contains _ e'.1) = false
        rw [Bool.not_eq_false', List.contains_iff_mem]
        exact this

/-! ## The parameters -/

theorem mem_selT_zipIdx {g : Param .impure × Nat → Bool} : ∀ (l : List (Param .impure)) (n i : Nat) (p : Param .impure),
    (p, i) ∈ l.zipIdx n → g (p, i) = true → p.fvarId ∈ selT ((l.zipIdx n).map g) (l.map (·.fvarId))
  | [], _, _, _, h, _ => by cases h
  | q :: l, n, i, p, h, hg => by
    simp only [List.zipIdx_cons, List.map_cons, selT] at h ⊢
    rcases List.mem_cons.1 h with h | h
    · cases h; rw [if_pos hg]; exact List.mem_cons_self
    · have := mem_selT_zipIdx l (n + 1) i p h hg
      split
      · exact List.mem_cons_of_mem _ this
      · exact this

/-- **The body of a checked declaration after the pass is in `OSynN`.** -/
theorem osynN_decl {P Ps : IProg} {S : RCB.Sig} {projB : Bool} {pf : Name → Option (List Bool)}
    {d : Decl .impure} {b b' : Code .impure} {tys : List RTy} (hP : P.decl? d.name = some d)
    (hv : d.value = .code b) (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hio : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hds : DSynP Ps (RC.declCtx P d true).isObj pf Cs Bs (tParams [] (declParams d)) b) (hnb : altNB b = true)
    (hb' : (RCB.rcDeclB P S d true projB).value = .code b')
    (hob : ownB (RCB.rcProgB P S true projB) (flagsB P S) Cs Bs (RCB.borVars true S d.name d b) []
      (tParams [] (declParams d)) (selT (flagsB P S d.name) (declParams d)) [] 0 0 b' = true) :
    OSynN (RCB.rcProgB P S true projB) (flagsB P S) Cs Bs (RCB.borVars true S d.name d b) []
      (tParams [] (declParams d)) (selT (flagsB P S d.name) (declParams d)) [] 0 0 b' := by
  have hpt : ∀ p ∈ d.params.toList, RCB.isObjParam p = true := by
    intro p hp
    obtain ⟨t, h2, h1⟩ := mapM_rtyOf_mem _ _ htys p hp
    rw [hobj t h2] at h1
    unfold RCB.isObjParam; rw [h1]
  have hfl : flagsB P S d.name =
      d.params.toList.zipIdx.map fun (p, i) => RCB.isObjParam p && S.owned d.name i := by
    unfold flagsB RCB.paramFlagsB; rw [hP]; rfl
  unfold RCB.rcDeclB at hb'
  rw [hv] at hb'
  dsimp only at hb'
  cases hb'
  have hC : (RCB.declCtxB P S d true projB).isObj = (RC.declCtx P d true).isObj := rfl
  have hCb : (RCB.declCtxB P S d true projB).bor = d.params.toList.zipIdx.filterMap fun (p, i) =>
      if (RC.declCtx P d true).isObj p.fvarId && !S.owned d.name i then some p.fvarId else none := rfl
  have hjp : ∀ j, (RCB.declCtxB P S d true projB).jpFV j = [] := fun j => rfl
  have hmem : ∀ x ∈ declParams d, x ∉ (RCB.declCtxB P S d true projB).bor →
      x ∈ selT (flagsB P S d.name) (declParams d) := by
    intro x hx hn
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    obtain ⟨i, hi, he⟩ := List.getElem_of_mem hp
    have hz : (p, i) ∈ d.params.toList.zipIdx := by
      rw [List.mk_mem_zipIdx_iff_getElem?, List.getElem?_eq_getElem hi, he]
    rw [hfl]
    refine mem_selT_zipIdx _ _ i p hz ?_
    show (RCB.isObjParam p && S.owned d.name i) = true
    rw [hpt p hp, Bool.true_and]
    cases ho : S.owned d.name i with
    | true => rfl
    | false =>
      refine absurd ?_ hn
      rw [hCb]
      refine List.mem_filterMap.2 ⟨(p, i), hz, ?_⟩
      simp only [hio _ hx, ho, Bool.not_false, Bool.and_self, ite_true]
  refine osynN_decs _ _ _ _ hob fun O₁ V₁ σ₁ hc h1 => osynN_pass hds (RCB.declCtxB P S d true projB) _ [] O₁ V₁ σ₁ 0
    hC rfl (fun f fd hf => ?_) (fun f hf => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun e he h2 => ?_) hnb
    (fun x hx hxo => ?_) (fun x hx => ?_) (fun j x hx => by rw [hjp] at hx; cases hx) h1
  · show RCB.paramFlagsB P S f = some (flagsB P S f)
    have hf' : (P.decl? f).map (RCB.rcDeclB P S · true projB) = some fd := hf
    obtain ⟨d₂, hd₂, -⟩ := Option.map_eq_some_iff.1 hf'
    unfold flagsB RCB.paramFlagsB; rw [hd₂]; rfl
  · show RCB.paramFlagsB P S f = none
    have hf' : (P.decl? f).map (RCB.rcDeclB P S · true projB) = none := hf
    have : P.decl? f = none := by simpa using hf'
    unfold RCB.paramFlagsB; rw [this]
  · rw [tParams_find] at hx
    split at hx
    · exact hio x ‹_›
    · simp [TEnv.find] at hx
  · rw [hCb] at hx
    obtain ⟨⟨p, i⟩, hz, hx⟩ := List.mem_filterMap.1 hx
    dsimp only at hx
    split at hx
    · rename_i h2
      cases hx
      simp only [Bool.and_eq_true] at h2
      unfold RCB.borVars
      refine closeFwd_sub _ _ _ (List.mem_filterMap.2 ⟨(p, i), hz, ?_⟩)
      have hp : p ∈ d.params.toList := by
        have := List.mk_mem_zipIdx_iff_getElem?.1 hz
        exact List.mem_of_getElem? this
      simp only [hpt p hp, h2.2, Bool.and_self, ite_true]
    · cases hx
  · unfold RCB.borVars at h2 ⊢
    exact closeFwd_closed _ _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) e he h2
  · have hxp : x ∈ declParams d := by
      rw [tParams_find] at hxo
      split at hxo
      · assumption
      · simp [TEnv.find] at hxo
    by_cases hxb : x ∈ (RCB.declCtxB P S d true projB).bor
    · exact .inr hxb
    · refine .inl (List.mem_filter.2 ⟨List.mem_filter.2 ⟨?_, by simp [hxb]⟩, List.contains_iff_mem.2 hx⟩)
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hxp
      refine List.mem_filterMap.2 ⟨p, hp, ?_⟩
      rw [hC, hio _ hxp]; rfl
  · obtain ⟨h2, h3⟩ := List.mem_filter.1 hx
    refine mem_of_count ?_
    rw [hc x (fun h => by have := (List.mem_filter.1 h).2; rw [h3] at this; cases this)]
    obtain ⟨h4, h5⟩ := List.mem_filter.1 h2
    refine count_of_mem (hmem x ?_ (by simpa using h5))
    obtain ⟨p, hp, h6⟩ := List.mem_filterMap.1 h4
    split at h6
    · cases h6; exact List.mem_map.2 ⟨p, hp, rfl⟩
    · cases h6

end PureVeir.Proof.RcMain.Free.Bor
