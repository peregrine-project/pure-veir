module

public import PureVeir.Proof.Gate.State
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The ownership check does not depend on the order of the references, nor on the two budget numbers alone

`ownB_move`: `Reu.ownB` gives the same answer for a permutation of the owned references, for join points with
permuted owned references, and for other budget numbers `σ'`, `δ'` with the same difference.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (takeL takeL_sound rdB pfT stepO lbC initK)
open PureVeir.Proof.RcMain.Live.Reu (Sp spOf rdV stepZ zsOf resetO reuseO isObjTy ownB JCtx ctxK entJ entJ_cons crJ
  ownJ tokJ)

variable {Cs Bs : List Name} {Pg : IProg} {F : Name → List Bool} {Y : List FVarId} {sp : Name → Option Sp}
  {Γ : TEnv} {O O' V : List FVarId} {W : List (FVarId × Nat)} {Z : List (FVarId × FVarId × Nat)}

/-- The same join points, the owned references of each up to the order. -/
def KP (K K' : JCtx) : Prop :=
  ListRel (fun a b => a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2.1.Perm b.2.2.1 ∧ a.2.2.2 = b.2.2.2) K K'

theorem KP.refl : ∀ K, KP K K
  | [] => .nil
  | _ :: K => .cons ⟨rfl, rfl, .refl _, rfl⟩ (KP.refl K)

/-- The entries of a join point in related contexts. -/
theorem KP.ent {K K' : JCtx} (h : KP K K') (j : FVarId) :
    crJ K j = crJ K' j ∧ (ownJ K j).Perm (ownJ K' j) ∧ tokJ K j = tokJ K' j := by
  unfold crJ ownJ tokJ
  induction h with
  | nil => exact ⟨rfl, .refl _, rfl⟩
  | cons h _ ih =>
    rename_i a b as bs _
    obtain ⟨j₁, l₁, o₁, w₁⟩ := a
    obtain ⟨j₂, l₂, o₂, w₂⟩ := b
    obtain ⟨rfl, rfl, h, rfl⟩ := h
    rw [entJ_cons, entJ_cons]
    split
    · exact ⟨rfl, h, rfl⟩
    · exact ih

theorem KP.fv {K K' : JCtx} (h : KP K K') (j : FVarId) : ((ctxK K).jpFV j).Perm ((ctxK K').jpFV j) := by
  rw [PureVeir.Proof.RcMain.Live.Reu.jpFV_ctxK, PureVeir.Proof.RcMain.Live.Reu.jpFV_ctxK, (h.ent j).2.2]
  exact (h.ent j).2.1.append_right _

theorem contains_perm {α : Type} [BEq α] [LawfulBEq α] {l l' : List α} (h : l.Perm l') (x : α) : l.contains x = l'.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h.mem_iff

theorem contains_congr {α : Type} [BEq α] [LawfulBEq α] {l l' : List α} (h : ∀ x, x ∈ l ↔ x ∈ l') (x : α) :
    l.contains x = l'.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem]; exact h x

theorem rdB_perm (h : O.Perm O') (x : FVarId) : rdB Y O V x = rdB Y O' V x := by
  unfold rdB; rw [contains_perm h]

theorem takeL_perm {xs O₁ : List FVarId} (h : O.Perm O') (ht : takeL xs O = some O₁) :
    ∃ O₂, takeL xs O' = some O₂ ∧ O₁.Perm O₂ := by
  obtain ⟨O₂, h1, h2⟩ := takeL_complete (h.symm.trans (takeL_sound ht))
  exact ⟨O₂, h1, h2.symm⟩

theorem rdV_perm (h : O.Perm O') (v : LetValue .impure) : rdV Pg Γ Y O V v = rdV Pg Γ Y O' V v := by
  unfold rdV
  split
  · simp only [rdB_perm h]
  · rfl

theorem stepZ_perm (h : O.Perm O') (y : FVarId) (v : LetValue .impure) : stepZ Y O Z y v = stepZ Y O' Z y v := by
  unfold stepZ
  split
  · rw [contains_perm h]
  · rfl

theorem stepO_perm {y : FVarId} {v : LetValue .impure} {t : RTy} {O₁ V₁ : List FVarId} {a : Nat} (h : O.Perm O')
    (hs : stepO Pg F Y O V y v t = some (O₁, V₁, a)) :
    ∃ O₂, stepO Pg F Y O' V y v t = some (O₂, V₁, a) ∧ O₁.Perm O₂ := by
  have tk : ∀ {xs : List FVarId} {V₂ : List FVarId} {n : Nat},
      ((takeL xs O).map fun O₁ => (y :: O₁, V₂, n)) = some (O₁, V₁, a) →
      ∃ O₂, ((takeL xs O').map fun O₁ => (y :: O₁, V₂, n)) = some (O₂, V₁, a) ∧ O₁.Perm O₂ := by
    intro xs V₂ n hs
    obtain ⟨O₃, h1, h2⟩ := Option.map_eq_some_iff.1 hs
    cases h2
    obtain ⟨O₄, h3, h4⟩ := takeL_perm h h1
    exact ⟨_, by rw [h3]; rfl, h4.cons _⟩
  cases v with
  | oproj i x =>
    simp only [stepO] at hs ⊢
    rw [← rdB_perm h]
    split at hs
    · rename_i hc; cases hs; rw [if_pos hc]; exact ⟨_, rfl, h⟩
    · cases hs
  | ctor ci args =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]
      split at hs
      · rename_i hz; cases hs; rw [if_pos hz]; exact ⟨_, rfl, h.cons _⟩
      · rename_i hz; rw [if_neg hz]; exact tk hs
  | pap f args =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]; exact tk hs
  | fvar f args =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]; exact tk hs
  | fap f args =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]
      split at hs
      · split at hs
        · rename_i O₃ h1
          obtain ⟨O₄, h3, h4⟩ := takeL_perm h h1
          rw [h3]
          rw [show rdB Y O₃ [] = rdB Y O₄ [] from funext (rdB_perm h4)] at hs
          split at hs
          · rename_i hz; cases hs; simp only [if_pos hz]; exact ⟨_, rfl, h4.cons _⟩
          · cases hs
        · cases hs
      · split at hs
        · rename_i hz; cases hs; simp only [if_pos hz]; exact ⟨_, rfl, h.cons _⟩
        · rename_i hz; cases hs; simp only [if_neg hz]; exact ⟨_, rfl, h⟩
  | erased =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]; cases hs; exact ⟨_, rfl, h.cons _⟩
  | lit l =>
    simp only [stepO] at hs ⊢
    split at hs
    · cases hs
    · rename_i hc; rw [if_neg hc]
      split at hs
      · rename_i hz; cases hs; rw [if_pos hz]; exact ⟨_, rfl, h.cons _⟩
      · rename_i hz; cases hs; rw [if_neg hz]; exact ⟨_, rfl, h⟩
  | _ => simp [stepO] at hs

theorem resetO_perm {y : FVarId} {v : LetValue .impure} {n M σ δ σ' δ' : Nat} {O₁ zs : List FVarId}
    (h : O.Perm O') (hσ : σ + δ' = σ' + δ) (hs : resetO Pg Y Γ O V W Z σ δ n M y v = some (O₁, zs)) :
    zs.length + δ ≤ σ + 1 ∧ ∃ O₂, resetO Pg Y Γ O' V W Z σ' δ' n M y v = some (O₂, zs) ∧ O₁.Perm O₂ := by
  unfold resetO at hs ⊢
  split at hs
  · split at hs
    · split at hs
      · rename_i O₃ zs₁ hO hz
        obtain ⟨O₄, h3, h4⟩ := takeL_perm h hO
        split at hs
        · rename_i hc
          cases hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨hc.2, O₄, ?_, h4⟩
          simp only [h3, hz]
          rw [if_pos]
          simp only [Bool.and_eq_true, decide_eq_true_eq, ← contains_perm h]
          exact ⟨hc.1, by omega⟩
        · cases hs
      · cases hs
    · cases hs
  · cases hs

theorem reuseO_perm {y : FVarId} {v : LetValue .impure} {n σ δ σ' δ' : Nat} {O₁ : List FVarId}
    {W₁ : List (FVarId × Nat)}
    (h : O.Perm O') (hσ : σ + δ' = σ' + δ) (hs : reuseO Pg Y Γ O V W σ δ n y v = some (O₁, W₁)) :
    ∃ O₂, reuseO Pg Y Γ O' V W σ' δ' n y v = some (O₂, W₁) ∧ O₁.Perm O₂ := by
  unfold reuseO at hs ⊢
  split at hs
  · split at hs
    · split at hs
      · rename_i O₃ hO
        obtain ⟨O₄, h3, h4⟩ := takeL_perm h hO
        split at hs
        · rename_i hc
          cases hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          refine ⟨O₄, ?_, h4⟩
          simp only [h3]
          rw [if_pos]
          simp only [Bool.and_eq_true, decide_eq_true_eq, ← contains_perm h]
          exact ⟨hc.1, by omega⟩
        · cases hs
      · cases hs
    · cases hs
  · cases hs

theorem sizeOf_value_lt (d : FunDecl .impure) : sizeOf d.value < sizeOf d := by
  cases d; simp [FunDecl.value]; omega

/-- **The check does not depend on the order of the references, and on the budget only through `σ - δ`.** -/
theorem ownB_move : ∀ (c : Code .impure) {K K' : JCtx} {Γ : TEnv} {O O' V : List FVarId} {W : List (FVarId × Nat)}
    {Z : List (FVarId × FVarId × Nat)} {σ δ σ' δ' : Nat}, KP K K' → O.Perm O' → σ + δ' = σ' + δ →
    ownB Pg F Cs Bs sp Y K Γ O V W Z σ δ c = true → ownB Pg F Cs Bs sp Y K' Γ O' V W Z σ' δ' c = true
  | .return x, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', _, hO, _, h => by
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
    obtain ⟨⟨h1, rfl⟩, h3⟩ := h
    exact ⟨⟨h1, List.singleton_perm.1 hO |>.symm⟩, h3⟩
  | .inc x N cc pp k _, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    exact ⟨⟨⟨⟨h1, by rw [← rdB_perm hO]; exact h2⟩, h3⟩, by omega⟩,
      ownB_move k hK (hO.append_left _) (by omega) h5⟩
  | .dec x N cc pp o k _, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · rename_i w hw
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
      exact ⟨h2.1, ownB_move k hK hO hσ h2.2⟩
    · split at h2
      · rename_i O₁ h3
        obtain ⟨O₂, h4, h5⟩ := takeL_perm hO h3
        simp only [h4]
        exact ownB_move k hK h5 (by omega) h2
      · cases h2
  | .let d k, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    split at h
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i O₁ zs hr
        obtain ⟨hle, O₂, h3, h4⟩ := resetO_perm hO hσ hr
        simp only [h3]
        exact ownB_move k hK (h4.append_left _) (by omega) h2
      · cases h2
    · simp only [Bool.and_eq_true] at h ⊢
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i O₁ W₁ hr
        obtain ⟨O₂, h3, h4⟩ := reuseO_perm hO hσ hr
        simp only [h3]
        exact ownB_move k hK (h4.cons _) (by omega) h2
      · cases h2
    · split at h
      · rename_i t t' ht ht'
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
        obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, hW⟩, hrd⟩, h5⟩ := h
        refine ⟨⟨⟨⟨⟨⟨h1, h2⟩, by rw [← contains_perm hO]; exact h3⟩, h4⟩, hW⟩, by rw [← rdV_perm hO]; exact hrd⟩, ?_⟩
        split at h5
        · rename_i O₁ V₁ a hs
          obtain ⟨O₂, h6, h7⟩ := stepO_perm hO hs
          simp only [h6]
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h5 ⊢
          obtain ⟨h8, h9⟩ := h5
          refine ⟨by omega, ?_⟩
          rw [← stepZ_perm hO]
          split at h9
          · split at h9
            · rename_i x N cc pp k' _
              simp only [Bool.and_eq_true] at h9 ⊢
              exact ⟨h9.1, ownB_move k' hK h7 (by omega) h9.2⟩
            · cases h9
          · exact ownB_move k hK h7 (by omega) h9
        · cases h5
      · cases h
  | .cases cs, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨?_, List.all_eq_true.2 fun a ha => ?_⟩
    · have h1 := h.1
      split at h1
      · rw [← rdB_perm hO]; exact h1
      · exact h1
      · cases h1
    · have := List.all_eq_true.1 h.2 a ha
      obtain ⟨a, ham⟩ := a
      exact ownB_move a.getCode hK hO hσ this
  | .jp d k, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    have hfv : ∀ x, (RC.fv (ctxK K).jpFV d.value).contains x = (RC.fv (ctxK K').jpFV d.value).contains x :=
      contains_congr fun x => ⟨fv_mono d.value _ _ (fun j z hz => (hK.fv j).subset hz) x,
        fv_mono d.value _ _ (fun j z hz => (hK.fv j).symm.subset hz) x⟩
    have hown := hO.filter fun x => (RC.fv (ctxK K').jpFV d.value).contains x && !(jpParams d).contains x
    have hmin : min 1 (σ - δ) = min 1 (σ' - δ') := by omega
    simp only [hfv, hmin] at h
    simp only [Bool.and_eq_true] at h ⊢
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, hw⟩, h7⟩, h8⟩, h9⟩ := h
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, nodupB_complete (hown.nodup_iff.1 (nodupB_sound h5))⟩, ?_⟩, hw⟩, h7⟩, ?_⟩, ?_⟩
    · exact List.all_eq_true.2 fun x hx => List.all_eq_true.1 h6 x (hown.symm.subset hx)
    · exact ownB_move d.value hK (hown.append_left _) rfl h8
    · refine ownB_move k ?_ hO hσ h9
      exact .cons ⟨rfl, rfl, hown, rfl⟩ hK
  | .jmp j args, K, K', Γ, O, O', V, W, Z, σ, δ, σ', δ', hK, hO, hσ, h => by
    rw [ownB] at h ⊢
    split at h
    · rename_i xs hxs
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
      obtain ⟨e1, e2, e3⟩ := hK.ent j
      refine ⟨⟨⟨h1, ?_⟩, by rw [← e1]; omega⟩, by rw [← e3]; exact h4⟩
      obtain ⟨O₂, h5, h6⟩ := takeL_complete (O := O') (xs := xs ++ ownJ K' j) (O' := [])
        (hO.symm.trans ((takeL_sound h2).trans ((e2.append_left xs).append_right [])))
      rw [h5, h6.eq_nil]
    · cases h
  | .unreach _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .uset .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .sset .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .oset .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .setTag .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .del .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
  | .fun .., _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by simp [ownB] at h
termination_by c => sizeOf c
decreasing_by
  all_goals first
    | (simp_wf <;> omega)
    | (have := sizeOf_value_lt d; simp_wf; omega)
    | (have := Array.sizeOf_lt_of_mem ham; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; simp_wf; omega)
    | (subst_vars; simp_wf <;> omega)

end PureVeir.Proof.RcMain.Gate
