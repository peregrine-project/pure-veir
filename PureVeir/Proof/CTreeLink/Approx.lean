module

public import PureVeir.Proof.CTreeLink.Pred
import all Init.Internal.Order.Basic
import all CTree.Defs

/-!
# The order of approximations

lean-ctrees orders trees by approximation (`CTree.le_unfold`): the silent spin is below every
tree, and otherwise two trees are related when they have the same head and related children.
Its least fixpoints are the trees of `CTree.iter`, `CTree.interp` and `CTree.mrec`. The run into
`Out` is monotone for this order (`runH_le`), and on trees without visible choice a tree below
another has the same outcome unless it diverges (`obs_eq_of_le`): the Kleene approximations of a
tree approximate its outcome. Together with the iterates of the call knot (`knotN_le_knotO`,
`knotO_reach`, `Run.lean`) these are the two orders of approximation of the development.
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

variable {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type}

/-- **The run is monotone in the order of approximations of trees.** -/
theorem runH_le (h : (i : EIn) → Out (E i)) (ch : (c : CIn) → C c) {t u : CTree E C R}
    (htu : t ⊑ u) : runH h ch t ⊑ runH h ch u := by
  refine runH.fixpoint_induct h ch (fun f => ∀ t u : CTree E C R, t ⊑ u → f t ⊑ runH h ch u)
    (admissible_pi _ fun t => admissible_pi _ fun u =>
      Out.admissible_at t (fun x => t ⊑ u → x ⊑ runH h ch u) fun _ => Out.div_le _) ?_ t u htu
  intro f hf t u htu
  have htu' := htu
  rw [CTree.le_unfold] at htu'
  rcases htu' with rfl | ⟨r, rfl, rfl⟩ | ⟨i, t', u', rfl, rfl, hk⟩ | ⟨i, t', u', rfl, rfl, hk⟩
  · dsimp only
    rw [CTree.spin.eq_1]
    simp only [unfold_tau1]
    exact hf _ _ htu
  · simp only [unfold_ret, runH_ret]; exact PartialOrder.rel_refl
  · rcases i with (c | c)
    · cases c
      simp only [unfold_tauG, runH_tauG_inl]
      exact hf _ _ (hk _)
    · simp only [unfold_tauG, runH_tauG_inr]
      exact hf _ _ (hk _)
  · simp only [unfold_vis, runH_vis]
    exact Out.bind_rel PartialOrder.rel_refl fun b => hf _ _ (hk _)

/-- A final tree below another has its outcome, unless it diverges. -/
theorem obs_eq_of_le {t u : BTree R} (htu : t ⊑ u) (hd : ¬ Diverges t) : obs t = obs u :=
  Out.eq_of_le (runH_le h₀ noCh htu) (fun h => hd (obs_eq_div_iff.mp h))

/-- The spin is below every tree, and diverges. -/
theorem spin_le (u : CTree E C R) : (CTree.spin : CTree E C R) ⊑ u := by
  rw [CTree.le_unfold]; exact .inl rfl

end PureVeir.CTreeLink
