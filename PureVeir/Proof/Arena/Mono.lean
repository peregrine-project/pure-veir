module

public import PureVeir.Proof.Arena.Knot
public import PureVeir.Proof.SimCfgCases.ModelFuel
public import PureVeir.Proof.SimCfgCases.Complete

/-!
# More depth and more fuel keep the outcome

`knotG_mono`: with more call depth and more fuel a run of the knot has the same outcome, or the shorter run ran
out (`fail none`). `okOrFail_of_model`: a specification of the arena's run that holds whenever the model's run
at the same depth and fuel does not fail holds at every depth and fuel, if the model's run succeeds at one.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren PureVeir.Proof.RcMain

variable {T : MTy → TypeAttr}

/-- Limits of ordered functionals are ordered. -/
theorem limF_mono {F F' : CallOracle → CallOracle} (hm : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F c₁) (F c₂))
    (hm' : ∀ {c₁ c₂}, OFLe c₁ c₂ → OFLe (F' c₁) (F' c₂)) (h : ∀ c, OFLe (F c) (F' c)) :
    OFLe (limF F) (limF F') := by
  have hc : ∀ k, OFLe (chainF F k) (chainF F' k) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ => .inr rfl
    | succ k ih => exact (h _).trans (hm' ih)
  intro s a m
  by_cases hex : ∃ n, chainF F n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    have h1 := (hc n s a m).resolve_left hn
    exact .inr (by rw [limF_eq hm hn, limF_eq hm' (n := n) (by rw [← h1]; exact hn), h1])
  · exact .inl (by unfold limF; rw [dif_neg hex])

theorem run_mono {c₁ c₂ : CallOracle} (h : OFLe c₁ c₂) {f f' : Nat} (hf : f ≤ f') (fn : MFunc)
    (a : Array RuntimeValue) (m : MemoryState) : FLe (runFuncCFG T c₁ f fn a m) (runFuncCFG T c₂ f' fn a m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hf
  exact (runFuncCFG_fle h f fn a m).trans (runFuncCFG_fuel_fle T c₂ f k fn a m)

variable {al fr mu : AllocFn} {fi fi' : Nat}

theorem rcG_le {E E' : CallOracle} (hfi : fi ≤ fi') (hE : OFLe E E') (c : CallOracle) :
    OFLe (rcG al fr T fi E c) (rcG al fr T fi' E' c) := by
  intro s a m
  unfold rcG
  split
  · exact run_mono (fun _ _ _ => .inr rfl) (by omega) _ _ _
  split
  · exact run_mono (fun _ _ _ => .inr rfl) (by omega) _ _ _
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  · exact hE s a m

/-- **More depth and more fuel**: the outcome stays, or the shorter run ran out. -/
theorem knotG_mono {t : List (ByteArray × MFunc)} (hfi : fi ≤ fi') {f f' : Nat} (hf : f ≤ f') :
    ∀ {n n' : Nat}, n ≤ n' → OFLe (knotG al fr mu (fun _ g => g) T fi (fueled f t) n)
      (knotG al fr mu (fun _ g => g) T fi' (fueled f' t) n')
  | 0, n', _ => by
    rw [knotG_eq, knotG_eq]
    exact limF_mono rcG_mono rcG_mono (rcG_le hfi fun _ _ _ => .inl rfl)
  | n + 1, 0, h => absurd h (Nat.not_succ_le_zero n)
  | n + 1, n' + 1, h => by
    have ih := knotG_mono (t := t) hfi hf (Nat.le_of_succ_le_succ h)
    rw [knotG_eq, knotG_eq]
    refine limF_mono rcG_mono rcG_mono (rcG_le hfi fun s a m => ?_)
    simp only [extG, tabE, fueled, List.find?_map]
    cases hq : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f, q.2)) with
    | none =>
      have hq' : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f', q.2)) = none := hq
      simp only [hq', Option.map_none]
      exact .inr rfl
    | some q =>
      have hq' : t.find? ((fun q => q.1 == s) ∘ fun q => (q.1, f', q.2)) = some q := hq
      simp only [hq', Option.map_some]
      exact run_mono ih hf _ _ _

/-- **From one successful run of the model to every run with the arena.** If the specification `Q` holds of the
    arena's run whenever the model's run at the same depth and fuel does not fail, and the model's run succeeds
    at some depth and fuel, then `Q` holds of the arena's run at every depth and fuel. -/
theorem okOrFail_of_model [OvfRt] {t : List (ByteArray × MFunc)} {s : ByteArray} {a : Array RuntimeValue}
    {m m₀ : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop} (j : Nat)
    (h : ∀ fi f n, (∀ e, @knotRC OvfRt.model T fi (fueled (f + j) t) n s a m₀ ≠ .fail e) →
      OkOrFail (knotA T fi (fueled (f + j) t) n s a m) Q)
    (hm : ∃ fi f n r, @knotRC OvfRt.model T fi (fueled (f + j) t) n s a m₀ = .ok r) (fi f n : Nat) :
    OkOrFail (knotA T fi (fueled (f + j) t) n s a m) Q := by
  obtain ⟨fi₁, f₁, n₁, r, hr⟩ := hm
  have e : ∀ fi fns n, @knotRC OvfRt.model T fi fns n = knotG pgAlloc pgFreeModel modelMul (fun _ g => g) T fi fns n :=
    fun fi fns n => (@knotG_model T fi OvfRt.model fns n).symm
  have h1 : @knotRC OvfRt.model T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) s a m₀ = .ok r := by
    rw [e] at hr ⊢
    exact (knotG_mono (Nat.le_max_right _ _) (by omega) (Nat.le_max_right _ _) s a m₀).ok_of hr
  have h2 := h (max fi fi₁) (max f f₁) (max n n₁) fun e he => by rw [h1] at he; cases he
  rcases knotG_mono (al := raAlloc T slowFail) (fr := raFree T) (mu := arMul) (T := T) (t := t)
    (Nat.le_max_left fi fi₁) (show f + j ≤ max f f₁ + j by omega) (Nat.le_max_left n n₁) s a m with h3 | h3
  · exact .inl ⟨none, h3⟩
  · have h4 : knotA T fi (fueled (f + j) t) n s a m =
      knotA T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) s a m := h3
    rw [h4]; exact h2

end PureVeir.Proof.Arena
