module

public import PureVeir.Semantics.Impure

/-!
# Fuel monotonicity of the λpure semantics

A result other than `timeout` is stable under more fuel: `evalCode P n ρ c = r`, `r ≠ .timeout`
and `n ≤ m` give `evalCode P m ρ c = r`, and the same for `evalLet`, `callDecl` and `applyVal`
(`evalCode_mono`, `evalLet_mono`, `callDecl_mono`, `applyVal_mono`). The proof is one induction
on the fuel for the four functions together (`mono_aux`). The converse direction
(`evalCode_timeout_mono` and the others): a timeout at some fuel is a timeout at every smaller
fuel.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir

theorem Res.bind_ok {α β} (a : α) (f : α → Res β) : (Res.ok a >>= f) = f a := rfl
theorem Res.bind_stuck {α β} (f : α → Res β) : ((Res.stuck : Res α) >>= f) = .stuck := rfl
theorem Res.bind_timeout {α β} (f : α → Res β) : ((Res.timeout : Res α) >>= f) = .timeout := rfl

/-- A bind that does not time out is unchanged when its first part is replaced by one that agrees
with it unless it times out, and its continuation by one that agrees with it on the value of the
first part unless it times out. -/
theorem Res.bind_mono {α β} {x x' : Res α} {f f' : α → Res β}
    (h : (x >>= f) ≠ .timeout)
    (hx : x ≠ .timeout → x' = x)
    (hf : ∀ a, x = .ok a → f a ≠ .timeout → f' a = f a) :
    (x' >>= f') = (x >>= f) := by
  cases x with
  | ok a =>
    rw [hx (by intro h'; cases h')]
    exact hf a rfl h
  | stuck => rw [hx (by intro h'; cases h')]; rfl
  | timeout => exact absurd rfl h

end PureVeir

namespace PureVeir.Impure

/-- The four functions of the interpreter at fuel `n` and at fuel `m ≥ n` agree on every
argument where the result at fuel `n` is not a timeout. -/
theorem mono_aux (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c, evalCode P n ρ c ≠ .timeout → evalCode P m ρ c = evalCode P n ρ c) ∧
    (∀ ρ v, evalLet P n ρ v ≠ .timeout → evalLet P m ρ v = evalLet P n ρ v) ∧
    (∀ f vs, callDecl P n f vs ≠ .timeout → callDecl P m f vs = callDecl P n f vs) ∧
    (∀ v vs, applyVal P n v vs ≠ .timeout → applyVal P m v vs = applyVal P n v vs) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih m (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c h
      cases c with
      | «let» d k =>
        simp only [evalCode] at h ⊢
        exact Res.bind_mono h (ihL _ _) (fun a _ ha => ihC _ _ ha)
      | jp d k =>
        simp only [evalCode] at h ⊢
        exact ihC _ _ h
      | jmp j args =>
        simp only [evalCode] at h ⊢
        refine Res.bind_mono h (fun _ => rfl) (fun vs _ hv => ?_)
        split
        · split
          · exact ihC _ _ (by simp_all)
          · rfl
        · rfl
      | cases cs =>
        simp only [evalCode] at h ⊢
        split
        · split
          · exact ihC _ _ (by simp_all)
          · rfl
        · rfl
      | uset x i y k =>
        simp only [evalCode] at h ⊢
        exact Res.bind_mono h (fun _ => rfl) (fun a _ ha => ihC _ _ ha)
      | sset x i off y ty k =>
        simp only [evalCode] at h ⊢
        exact Res.bind_mono h (fun _ => rfl) (fun a _ ha => ihC _ _ ha)
      | inc x m c p k =>
        simp only [evalCode] at h ⊢
        exact ihC _ _ h
      | dec x m c p o k =>
        simp only [evalCode] at h ⊢
        exact ihC _ _ h
      | _ => simp only [evalCode]
    · intro ρ v h
      cases v with
      | fap f args =>
        simp only [evalLet] at h ⊢
        exact Res.bind_mono h (fun _ => rfl) (fun vs _ hv => ihD _ _ hv)
      | fvar f args =>
        simp only [evalLet] at h ⊢
        refine Res.bind_mono h (fun _ => rfl) (fun vs _ hv => ?_)
        split
        · exact ihA _ _ (by simp_all)
        · rfl
      | _ => simp only [evalLet]
    · intro f vs h
      simp only [callDecl] at h ⊢
      split
      · split
        · split
          · exact ihC _ _ (by simp_all)
          · rfl
        · rfl
      · rfl
    · intro v vs h
      match v, vs with
      | _, [] => simp only [applyVal]
      | .pap f us, w :: ws =>
        simp only [applyVal] at h ⊢
        split
        · split
          · rfl
          · rename_i ar har hlt
            simp only [har, hlt] at h
            exact Res.bind_mono h (ihD _ _) (fun r _ hr => ihA _ _ hr)
        · rfl
      | .erased, _ :: _ | .num _, _ :: _ | .str _, _ :: _ | .ctor .., _ :: _ | .jp .., _ :: _ =>
        simp only [applyVal]

variable (P : IProg)

/-- Fuel monotonicity of `evalCode`. -/
theorem evalCode_mono {n m : Nat} {ρ : IEnv} {c : Code .impure} {r : Res IVal}
    (h : evalCode P n ρ c = r) (hr : r ≠ .timeout) (hnm : n ≤ m) : evalCode P m ρ c = r := by
  subst h; exact (mono_aux P n m hnm).1 ρ c hr

/-- Fuel monotonicity of `evalLet`. -/
theorem evalLet_mono {n m : Nat} {ρ : IEnv} {v : LetValue .impure} {r : Res IVal}
    (h : evalLet P n ρ v = r) (hr : r ≠ .timeout) (hnm : n ≤ m) : evalLet P m ρ v = r := by
  subst h; exact (mono_aux P n m hnm).2.1 ρ v hr

/-- Fuel monotonicity of `callDecl`. -/
theorem callDecl_mono {n m : Nat} {f : Name} {vs : List IVal} {r : Res IVal}
    (h : callDecl P n f vs = r) (hr : r ≠ .timeout) (hnm : n ≤ m) : callDecl P m f vs = r := by
  subst h; exact (mono_aux P n m hnm).2.2.1 f vs hr

/-- Fuel monotonicity of `applyVal`. -/
theorem applyVal_mono {n m : Nat} {v : IVal} {vs : List IVal} {r : Res IVal}
    (h : applyVal P n v vs = r) (hr : r ≠ .timeout) (hnm : n ≤ m) : applyVal P m v vs = r := by
  subst h; exact (mono_aux P n m hnm).2.2.2 v vs hr

/-- A timeout at fuel `m` is a timeout at every smaller fuel. -/
theorem evalCode_timeout_mono {n m : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P m ρ c = .timeout) (hnm : n ≤ m) : evalCode P n ρ c = .timeout := by
  cases hn : evalCode P n ρ c with
  | timeout => rfl
  | ok a => rw [evalCode_mono P hn (by intro h'; cases h') hnm] at h; cases h
  | stuck => rw [evalCode_mono P hn (by intro h'; cases h') hnm] at h; cases h

theorem evalLet_timeout_mono {n m : Nat} {ρ : IEnv} {v : LetValue .impure}
    (h : evalLet P m ρ v = .timeout) (hnm : n ≤ m) : evalLet P n ρ v = .timeout := by
  cases hn : evalLet P n ρ v with
  | timeout => rfl
  | ok a => rw [evalLet_mono P hn (by intro h'; cases h') hnm] at h; cases h
  | stuck => rw [evalLet_mono P hn (by intro h'; cases h') hnm] at h; cases h

theorem callDecl_timeout_mono {n m : Nat} {f : Name} {vs : List IVal}
    (h : callDecl P m f vs = .timeout) (hnm : n ≤ m) : callDecl P n f vs = .timeout := by
  cases hn : callDecl P n f vs with
  | timeout => rfl
  | ok a => rw [callDecl_mono P hn (by intro h'; cases h') hnm] at h; cases h
  | stuck => rw [callDecl_mono P hn (by intro h'; cases h') hnm] at h; cases h

theorem applyVal_timeout_mono {n m : Nat} {v : IVal} {vs : List IVal}
    (h : applyVal P m v vs = .timeout) (hnm : n ≤ m) : applyVal P n v vs = .timeout := by
  cases hn : applyVal P n v vs with
  | timeout => rfl
  | ok a => rw [applyVal_mono P hn (by intro h'; cases h') hnm] at h; cases h
  | stuck => rw [applyVal_mono P hn (by intro h'; cases h') hnm] at h; cases h

/-- Fuel monotonicity of `evalDecl`. -/
theorem evalDecl_mono {n m : Nat} {c : Name} {r : Res IVal}
    (h : evalDecl P n c = r) (hr : r ≠ .timeout) (hnm : n ≤ m) : evalDecl P m c = r := by
  subst h
  unfold evalDecl at hr ⊢
  split
  · split
    · split
      · exact evalCode_mono P rfl (by simp_all) hnm
      · rfl
    · rfl
  · rfl

end PureVeir.Impure
