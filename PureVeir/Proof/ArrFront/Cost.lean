module

public import PureVeir.Proof.ArrFront.Phi
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The budget of an evaluation with builtins that count

The text of `RCCost.lean` with a budget `pc f vs` for a call of a builtin (there it is 0): the copy of a shared array
makes a reference to each of its elements. The budget bounds the references of a run. The end theorem has no premise on
it: it takes the budget of the run at hand.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.ArrF

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (lbC initK argVals_length)

mutual
  /-- The budget of the evaluation of a code. -/
  def costCodeA (pc : Name → List IVal → Nat) (P : IProg) : Nat → IEnv → Code .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, .let d k => costLetA pc P n ρ d +
      match evalLet P n ρ d.value with
      | .ok v => costCodeA pc P n ((d.fvarId, v) :: ρ) k
      | _ => 0
    | n + 1, ρ, .jp d k => costCodeA pc P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args =>
      match argVals ρ args, ρ.find? j with
      | .ok vs, some (.jp ρ' ps body) =>
        if ps.length == vs.length then args.size + costCodeA pc P n (bindParams ρ' ps vs) body else 0
      | _, _ => 0
    | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => costCodeA pc P n ρ code
        | none => 0
      | none => 0
    | n + 1, ρ, .inc _ _ _ _ k _ => costCodeA pc P n ρ k
    | n + 1, ρ, .dec _ _ _ _ _ k _ => costCodeA pc P n ρ k
    | _ + 1, _, _ => 0

  /-- The budget of the value of a `let`. -/
  def costLetA (pc : Name → List IVal → Nat) (P : IProg) : Nat → IEnv → LetDecl .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, d =>
      match d.value with
      | .lit _ => 1
      | .erased => 1
      | .ctor _ args _ => args.size + 1
      | .oproj .. => 1
      | .pap _ args _ => args.size + 1
      | .fap f args _ =>
        match argVals ρ args with
        | .ok vs => args.size + costCallA pc P n f vs
        | _ => 0
      | .fvar h args =>
        match argVals ρ args, ρ.find? h with
        | .ok [x], some v => 2 + costApply1A pc P n v x
        | _, _ => 0
      | _ => 0

  /-- The budget of a call: the budget of the callee's body, or of the builtin. -/
  def costCallA (pc : Name → List IVal → Nat) (P : IProg) : Nat → Name → List IVal → Nat
    | 0, _, _ => 0
    | n + 1, f, vs =>
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then costCodeA pc P n (bindParams [] (declParams d) vs) body
          else 0
        | .extern _ => 0
      | none => pc f vs

  /-- The budget of `pg_apply_1` on a closure and one argument. -/
  def costApply1A (pc : Name → List IVal → Nat) (P : IProg) : Nat → IVal → IVal → Nat
    | 0, _, _ => 0
    | n + 1, .pap f us, x =>
      match P.arity? f with
      | some ar =>
        if us.length + 1 < ar then us.length else us.length + costCallA pc P n f ((us ++ [x]).take ar)
      | none => 0
    | _ + 1, _, _ => 0
end

variable (pc : Name → List IVal → Nat)

/-- At a fuel where the evaluation returns, the budget does not change with more fuel. -/
theorem costA_mono_aux (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c w, evalCode P n ρ c = .ok w → costCodeA pc P m ρ c = costCodeA pc P n ρ c) ∧
    (∀ ρ (d : LetDecl .impure) w, evalLet P n ρ d.value = .ok w → costLetA pc P m ρ d = costLetA pc P n ρ d) ∧
    (∀ f vs w, callDecl P n f vs = .ok w → costCallA pc P m f vs = costCallA pc P n f vs) ∧
    (∀ v x w, applyVal P n v [x] = .ok w → costApply1A pc P m v x = costApply1A pc P n v x) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih m (by omega)
    obtain ⟨-, mL, -, -⟩ := mono_aux P n m (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c w h
      cases c with
      | «let» d k =>
        simp only [evalCode] at h
        obtain ⟨v, hv, h⟩ := bind_ok_inv h
        simp only [costCodeA, mL ρ d.value (by rw [hv]; simp), ihL ρ d v hv, hv, ihC _ _ _ h]
      | jp d k =>
        simp only [evalCode] at h
        simp only [costCodeA, ihC _ _ _ h]
      | jmp j args =>
        simp only [evalCode] at h
        obtain ⟨vs, hvs, h⟩ := bind_ok_inv h
        simp only [costCodeA, hvs]
        split at h
        · rename_i ρ' ps b hj
          split at h
          · rename_i hl; simp only [hj, hl, ite_true, ihC _ _ _ h]
          · cases h
        · cases h
      | cases cs =>
        simp only [evalCode] at h
        simp only [costCodeA]
        split at h
        · rename_i t ht
          split at h
          · rename_i code hc; simp only [ht, hc, ihC _ _ _ h]
          · cases h
        · cases h
      | inc x n' cc pp k hk => simp only [evalCode] at h; simp only [costCodeA, ihC _ _ _ h]
      | dec x n' cc pp o k hk => simp only [evalCode] at h; simp only [costCodeA, ihC _ _ _ h]
      | _ => simp only [costCodeA]
    · intro ρ d w h
      simp only [costLetA]
      cases hv : d.value with
      | fap f args =>
        rw [hv] at h
        simp only [evalLet] at h
        obtain ⟨vs, hvs, h⟩ := bind_ok_inv h
        simp only [hvs, ihD _ _ _ h]
      | fvar f args =>
        rw [hv] at h
        simp only [evalLet] at h
        obtain ⟨vs, hvs, h⟩ := bind_ok_inv h
        simp only [hvs]
        split
        · rename_i x v e hf
          cases e
          rw [hf] at h
          rw [ihA _ _ _ h]
        · rfl
      | _ => rfl
    · intro f vs w h
      simp only [callDecl] at h
      simp only [costCallA]
      split
      · rename_i d hd
        rw [hd] at h
        simp only at h
        split
        · rename_i body hb
          rw [hb] at h
          simp only at h
          split
          · rename_i he
            simp only [he, ite_true] at h
            rw [ihC _ _ _ h]
          · rfl
        · rfl
      · rfl
    · intro v x w h
      cases v with
      | pap f us =>
        simp only [applyVal] at h
        simp only [costApply1A]
        split
        · rename_i ar har
          rw [har] at h
          simp only at h
          split
          · rfl
          · rename_i hlt
            have hlt' : ¬ (us ++ [x]).length < ar := by simpa using hlt
            simp only [hlt', ite_false] at h
            obtain ⟨r, hr, -⟩ := bind_ok_inv h
            rw [ihD _ _ _ hr]
        · rfl
      | _ => simp only [costApply1A]

open Classical in
/-- The budget of a call that returns, independent of the fuel. -/
noncomputable def costFA (P : IProg) (f : Name) (vs : List IVal) : Nat :=
  if h : ∃ n w, callDecl P n f vs = .ok w then costCallA pc P (Classical.choose h) f vs else 0

open Classical in
/-- The budget of the evaluation of a code that returns, independent of the fuel. -/
noncomputable def costBA (P : IProg) (ρ : IEnv) (c : Code .impure) : Nat :=
  if h : ∃ n w, evalCode P n ρ c = .ok w then costCodeA pc P (Classical.choose h) ρ c else 0

theorem costCallA_eq (P : IProg) {n : Nat} {f : Name} {vs : List IVal} {w : IVal} (h : callDecl P n f vs = .ok w) :
    costCallA pc P n f vs = costFA pc P f vs := by
  classical
  have he : ∃ n w, callDecl P n f vs = .ok w := ⟨n, w, h⟩
  simp only [costFA, he, dite_true]
  obtain ⟨w', hw⟩ := Classical.choose_spec he
  rw [← (costA_mono_aux pc P n _ (Nat.le_max_left n (Classical.choose he))).2.2.1 _ _ _ h,
    (costA_mono_aux pc P _ _ (Nat.le_max_right n (Classical.choose he))).2.2.1 _ _ _ hw]

theorem costCodeA_eq (P : IProg) {n : Nat} {ρ : IEnv} {c : Code .impure} {w : IVal} (h : evalCode P n ρ c = .ok w) :
    costCodeA pc P n ρ c = costBA pc P ρ c := by
  classical
  have he : ∃ n w, evalCode P n ρ c = .ok w := ⟨n, w, h⟩
  simp only [costBA, he, dite_true]
  obtain ⟨w', hw⟩ := Classical.choose_spec he
  rw [← (costA_mono_aux pc P n _ (Nat.le_max_left n (Classical.choose he))).1 _ _ _ h,
    (costA_mono_aux pc P _ _ (Nat.le_max_right n (Classical.choose he))).1 _ _ _ hw]

variable {pc}

theorem letA_inv {P : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {w : IVal}
    (he : evalCode P n ρ (.let d k) = .ok w) :
    ∃ n' v, evalLet P (n' + 1) ρ d.value = .ok v ∧
      evalCode P (n' + 1) ((d.fvarId, v) :: ρ) k = .ok w ∧
      costCodeA pc P n ρ (.let d k) =
        costLetA pc P (n' + 1) ρ d + costCodeA pc P (n' + 1) ((d.fvarId, v) :: ρ) k ∧ n = n' + 2 := by
  obtain ⟨n', v, h1, h2, -, rfl⟩ := let_inv he
  exact ⟨n', v, h1, h2, by simp only [costCodeA, h1], rfl⟩

/-- `initK` changes neither the evaluation nor its cost, and needs no more fuel. -/
theorem initKA_inv {P : IProg} {v : LetValue .impure} {y : FVarId} {k : Code .impure} {n : Nat} {ρ : IEnv} {w : IVal}
    (h : evalCode P n ρ (initK v y k) = .ok w) :
    ∃ n', n' ≤ n ∧ evalCode P n' ρ k = .ok w ∧ costCodeA pc P n' ρ k = costCodeA pc P n ρ (initK v y k) := by
  unfold initK at h ⊢
  split at h
  · cases n with
    | zero => simp [evalCode] at h
    | succ n =>
      simp only [RC.mkInit, evalCode] at h
      exact ⟨n, by omega, h, by simp only [RC.mkInit, costCodeA]⟩
  · exact ⟨n, Nat.le_refl _, h, rfl⟩

theorem lbC_leA {P : IProg} : ∀ (c : Code .impure) (n : Nat) (ρ : IEnv) (w : IVal), evalCode P n ρ c = .ok w →
    lbC c ≤ costCodeA pc P n ρ c
  | c, 0, ρ, w, h => by simp [evalCode] at h
  | .inc x N cc pp k hh, n + 1, ρ, w, h => by
    simp only [evalCode] at h; simp only [lbC, costCodeA]; exact lbC_leA k n ρ w h
  | .dec x N cc pp o k hh, n + 1, ρ, w, h => by
    simp only [evalCode] at h; simp only [lbC, costCodeA]; exact lbC_leA k n ρ w h
  | .let d k, n + 1, ρ, w, h => by
    obtain ⟨n', v, hl, -, hc, -⟩ := letA_inv (pc := pc) h
    rw [hc]
    refine Nat.le_trans ?_ (Nat.le_add_right _ _)
    simp only [lbC]
    simp only [costLetA]
    cases hv : d.value with
    | ctor ci args => simp only; omega
    | pap g args => simp only; omega
    | fap f args =>
      rw [hv] at hl; simp only [evalLet] at hl
      obtain ⟨vs, hvs, -⟩ := bind_ok_inv hl
      simp only [hvs]; omega
    | fvar g args =>
      rw [hv] at hl; simp only [evalLet] at hl
      obtain ⟨vs, hvs, hl⟩ := bind_ok_inv hl
      split at hl
      · rename_i vh hvh
        by_cases h1 : args.size = 1
        · simp only [h1, ite_true]
          have hlen : vs.length = 1 := by rw [argVals_length hvs, h1]
          match vs, hlen with
          | [x], _ => simp only [hvs, hvh]; omega
        · simp only [h1, ite_false]; exact Nat.zero_le _
      · cases hl
    | _ => simp
  | .jmp j args, n + 1, ρ, w, h => by
    simp only [evalCode] at h
    obtain ⟨vs, hvs, h⟩ := bind_ok_inv h
    simp only [lbC, costCodeA, hvs]
    split at h
    · rename_i ρ₁ ps b hj
      split at h
      · rename_i hl; simp only [hj, hl, ite_true]; omega
      · cases h
    · cases h
  | .return _, _ + 1, _, _, _ => Nat.zero_le _
  | .cases _, _ + 1, _, _, _ => Nat.zero_le _
  | .jp _ _, _ + 1, _, _, _ => Nat.zero_le _
  | .unreach _, _ + 1, _, _, _ => Nat.zero_le _
  | .uset .., _ + 1, _, _, _ => Nat.zero_le _
  | .sset .., _ + 1, _, _, _ => Nat.zero_le _
  | .oset .., _ + 1, _, _, _ => Nat.zero_le _
  | .setTag .., _ + 1, _, _, _ => Nat.zero_le _
  | .del .., _ + 1, _, _, _ => Nat.zero_le _
  | .fun .., _ + 1, _, _, _ => Nat.zero_le _

/-! ## The least budget of the values that `phi` maps to given ones -/

theorem exists_least {S : Nat → Prop} (h : ∃ n, S n) : ∃ n, S n ∧ ∀ m, S m → n ≤ m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ m, m < n ∧ S m
    · obtain ⟨m, hm, hs⟩ := h; exact ih m hm hs
    · exact ⟨n, hn, fun m hm => Nat.le_of_not_lt fun hl => h ⟨m, hl, hm⟩⟩

open Classical in
/-- The least number in `S`, 0 if there is none. -/
noncomputable def minB (S : Nat → Prop) : Nat := if h : ∃ n, S n then Classical.choose (exists_least h) else 0

theorem minB_le {S : Nat → Prop} {n : Nat} (h : S n) : minB S ≤ n := by
  classical
  have he : ∃ n, S n := ⟨n, h⟩
  simp only [minB, he, dite_true]
  exact (Classical.choose_spec (exists_least he)).2 n h

theorem minB_mem {S : Nat → Prop} {n : Nat} (h : S n) : S (minB S) := by
  classical
  have he : ∃ n, S n := ⟨n, h⟩
  simp only [minB, he, dite_true]
  exact (Classical.choose_spec (exists_least he)).1

end PureVeir.Proof.RcMain.ArrF
