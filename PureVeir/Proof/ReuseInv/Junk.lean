module

public import PureVeir.Proof.ReuseInv.Rederive
public import PureVeir.Proof.ReuseInv.Avoid
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# Forgotten variables and the generalised call rule

After a step that changes the view other than by extension (a callee with the generalised
specification `CallSpecCV`, a reuse in place), the variables of the λpure environment that the
continuation does not use need not stay related: the caller's argument that the callee consumed
may now be the memory of another object.

* `junkEnv J ρ`: `ρ` with the variables `J` bound to a join-point value (`junkV`), which the
  variable relation does not constrain (not first-class).
* `evalCode_junk`: **the continuation's result is unchanged** when the forgotten variables do not
  occur in it (`NotIn`), for results without join points; the frame lemma of the λpure
  interpreter (`PureVeir.Theory.Frame`, `frame_aux`) under its hypothesis on the builtins
  (`FrameHyp`).
* `varState_keep`: after a step related by `ExtendsV R (L ++ Tx)`, the variables that are kept
  (owned, at an address of `L`, with a value of the fragments; or not of object type) are related
  on the new view.
* `sim_call_cntV`: **the call rule with the generalised callee specification**. The continuation
  starts from the view after the call (the new start view `M'`, with
  `ExtendsV R Tx M M'`), with the variables `J` forgotten; every other first-class variable is
  owned after the call or not of object type.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## Forgotten variables -/

/-- The value of a forgotten variable: a join point, which the variable relation does not
    constrain. -/
def junkV : IVal := .jp [] [] (.return ⟨.anonymous⟩)

theorem junkV_not_firstClass : ¬ IVal.FirstClass junkV := fun h => h

/-- `ρ` with the variables `J` forgotten. -/
def junkEnv (J : List FVarId) (ρ : IEnv) : IEnv := J.map (fun x => (x, junkV)) ++ ρ

theorem junkEnv_cons (x : FVarId) (J : List FVarId) (ρ : IEnv) :
    junkEnv (x :: J) ρ = (x, junkV) :: junkEnv J ρ := rfl

theorem junkEnv_find (J : List FVarId) (ρ : IEnv) (y : FVarId) :
    (junkEnv J ρ).find? y = if y ∈ J then some junkV else ρ.find? y := by
  induction J with
  | nil => simp [junkEnv]
  | cons x J ih =>
    rw [junkEnv_cons, IEnv.find?_cons, ih]
    by_cases hxy : x = y
    · subst hxy; simp
    · have : (x == y) = false := FVarId.beq_false_of_ne hxy
      rw [this]
      simp only [List.mem_cons, Bool.false_eq_true, ite_false]
      by_cases hy : y ∈ J
      · simp [hy]
      · simp [hy, Ne.symm hxy]

theorem IEnv.find?_append (pre ρ : IEnv) (y : FVarId) :
    IEnv.find? (pre ++ ρ) y = (IEnv.find? pre y).or (IEnv.find? ρ y) := by
  induction pre with
  | nil => simp [IEnv.find?_nil]
  | cons b pre ih =>
    obtain ⟨z, v⟩ := b
    rw [List.cons_append, IEnv.find?_cons, IEnv.find?_cons, ih]
    split <;> simp

/-- One forgotten variable that does not occur in the code, below any bindings `pre`. -/
theorem evalCode_drop {Pg : IProg} {x : FVarId} (hP : FrameHyp x Pg) {c : Code .impure}
    (hc : NotIn x c) (n : Nat) (pre ρ : IEnv) (v a : IVal)
    (h : evalCode Pg n (pre ++ (x, v) :: ρ) c = .ok a) (ha : NoJp a) :
    evalCode Pg n (pre ++ ρ) c = .ok a := by
  refine RRel.eq_ok_of_noJp ((frame_aux x Pg hP n).1 (pre ++ (x, v) :: ρ) (pre ++ ρ) c ?_) h ha
  intro y hy
  have hyx : y ≠ x := hy.resolve_right (fun h => h hc)
  rw [IEnv.find?_append, IEnv.find?_append, IEnv.find?_cons]
  have : (x == y) = false := FVarId.beq_false_of_ne (Ne.symm hyx)
  rw [this]
  simp only [Bool.false_eq_true, ite_false]
  exact ORel.refl_find' x _ _
where
  ORel.refl_find' (x : FVarId) (o₁ o₂ : Option IVal) : ORel x (o₁.or o₂) (o₁.or o₂) := by
    cases h : o₁.or o₂ with
    | none => exact .none
    | some v => exact .some (VRel.refl x v)

/-- **The result is unchanged by forgetting variables that the code does not use.** -/
theorem evalCode_junk {Pg : IProg} (hP : ∀ x, FrameHyp x Pg) {c : Code .impure} (n : Nat)
    (pre ρ : IEnv) (a : IVal) (ha : NoJp a) :
    ∀ (J : List FVarId), (∀ x ∈ J, NotIn x c) → evalCode Pg n (pre ++ junkEnv J ρ) c = .ok a →
      evalCode Pg n (pre ++ ρ) c = .ok a
  | [], _, h => h
  | x :: J, hJ, h => by
    rw [junkEnv_cons] at h
    exact evalCode_junk hP n pre ρ a ha J (fun y hy => hJ y (List.mem_cons_of_mem _ hy))
      (evalCode_drop (hP x) (hJ x List.mem_cons_self) n pre (junkEnv J ρ) junkV a h ha)

/-! ## The variables kept across a step of the generalised view relation -/

theorem ListRel.exists_mem {α β : Type} {r : α → β → Prop} {O : List α} {L : List β}
    (h : ListRel r O L) {y : α} (hy : y ∈ O) : ∃ q ∈ L, r y q := by
  induction h with
  | nil => cases hy
  | cons hab _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨q, hq, h⟩ := ih hy
      exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

/-- The relation at a type other than objects does not read the memory. -/
theorem Rv_of_ne_obj {R : RtCtx} {m m' : MemoryState} {t : RTy} {v : IVal} {rv : RuntimeValue}
    (ht : t ≠ .obj) (h : Rv R m t v rv) : Rv R m' t v rv := by
  match t, v, rv, h with
  | .obj, _, _, _ => exact absurd rfl ht
  | .u _, .num _, .int _ (.val _), h => exact h
  | .u _, .erased, .int _ (.val _), h => exact h

/-- The condition on the variables kept by a step: forgotten (`J`), owned after the step with a
    value of the fragments, or not of object type. -/
def KeepOK (env : Compiler.Env) (ρ : IEnv) (J O : List FVarId) : Prop :=
  ∀ y v, ρ.find? y = some v → IVal.FirstClass v → y ∉ J →
    (y ∈ O ∧ RCVal v) ∨ ∃ s t, env.vars[y]? = some (s, t) ∧ t ≠ .obj

/-- **The kept variables are related on the new view.** -/
theorem varState_keep {R : RtCtx} {m₀ m₀' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs : Regs} {J O : List FVarId} {L Tx : List Nat} (hvs : VarState R m₀ env ρ regs)
    (hk : KeepOK env ρ J O) (hLO : ListRel (VarAddr env regs) O L)
    (hext : ExtendsV R (L ++ Tx) m₀ m₀') : VarState R m₀' env (junkEnv J ρ) regs := by
  intro y v hy hfc
  rw [junkEnv_find] at hy
  by_cases hyJ : y ∈ J
  · rw [ite_eq_left hyJ] at hy
    cases hy
    exact absurd hfc junkV_not_firstClass
  · rw [ite_eq_right hyJ] at hy
    obtain ⟨s, t, rv, h1, h2, h3⟩ := hvs y v hy hfc
    rcases hk y v hy hfc hyJ with ⟨hyO, hrc⟩ | ⟨s', t', hs', ht'⟩
    · obtain ⟨q, hqL, s'', hs'', hr'', hq⟩ := ListRel.exists_mem hLO hyO
      rw [h1] at hs''
      simp only [Option.some.injEq, Prod.mk.injEq] at hs''
      obtain ⟨rfl, rfl⟩ := hs''
      rw [h2] at hr''
      cases hr''
      refine ⟨s, .obj, _, h1, h2, ?_⟩
      change RObj R m₀' v (UInt64.ofNat q).toNat
      have e : (UInt64.ofNat q).toNat = q := UInt64.toNat_ofNat_of_lt (show q < 2 ^ 64 from hq)
      have h3' : RObj R m₀ v (UInt64.ofNat q).toNat := h3
      rw [e] at h3' ⊢
      exact hext.vals v q (List.mem_append_left _ hqL) hrc h3'
    · rw [h1] at hs'
      simp only [Option.some.injEq, Prod.mk.injEq] at hs'
      obtain ⟨rfl, rfl⟩ := hs'
      exact ⟨s, t, rv, h1, h2, Rv_of_ne_obj ht' h3⟩

end PureVeir.Proof
