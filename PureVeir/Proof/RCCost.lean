module

public import PureVeir.Proof.RCPassJoin
public import PureVeir.Theory.Mono

/-!
# The budget of an evaluation

The rules of the source judgment `SrcLJ` consume a budget along a body: one unit for an object
literal, an erased value or a projection, `|args| + 1` for a constructor or a partial application,
`|args|` plus the callee's budget for a call, `2` plus the application's budget for a closure
application to one argument (`pg_apply_1`: the captured values of a partial result, the callee's
budget when the application saturates), `|args|` plus the join point's budget for a `jmp`, nothing
for `return`, `cases`, scalar values and reference counting instructions.

`costCode`, `costLet`, `costCall` and `costApply1` compute this budget along the evaluation of
`evalCode` (the values are those of `evalLet`, `callDecl` and `applyVal`); they follow the fuel of
the evaluator, and at a fuel where the evaluation does not time out they do not change with more
fuel (`cost_mono_aux`). `costF` is the budget of a call independent of the fuel. Applications to
several arguments (`appN`, whose rule bounds each step by one constant) have no cost here.
-/

@[expose] public section

namespace PureVeir.Proof

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

mutual
  /-- The budget of the evaluation of a code. -/
  def costCode (P : IProg) : Nat → IEnv → Code .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, .let d k => costLet P n ρ d +
      match evalLet P n ρ d.value with
      | .ok v => costCode P n ((d.fvarId, v) :: ρ) k
      | _ => 0
    | n + 1, ρ, .jp d k => costCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args =>
      match argVals ρ args, ρ.find? j with
      | .ok vs, some (.jp ρ' ps body) =>
        if ps.length == vs.length then args.size + costCode P n (bindParams ρ' ps vs) body else 0
      | _, _ => 0
    | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => costCode P n ρ code
        | none => 0
      | none => 0
    | n + 1, ρ, .uset x i y k _ =>
      match setScalar ρ x y i with
      | .ok ρ' => costCode P n ρ' k
      | _ => 0
    | n + 1, ρ, .sset x i off y _ k _ =>
      match setScalar ρ x y (i + off) with
      | .ok ρ' => costCode P n ρ' k
      | _ => 0
    | n + 1, ρ, .inc _ _ _ _ k _ => costCode P n ρ k
    | n + 1, ρ, .dec _ _ _ _ _ k _ => costCode P n ρ k
    | _ + 1, _, _ => 0

  /-- The budget of the value of a `let`. -/
  def costLet (P : IProg) : Nat → IEnv → LetDecl .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, d =>
      match d.value with
      | .lit _ =>
        match rtyOf d.type with
        | .ok .obj => 1
        | _ => 0
      | .erased => 1
      | .ctor _ args _ => args.size + 1
      | .oproj .. => 1
      | .pap _ args _ => args.size + 1
      | .fap f args _ =>
        match argVals ρ args with
        | .ok vs => args.size + costCall P n f vs
        | _ => 0
      | .fvar h args =>
        match argVals ρ args, ρ.find? h with
        | .ok [x], some v => 2 + costApply1 P n v x
        | _, _ => 0
      | _ => 0

  /-- The budget of a call: the budget of the callee's body. -/
  def costCall (P : IProg) : Nat → Name → List IVal → Nat
    | 0, _, _ => 0
    | n + 1, f, vs =>
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then costCode P n (bindParams [] (declParams d) vs) body
          else 0
        | .extern _ => 0
      | none => 0

  /-- The budget of `pg_apply_1` on a closure and one argument: the captured values when the result
      is partial, plus the callee's budget when the application saturates. -/
  def costApply1 (P : IProg) : Nat → IVal → IVal → Nat
    | 0, _, _ => 0
    | n + 1, .pap f us, x =>
      match P.arity? f with
      | some ar =>
        if us.length + 1 < ar then us.length else us.length + costCall P n f ((us ++ [x]).take ar)
      | none => 0
    | _ + 1, _, _ => 0
end

theorem costCode_let (P : IProg) (n : Nat) (ρ : IEnv) (d : LetDecl .impure) (k : Code .impure) :
    costCode P (n + 1) ρ (.let d k) = costLet P n ρ d +
      match evalLet P n ρ d.value with
      | .ok v => costCode P n ((d.fvarId, v) :: ρ) k
      | _ => 0 := by
  simp only [costCode]

theorem costCode_return (P : IProg) (n : Nat) (ρ : IEnv) (x : FVarId) :
    costCode P (n + 1) ρ (.return x) = 0 := by
  simp only [costCode]

/-- At a fuel where the evaluation does not time out, the budget does not change with more fuel. -/
theorem cost_mono_aux (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c, evalCode P n ρ c ≠ .timeout → costCode P m ρ c = costCode P n ρ c) ∧
    (∀ ρ (d : LetDecl .impure), evalLet P n ρ d.value ≠ .timeout → costLet P m ρ d = costLet P n ρ d) ∧
    (∀ f vs, callDecl P n f vs ≠ .timeout → costCall P m f vs = costCall P n f vs) ∧
    (∀ v x, applyVal P n v [x] ≠ .timeout → costApply1 P m v x = costApply1 P n v x) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih m (by omega)
    obtain ⟨mC, mL, mD, mA⟩ := mono_aux P n m (by omega)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c h
      cases c with
      | «let» d k =>
        simp only [evalCode] at h
        have hl : evalLet P n ρ d.value ≠ .timeout := by
          intro e; rw [e] at h; exact h rfl
        simp only [costCode, mL ρ d.value hl, ihL ρ d hl]
        congr 1
        split
        · rename_i v hv
          rw [hv] at h
          exact ihC _ _ h
        · rfl
      | «fun» d k => simp only [costCode]
      | jp d k =>
        simp only [evalCode] at h
        simp only [costCode]
        exact ihC _ _ h
      | jmp j args =>
        simp only [evalCode] at h
        simp only [costCode]
        split
        · rename_i vs ρ' ps body hvs hj
          rw [hvs] at h
          simp only [Res.bind_ok, hj] at h
          split
          · rename_i he
            simp only [he, ite_true] at h
            rw [ihC _ _ h]
          · rfl
        · rfl
      | cases cs =>
        simp only [evalCode] at h
        simp only [costCode]
        split
        · rename_i t ht
          rw [ht] at h
          simp only at h
          split
          · rename_i code hc
            rw [hc] at h
            exact ihC _ _ h
          · rfl
        · rfl
      | «return» x => simp only [costCode]
      | uset x i y k hk =>
        simp only [evalCode] at h
        simp only [costCode]
        split
        · rename_i ρ' hs
          rw [hs] at h
          exact ihC _ _ h
        · rfl
      | sset x i off y ty k hk =>
        simp only [evalCode] at h
        simp only [costCode]
        split
        · rename_i ρ' hs
          rw [hs] at h
          exact ihC _ _ h
        · rfl
      | inc x n' cc pp k hk =>
        simp only [evalCode] at h
        simp only [costCode]
        exact ihC _ _ h
      | dec x n' cc pp o k hk =>
        simp only [evalCode] at h
        simp only [costCode]
        exact ihC _ _ h
      | unreach t => simp only [costCode]
      | _ => simp only [costCode]
    · intro ρ d h
      simp only [costLet]
      cases hv : d.value with
      | fap f args =>
        rw [hv] at h
        simp only [evalLet] at h
        simp only
        split
        · rename_i vs hvs
          rw [hvs] at h
          simp only [Res.bind_ok] at h
          rw [ihD _ _ h]
        · rfl
      | fvar f args =>
        rw [hv] at h
        simp only [evalLet] at h
        simp only
        split
        · rename_i x v hvs hf
          rw [hvs] at h
          simp only [Res.bind_ok, hf] at h
          rw [ihA _ _ h]
        · rfl
      | _ => rfl
    · intro f vs h
      simp only [callDecl] at h
      simp only [costCall]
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
            rw [ihC _ _ h]
          · rfl
        · rfl
      · rfl
    · intro v x h
      cases v with
      | pap f us =>
        simp only [applyVal] at h
        simp only [costApply1]
        split
        · rename_i ar har
          rw [har] at h
          simp only at h
          split
          · rfl
          · rename_i hlt
            have hlt' : ¬ (us ++ [x]).length < ar := by simpa using hlt
            simp only [hlt', ite_false] at h
            have hc : callDecl P n f ((us ++ [x]).take ar) ≠ .timeout := by
              intro e; rw [e] at h; exact h rfl
            rw [ihD _ _ hc]
        · rfl
      | _ => simp only [costApply1]

/-- **Fuel monotonicity of the budget**: at a fuel where the evaluation does not time out, more
    fuel gives the same budget. -/
theorem costCode_mono (P : IProg) {n m : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P n ρ c ≠ .timeout) (hnm : n ≤ m) : costCode P m ρ c = costCode P n ρ c :=
  (cost_mono_aux P n m hnm).1 ρ c h

theorem costCall_mono (P : IProg) {n m : Nat} {f : Name} {vs : List IVal}
    (h : callDecl P n f vs ≠ .timeout) (hnm : n ≤ m) : costCall P m f vs = costCall P n f vs :=
  (cost_mono_aux P n m hnm).2.2.1 f vs h

open Classical in
/-- **The budget of a call**, independent of the fuel: the budget at some fuel where the call does
    not time out (`0` for a call that times out at every fuel). -/
noncomputable def costF (P : IProg) (f : Name) (vs : List IVal) : Nat :=
  if h : ∃ n, callDecl P n f vs ≠ .timeout then costCall P (Classical.choose h) f vs else 0

/-- At every fuel where the call does not time out, its budget is `costF`. -/
theorem costCall_eq_costF (P : IProg) {n : Nat} {f : Name} {vs : List IVal}
    (h : callDecl P n f vs ≠ .timeout) : costCall P n f vs = costF P f vs := by
  classical
  have he : ∃ n, callDecl P n f vs ≠ .timeout := ⟨n, h⟩
  simp only [costF, he, dite_true]
  have h1 := costCall_mono P h (Nat.le_max_left n (Classical.choose he))
  have h2 := costCall_mono P (Classical.choose_spec he) (Nat.le_max_right n (Classical.choose he))
  rw [← h1, h2]

end PureVeir.Proof
