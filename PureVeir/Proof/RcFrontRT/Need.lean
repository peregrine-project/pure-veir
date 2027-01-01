module

public import PureVeir.Proof.RCCost
public import PureVeir.Proof.RcRet.Need

/-!
# The bytes of an evaluation in which a reuse costs a new object

The text of `RcRet/Need.lean` for a count in which a call of `f` on `vs` costs `XtraB.x f vs` bytes beside the bytes of its
body. In the counted program with reset and reuse the declaration of a reuse has a body that allocates nothing, so
`RcRet.needCall` counts 0 bytes for it; the emitted function allocates a new object when the old one is shared. The
instance for a program (`RcFrontRT/Prog.lean`) gives a reuse the bytes of the new object, in both cases.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

/-- The bytes that a call costs beside those of its body. -/
class XtraB where
  x : Name → List IVal → Nat

variable [XtraB]

mutual
  /-- The bytes of the evaluation of a code. -/
  def needCode (P : IProg) : Nat → IEnv → Code .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, .let d k => needLet P n ρ d +
      match evalLet P n ρ d.value with
      | .ok v => needCode P n ((d.fvarId, v) :: ρ) k
      | _ => 0
    | n + 1, ρ, .jp d k => needCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args =>
      match argVals ρ args, ρ.find? j with
      | .ok vs, some (.jp ρ' ps body) =>
        if ps.length == vs.length then needCode P n (bindParams ρ' ps vs) body else 0
      | _, _ => 0
    | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => needCode P n ρ code
        | none => 0
      | none => 0
    | n + 1, ρ, .uset x i y k _ =>
      match setScalar ρ x y i with
      | .ok ρ' => needCode P n ρ' k
      | _ => 0
    | n + 1, ρ, .sset x i off y _ k _ =>
      match setScalar ρ x y (i + off) with
      | .ok ρ' => needCode P n ρ' k
      | _ => 0
    | n + 1, ρ, .inc _ _ _ _ k _ => needCode P n ρ k
    | n + 1, ρ, .dec _ _ _ _ _ k _ => needCode P n ρ k
    | _ + 1, _, _ => 0

  /-- The bytes of the value of a `let`. -/
  def needLet (P : IProg) : Nat → IEnv → LetDecl .impure → Nat
    | 0, _, _ => 0
    | n + 1, ρ, d =>
      match d.value with
      | .ctor i _ _ => ctorB i
      | .pap .. => 2 ^ 64
      | .fvar .. => 2 ^ 64
      | .fap f args _ =>
        match argVals ρ args with
        | .ok vs => needCall P n f vs
        | _ => 0
      | _ => 0

  /-- The bytes of a call: `XtraB.x`, and those of the callee's body or of the builtin. -/
  def needCall (P : IProg) : Nat → Name → List IVal → Nat
    | 0, _, _ => 0
    | n + 1, f, vs => XtraB.x f vs +
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then needCode P n (bindParams [] (declParams d) vs) body
          else 0
        | .extern _ => 0
      | none => primB f vs
end

/-- At a fuel where the evaluation does not time out, the number of bytes does not change with more fuel. -/
theorem need_mono_aux (P : IProg) : ∀ n m, n ≤ m →
    (∀ ρ c, evalCode P n ρ c ≠ .timeout → needCode P m ρ c = needCode P n ρ c) ∧
    (∀ ρ (d : LetDecl .impure), evalLet P n ρ d.value ≠ .timeout → needLet P m ρ d = needLet P n ρ d) ∧
    (∀ f vs, callDecl P n f vs ≠ .timeout → needCall P m f vs = needCall P n f vs) := by
  intro n
  induction n with
  | zero =>
    intro m _
    refine ⟨?_, ?_, ?_⟩ <;> intro _ _ h <;> simp [evalCode, evalLet, callDecl] at h
  | succ n ih =>
    intro m hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨ihC, ihL, ihD⟩ := ih m (by omega)
    obtain ⟨mC, mL, mD, mA⟩ := mono_aux P n m (by omega)
    refine ⟨?_, ?_, ?_⟩
    · intro ρ c h
      cases c with
      | «let» d k =>
        simp only [evalCode] at h
        have hl : evalLet P n ρ d.value ≠ .timeout := by
          intro e; rw [e] at h; exact h rfl
        simp only [needCode, mL ρ d.value hl, ihL ρ d hl]
        congr 1
        split
        · rename_i v hv
          rw [hv] at h
          exact ihC _ _ h
        · rfl
      | «fun» d k => simp only [needCode]
      | jp d k =>
        simp only [evalCode] at h
        simp only [needCode]
        exact ihC _ _ h
      | jmp j args =>
        simp only [evalCode] at h
        simp only [needCode]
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
        simp only [needCode]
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
      | «return» x => simp only [needCode]
      | uset x i y k hk =>
        simp only [evalCode] at h
        simp only [needCode]
        split
        · rename_i ρ' hs
          rw [hs] at h
          exact ihC _ _ h
        · rfl
      | sset x i off y ty k hk =>
        simp only [evalCode] at h
        simp only [needCode]
        split
        · rename_i ρ' hs
          rw [hs] at h
          exact ihC _ _ h
        · rfl
      | inc x n' cc pp k hk =>
        simp only [evalCode] at h
        simp only [needCode]
        exact ihC _ _ h
      | dec x n' cc pp o k hk =>
        simp only [evalCode] at h
        simp only [needCode]
        exact ihC _ _ h
      | unreach t => simp only [needCode]
      | _ => simp only [needCode]
    · intro ρ d h
      simp only [needLet]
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
      | _ => rfl
    · intro f vs h
      simp only [callDecl] at h
      simp only [needCall]
      congr 1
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

/-- **The cost of a code**: references and bytes. -/
def budC (P : IProg) (n : Nat) (ρ : IEnv) (c : Code .impure) : Bud := ⟨costCode P n ρ c, needCode P n ρ c⟩

/-- **The cost of a `let`.** -/
def budL (P : IProg) (n : Nat) (ρ : IEnv) (d : LetDecl .impure) : Bud := ⟨costLet P n ρ d, needLet P n ρ d⟩

theorem budC_mono (P : IProg) {n m : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P n ρ c ≠ .timeout) (hnm : n ≤ m) : budC P m ρ c = budC P n ρ c := by
  simp only [budC, costCode_mono P h hnm, (need_mono_aux P n m hnm).1 ρ c h]

open Classical in
/-- The cost of a code, independent of the fuel. -/
noncomputable def budB (P : IProg) (ρ : IEnv) (c : Code .impure) : Bud :=
  if h : ∃ n, evalCode P n ρ c ≠ .timeout then budC P (Classical.choose h) ρ c else ⟨0, 0⟩

theorem budC_eq_budB (P : IProg) {n : Nat} {ρ : IEnv} {c : Code .impure}
    (h : evalCode P n ρ c ≠ .timeout) : budC P n ρ c = budB P ρ c := by
  classical
  have he : ∃ n, evalCode P n ρ c ≠ .timeout := ⟨n, h⟩
  simp only [budB, he, dite_true]
  rw [← budC_mono P h (Nat.le_max_left n (Classical.choose he)),
    budC_mono P (Classical.choose_spec he) (Nat.le_max_right n (Classical.choose he))]

open Classical in
/-- **The bytes of a call**, independent of the fuel (`0` for a call that times out at every fuel). -/
noncomputable def needN (P : IProg) (f : Name) (vs : List IVal) : Nat :=
  if h : ∃ n, callDecl P n f vs ≠ .timeout then needCall P (Classical.choose h) f vs else 0

theorem needCall_eq_needN (P : IProg) {n : Nat} {f : Name} {vs : List IVal}
    (h : callDecl P n f vs ≠ .timeout) : needCall P n f vs = needN P f vs := by
  classical
  have he : ∃ n, callDecl P n f vs ≠ .timeout := ⟨n, h⟩
  simp only [needN, he, dite_true]
  rw [← (need_mono_aux P n _ (Nat.le_max_left n (Classical.choose he))).2.2 f vs h,
    (need_mono_aux P _ _ (Nat.le_max_right n (Classical.choose he))).2.2 f vs (Classical.choose_spec he)]

/-- The bytes of a call that returns are at least its extra bytes. -/
theorem xtra_le_needN (P : IProg) {n : Nat} {f : Name} {vs : List IVal} {w : IVal}
    (h : callDecl P n f vs = .ok w) : XtraB.x f vs ≤ needN P f vs := by
  rw [← needCall_eq_needN P (n := n) (by rw [h]; simp)]
  cases n with
  | zero => simp [callDecl] at h
  | succ n => simp only [needCall]; exact Nat.le_add_right _ _

/-- The cost of a call: references and bytes. -/
noncomputable def budF (P : IProg) (f : Name) (vs : List IVal) : Bud := ⟨costF P f vs, needN P f vs⟩

end PureVeir.Proof.RcRet.Tok
