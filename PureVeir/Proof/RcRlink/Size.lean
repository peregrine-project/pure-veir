module

public import PureVeir.Proof.RcMain.AgreeP
import all Lean.Compiler.LCNF.Basic

/-!
# The evaluator with a budget

`callDeclS P n f vs` evaluates a call as `callDecl` does. It
returns the value together with a budget: a bound for the references that a counted program with reset
and reuse handles in this run. The budget is the one of `costCall` with these changes: a constructor is
charged twice (a reuse passes its fields through one more call), an alternative with object fields has
two units more (a reset), and a literal is always one unit.

The evaluator does not ask that a value has as many fields as the alternative states: the emitted reset
and reuse read the number of fields from the header of the object (`hdrOps`).

`callDeclS_sound`: a result of `callDeclS` is the result of `callDecl`. The converse for a source program:
`Total.lean`.

The scalar fields (`uset`, `sset`, `uproj`, `sproj`) and the counting instructions are stuck: the
fragment of the program theorems has no scalar fields, and a source has no counting instructions.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-- An alternative for the constructor with the tag `t`. -/
def isTag (t : Nat) : Alt .impure → Bool
  | .ctorAlt i _ _ => i.cidx == t
  | _ => false

/-- The default alternative. -/
def isDflt : Alt .impure → Bool
  | .default _ => true
  | _ => false

/-- The alternative that `altForTag` takes. -/
def altOf (alts : List (Alt .impure)) (t : Nat) : Option (Alt .impure) :=
  (alts.find? (isTag t)).or (alts.find? isDflt)

theorem altOf_code (alts : List (Alt .impure)) (t : Nat) :
    altForTag alts t = (altOf alts t).map (·.getCode) := by
  have h1 : ∀ l : List (Alt .impure), l.findSome? (fun
      | .ctorAlt i code _ => if i.cidx == t then some code else none
      | _ => none) = (l.find? (isTag t)).map (·.getCode) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.find?_cons]
      cases a with
      | ctorAlt i code => cases h : i.cidx == t <;> simp only [isTag, h, ite_true] <;> first | rfl | exact ih
      | default code => exact ih
      | alt _ _ _ h => cases h
  have h2 : ∀ l : List (Alt .impure), l.findSome? (fun
      | .default code => some code
      | _ => none) = (l.find? isDflt).map (·.getCode) := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.findSome?_cons, List.find?_cons]
      cases a with
      | ctorAlt i code => exact ih
      | default code => rfl
      | alt _ _ _ h => cases h
  have key : ∀ (a b : Option (Code .impure)) (c d : Option (Alt .impure)), a = c.map (·.getCode) →
      b = d.map (·.getCode) → (a.orElse fun _ => b) = (c.or d).map (·.getCode) := by
    rintro _ _ c d rfl rfl; cases c <;> rfl
  exact key _ _ _ _ (h1 alts) (h2 alts)

/-- The number of object fields that an alternative states. -/
def altSz : Alt .impure → Nat
  | .ctorAlt i _ _ => i.size
  | _ => 0

/-- The alternative is for a constructor with a tag of a box or of an object: its value can be reset. -/
def altTg : Alt .impure → Bool
  | .ctorAlt i _ _ => decide (i.cidx < 245)
  | _ => false

/-- An alternative for a constructor is taken only for its tag. -/
theorem altOf_tag {l : List (Alt .impure)} {t : Nat} {i : CtorInfo} {c : Code .impure} {h : Purity.impure = .impure}
    (ha : altOf l t = some (.ctorAlt i c h)) : i.cidx = t := by
  unfold altOf at ha
  rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩
  · have h2 : isTag t (.ctorAlt i c h) = true := List.find?_some h1
    exact beq_iff_eq.1 h2
  · have := List.find?_some h1; cases this

/-- The units of an alternative: two when it has object fields. -/
def altCr (a : Alt .impure) : Nat := if altSz a = 0 then 0 else 2

mutual
  /-- Evaluate code: the value and the budget. -/
  def evalCodeS (P : IProg) : Nat → IEnv → Code .impure → Res (IVal × Nat)
    | 0, _, _ => .timeout
    | n + 1, ρ, .let d k => do
      let r ← evalLetS P n ρ d.value
      let r' ← evalCodeS P n ((d.fvarId, r.1) :: ρ) k
      .ok (r'.1, r.2 + r'.2)
    | n + 1, ρ, .jp d k => evalCodeS P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args => do
      let vs ← argVals ρ args
      match ρ.find? j with
      | some (.jp ρ' ps body) =>
        if ps.length == vs.length then do
          let r ← evalCodeS P n (bindParams ρ' ps vs) body
          .ok (r.1, args.size + r.2)
        else .stuck
      | _ => .stuck
    | n + 1, ρ, .cases c =>
      match ρ.find? c.discr with
      | some v =>
        match (tagOf v).bind (altOf c.alts.toList) with
        | some a => do
            let r ← evalCodeS P n ρ a.getCode
            .ok (r.1, altCr a + r.2)
        | none => .stuck
      | none => .stuck
    | _ + 1, ρ, .return x =>
      match ρ.find? x with
      | some v => .ok (v, 0)
      | none => .stuck
    | _ + 1, _, _ => .stuck

  /-- Evaluate the value of a `let`. -/
  def evalLetS (P : IProg) : Nat → IEnv → LetValue .impure → Res (IVal × Nat)
    | 0, _, _ => .timeout
    | _ + 1, _, .lit l => .ok (litVal l, 1)
    | _ + 1, _, .erased => .ok (.erased, 1)
    | _ + 1, ρ, .ctor i args _ => do
      let vs ← argVals ρ args
      if vs.length == i.size then .ok (.ctor i vs [], 2 * (args.size + 1)) else .stuck
    | _ + 1, ρ, .oproj i x _ =>
      match ρ.find? x with
      | some (.ctor _ objs _) =>
        match objs[i]? with
        | some v => .ok (v, 1)
        | none => .stuck
      | _ => .stuck
    | n + 1, ρ, .fap f args _ => do
      let vs ← argVals ρ args
      let r ← callDeclS P n f vs
      .ok (r.1, args.size + r.2)
    | _ + 1, ρ, .pap f args _ => do
      let vs ← argVals ρ args
      match P.arity? f with
      | some ar => if vs.length < ar then .ok (.pap f vs, args.size + 1) else .stuck
      | none => .stuck
    | n + 1, ρ, .fvar f args => do
      let vs ← argVals ρ args
      match ρ.find? f with
      | some v => do
        let r ← applyValS P n v vs
        .ok (r.1, 2 + r.2)
      | none => .stuck
    | _ + 1, _, _ => .stuck

  /-- Call a global name with exactly its arity. -/
  def callDeclS (P : IProg) : Nat → Name → List IVal → Res (IVal × Nat)
    | 0, _, _ => .timeout
    | n + 1, f, vs =>
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then evalCodeS P n (bindParams [] (declParams d) vs) body
          else .stuck
        | .extern _ => .stuck
      | none =>
        match P.prim? f with
        | some (ar, g) =>
          if ar == vs.length then
            match g vs with
            | some v => .ok (v, 0)
            | none => .stuck
          else .stuck
        | none => .stuck

  /-- Apply a closure to arguments. -/
  def applyValS (P : IProg) : Nat → IVal → List IVal → Res (IVal × Nat)
    | 0, _, _ => .timeout
    | _ + 1, v, [] => .ok (v, 0)
    | n + 1, .pap f us, vs@(_ :: _) =>
      let all := us ++ vs
      match P.arity? f with
      | some ar =>
        if all.length < ar then .ok (.pap f all, us.length)
        else do
          let r ← callDeclS P n f (all.take ar)
          let r' ← applyValS P n r.1 (all.drop ar)
          .ok (r'.1, us.length + r.2 + r'.2)
      | none => .stuck
    | _ + 1, _, _ :: _ => .stuck
end

/-- **A result of the evaluator with sizes is a result of the evaluator.** -/
theorem evalS_sound (P : IProg) : ∀ n,
    (∀ ρ c r, evalCodeS P n ρ c = .ok r → evalCode P n ρ c = .ok r.1) ∧
    (∀ ρ v r, evalLetS P n ρ v = .ok r → evalLet P n ρ v = .ok r.1) ∧
    (∀ f vs r, callDeclS P n f vs = .ok r → callDecl P n f vs = .ok r.1) ∧
    (∀ v vs r, applyValS P n v vs = .ok r → applyVal P n v vs = .ok r.1) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCodeS, evalLetS, callDeclS, applyValS] at h
  | succ n ih =>
    obtain ⟨iC, iL, iD, iA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c r h
      cases c with
      | «let» d k =>
        simp only [evalCodeS] at h
        obtain ⟨a, h1, h⟩ := bind_ok_inv h
        obtain ⟨b, h2, h⟩ := bind_ok_inv h
        cases h
        simp only [evalCode, iL _ _ _ h1, bind, Res.bind]
        exact iC _ _ _ h2
      | jp d k => simp only [evalCodeS] at h; simp only [evalCode]; exact iC _ _ _ h
      | jmp j args =>
        simp only [evalCodeS] at h
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        simp only [evalCode, h1, bind, Res.bind]
        split at h
        · rename_i ρ' ps body hj
          split at h
          · rename_i hl
            obtain ⟨b, h2, h⟩ := bind_ok_inv h
            cases h
            simp only [hj, hl, ite_true]
            exact iC _ _ _ h2
          · cases h
        · cases h
      | cases cs =>
        simp only [evalCodeS] at h
        split at h
        · rename_i v hv
          split at h
          · rename_i a ha
            obtain ⟨b, h2, h⟩ := bind_ok_inv h
            cases h
            obtain ⟨t, ht, hal⟩ := Option.bind_eq_some_iff.1 ha
            simp only [evalCode, hv, Option.bind_some, ht, altOf_code, hal, Option.map_some]
            exact iC _ _ _ h2
          · cases h
        · cases h
      | «return» x =>
        simp only [evalCodeS] at h
        split at h
        · rename_i v hv; cases h; simp only [evalCode, hv, Res.ofOption]
        · cases h
      | _ => simp [evalCodeS] at h
    · intro ρ v r h
      cases v with
      | lit l => simp only [evalLetS] at h; cases h; simp only [evalLet]
      | erased => simp only [evalLetS] at h; cases h; simp only [evalLet]
      | ctor i args =>
        simp only [evalLetS] at h
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        split at h
        · rename_i hl; cases h; simp only [evalLet, h1, bind, Res.bind, hl, ite_true]
        · cases h
      | oproj i x =>
        simp only [evalLetS] at h
        split at h
        · rename_i hx
          split at h
          · rename_i hv; cases h; simp only [evalLet, hx, hv, Res.ofOption]
          · cases h
        · cases h
      | fap f args =>
        simp only [evalLetS] at h
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        obtain ⟨b, h2, h⟩ := bind_ok_inv h
        cases h
        simp only [evalLet, h1, bind, Res.bind]
        exact iD _ _ _ h2
      | pap f args =>
        simp only [evalLetS] at h
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        split at h
        · rename_i ar har
          split at h
          · rename_i hl; cases h; simp only [evalLet, h1, bind, Res.bind, har, hl, ite_true]
          · cases h
        · cases h
      | fvar f args =>
        simp only [evalLetS] at h
        obtain ⟨vs, h1, h⟩ := bind_ok_inv h
        split at h
        · rename_i v hv
          obtain ⟨b, h2, h⟩ := bind_ok_inv h
          cases h
          simp only [evalLet, h1, bind, Res.bind, hv]
          exact iA _ _ _ h2
        · cases h
      | _ => simp [evalLetS] at h
    · intro f vs r h
      simp only [callDeclS] at h
      simp only [callDecl]
      split at h
      · rename_i d hd
        split at h
        · rename_i b hb
          split at h
          · rename_i hl
            simp only [hd, hb, hl, ite_true]
            exact iC _ _ _ h
          · cases h
        · cases h
      · rename_i hd
        split at h
        · rename_i ar g hp
          split at h
          · rename_i hl
            split at h
            · rename_i v hv; cases h; simp only [hd, hp, hl, ite_true, hv, Res.ofOption]
            · cases h
          · cases h
        · cases h
    · intro v vs r h
      cases vs with
      | nil => simp only [applyValS] at h; cases h; simp only [applyVal]
      | cons u us =>
        cases v with
        | pap f ps =>
          simp only [applyValS] at h
          simp only [applyVal]
          split at h
          · rename_i ar har
            split at h
            · rename_i hl; cases h; simp only [har, hl, ite_true]
            · rename_i hl
              obtain ⟨a, h1, h⟩ := bind_ok_inv h
              obtain ⟨b, h2, h⟩ := bind_ok_inv h
              cases h
              simp only [har, hl, ite_false, iD _ _ _ h1, bind, Res.bind]
              exact iA _ _ _ h2
          · cases h
        | _ => simp [applyValS] at h

theorem callDeclS_sound {P : IProg} {n : Nat} {f : Name} {vs : List IVal} {r : IVal × Nat}
    (h : callDeclS P n f vs = .ok r) : callDecl P n f vs = .ok r.1 := (evalS_sound P n).2.2.1 f vs r h

end PureVeir.Proof.RcRlink
