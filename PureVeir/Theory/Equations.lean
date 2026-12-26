module

public import PureVeir.Theory.Mono

/-!
# Unfolding equations of the λpure interpreter

One equation of `evalCode` for each constructor of `Code .impure` (v4.36 names) at fuel `n + 1`,
of `evalLet` for each constructor of `LetValue .impure`, of `callDecl`, and the three cases of
`applyVal` on a partial application (`applyVal_pap_partial`, in `PureVeir/Semantics/Impure.lean`,
`applyVal_pap_exact`, `applyVal_pap_over`). Fuel `0` is a timeout (`evalCode_zero` and the
others).

`Code.fun` has the field `h : pu = .pure`, so it has no value at `.impure`; it has no equation.
The same holds for `LetValue.proj`, `LetValue.const` and `Arg.type`.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir

theorem Res.bind_ok_right {α} (x : Res α) : (x >>= Res.ok) = x := by
  cases x <;> rfl

end PureVeir

namespace PureVeir.Impure

variable (P : IProg)

/-! ## Fuel `0` -/

theorem evalCode_zero (ρ : IEnv) (c : Code .impure) : evalCode P 0 ρ c = .timeout := by
  simp only [evalCode] <;> rfl
theorem evalLet_zero (ρ : IEnv) (v : LetValue .impure) : evalLet P 0 ρ v = .timeout := by
  simp only [evalLet] <;> rfl
theorem callDecl_zero (f : Name) (vs : List IVal) : callDecl P 0 f vs = .timeout := by
  simp only [callDecl] <;> rfl
theorem applyVal_zero (v : IVal) (vs : List IVal) : applyVal P 0 v vs = .timeout := by
  simp only [applyVal] <;> rfl

/-! ## `evalCode` at fuel `n + 1` -/

variable (n : Nat) (ρ : IEnv)

theorem evalCode_let (d : LetDecl .impure) (k : Code .impure) :
    evalCode P (n + 1) ρ (.let d k) =
      (evalLet P n ρ d.value >>= fun v => evalCode P n ((d.fvarId, v) :: ρ) k) := by
  simp only [evalCode] <;> rfl

theorem evalCode_jp (d : FunDecl .impure) (k : Code .impure) :
    evalCode P (n + 1) ρ (.jp d k) = evalCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k := by
  simp only [evalCode] <;> rfl

theorem evalCode_jmp (j : FVarId) (args : Array (Arg .impure)) :
    evalCode P (n + 1) ρ (.jmp j args) =
      (argVals ρ args >>= fun vs =>
        match ρ.find? j with
        | some (.jp ρ' ps body) =>
          if ps.length == vs.length then evalCode P n (bindParams ρ' ps vs) body else .stuck
        | _ => .stuck) := by
  simp only [evalCode] <;> rfl

/-- `jmp` to a join point bound in the environment, with as many arguments as parameters. -/
theorem evalCode_jmp_jp (j : FVarId) (args : Array (Arg .impure)) (ρ' : IEnv) (ps : List FVarId)
    (body : Code .impure) (vs : List IVal) (hj : ρ.find? j = some (.jp ρ' ps body))
    (hvs : argVals ρ args = .ok vs) (hlen : ps.length = vs.length) :
    evalCode P (n + 1) ρ (.jmp j args) = evalCode P n (bindParams ρ' ps vs) body := by
  simp [evalCode, hvs, hj, hlen, Res.bind_ok]

theorem evalCode_cases (cs : Cases .impure) :
    evalCode P (n + 1) ρ (.cases cs) =
      match (ρ.find? cs.discr).bind tagOf with
      | some t =>
        match altForTag cs.alts.toList t with
        | some code => evalCode P n ρ code
        | none => .stuck
      | none => .stuck := by
  simp only [evalCode] <;> rfl

/-- `cases` on a discriminant with tag `t` whose alternative is `code`. -/
theorem evalCode_cases_alt (cs : Cases .impure) (t : Nat) (code : Code .impure)
    (ht : (ρ.find? cs.discr).bind tagOf = some t) (halt : altForTag cs.alts.toList t = some code) :
    evalCode P (n + 1) ρ (.cases cs) = evalCode P n ρ code := by
  simp [evalCode, ht, halt]

-- `evalCode_return` is in `PureVeir/Semantics/Impure.lean`.

theorem evalCode_unreach (ty : Expr) : evalCode P (n + 1) ρ (.unreach ty) = .stuck := by
  simp only [evalCode] <;> rfl

theorem evalCode_uset (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure) :
    evalCode P (n + 1) ρ (.uset x i y k) = (setScalar ρ x y i >>= fun ρ' => evalCode P n ρ' k) := by
  simp only [evalCode] <;> rfl

theorem evalCode_sset (x : FVarId) (i off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure) :
    evalCode P (n + 1) ρ (.sset x i off y ty k) =
      (setScalar ρ x y (i + off) >>= fun ρ' => evalCode P n ρ' k) := by
  simp only [evalCode] <;> rfl

theorem evalCode_oset (x : FVarId) (i : Nat) (y : Arg .impure) (k : Code .impure) :
    evalCode P (n + 1) ρ (.oset x i y k) = .stuck := by
  simp only [evalCode] <;> rfl

theorem evalCode_setTag (x : FVarId) (cidx : Nat) (k : Code .impure) :
    evalCode P (n + 1) ρ (.setTag x cidx k) = .stuck := by
  simp only [evalCode] <;> rfl

/-- `inc` is a no-op of the semantics. -/
theorem evalCode_inc (x : FVarId) (m : Nat) (check persistent : Bool) (k : Code .impure) :
    evalCode P (n + 1) ρ (.inc x m check persistent k) = evalCode P n ρ k := by
  simp only [evalCode]

/-- `dec` is a no-op of the semantics. -/
theorem evalCode_dec (x : FVarId) (m : Nat) (check persistent : Bool) (objs? : Option Nat)
    (k : Code .impure) : evalCode P (n + 1) ρ (.dec x m check persistent objs? k) = evalCode P n ρ k := by
  simp only [evalCode]

theorem evalCode_del (x : FVarId) (k : Code .impure) : evalCode P (n + 1) ρ (.del x k) = .stuck := by
  simp only [evalCode] <;> rfl

/-! ## `evalLet` at fuel `n + 1` -/

theorem evalLet_lit (l : LitValue) : evalLet P (n + 1) ρ (.lit l) = .ok (litVal l) := by
  simp only [evalLet] <;> rfl

theorem evalLet_erased : evalLet P (n + 1) ρ .erased = .ok .erased := by
  simp only [evalLet] <;> rfl

theorem evalLet_ctor (i : CtorInfo) (args : Array (Arg .impure)) :
    evalLet P (n + 1) ρ (.ctor i args) =
      (argVals ρ args >>= fun vs => if vs.length == i.size then .ok (.ctor i vs []) else .stuck) := by
  simp only [evalLet] <;> rfl

theorem evalLet_oproj (i : Nat) (x : FVarId) :
    evalLet P (n + 1) ρ (.oproj i x) =
      match ρ.find? x with
      | some (.ctor _ objs _) => .ofOption objs[i]?
      | _ => .stuck := by
  simp only [evalLet] <;> rfl

theorem evalLet_uproj (i : Nat) (x : FVarId) :
    evalLet P (n + 1) ρ (.uproj i x) = scalarAt (ρ.find? x) i := by
  simp only [evalLet] <;> rfl

theorem evalLet_sproj (m off : Nat) (x : FVarId) :
    evalLet P (n + 1) ρ (.sproj m off x) = scalarAt (ρ.find? x) (m + off) := by
  simp only [evalLet] <;> rfl

theorem evalLet_fap (f : Name) (args : Array (Arg .impure)) :
    evalLet P (n + 1) ρ (.fap f args) = (argVals ρ args >>= fun vs => callDecl P n f vs) := by
  simp only [evalLet] <;> rfl

theorem evalLet_pap (f : Name) (args : Array (Arg .impure)) :
    evalLet P (n + 1) ρ (.pap f args) =
      (argVals ρ args >>= fun vs =>
        match P.arity? f with
        | some ar => if vs.length < ar then .ok (.pap f vs) else .stuck
        | none => .stuck) := by
  simp only [evalLet] <;> rfl

theorem evalLet_fvar (f : FVarId) (args : Array (Arg .impure)) :
    evalLet P (n + 1) ρ (.fvar f args) =
      (argVals ρ args >>= fun vs =>
        match ρ.find? f with
        | some v => applyVal P n v vs
        | none => .stuck) := by
  simp only [evalLet] <;> rfl

theorem evalLet_reset (m : Nat) (x : FVarId) : evalLet P (n + 1) ρ (.reset m x) = .stuck := by
  simp only [evalLet] <;> rfl

theorem evalLet_reuse (x : FVarId) (i : CtorInfo) (u : Bool) (args : Array (Arg .impure)) :
    evalLet P (n + 1) ρ (.reuse x i u args) = .stuck := by
  simp only [evalLet] <;> rfl

theorem evalLet_box (ty : Expr) (x : FVarId) : evalLet P (n + 1) ρ (.box ty x) = .stuck := by
  simp only [evalLet] <;> rfl

theorem evalLet_unbox (x : FVarId) : evalLet P (n + 1) ρ (.unbox x) = .stuck := by
  simp only [evalLet] <;> rfl

theorem evalLet_isShared (x : FVarId) : evalLet P (n + 1) ρ (.isShared x) = .stuck := by
  simp only [evalLet] <;> rfl

/-! ## `callDecl` -/

theorem callDecl_succ (f : Name) (vs : List IVal) :
    callDecl P (n + 1) f vs =
      match P.decl? f with
      | some d =>
        match d.value with
        | .code body =>
          if d.params.size == vs.length then evalCode P n (bindParams [] (declParams d) vs) body
          else .stuck
        | .extern _ => .stuck
      | none =>
        match P.prim? f with
        | some (ar, g) => if ar == vs.length then .ofOption (g vs) else .stuck
        | none => .stuck := by
  simp only [callDecl] <;> rfl

/-- A call of a declaration with code and exactly its arity. -/
theorem callDecl_code (f : Name) (vs : List IVal) (d : Decl .impure) (body : Code .impure)
    (hd : P.decl? f = some d) (hb : d.value = .code body) (hlen : d.params.size = vs.length) :
    callDecl P (n + 1) f vs = evalCode P n (bindParams [] (declParams d) vs) body := by
  simp [callDecl, hd, hb, hlen]

/-- A call of a builtin with exactly its arity. -/
theorem callDecl_prim (f : Name) (vs : List IVal) (ar : Nat) (g : List IVal → Option IVal)
    (hd : P.decl? f = none) (hp : P.prim? f = some (ar, g)) (hlen : ar = vs.length) :
    callDecl P (n + 1) f vs = .ofOption (g vs) := by
  simp [callDecl, hd, hp, hlen]

/-! ## `applyVal` on a partial application -/

theorem applyVal_cons (f : Name) (us : List IVal) (v : IVal) (vs : List IVal) :
    applyVal P (n + 1) (.pap f us) (v :: vs) =
      match P.arity? f with
      | some ar =>
        if (us ++ v :: vs).length < ar then .ok (.pap f (us ++ v :: vs))
        else (callDecl P n f ((us ++ v :: vs).take ar) >>= fun r =>
          applyVal P n r ((us ++ v :: vs).drop ar))
      | none => .stuck := by
  simp only [applyVal] <;> rfl

/-- Applying a value other than a partial application to arguments is stuck. -/
theorem applyVal_not_pap (v : IVal) (hv : ∀ f us, v ≠ .pap f us) (w : IVal) (ws : List IVal) :
    applyVal P (n + 1) v (w :: ws) = .stuck := by
  cases v with
  | pap f us => exact absurd rfl (hv f us)
  | _ => simp only [applyVal]

/-- A partial application that becomes saturated: a call of the declaration. -/
theorem applyVal_pap_exact (f : Name) (us vs : List IVal) (ar : Nat)
    (hvs : vs ≠ []) (har : P.arity? f = some ar) (heq : (us ++ vs).length = ar) :
    applyVal P (n + 2) (.pap f us) vs = callDecl P (n + 1) f (us ++ vs) := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  rw [applyVal_cons, har]
  simp only [heq, Nat.lt_irrefl, ite_false]
  rw [← heq, List.take_length, List.drop_length]
  have : (fun r => applyVal P (n + 1) r []) = Res.ok := by
    funext r; exact applyVal_nil P n r
  rw [this, Res.bind_ok_right]

/-- A partial application applied to more arguments than it lacks: a call of the declaration on
the first ones, then an application of its result to the rest. -/
theorem applyVal_pap_over (f : Name) (us vs : List IVal) (ar : Nat)
    (hvs : vs ≠ []) (har : P.arity? f = some ar) (hgt : ar < (us ++ vs).length) :
    applyVal P (n + 1) (.pap f us) vs =
      (callDecl P n f ((us ++ vs).take ar) >>= fun r => applyVal P n r ((us ++ vs).drop ar)) := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  rw [applyVal_cons, har]
  have : ¬ (us ++ v :: vs).length < ar := by omega
  simp only [this, ite_false]

/-- The general form: a saturated or over-saturated partial application. -/
theorem applyVal_pap_ge (f : Name) (us vs : List IVal) (ar : Nat)
    (hvs : vs ≠ []) (har : P.arity? f = some ar) (hge : ar ≤ (us ++ vs).length) :
    applyVal P (n + 1) (.pap f us) vs =
      (callDecl P n f ((us ++ vs).take ar) >>= fun r => applyVal P n r ((us ++ vs).drop ar)) := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  rw [applyVal_cons, har]
  have : ¬ (us ++ v :: vs).length < ar := by omega
  simp only [this, ite_false]

end PureVeir.Impure
