module

public import Lean.Compiler.LCNF.Basic
public import PureVeir.Semantics.Base


/-!
# A semantics for impure LCNF at the `toImpure` stage (λpure)

Lean 4.35 lowers the mono phase of LCNF to `Code .impure` with the pass `toImpure`
(`Lean/Compiler/LCNF/ToImpure.lean`); the passes after it (`insertResetReuse`, `explicitBoxing`,
`explicitRc`, ...) add memory management. The output of `toImpure` is λpure of Ullrich and
de Moura (IFL 2019): first-order code over constructor objects, with partial applications as the
only closures. This file gives an interpreter for it, in the style of `PureVeir.Semantics.Base`: a
functional big-step semantics with a clock, structural on the clock, with the same `Res`.

What `toImpure` produces (read from `ToImpure.lean`):
* `let x := ctor i ys`: `i : CtorInfo` gives the constructor name, its tag `cidx`, and the numbers
  of object fields (`size`), `USize` fields (`usize`) and bytes of other scalar fields (`ssize`);
  `ys` are the object fields only. The scalar fields are written by `uset x i y` and
  `sset x n off y ty` right after the allocation. A constructor of an enumeration (a type whose
  constructors have no relevant field) is not a `ctor` but a literal: its tag as a `UInt8`
  (`UInt16`, `UInt32`) number. A structure with one relevant field is that field.
* `oproj i x` reads object field `i`; `uproj i x` and `sproj n off x` read scalar fields. They come
  from `proj` and from the fields bound by a `cases` alternative (`Alt.toImpure`).
* `cases` has alternatives `ctorAlt i k` and `default k`, selected by the tag of the discriminant
  (`lean_obj_tag`: the tag of an object, or the number of a scalar). Alternatives bind no
  variables: the fields are projected in `k`.
* `fap f ys` calls `f` with exactly its arity; `pap f ys` is a partial application (`ys` shorter
  than the arity); an over-application of a constant is `let z := fap f ys₁; let x := z ys₂`;
  `fvar f ys` applies a closure.
* Join points (`jp`, `jmp`) as in the pure phases, with erased parameters removed. No local
  function (`fun`) remains: lambda lifting ran in the mono phase.

Values (`IVal`): erased values (`box(0)`), numbers (`Nat`, the fixed-width types, `Char`, and the
tags of enumerations), strings, constructor objects (`CtorInfo`, object fields, scalar fields), and
partial applications `pap f args` of top-level declarations. A join point is bound in the
environment to `IVal.jp`, which is not a first-class value.

The reference-counting instructions `inc` and `dec` (inserted by `PureVeir.Compiler.RC`, the owned-only development)
are no-ops: they take one step of the clock and change no value. The other constructs that
`toImpure` does not produce (`reset`, `reuse`, `box`, `unbox`, `isShared`, `oset`, `setTag`, `del`)
are stuck. `uset`, `sset`, `uproj` and `sproj` *are* produced
by `toImpure` (constructors with scalar fields, e.g. a structure with a `UInt8` field) and are
interpreted: a scalar field is stored in the object under its index (`uset`/`uproj`) or under
`n + off` (`sset`/`sproj`, where `n = size + usize`), which cannot collide.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir.Impure

/-- Values of impure LCNF at the `toImpure` stage. -/
inductive IVal where
  /-- An erased value (`box(0)` at run time). -/
  | erased
  /-- A number: a `Nat`, a fixed-width number, a `Char`, or the tag of an enumeration. -/
  | num (n : Nat)
  | str (s : String)
  /-- A constructor object: its `CtorInfo`, its object fields, and its scalar fields by key. -/
  | ctor (info : CtorInfo) (objs : List IVal) (scalars : List (Nat × Nat))
  /-- A top-level declaration applied to fewer arguments than its arity. -/
  | pap (f : Name) (args : List IVal)
  /-- A join point with its environment (bound only to join-point variables). -/
  | jp (env : List (FVarId × IVal)) (params : List FVarId) (body : Code .impure)
  deriving Inhabited

abbrev IEnv := List (FVarId × IVal)

def IEnv.find? (ρ : IEnv) (x : FVarId) : Option IVal := (List.find? (·.1 == x) ρ).map (·.2)

/-- What the semantics needs of the global environment. -/
structure IProg where
  /-- The `toImpure`-stage declaration of a global name, if it has code. -/
  decl? : Name → Option (Decl .impure)
  /-- Builtins: arity and meaning, for declarations without code. -/
  prim? : Name → Option (Nat × (List IVal → Option IVal))

def argVal (ρ : IEnv) : Arg .impure → Res IVal
  | .fvar x => .ofOption (ρ.find? x)
  | _ => .ok .erased

def argVals (ρ : IEnv) (args : Array (Arg .impure)) : Res (List IVal) :=
  args.toList.mapM (argVal ρ)

def bindParams (ρ : IEnv) (ps : List FVarId) (vs : List IVal) : IEnv := (ps.zip vs).reverse ++ ρ

def declParams (d : Decl .impure) : List FVarId := d.params.toList.map (·.fvarId)

def jpParams (d : FunDecl .impure) : List FVarId := d.params.toList.map (·.fvarId)

/-- A literal as a value. -/
def litVal : LitValue → IVal
  | .nat n => .num n
  | .str s => .str s
  | .uint8 v => .num v.toNat
  | .uint16 v => .num v.toNat
  | .uint32 v => .num v.toNat
  | .uint64 v => .num v.toNat
  | .usize v => .num v.toNat

/-- The tag that a `cases` reads: the tag of an object, the number of a scalar. -/
def tagOf : IVal → Option Nat
  | .ctor i _ _ => some i.cidx
  | .num n => some n
  | _ => none

/-- The alternative of a tag, else the default alternative. -/
def altForTag (alts : List (Alt .impure)) (t : Nat) : Option (Code .impure) :=
  (alts.findSome? fun
    | .ctorAlt i code _ => if i.cidx == t then some code else none
    | _ => none).orElse fun _ => alts.findSome? fun
    | .default code => some code
    | _ => none

/-- A scalar field of an object, by key. -/
def scalarAt (v : Option IVal) (key : Nat) : Res IVal :=
  match v with
  | some (.ctor _ _ sc) => .ofOption ((sc.find? (·.1 == key)).map (.num ·.2))
  | _ => .stuck

/-- The object `x` of `ρ` with a scalar field written. -/
def setScalar (ρ : IEnv) (x y : FVarId) (key : Nat) : Res IEnv :=
  match ρ.find? x, ρ.find? y with
  | some (.ctor i objs sc), some (.num m) => .ok ((x, .ctor i objs ((key, m) :: sc)) :: ρ)
  | _, _ => .stuck

/-- The arity of a global name: the number of parameters of its declaration, or of its builtin. -/
def IProg.arity? (P : IProg) (f : Name) : Option Nat :=
  match P.decl? f with
  | some d => some d.params.size
  | none => (P.prim? f).map (·.1)

mutual
  /-- Evaluate code in an environment. -/
  def evalCode (P : IProg) : Nat → IEnv → Code .impure → Res IVal
    | 0, _, _ => .timeout
    | n + 1, ρ, .let d k => do
      let v ← evalLet P n ρ d.value
      evalCode P n ((d.fvarId, v) :: ρ) k
    | n + 1, ρ, .jp d k => evalCode P n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
    | n + 1, ρ, .jmp j args => do
      let vs ← argVals ρ args
      match ρ.find? j with
      | some (.jp ρ' ps body) =>
        if ps.length == vs.length then evalCode P n (bindParams ρ' ps vs) body else .stuck
      | _ => .stuck
    | n + 1, ρ, .cases c =>
      match (ρ.find? c.discr).bind tagOf with
      | some t =>
        match altForTag c.alts.toList t with
        | some code => evalCode P n ρ code
        | none => .stuck
      | none => .stuck
    | _ + 1, ρ, .return x => .ofOption (ρ.find? x)
    | n + 1, ρ, .uset x i y k _ => do evalCode P n (← setScalar ρ x y i) k
    | n + 1, ρ, .sset x i off y _ k _ => do evalCode P n (← setScalar ρ x y (i + off)) k
    -- reference counting: `inc` and `dec` change no value
    | n + 1, ρ, .inc _ _ _ _ k _ => evalCode P n ρ k
    | n + 1, ρ, .dec _ _ _ _ _ k _ => evalCode P n ρ k
    | _ + 1, _, _ => .stuck

  /-- Evaluate the value of a `let`. -/
  def evalLet (P : IProg) : Nat → IEnv → LetValue .impure → Res IVal
    | 0, _, _ => .timeout
    | _ + 1, _, .lit l => .ok (litVal l)
    | _ + 1, _, .erased => .ok .erased
    | _ + 1, ρ, .ctor i args _ => do
      let vs ← argVals ρ args
      if vs.length == i.size then .ok (.ctor i vs []) else .stuck
    | _ + 1, ρ, .oproj i x _ =>
      match ρ.find? x with
      | some (.ctor _ objs _) => .ofOption objs[i]?
      | _ => .stuck
    | _ + 1, ρ, .uproj i x _ => scalarAt (ρ.find? x) i
    | _ + 1, ρ, .sproj m off x _ => scalarAt (ρ.find? x) (m + off)
    | n + 1, ρ, .fap f args _ => do
      let vs ← argVals ρ args
      callDecl P n f vs
    | _ + 1, ρ, .pap f args _ => do
      let vs ← argVals ρ args
      match P.arity? f with
      | some ar => if vs.length < ar then .ok (.pap f vs) else .stuck
      | none => .stuck
    | n + 1, ρ, .fvar f args => do
      let vs ← argVals ρ args
      match ρ.find? f with
      | some v => applyVal P n v vs
      | none => .stuck
    | _ + 1, _, _ => .stuck

  /-- Call a global name with exactly its arity. -/
  def callDecl (P : IProg) : Nat → Name → List IVal → Res IVal
    | 0, _, _ => .timeout
    | n + 1, f, vs =>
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
        | none => .stuck

  /-- Apply a closure to arguments: partial, saturating, or over-application. -/
  def applyVal (P : IProg) : Nat → IVal → List IVal → Res IVal
    | 0, _, _ => .timeout
    | _ + 1, v, [] => .ok v
    | n + 1, .pap f us, vs@(_ :: _) =>
      let all := us ++ vs
      match P.arity? f with
      | some ar =>
        if all.length < ar then .ok (.pap f all)
        else do
          let r ← callDecl P n f (all.take ar)
          applyVal P n r (all.drop ar)
      | none => .stuck
    | _ + 1, _, _ :: _ => .stuck
end

/-- Run a declaration without parameters; a declaration with parameters is a closure. -/
def evalDecl (P : IProg) (fuel : Nat) (c : Name) : Res IVal :=
  match P.decl? c with
  | some d =>
    match d.value with
    | .code body => if d.params.isEmpty then evalCode P fuel [] body else .ok (.pap c [])
    | .extern _ => .stuck
  | none => .stuck

/-! ## Equations

The clock is the only measure; the equations below are those of the definitions. -/

theorem evalCode_return (P : IProg) (n : Nat) (ρ : IEnv) (x : FVarId) :
    evalCode P (n + 1) ρ (.return x) = .ofOption (ρ.find? x) := by
  simp [evalCode]

theorem applyVal_nil (P : IProg) (n : Nat) (v : IVal) : applyVal P (n + 1) v [] = .ok v := by
  simp [applyVal]

/-- A partial application that stays partial evaluates to a larger partial application. -/
theorem applyVal_pap_partial (P : IProg) (n : Nat) (f : Name) (us vs : List IVal) (ar : Nat)
    (hvs : vs ≠ []) (har : P.arity? f = some ar) (hlt : (us ++ vs).length < ar) :
    applyVal P (n + 1) (.pap f us) vs = .ok (.pap f (us ++ vs)) := by
  obtain ⟨v, vs, rfl⟩ := List.exists_cons_of_ne_nil hvs
  simp only [List.length_append, List.length_cons] at hlt
  simp [applyVal, har]
  omega

end PureVeir.Impure
