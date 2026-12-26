module

public import Lean.Compiler.LCNF.Basic

/-!
# Base definitions shared with the pure-LCNF semantics

Ported from `proof/LcnfProof/Semantics.lean` of lean-to-lambdabox (
45f6b84, Lean v4.35.0), as far as the λpure semantics needs it: the result type `Res` with its
monad, and the values `Val` of the pure/mono semantics, which the mono builtins
(`PureVeir.Mono.monoPrims`, reused by the impure builtins) take and return. The interpreter of
pure LCNF itself is not ported.

`Val` is a value of pure LCNF: an erased value, a number, a string, a constructor applied to all
its parameters and fields, a closure of a local function or join point, or a partial application
`fn` of a global declaration.
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir

/-- Values of pure LCNF. -/
inductive Val where
  /-- An erased value: a type, a proof, or an erased argument. -/
  | erased
  | nat (n : Nat)
  | str (s : String)
  /-- A constructor applied to all its parameters and fields. -/
  | ctor (name : Name) (args : List Val)
  /-- A local function or join point with its environment; `params` are those still to bind. -/
  | clo (env : List (FVarId × Val)) (params : List FVarId) (body : Code .pure)
  /-- A global declaration applied to fewer arguments than it has parameters. -/
  | fn (decl : Name) (args : List Val)
  deriving Inhabited

abbrev Env := List (FVarId × Val)

def Env.find? (ρ : Env) (x : FVarId) : Option Val := (List.find? (·.1 == x) ρ).map (·.2)

/-- The result of running out of clock is distinct from getting stuck. -/
inductive Res (α : Type) where
  | ok (a : α)
  | stuck
  | timeout
  deriving Inhabited

def Res.bind {α β} : Res α → (α → Res β) → Res β
  | .ok a, f => f a
  | .stuck, _ => .stuck
  | .timeout, _ => .timeout

instance : Monad Res where
  pure := .ok
  bind := Res.bind

def Res.ofOption {α} : Option α → Res α
  | some a => .ok a
  | none => .stuck


/-- First-order values: numbers and constructor trees, with erased parts. -/
inductive FirstOrder : Val → Prop where
  | erased : FirstOrder .erased
  | nat (n : Nat) : FirstOrder (.nat n)
  | ctor (c : Name) (args : List Val) : (∀ a ∈ args, FirstOrder a) → FirstOrder (.ctor c args)

end PureVeir
