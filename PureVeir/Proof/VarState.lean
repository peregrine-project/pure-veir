module

public import PureVeir.Proof.Gen
public import PureVeir.Theory.Frame

/-!
# The variable state

`VarState R m env ρ regs`: every variable of the λpure environment `ρ` bound to a first-class
value (not a join point) is bound by the emitter's environment `env` to a value name `s` and a
representation `t`, and the register `s` of the frame holds a runtime value related to the
λpure value by `Rv R m t`. `NamesBelow env n`: the names of `env` were made by `fresh` before the
counter reached `n`, so the operations emitted afterwards do not overwrite them.

`varState_let`: the emitter's handling of `let x := e` (`genCode`, the `let` case: the value name
`r` of `genLet`, inserted into `env.vars` at `x`) preserves the relation, given that the
registers changed only at names made after `n`, the memory was extended, and `r` holds a value
related to the value of `e`. `Triple.var`: the lookup `env.var x` of the emitter.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- A first-class value: not a join point. -/
def IVal.FirstClass : IVal → Prop
  | .jp .. => False
  | _ => True

/-- The λpure environment and the registers of the frame. -/
def VarState (R : RtCtx) (m : MemoryState) (env : Compiler.Env) (ρ : IEnv) (regs : Regs) : Prop :=
  ∀ x v, ρ.find? x = some v → IVal.FirstClass v →
    ∃ s t rv, env.vars[x]? = some (s, t) ∧ regs s = some rv ∧ Rv R m t v rv

/-- The names of the environment were made before the counter `n`. -/
def NamesBelow (env : Compiler.Env) (n : Nat) : Prop :=
  ∀ (x : FVarId) (s : String) (t : RTy), env.vars[x]? = some (s, t) → OldName n s

theorem NamesBelow.mono {env : Compiler.Env} {n n' : Nat} (h : NamesBelow env n) (hn : n ≤ n') :
    NamesBelow env n' := fun x s t hx => (h x s t hx).mono hn

theorem VarState.mono {R : RtCtx} {m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} (h : VarState R m env ρ regs) (hn : NamesBelow env n)
    (he : Extends m m') (ha : AgreeBelow n regs regs') : VarState R m' env ρ regs' := by
  intro x v hx hv
  obtain ⟨s, t, rv, h1, h2, h3⟩ := h x v hx hv
  exact ⟨s, t, rv, h1, by rw [ha s (hn x s t h1)]; exact h2, Rv_mono_ext he h3⟩

/-- `let x := e` preserves the variable state. -/
theorem varState_let {R : RtCtx} {m m' : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {regs regs' : Regs} {n : Nat} {x : FVarId} {v : IVal} {r : String} {bt : RTy}
    {rv : RuntimeValue}
    (h : VarState R m env ρ regs) (hn : NamesBelow env n) (he : Extends m m')
    (ha : AgreeBelow n regs regs') (hr : regs' r = some rv) (hrel : Rv R m' bt v rv) :
    VarState R m' { env with vars := env.vars.insert x (r, bt) } ((x, v) :: ρ) regs' := by
  intro y w hy hw
  rw [IEnv.find?_cons] at hy
  simp only [Std.HashMap.getElem?_insert]
  by_cases hxy : (x == y) = true
  · simp only [hxy, ite_true, Option.some.injEq] at hy ⊢
    subst hy
    exact ⟨r, bt, rv, rfl, hr, hrel⟩
  · simp only [hxy] at hy ⊢
    simp only [Bool.false_eq_true, ite_false] at hy ⊢
    exact (h.mono hn he ha) y w hy hw

theorem namesBelow_let {env : Compiler.Env} {n n' : Nat} {x : FVarId} {r : String} {bt : RTy}
    (hn : NamesBelow env n) (hle : n ≤ n') (hr : OldName n' r) :
    NamesBelow { env with vars := env.vars.insert x (r, bt) } n' := by
  intro y s t hy
  simp only [Std.HashMap.getElem?_insert] at hy
  split at hy
  · cases hy; exact hr
  · exact (hn y s t hy).mono hle

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The lookup of a variable by the emitter. -/
theorem Triple.var (env : Compiler.Env) (x : FVarId)
    (Q : String × RTy → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (env.var x) (fun n r m => ∀ st, env.vars[x]? = some st → Q st n r m) Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    exact Triple.conseq (Triple.pure st Q) (fun n r m h => h st hst) (fun _ _ _ _ h => h)
  · exact Triple.throw

end PureVeir.Proof
