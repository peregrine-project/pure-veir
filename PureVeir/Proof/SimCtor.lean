module

public import PureVeir.Proof.Apply
public import PureVeir.Theory.Frame
import all Lean.Expr

/-!
# A first case of the simulation

The block `let x := ctor i ys; return x`. On the source side `evalCode` returns the constructor
value `ctor i vs []` of the argument values `vs`; on the target side the emitted operations are
`allocCtor` (for a constructor with fields) or the box word `boxWord cidx` (without fields), and
the returned pointer realises the source value (`sim_ctor_return`, `sim_ctor_return_nullary`).
The relation between the λpure environment and VeIR's variable state is given here by the list of
pointers `qs` of the arguments, realising `vs`; the variable-state part is the straight-line simulation.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Compiler.LCNF

theorem fvarId_beq_self (x : Lean.FVarId) : (x == x) = true := by
  cases x with
  | mk a =>
    have h : (a == a) = true := beq_self_eq_true a
    exact h

/-- The source side: `let x := ctor i ys; return x` returns `ctor i vs []`. -/
theorem evalCode_ctor_return {P : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure}
    {i : CtorInfo} {args : Array (Arg .impure)} {vs : List IVal} {w : IVal}
    (hval : d.value = .ctor i args) (hargs : argVals ρ args = .ok vs)
    (h : evalCode P n ρ (.let d (.return d.fvarId)) = .ok w) :
    vs.length = i.size ∧ w = .ctor i vs [] := by
  match n, h with
  | 0, h => simp [evalCode] at h
  | 1, h =>
    simp only [evalCode, hval] at h
    simp [evalLet, bind, Res.bind] at h
  | n + 2, h =>
    rw [evalCode] at h
    rw [hval] at h
    by_cases hl : vs.length = i.size
    · have he : evalLet P (n + 1) ρ (.ctor i args) = .ok (.ctor i vs []) := by
        simp [evalLet, hargs, bind, Res.bind, hl]
      rw [he] at h
      have hf : IEnv.find? ((d.fvarId, IVal.ctor i vs []) :: ρ) d.fvarId = some (.ctor i vs []) := by
        rw [IEnv.find?_cons, fvarId_beq_self]; rfl
      have : evalCode P (n + 1) ((d.fvarId, IVal.ctor i vs []) :: ρ) (.return d.fvarId) =
          .ok (.ctor i vs []) := by rw [evalCode_return, hf]; rfl
      change (Res.bind (Res.ok _) _) = _ at h
      simp only [Res.bind] at h
      rw [this] at h
      cases h
      exact ⟨hl, rfl⟩
    · have he : evalLet P (n + 1) ρ (.ctor i args) = .stuck := by
        simp [evalLet, hargs, bind, Res.bind, hl]
      rw [he] at h
      cases h

/-- Constructor with fields: the allocation and initialisation that the emitter
    generates for `let x := ctor i ys`, followed by `return x`, returns a pointer realising the
    value that `evalCode` returns. -/
theorem sim_ctor_return {R : RtCtx} {P : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure}
    {i : CtorInfo} {args : Array (Arg .impure)} {vs : List IVal} {w : IVal}
    {m m' : MemoryState} {qs : List Pointer} {p : Pointer}
    (hval : d.value = .ctor i args) (hargs : argVals ρ args = .ok vs)
    (hsrc : evalCode P n ρ (.let d (.return d.fvarId)) = .ok w)
    (hinv : HeapInv m) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64) (hqs : qs.length = vs.length)
    (hrel : ∀ k (h1 : k < vs.length) (h2 : k < qs.length), RObj R m vs[k] qs[k].address.toNat)
    (h : allocCtor m i qs = .ok (m', p)) (hfd : ctorHasFields i = true)
    (hp : CtorPlain R i := by exact NoKinds.plain _) :
    Extends m m' ∧ HeapInv m' ∧ Rv R m' .obj w (.addr (.val p)) := by
  obtain ⟨hl, rfl⟩ := evalCode_ctor_return hval hargs hsrc
  exact alloc_ctor_spec hinv htag hsz hb hl (hqs.trans hl) hrel h hfd hp

/-- Constructor without fields: the box word `cidx << 1 | 1` realises the value. -/
theorem sim_ctor_return_nullary {R : RtCtx} {P : IProg} {n : Nat} {ρ : IEnv}
    {d : LetDecl .impure} {i : CtorInfo} {args : Array (Arg .impure)} {vs : List IVal}
    {w : IVal} {m : MemoryState}
    (hval : d.value = .ctor i args) (hargs : argVals ρ args = .ok vs)
    (hsrc : evalCode P n ρ (.let d (.return d.fvarId)) = .ok w)
    (h0 : i.size = 0) (hu : i.usize = 0) (hs : i.ssize = 0) (hc : i.cidx < 2 ^ 63)
    (hp : CtorPlain R i := by exact NoKinds.plain _) :
    Rv R m .obj w (.addr (.val (ptrAt (boxWord i.cidx)))) := by
  obtain ⟨hl, rfl⟩ := evalCode_ctor_return hval hargs hsrc
  have hvs : vs = [] := List.eq_nil_of_length_eq_zero (hl.trans h0)
  subst hvs
  show RObj R m (.ctor i [] []) (ptrAt (boxWord i.cidx)).address.toNat
  rw [ptrAt_address (by unfold boxWord; omega), RObj_ctor (hp _ _)]
  exact .inl ⟨h0, hu, hs, rfl, rfl, hc, rfl⟩

end PureVeir.Proof
