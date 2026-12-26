module

public import PureVeir.Proof.SimLet
import all Veir.Interpreter.Memory

/-!
# Simulation of straight-line code

`RetTriple ctx T call g P Q`: every successful run of the generator `g` closes the current block
with a `return` of some value name `v`: it appends one block whose operations are the current
ones followed by `new`; from registers and memory satisfying `P`, `execOps` of `new` fails or
ends with `v` holding a runtime value `rv` and the memory `m` with `Q rv m`.

`Straight c`: `c` is a sequence of `let`s, each at an object binder and of a value of the
fragment (`LetOK`), ending in `return`. `sim_code`: for straight-line code that `evalCode`
evaluates to `w` from an environment related to the registers, `genCode` closes the block with a
return of a value related to `w` (the body of a declaration).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The block that `terminate` appends. -/
def retBlock (fs : FnState) (new : List MOp) (v : String) (ty : MTy) : MBlock :=
  { label := fs.cur, args := fs.curArgs, ops := fs.ops ++ new.toArray, term := .ret (v, ty) }

def RetTriple (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (g : GenM Unit)
    (P : Nat → Regs → MemoryState → Prop) (Q : RuntimeValue → MemoryState → Prop) : Prop :=
  ∀ fs ms fs' ms', g ctx fs ms = .ok (((), fs'), ms') →
    ∃ new v ty, fs'.blocks = fs.blocks.push (retBlock fs new v ty) ∧
      ∀ regs m, P fs.next regs m →
        OkOrFail (execOps T call new (regs, m)) fun s => ∃ rv, s.1 v = some rv ∧ Q rv s.2

theorem RetTriple.bind {α : Type} {g : GenM α} {f : α → GenM Unit}
    {P : Nat → Regs → MemoryState → Prop} {Q : α → Nat → Regs → MemoryState → Prop}
    {R : RuntimeValue → MemoryState → Prop}
    (hg : Triple ctx T call g P Q) (hf : ∀ a, RetTriple ctx T call (f a) (Q a) R) :
    RetTriple ctx T call (g >>= f) P R := by
  intro fs ms fs'' ms'' h
  change (do let ((a, fs'), ms') ← g ctx fs ms; f a ctx fs' ms') = _ at h
  cases hr : g ctx fs ms with
  | error e => rw [hr] at h; cases h
  | ok r =>
    obtain ⟨⟨a, fs'⟩, ms'⟩ := r
    rw [hr] at h
    change f a ctx fs' ms' = _ at h
    obtain ⟨hb1, hc1, ha1, hn1, new1, ho1, hs1⟩ := hg fs ms a fs' ms' hr
    obtain ⟨new2, v, ty, hb2, hs2⟩ := hf a fs' ms' fs'' ms'' h
    refine ⟨new1 ++ new2, v, ty, ?_, fun regs m hp => ?_⟩
    · rw [hb2, hb1]; simp only [retBlock, hc1, ha1, ho1, Array.append_assoc, List.toArray_appendList]
      simp
    · rw [execOps_append]
      exact (hs1 regs m hp).bind fun s1 hq => hs2 s1.1 s1.2 hq

theorem retBlock_inj {fs : FnState} {new new' : List MOp} {v v' : String} {ty ty' : MTy}
    {bs : Array MBlock} (h : bs.push (retBlock fs new v ty) = bs.push (retBlock fs new' v' ty')) :
    new = new' ∧ v = v' := by
  have h1 := congrArg (fun a : Array MBlock => a[bs.size]?) h
  simp only [Array.getElem?_push_size, Option.some.injEq, retBlock, MBlock.mk.injEq,
    MTerm.ret.injEq, Prod.mk.injEq] at h1
  obtain ⟨-, -, hops, hv, -⟩ := h1
  have := congrArg Array.toList hops
  simp only [Array.toList_append, List.append_cancel_left_eq] at this
  exact ⟨by simpa using this, hv⟩

/-- Several instances of a `RetTriple` for the same generator combine. -/
theorem RetTriple.of_forall {ι : Type} [Inhabited ι] {g : GenM Unit}
    {P : Nat → Regs → MemoryState → Prop} {Pi : ι → Nat → Regs → MemoryState → Prop}
    {Q : ι → RuntimeValue → MemoryState → Prop} {Q' : RuntimeValue → MemoryState → Prop}
    (h : ∀ i, RetTriple ctx T call g (Pi i) (Q i))
    (hP : ∀ n r m, P n r m → ∃ i, Pi i n r m ∧ ∀ rv m', Q i rv m' → Q' rv m') :
    RetTriple ctx T call g P Q' := by
  intro fs ms fs' ms' hr
  obtain ⟨new, v, ty, hb, -⟩ := h default fs ms fs' ms' hr
  refine ⟨new, v, ty, hb, fun regs m hp => ?_⟩
  obtain ⟨i, hi, hQ⟩ := hP _ _ _ hp
  obtain ⟨new', v', ty', hb', hs'⟩ := h i fs ms fs' ms' hr
  obtain ⟨rfl, rfl⟩ := retBlock_inj (hb.symm.trans hb')
  exact (hs' regs m hi).mono fun s ⟨rv, h1, h2⟩ => ⟨rv, h1, hQ _ _ h2⟩

theorem RetTriple.ret (v : String) (ty : MTy) (Q : RuntimeValue → MemoryState → Prop) :
    RetTriple ctx T call (terminate (.ret (v, ty)))
      (fun _ regs m => ∃ rv, regs v = some rv ∧ Q rv m) Q := by
  intro fs ms fs' ms' h
  change Except.ok (((), { fs with blocks := fs.blocks.push ⟨fs.cur, fs.curArgs, fs.ops, .ret (v, ty)⟩, ops := #[], cur := "dead", curArgs := [] }), ms) = _ at h
  cases h
  refine ⟨[], v, ty, by simp [retBlock], fun regs m hp => ?_⟩
  rw [execOps_nil]; exact OkOrFail.ok hp


/-- Every variable of the emitter's environment is an object. -/
def ObjEnv (env : Compiler.Env) : Prop :=
  ∀ (x : FVarId) (s : String) (t : RTy), env.vars[x]? = some (s, t) → t = .obj

/-- The variable `x`, if bound by the emitter's environment, is an object. -/
def ObjVar (env : Compiler.Env) (x : FVarId) : Prop :=
  ∀ (s : String) (t : RTy), env.vars[x]? = some (s, t) → t = .obj

/-- An argument that is a variable is an object. -/
def ObjArg (env : Compiler.Env) : Arg .impure → Prop
  | .fvar x => ObjVar env x
  | _ => True

theorem ObjEnv.objArg {env : Compiler.Env} (h : ObjEnv env) (a : Arg .impure) : ObjArg env a := by
  cases a with
  | fvar x => exact fun s t hx => h x s t hx
  | erased => trivial
  | type e h => trivial

/-- The values of the λpure environment are first-class. -/
def RhoFC (ρ : IEnv) : Prop := ∀ x v, ρ.find? x = some v → IVal.FirstClass v

theorem RhoFC.cons {ρ : IEnv} {x : FVarId} {v : IVal} (h : RhoFC ρ) (hv : IVal.FirstClass v) :
    RhoFC ((x, v) :: ρ) := by
  intro y w hy
  rw [IEnv.find?_cons] at hy
  split at hy
  · cases hy; exact hv
  · exact h y w hy

theorem ObjEnv.of_vars {env env' : Compiler.Env} (h : ObjEnv env) {x : FVarId} {r : String}
    (he : env'.vars = env.vars.insert x (r, .obj)) : ObjEnv env' := by
  intro y s t hy
  rw [he] at hy
  simp only [Std.HashMap.getElem?_insert] at hy
  split at hy
  · cases hy; rfl
  · exact h y s t hy

theorem Triple.frame {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (φ : Prop) (h : Triple ctx T call g P Q) :
    Triple ctx T call g (fun n r m => P n r m ∧ φ) (fun a n r m => Q a n r m ∧ φ) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨hp, hφ⟩ =>
    (h6 regs m hp).mono fun s hs => ⟨hs, hφ⟩⟩

end PureVeir.Proof
