module

public import PureVeir.Proof.SimFap
import all Veir.Interpreter.Memory

/-!
# Simulation of straight-line blocks

`Straight c`: `c` is a sequence of `let`s, each at an object binder and of a value of the
fragment (`LetOK`: `Nat` literals below `2^63`, erased values, `oproj`, constructors with or
without fields, calls `fap` of declarations with object signature), ending in `return`. Calls are
simulated under `CallSpec` for the fuels below a bound `K` (the induction hypothesis of the knot). `sim_code`: for straight-line code that `evalCode` evaluates
to `w` from an environment related to the registers, `genCode` closes the block with a return of
a value related to `w`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Straight-line code -/

/-- The `let` values of the fragment proved so far. -/
inductive LetOK (Pg : IProg) : LetValue .impure → Prop
  | lit (k : Nat) : k < 2 ^ 63 → LetOK Pg (.lit (.nat k))
  | erased : LetOK Pg .erased
  | oproj (i : Nat) (x : FVarId) : LetOK Pg (.oproj i x)
  | ctor (i : CtorInfo) (args : Array (Arg .impure)) : i.cidx < 256 → i.size < 256 →
      ctorBytes i.size i.usize i.ssize < 2 ^ 64 →
      (i.size == 0 && i.usize == 0 && i.ssize == 0) = false → LetOK Pg (.ctor i args)
  | ctor0 (i : CtorInfo) (args : Array (Arg .impure)) :
      (i.size == 0 && i.usize == 0 && i.ssize == 0) = true → i.cidx < 2 ^ 63 → LetOK Pg (.ctor i args)
  | fap (f : Name) (args : Array (Arg .impure)) (d : Decl .impure) :
      ObjSig Pg f d → args.size = d.params.size → LetOK Pg (.fap f args)

/-- Straight-line code: `let`s of `LetOK` values at object binders, then `return`. -/
inductive Straight (Pg : IProg) : Code .impure → Prop
  | ret (x : FVarId) : Straight Pg (.return x)
  | let (d : LetDecl .impure) (k : Code .impure) :
      LetOK Pg d.value → rtyOf d.type = .ok .obj → Straight Pg k → Straight Pg (.let d k)

def CodePre (R : RtCtx) (Pg : IProg) (kf : Nat) (ρ : IEnv) (env : Compiler.Env)
    (c : Code .impure) (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧
    NamesBelow env n ∧ ObjEnv env ∧ RhoFC ρ ∧ HeapInv m ∧ evalCode Pg kf ρ c = .ok w

def CodePost (R : RtCtx) (m₀ : MemoryState) (w : IVal) : RuntimeValue → MemoryState → Prop :=
  fun rv m => Extends m₀ m ∧ HeapInv m ∧ Rv R m .obj w rv

/-- `let x := ctor i ys` for a constructor without fields: `lean_box cidx`. -/
theorem sim_ctor_nullary {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)}
    (h0 : (i.size == 0 && i.usize == 0 && i.ssize == 0) = true) (hc : i.cidx < 2 ^ 63)
    (hp : CtorPlain R i := by exact NoKinds.plain _) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc' : (args.size != i.size) = false := by simp [hsz']
    simp only [hc', Bool.false_eq_true, ite_false, h0, ite_true]
    refine Triple.conseq (boxConst_spec (boxWord_lt hc) _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
    obtain ⟨vs, -, hvl, rfl⟩ := evalLet_ctor hsrc
    simp only [Bool.and_eq_true, beq_iff_eq] at h0
    obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
    have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hvs
    refine letPost_box hinv (boxWord_lt hc) ?_
    show RObj R m (.ctor i [] []) (ptrAt (boxWord i.cidx)).address.toNat
    rw [ptrAt_address (boxWord_lt hc), RObj_ctor (hp _ _)]
    exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
  · have hc' : (args.size != i.size) = true := by simp [hsz']
    simp only [hc', ite_true]
    exact Triple.throwM_bind

theorem sim_letValue {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {e : LetValue .impure}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hobj : ObjEnv env) (hctx : ctx.prog = Pg)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k) (he : LetOK Pg e) :
    Triple ctx T call (genLet env e .obj)
      (fun n regs m => SemPre R Pg kf ρ env e w n₀ regs₀ m₀ n regs m ∧ NamesBelow env n₀ ∧
        RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  cases he with
  | lit k hk => exact Triple.conseq (sim_lit_nat hk) (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)
  | erased => exact Triple.conseq sim_erased (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)
  | oproj i x => exact Triple.conseq (sim_oproj hT) (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)
  | ctor i args h1 h2 h3 h4 => exact sim_ctor_fields hcall (fun k _ => hobj.objArg _) h1 h2 h3 h4
  | ctor0 i args h1 h2 =>
    exact Triple.conseq (sim_ctor_nullary h1 h2) (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)
  | fap f args d hsig hlen => exact sim_fap (fun a _ => hobj.objArg a) hctx hsig hlen (hcs f d hsig)

theorem evalCode_let_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {d : LetDecl .impure}
    {k : Code .impure} {w : IVal} (h : evalCode Pg kf ρ (.let d k) = .ok w) :
    ∃ kf' v, kf = kf' + 1 ∧ evalLet Pg kf' ρ d.value = .ok v ∧
      evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w := by
  match kf, h with
  | 0, h => simp [evalCode] at h
  | kf + 1, h =>
    rw [evalCode] at h
    cases hv : evalLet Pg kf ρ d.value with
    | ok v => rw [hv] at h; exact ⟨kf, v, rfl, hv, h⟩
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h

theorem evalCode_return_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {x : FVarId} {w : IVal}
    (h : evalCode Pg kf ρ (.return x) = .ok w) : ρ.find? x = some w := by
  match kf, h with
  | 0, h => simp [evalCode] at h
  | kf + 1, h =>
    rw [evalCode_return] at h
    cases hx : ρ.find? x with
    | none => rw [hx] at h; cases h
    | some v => rw [hx] at h; cases h; rfl

theorem Rv.firstClass {R : RtCtx} {m : MemoryState} {w : IVal} {rv : RuntimeValue}
    (h : Rv R m .obj w rv) : IVal.FirstClass w := by
  match w, rv, h with
  | .jp .., .addr (.val _), h => exact absurd h (by simp [Rv, RObj])
  | .erased, _, _ | .num _, _, _ | .str _, _, _ | .ctor .., _, _ | .pap .., _, _ => trivial

theorem RetTriple.conseq {g : GenM Unit} {P P' : Nat → Regs → MemoryState → Prop}
    {Q Q' : RuntimeValue → MemoryState → Prop} (h : RetTriple ctx T call g P Q)
    (hP : ∀ n r m, P' n r m → P n r m) (hQ : ∀ rv m, Q rv m → Q' rv m) :
    RetTriple ctx T call g P' Q' := by
  intro fs ms fs' ms' hr
  obtain ⟨new, v, ty, hb, hs⟩ := h fs ms fs' ms' hr
  exact ⟨new, v, ty, hb, fun regs m hp =>
    (hs regs m (hP _ _ _ hp)).mono fun s ⟨rv, h1, h2⟩ => ⟨rv, h1, hQ _ _ h2⟩⟩

theorem RetTriple.throw {α : Type} {e : CompileError} {f : α → GenM Unit}
    {P : Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop} :
    RetTriple ctx T call ((throw e : GenM α) >>= f) P Q := by
  intro fs ms fs' ms' h; cases h

/-- The lookup `env.var x` is determined by `env`. -/
theorem RetTriple.bind_var {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM Unit}
    {P : Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → RetTriple ctx T call (f st) P Q) :
    RetTriple ctx T call (env.var x >>= f) P Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · exact RetTriple.throw

theorem RetTriple.bind_read {f : FnCtx → GenM Unit}
    {P : Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : RetTriple ctx T call (f ctx) P Q) :
    RetTriple ctx T call ((MonadReader.read : GenM FnCtx) >>= f) P Q := by
  intro fs ms fs' ms' hr
  exact h fs ms fs' ms' hr

theorem sim_return {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {x : FVarId}
    (hret : ctx.selfRet = .obj) (hobj : ObjEnv env) :
    RetTriple ctx T call (genCode env (.return x))
      (CodePre R Pg kf ρ env (.return x) w n₀ regs₀ m₀) (CodePost R m₀ w) := by
  rw [genCode]
  refine RetTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  have ht := hobj x v t hst; subst ht
  refine RetTriple.bind_read ?_
  rw [hret]
  simp only [coerce, pure_bind]
  refine RetTriple.conseq (RetTriple.ret v _ (CodePost R m₀ w)) ?_ (fun _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, -, -, hfc, hinv, hsrc⟩
  have hx := evalCode_return_inv hsrc
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x w hx (hfc x w hx)
  rw [hst] at hs; cases hs
  exact ⟨rv, hr, Extends.refl _, hinv, hrel⟩

/-- The continuation of a `let`: the rest of the block from the post-state of the value. -/
theorem sim_let_cont {R : RtCtx} {Pg : IProg} {kf' : Nat} {ρ : IEnv} {env env' : Compiler.Env}
    {w v : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {x : FVarId} {k : Code .impure}
    {r : String} (henv : env'.vars = env.vars.insert x (r, .obj)) (hobj' : ObjEnv env')
    (ih : ∀ n₁ regs₁ m₁, RetTriple ctx T call (genCode env' k)
      (CodePre R Pg kf' ((x, v) :: ρ) env' k w n₁ regs₁ m₁) (CodePost R m₁ w)) :
    RetTriple ctx T call (genCode env' k)
      (fun n regs m => LetPost R n₀ regs₀ m₀ .obj v r n regs m ∧
        (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          evalCode Pg kf' ((x, v) :: ρ) k = .ok w)) (CodePost R m₀ w) := by
  refine RetTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i => CodePre R Pg kf' ((x, v) :: ρ) env' k w i.1 i.2.1 i.2.2)
    (Q := fun i => CodePost R i.2.2 w) (fun i => ih i.1 i.2.1 i.2.2) ?_
  rintro n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hfc, hk⟩
  refine ⟨(n, regs, m), ⟨rfl, rfl, rfl, ?_, ?_, ?_, hfc.cons hrel.firstClass, hinv, hk⟩, ?_⟩
  · have := varState_let hvs hnb hext hagree hr hrel (x := x)
    unfold VarState at this ⊢; rw [henv]; exact this
  · have := namesBelow_let hnb hle hold (x := x) (bt := .obj)
    unfold NamesBelow at this ⊢; rw [henv]; exact this
  · exact hobj'
  · rintro rv' m' ⟨he, hi, hrv⟩; exact ⟨hext.trans he, hi, hrv⟩

/-- The block of straight-line code, under the specification of the callees at the
    fuels below `K` (`CallSpec`, the induction hypothesis of the knot). -/
theorem sim_code {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hloop : ctx.loop = none)
    (hret : ctx.selfRet = .obj) (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k) :
    ∀ {c : Code .impure}, Straight Pg c → ∀ (env : Compiler.Env), ObjEnv env →
      ∀ (ρ : IEnv) (w : IVal) (kf : Nat), kf ≤ K → ∀ (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState),
        RetTriple ctx T call (genCode env c) (CodePre R Pg kf ρ env c w n₀ regs₀ m₀)
          (CodePost R m₀ w)
  | _, .ret x, env, hobj, ρ, w, kf, _, n₀, regs₀, m₀ => sim_return hret hobj
  | _, .let d k hv hty hk, env, hobj, ρ, w, kf, hkK, n₀, regs₀, m₀ => by
    rw [genCode]
    refine RetTriple.bind_read ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind]
      -- the instance at fuel `kf'` of the value, for `kf' < K`
      have good : ∀ (kf' : Nat) (v : IVal), kf' ≤ K →
          RetTriple ctx T call (genLet env d.value .obj >>= fun r => genCode
            (match d.value with
              | LetValue.ctor i _ _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors.insert d.fvarId i.name }
              | _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors }) k)
            (fun n r m => CodePre R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
              kf = kf' + 1 ∧ evalLet Pg kf' ρ d.value = .ok v ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w) (CodePost R m₀ w) := by
        intro kf' v hk'K
        refine RetTriple.bind (Triple.conseq (Triple.frame
            (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w)
            (sim_letValue (R := R) (Pg := Pg) (kf := kf') (ρ := ρ) (env := env) (w := v) (n₀ := n₀)
              (regs₀ := regs₀) (m₀ := m₀) hT hcall hobj hctx
              (fun g d' hd j hj => hcs g d' hd j (by omega)) hv)) ?_ (fun _ _ _ _ h => h)) fun r => ?_
        · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hnb, -, hfc, hinv, -⟩, -, hl, hk'⟩
          exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, hl⟩, hnb, hfc⟩, hvs, hnb, hfc, hk'⟩
        · split
          all_goals
            exact sim_let_cont (env := env) (x := d.fvarId) rfl (hobj.of_vars rfl)
              fun n₁ regs₁ m₁ => sim_code hT hcall hloop hret hctx K hcs hk _ (hobj.of_vars rfl) _
                w kf' (by omega) n₁ regs₁ m₁
      refine RetTriple.of_forall (ι := Nat × IVal)
        (Pi := fun i n r m => CodePre R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
          kf = i.1 + 1 ∧ evalLet Pg i.1 ρ d.value = .ok i.2 ∧
          evalCode Pg i.1 ((d.fvarId, i.2) :: ρ) k = .ok w)
        (Q := fun _ => CodePost R m₀ w) (fun i => ?_) ?_
      · obtain ⟨kf', v⟩ := i
        by_cases hk'K : kf' ≤ K
        · exact good kf' v hk'K
        · -- unsatisfiable: `kf = kf' + 1 ≤ K`; the shape from the instance at fuel `0`
          exact RetTriple.conseq (good 0 v (Nat.zero_le K))
            (fun n r m hp => absurd hp.2.1 (by omega)) (fun _ _ h => h)
      · rintro n r m hp
        have hsrc := hp.2.2.2.2.2.2.2.2
        obtain ⟨kf', v, hkf, hl, hk'⟩ := evalCode_let_inv hsrc
        exact ⟨(kf', v), ⟨hp, hkf, hl, hk'⟩, fun _ _ h => h⟩

end PureVeir.Proof
