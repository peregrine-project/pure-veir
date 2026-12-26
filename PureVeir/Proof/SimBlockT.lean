module

public import PureVeir.Proof.SimInit
public import PureVeir.Proof.SimBlock

/-!
# Typed straight-line blocks

The block induction of `SimBlock.lean` with a static typing `Γ` of the variables (`EnvTy Γ env`:
the representation that the emitter records for a variable is its type in `Γ`), so that scalar
binders occur: fixed-width literals at `uN` binders, and initialisation chains `let x := ctor i ys;
sset x n off y; …` (`SsetChain`), whose stores go into the fresh object of `x` (`SimInit.lean`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- A static typing of variables. -/
abbrev Ctx := FVarId → Option RTy

def Ctx.set (Γ : Ctx) (x : FVarId) (t : RTy) : Ctx := fun y => if x == y then some t else Γ y

/-- The representations of the emitter's environment are the types of `Γ`. -/
def EnvTy (Γ : Ctx) (env : Compiler.Env) : Prop :=
  ∀ (x : FVarId) (s : String) (t : RTy), env.vars[x]? = some (s, t) → Γ x = some t

theorem EnvTy.of_vars {Γ : Ctx} {env env' : Compiler.Env} (h : EnvTy Γ env) {x : FVarId}
    {r : String} {t : RTy} (he : env'.vars = env.vars.insert x (r, t)) :
    EnvTy (Γ.set x t) env' := by
  intro y s t' hy
  rw [he] at hy
  simp only [Std.HashMap.getElem?_insert] at hy
  simp only [Ctx.set]
  split at hy
  · rename_i hxy
    simp only [hxy, ite_true]
    have := Option.some.inj hy
    injection this with h1 h2
    rw [h2]
  · rename_i hxy
    simp only [hxy, Bool.false_eq_true, ite_false]
    exact h y s t' hy

theorem EnvTy.objVar {Γ : Ctx} {env : Compiler.Env} (h : EnvTy Γ env) {x : FVarId}
    (hx : Γ x = some .obj) : ObjVar env x := fun s t hs => by
  have := h x s t hs; rw [hx] at this; exact (Option.some.inj this).symm

/-- An argument that is a variable has type `obj`. -/
def ArgObjΓ (Γ : Ctx) (a : Arg .impure) : Prop := ∀ x, a = .fvar x → Γ x = some .obj

theorem EnvTy.objArg {Γ : Ctx} {env : Compiler.Env} (h : EnvTy Γ env) {a : Arg .impure}
    (ha : ArgObjΓ Γ a) : ObjArg env a := by
  cases a with
  | fvar x => exact h.objVar (ha x rfl)
  | erased => trivial
  | type e hp => trivial

/-- The arguments of a `let` value that the emitter passes as objects have type `obj`. -/
def LetArgsObj (Γ : Ctx) : LetValue .impure → Prop
  | .ctor _ args _ => ∀ a ∈ args.toList, ArgObjΓ Γ a
  | .fap _ args _ => ∀ a ∈ args.toList, ArgObjΓ Γ a
  | _ => True

/-- A chain of scalar stores into the object of `x` (constructor `i`), the keys `keys` already
    written, ending in the code `k`. The layout facts are static. -/
inductive SsetChain (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    List Nat → Code .impure → Code .impure → Prop
  | nil (keys : List Nat) (k : Code .impure) : SsetChain R Γ x i keys k k
  | cons (keys : List Nat) (n off : Nat) (y : FVarId) (ty : Expr) (kk : Nat)
      (rest k : Code .impure) (h : Purity.impure = .impure) :
      rtyOf ty = .ok (.u (8 * kk)) → (kk = 1 ∨ kk = 2 ∨ kk = 4 ∨ kk = 8) →
      Γ y = some (.u (8 * kk)) → n = ctorWords i → scalarWidth R i (n + off) = kk →
      off + kk ≤ i.ssize →
      (∀ k' ∈ keys, k' ≠ n + off → scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
        scalarOff i (n + off) + kk ≤ scalarOff i k') →
      SsetChain R Γ x i ((n + off) :: keys) rest k →
      SsetChain R Γ x i keys (.sset x n off y ty rest h) k

/-- Typed straight-line code. -/
inductive StraightT (Pg : IProg) (R : RtCtx) : Ctx → Code .impure → Prop
  | ret (Γ : Ctx) (x : FVarId) : Γ x = some .obj → StraightT Pg R Γ (.return x)
  | letObj (Γ : Ctx) (d : LetDecl .impure) (k : Code .impure) :
      LetOK Pg d.value → rtyOf d.type = .ok .obj → LetArgsObj Γ d.value →
      StraightT Pg R (Γ.set d.fvarId .obj) k → StraightT Pg R Γ (.let d k)
  | letLit (Γ : Ctx) (d : LetDecl .impure) (k : Code .impure) (l : LitValue) (kk w : Nat) :
      d.value = .lit l → litUInt l = some (kk, w) → rtyOf d.type = .ok (.u w) →
      StraightT Pg R (Γ.set d.fvarId (.u w)) k → StraightT Pg R Γ (.let d k)
  | init (Γ : Ctx) (d : LetDecl .impure) (i : CtorInfo) (args : Array (Arg .impure))
      (c k : Code .impure) :
      d.value = .ctor i args → i.cidx < 256 → i.size < 256 →
      ctorBytes i.size i.usize i.ssize < 2 ^ 64 →
      (i.size == 0 && i.usize == 0 && i.ssize == 0) = false → rtyOf d.type = .ok .obj →
      (∀ a ∈ args.toList, ArgObjΓ Γ a) →
      SsetChain R (Γ.set d.fvarId .obj) d.fvarId i [] c k →
      StraightT Pg R (Γ.set d.fvarId .obj) k → StraightT Pg R Γ (.let d c)

def CodePreT (R : RtCtx) (Pg : IProg) (kf : Nat) (ρ : IEnv) (env : Compiler.Env)
    (c : Code .impure) (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧
    NamesBelow env n ∧ RhoFC ρ ∧ HeapInv m ∧ evalCode Pg kf ρ c = .ok w


variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem sim_returnT {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {x : FVarId}
    (hret : ctx.selfRet = .obj) (hobj : ObjVar env x) :
    RetTriple ctx T call (genCode env (.return x))
      (CodePreT R Pg kf ρ env (.return x) w n₀ regs₀ m₀) (CodePost R m₀ w) := by
  rw [genCode]
  refine RetTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  have ht := hobj v t hst; subst ht
  refine RetTriple.bind_read ?_
  rw [hret]
  simp only [coerce, pure_bind]
  refine RetTriple.conseq (RetTriple.ret v _ (CodePost R m₀ w)) ?_ (fun _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, -, hfc, hinv, hsrc⟩
  have hx := evalCode_return_inv hsrc
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x w hx (hfc x w hx)
  rw [hst] at hs; cases hs
  exact ⟨rv, hr, Extends.refl _, hinv, hrel⟩

/-- `sim_letValueT`, for every allocator meeting `AllocSpecN`. -/
theorem sim_letValueTN {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {e : LetValue .impure} {Γ : Ctx}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hA : AllocSpecN (call (sym "pg_alloc"))) (hΓ : EnvTy Γ env)
    (hctx : ctx.prog = Pg) (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (he : LetOK Pg e) (ha : LetArgsObj Γ e) :
    Triple ctx T call (genLet env e .obj)
      (fun n regs m => (SemPre R Pg kf ρ env e w n₀ regs₀ m₀ n regs m ∧ NamesBelow env n₀ ∧
        RhoFC ρ) ∧ LetPlain R ρ e)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  cases he with
  | lit k hk => exact Triple.conseq (sim_lit_nat hk) (fun _ _ _ h => h.1.1) (fun _ _ _ _ h => h)
  | erased => exact Triple.conseq sim_erased (fun _ _ _ h => h.1.1) (fun _ _ _ _ h => h)
  | oproj i x =>
    exact Triple.of_pre (fun hp => Triple.conseq (sim_oproj hT hp) (fun _ _ _ h => h.1)
      (fun _ _ _ _ h => h)) (sim_oproj (R := .plain) (Pg := Pg) (kf := kf) (ρ := ρ) (w := w)
        (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) hT)
  | ctor i args h1 h2 h3 h4 =>
    have hobj := fun k (hk : k < args.size) => hΓ.objArg (ha _ (Array.getElem_mem_toList hk))
    exact Triple.of_pre (fun hp => sim_ctor_fieldsN hA hobj h1 h2 h3 h4 hp)
      (sim_ctor_fieldsN (R := .plain) (Pg := Pg) (kf := kf) (ρ := ρ) (w := w)
        (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) hA hobj h1 h2 h3 h4)
  | ctor0 i args h1 h2 =>
    exact Triple.of_pre (fun hp => Triple.conseq (sim_ctor_nullary h1 h2 hp) (fun _ _ _ h => h.1)
      (fun _ _ _ _ h => h)) (sim_ctor_nullary (R := .plain) (Pg := Pg) (kf := kf) (ρ := ρ) (w := w)
        (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) h1 h2)
  | fap f args d hsig hlen =>
    exact Triple.conseq (sim_fap (fun a h => hΓ.objArg (ha a h)) hctx hsig hlen (hcs f d hsig))
      (fun _ _ _ h => h.1) (fun _ _ _ _ h => h)

theorem sim_letValueT {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {e : LetValue .impure} {Γ : Ctx}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hΓ : EnvTy Γ env)
    (hctx : ctx.prog = Pg) (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (he : LetOK Pg e) (ha : LetArgsObj Γ e) :
    Triple ctx T call (genLet env e .obj)
      (fun n regs m => SemPre R Pg kf ρ env e w n₀ regs₀ m₀ n regs m ∧ NamesBelow env n₀ ∧
        RhoFC ρ)
      (LetPost R n₀ regs₀ m₀ .obj w) :=
  Triple.conseq (sim_letValueTN hT (allocSpecN_of_eq hcall) hΓ hctx hcs he ha)
    (fun _ _ _ h => ⟨h, NoKinds.letPlain _ _⟩) (fun _ _ _ _ h => h)

/-- The continuation of a `let` at the binder `bt`. -/
theorem sim_let_contT {R : RtCtx} {Pg : IProg} {kf' : Nat} {ρ : IEnv}
    {env env' : Compiler.Env} {w v : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState}
    {x : FVarId} {k : Code .impure} {r : String} {bt : RTy}
    (henv : env'.vars = env.vars.insert x (r, bt))
    (ih : ∀ n₁ regs₁ m₁, RetTriple ctx T call (genCode env' k)
      (CodePreT R Pg kf' ((x, v) :: ρ) env' k w n₁ regs₁ m₁) (CodePost R m₁ w)) :
    RetTriple ctx T call (genCode env' k)
      (fun n regs m => LetPost R n₀ regs₀ m₀ bt v r n regs m ∧
        (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
          evalCode Pg kf' ((x, v) :: ρ) k = .ok w ∧ IVal.FirstClass v)) (CodePost R m₀ w) := by
  refine RetTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i => CodePreT R Pg kf' ((x, v) :: ρ) env' k w i.1 i.2.1 i.2.2)
    (Q := fun i => CodePost R i.2.2 w) (fun i => ih i.1 i.2.1 i.2.2) ?_
  rintro n regs m ⟨⟨hle, hold, hagree, hext, hinv, rv, hr, hrel⟩, hvs, hnb, hfc, hk, hv⟩
  refine ⟨(n, regs, m), ⟨rfl, rfl, rfl, ?_, ?_, hfc.cons hv, hinv, hk⟩, ?_⟩
  · have := varState_let hvs hnb hext hagree hr hrel (x := x)
    unfold VarState at this ⊢; rw [henv]; exact this
  · have := namesBelow_let hnb hle hold (x := x) (bt := bt)
    unfold NamesBelow at this ⊢; rw [henv]; exact this
  · rintro rv' m' ⟨he, hi, hrv⟩; exact ⟨hext.trans he, hi, hrv⟩


theorem evalCode_sset_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {x y : FVarId} {n off : Nat}
    {ty : Expr} {k : Code .impure} {h : Purity.impure = .impure} {w : IVal}
    (he : evalCode Pg kf ρ (.sset x n off y ty k h) = .ok w) :
    ∃ kf' ρ', kf = kf' + 1 ∧ setScalar ρ x y (n + off) = .ok ρ' ∧ evalCode Pg kf' ρ' k = .ok w := by
  match kf, he with
  | 0, he => simp [evalCode] at he
  | kf + 1, he =>
    rw [evalCode] at he
    cases hs : setScalar ρ x y (n + off) with
    | ok ρ' => rw [hs] at he; exact ⟨kf, ρ', rfl, rfl, he⟩
    | stuck => rw [hs] at he; cases he
    | timeout => rw [hs] at he; cases he

/-- The precondition of a chain of stores into the object of `x` (register `r`, pointer `P`),
    at the scalar fields `sc`: the variables other than `x` are related in `mb`, the memory
    before the allocation. -/
def ChainPre (R : RtCtx) (Pg : IProg) (kf : Nat) (env : Compiler.Env) (ρ0 ρc : IEnv)
    (x : FVarId) (r : String) (P : Pointer) (i : CtorInfo) (vs : List IVal)
    (sc : List (Nat × Nat)) (c : Code .impure) (w : IVal) (nb : Nat) (regsb : Regs)
    (mb : MemoryState) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => ChainSt R nb regsb mb r P i vs sc n regs m ∧
    (VarState R mb env ρ0 regsb ∧ NamesBelow env nb ∧ RhoFC ρ0 ∧
      ρc.find? x = some (.ctor i vs sc) ∧ (∀ y, y ≠ x → ρc.find? y = ρ0.find? y) ∧
      evalCode Pg kf ρc c = .ok w)

/-- The end of a chain: the state is a `CodePreT` for the rest of the block. -/
theorem chain_end {R : RtCtx} {Pg : IProg} {kf : Nat} {env env1 : Compiler.Env} {ρ0 ρc : IEnv}
    {x : FVarId} {r : String} {P : Pointer} {i : CtorInfo} {vs : List IVal}
    {sc : List (Nat × Nat)} {k : Code .impure} {w : IVal} {nb : Nat} {regsb : Regs}
    {mb : MemoryState} (henv1 : env1.vars = env.vars.insert x (r, .obj)) {n : Nat} {regs : Regs}
    {m : MemoryState} (h : ChainPre R Pg kf env ρ0 ρc x r P i vs sc k w nb regsb mb n regs m) :
    CodePreT R Pg kf ρc env1 k w n regs m n regs m ∧ Extends mb m := by
  obtain ⟨⟨hnb, hr, hag, hrP, -, hext, hinv, hrel, -⟩, hvs, hnbe, hfc, hx, hoth, hk⟩ := h
  refine ⟨⟨rfl, rfl, rfl, fun y v hy hv => ?_, fun y s t hy => ?_, fun y v hy => ?_, hinv, hk⟩,
    hext⟩
  · by_cases hyx : y = x
    · subst hyx
      rw [hx] at hy; cases hy
      exact ⟨r, .obj, .addr (.val P), by rw [henv1]; simp, hrP, hrel⟩
    · rw [hoth y hyx] at hy
      obtain ⟨s, t, rv, hs, hr', hrel'⟩ := hvs y v hy hv
      have hne : (x == y) = false := by simpa using Ne.symm hyx
      refine ⟨s, t, rv, by rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs, ?_,
        Rv_mono_ext hext hrel'⟩
      rw [hag s (hnbe y s t hs)]; exact hr'
  · rw [henv1, Std.HashMap.getElem?_insert] at hy
    split at hy
    · cases hy; exact hr
    · exact (hnbe y s t hy).mono hnb
  · by_cases hyx : y = x
    · subst hyx; rw [hx] at hy; cases hy; trivial
    · rw [hoth y hyx] at hy; exact hfc y v hy


theorem RetTriple.unsat {g : GenM Unit} {P P' : Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h : RetTriple ctx T call g P Q)
    (hP : ∀ n r m, P' n r m → False) : RetTriple ctx T call g P' Q :=
  RetTriple.conseq h (fun n r m hp => (hP n r m hp).elim) (fun _ _ h => h)

/-- A chain of scalar stores into the fresh object of `x`, then the rest of the block,
    given the rest of the block for every fuel up to `K` and every state. -/
theorem sim_chain {R : RtCtx} {Pg : IProg} {Γ' : Ctx} {env env1 : Compiler.Env} {x : FVarId}
    {r : String} {i : CtorInfo} {k : Code .impure} {w : IVal} {K : Nat}
    (henv1 : env1.vars = env.vars.insert x (r, .obj)) (hΓ : EnvTy Γ' env1)
    (ihk : ∀ kf ρ n₁ regs₁ m₁, kf ≤ K → RetTriple ctx T call (genCode env1 k)
      (CodePreT R Pg kf ρ env1 k w n₁ regs₁ m₁) (CodePost R m₁ w)) :
    ∀ {keys : List Nat} {c : Code .impure}, SsetChain R Γ' x i keys c k →
      ∀ (sc : List (Nat × Nat)), keys = sc.map (·.1) →
      ∀ (P : Pointer) (vs : List IVal) (kf : Nat) (ρ0 ρc : IEnv) (nb : Nat) (regsb : Regs)
        (mb : MemoryState), kf ≤ K →
        RetTriple ctx T call (genCode env1 c)
          (ChainPre R Pg kf env ρ0 ρc x r P i vs sc c w nb regsb mb) (CodePost R mb w)
  | _, _, .nil keys _, sc, _, P, vs, kf, ρ0, ρc, nb, regsb, mb, hK => by
    refine RetTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun j => CodePreT R Pg kf ρc env1 k w j.1 j.2.1 j.2.2)
      (Q := fun j => CodePost R j.2.2 w) (fun j => ihk kf ρc j.1 j.2.1 j.2.2 hK) ?_
    intro n regs m h
    obtain ⟨hpre, hext⟩ := chain_end henv1 h
    exact ⟨(n, regs, m), hpre, fun rv m' ⟨he, hi, hr⟩ => ⟨hext.trans he, hi, hr⟩⟩
  | _, _, .cons keys n off y ty kk rest _ h hty hkk hΓy hn hwid hss hdisj hrest, sc, hkeys, P,
      vs, kf, ρ0, ρc, nb, regsb, mb, hK => by
    rw [genCode_sset]
    have hx1 : env1.vars[x]? = some (r, .obj) := by rw [henv1]; simp
    have hΓx : Γ' x = some .obj := hΓ x r .obj hx1
    have hyx : y ≠ x := fun he => by subst he; rw [hΓx] at hΓy; cases hΓy
    let φ : Nat → Prop := fun mv =>
      VarState R mb env ρ0 regsb ∧ NamesBelow env nb ∧ RhoFC ρ0 ∧
        ρc.find? x = some (.ctor i vs sc) ∧ (∀ y', y' ≠ x → ρc.find? y' = ρ0.find? y') ∧
        evalCode Pg kf ρc (.sset x n off y ty rest h) = .ok w ∧ ρc.find? y = some (.num mv)
    have hstep : Triple ctx T call (ssetGen env1 x n off y ty)
        (ChainPre R Pg kf env ρ0 ρc x r P i vs sc (.sset x n off y ty rest h) w nb regsb mb)
        (fun _ n' regs m => ∃ mv : Nat,
          ChainSt R nb regsb mb r P i vs ((n + off, mv) :: sc) n' regs m ∧ φ mv) := by
      cases hyl : env1.vars[y]? with
      | none =>
        unfold ssetGen
        refine Triple.bind_var fun st _ => Triple.bind_var fun st' hst' => ?_
        rw [hyl] at hst'; cases hst'
      | some st =>
        obtain ⟨sy, t⟩ := st
        have ht : t = .u (8 * kk) := by
          have := hΓ y sy t hyl; rw [hΓy] at this; exact (Option.some.inj this).symm
        subst ht
        have hdisj' : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ n + off →
            scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
              scalarOff i (n + off) + kk ≤ scalarOff i k' := by
          intro k' v' hf hne
          refine hdisj k' ?_ hne
          rw [hkeys]
          obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hf
          have := List.mem_of_find?_eq_some he
          have hk' : e.1 = k' := by simpa using List.find?_some he
          exact List.mem_map.mpr ⟨e, this, hk'⟩
        refine Triple.conseq (Triple.exists (ι := Nat) fun mv => Triple.frame (φ mv)
          (sim_sset_init (R := R) (n₀ := nb) (regs₀ := regsb) (mb := mb) (P := P) (vs := vs)
            (sc := sc) (mv := mv) hx1 hyl hty hkk hn hwid hss hdisj')) ?_
          (fun _ _ _ _ h => h)
        rintro n' regs m ⟨hcs, hvs, hnbe, hfc, hxv, hoth, hsrc⟩
        obtain ⟨kf', ρ', -, hset, -⟩ := evalCode_sset_inv hsrc
        obtain ⟨ci, objs, sc', mv, hx', hy', -⟩ := setScalar_inv hset
        refine ⟨mv, ⟨hcs, ?_⟩, hvs, hnbe, hfc, hxv, hoth, hsrc, hy'⟩
        have hy0 : ρ0.find? y = some (.num mv) := by rw [← hoth y hyx]; exact hy'
        obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs y _ hy0 trivial
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        have hs1 : env1.vars[y]? = some (s, t') := by
          rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs
        rw [hyl] at hs1
        injection hs1 with hs1; injection hs1 with hs2 hs3; subst hs2; subst hs3
        match rv, hrel with
        | .int w' (.val b), hrel =>
          obtain ⟨rfl, hb⟩ := hrel
          have hbv : b = BitVec.ofNat (8 * kk) mv := by rw [← hb]; simp
          subst hbv
          have hlt := (BitVec.ofNat (8 * kk) mv).isLt
          rw [hb] at hlt
          exact ⟨hnbe y _ _ hs, hr, hlt⟩
    refine RetTriple.bind hstep fun _ => ?_
    -- the rest of the chain, at the instance of the value stored and the source after the store
    refine RetTriple.of_forall (ι := Nat × Nat × IEnv)
      (Pi := fun j n' r' m' => ChainPre R Pg j.2.1 env ρ0 j.2.2 x r P i vs ((n + off, j.1) :: sc)
        rest w nb regsb mb n' r' m' ∧ kf = j.2.1 + 1)
      (Q := fun _ => CodePost R mb w) (fun j => ?_) ?_
    · by_cases hj : j.2.1 ≤ K
      · exact RetTriple.conseq (sim_chain henv1 hΓ ihk hrest ((n + off, j.1) :: sc)
          (by simp [hkeys]) P vs j.2.1 ρ0 j.2.2 nb regsb mb hj) (fun _ _ _ hp => hp.1)
          (fun _ _ h => h)
      · exact RetTriple.unsat (sim_chain henv1 hΓ ihk hrest ((n + off, j.1) :: sc)
          (by simp [hkeys]) P vs 0 ρ0 j.2.2 nb regsb mb (Nat.zero_le K)) fun n' r' m' hp => by
          have := hp.2; omega
    · rintro n' regs m ⟨mv, hcs, hvs, hnbe, hfc, hxv, hoth, hsrc, hyv⟩
      obtain ⟨kf', ρ', hkf, hset, hrest'⟩ := evalCode_sset_inv hsrc
      obtain ⟨ci, objs, sc', mv', hx', hy', rfl⟩ := setScalar_inv hset
      rw [hxv] at hx'; cases hx'
      rw [hyv] at hy'; cases hy'
      refine ⟨(mv, kf', (x, .ctor i vs ((n + off, mv) :: sc)) :: ρc),
        ⟨⟨hcs, hvs, hnbe, hfc, ?_, fun y' hy' => ?_, hrest'⟩, hkf⟩, fun _ _ h => h⟩
      · rw [IEnv.find?_cons]; simp
      · rw [IEnv.find?_cons]
        have : (x == y') = false := by simpa using Ne.symm hy'
        simp only [this, Bool.false_eq_true, ite_false]
        exact hoth y' hy'


theorem evalLet_firstClass_lit {Pg : IProg} {kf : Nat} {ρ : IEnv} {l : LitValue} {v : IVal}
    (h : evalLet Pg kf ρ (.lit l) = .ok v) : IVal.FirstClass v := by
  rw [evalLet_lit h]; cases l <;> trivial

/-- Typed straight-line blocks (scalar literals, initialisation chains), under the
    specification of the callees at the fuels below `K`. -/
theorem sim_codeT {R : RtCtx} [NoKinds R] {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hloop : ctx.loop = none)
    (hret : ctx.selfRet = .obj) (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k) :
    ∀ {Γ : Ctx} {c : Code .impure}, StraightT Pg R Γ c → ∀ (env : Compiler.Env), EnvTy Γ env →
      ∀ (ρ : IEnv) (w : IVal) (kf : Nat), kf ≤ K → ∀ (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState),
        RetTriple ctx T call (genCode env c) (CodePreT R Pg kf ρ env c w n₀ regs₀ m₀)
          (CodePost R m₀ w)
  | _, _, .ret Γ x hx, env, hΓ, ρ, w, kf, _, n₀, regs₀, m₀ => sim_returnT hret (hΓ.objVar hx)
  | _, _, .letObj Γ d k hv hty hargs hk, env, hΓ, ρ, w, kf, hkK, n₀, regs₀, m₀ => by
    rw [genCode]
    refine RetTriple.bind_read ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind]
      have good : ∀ (kf' : Nat) (v : IVal), kf' ≤ K →
          RetTriple ctx T call (genLet env d.value .obj >>= fun r => genCode
            (match d.value with
              | LetValue.ctor i _ _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors.insert d.fvarId i.name }
              | _ => { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors }) k)
            (fun n r m => CodePreT R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
              kf = kf' + 1 ∧ evalLet Pg kf' ρ d.value = .ok v ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w) (CodePost R m₀ w) := by
        intro kf' v hk'K
        refine RetTriple.bind (Triple.conseq (Triple.frame
            (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w)
            (sim_letValueT (R := R) (Pg := Pg) (kf := kf') (ρ := ρ) (env := env) (w := v)
              (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) hT hcall hΓ hctx
              (fun g d' hd j hj => hcs g d' hd j (by omega)) hv hargs)) ?_
            (fun _ _ _ _ h => h)) fun r => ?_
        · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hnb, hfc, hinv, -⟩, -, hl, hk'⟩
          exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, hl⟩, hnb, hfc⟩, hvs, hnb, hfc, hk'⟩
        · split
          all_goals
            refine RetTriple.conseq (sim_let_contT (Pg := Pg) (kf' := kf') (ρ := ρ) (v := v)
              (n₀ := n₀) (regs₀ := regs₀) (env := env) (x := d.fvarId) (bt := .obj) rfl
              ?_) ?_ (fun _ _ h => h)
            · exact fun n₁ regs₁ m₁ => sim_codeT hT hcall hloop hret hctx K hcs hk _
                (hΓ.of_vars rfl) _ w kf' (by omega) n₁ regs₁ m₁
            · rintro n regs m ⟨hp, hvs, hnb, hfc, hk'⟩
              have hp' := hp
              obtain ⟨-, -, -, -, -, rv, -, hrel⟩ := hp'
              exact ⟨hp, hvs, hnb, hfc, hk', hrel.firstClass⟩
      refine RetTriple.of_forall (ι := Nat × IVal)
        (Pi := fun j n r m => CodePreT R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
          kf = j.1 + 1 ∧ evalLet Pg j.1 ρ d.value = .ok j.2 ∧
          evalCode Pg j.1 ((d.fvarId, j.2) :: ρ) k = .ok w)
        (Q := fun _ => CodePost R m₀ w) (fun j => ?_) ?_
      · obtain ⟨kf', v⟩ := j
        by_cases hk'K : kf' ≤ K
        · exact good kf' v hk'K
        · exact RetTriple.conseq (good 0 v (Nat.zero_le K))
            (fun n r m hp => absurd hp.2.1 (by omega)) (fun _ _ h => h)
      · rintro n r m hp
        have hsrc := hp.2.2.2.2.2.2.2
        obtain ⟨kf', v, hkf, hl, hk'⟩ := evalCode_let_inv hsrc
        exact ⟨(kf', v), ⟨hp, hkf, hl, hk'⟩, fun _ _ h => h⟩
  | _, _, .letLit Γ d k l kk wd hd hl hty hk, env, hΓ, ρ, w, kf, hkK, n₀, regs₀, m₀ => by
    rw [genCode]
    refine RetTriple.bind_read ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind, hd]
      have good : ∀ (kf' : Nat) (v : IVal), kf' ≤ K →
          RetTriple ctx T call (genLet env (.lit l) (.u wd) >>= fun r => genCode
            { vars := env.vars.insert d.fvarId (r, RTy.u wd), jps := env.jps, ctors := env.ctors } k)
            (fun n r m => CodePreT R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
              kf = kf' + 1 ∧ evalLet Pg kf' ρ d.value = .ok v ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w) (CodePost R m₀ w) := by
        intro kf' v hk'K
        refine RetTriple.bind (Triple.conseq (Triple.frame
            (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) k = .ok w ∧ IVal.FirstClass v)
            (sim_lit_uint (R := R) (Pg := Pg) (kf := kf') (ρ := ρ) (env := env) (w' := v)
              (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) hl)) ?_
            (fun _ _ _ _ h => h)) fun r => ?_
        · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hnb, hfc, hinv, -⟩, -, hl', hk'⟩
          rw [hd] at hl'
          exact ⟨⟨rfl, rfl, rfl, hvs, hinv, hl'⟩, hvs, hnb, hfc, hk', evalLet_firstClass_lit hl'⟩
        · exact sim_let_contT (Pg := Pg) (kf' := kf') (ρ := ρ) (v := v)
              (n₀ := n₀) (regs₀ := regs₀) (env := env) (x := d.fvarId) (bt := .u wd) rfl
              fun n₁ regs₁ m₁ => sim_codeT hT hcall hloop hret hctx K hcs hk _
                (hΓ.of_vars rfl) _ w kf' (by omega) n₁ regs₁ m₁
      refine RetTriple.of_forall (ι := Nat × IVal)
        (Pi := fun j n r m => CodePreT R Pg kf ρ env (.let d k) w n₀ regs₀ m₀ n r m ∧
          kf = j.1 + 1 ∧ evalLet Pg j.1 ρ d.value = .ok j.2 ∧
          evalCode Pg j.1 ((d.fvarId, j.2) :: ρ) k = .ok w)
        (Q := fun _ => CodePost R m₀ w) (fun j => ?_) ?_
      · obtain ⟨kf', v⟩ := j
        by_cases hk'K : kf' ≤ K
        · exact good kf' v hk'K
        · exact RetTriple.conseq (good 0 v (Nat.zero_le K))
            (fun n r m hp => absurd hp.2.1 (by omega)) (fun _ _ h => h)
      · rintro n r m hp
        have hsrc := hp.2.2.2.2.2.2.2
        obtain ⟨kf', v, hkf, hl', hk'⟩ := evalCode_let_inv hsrc
        exact ⟨(kf', v), ⟨hp, hkf, hl', hk'⟩, fun _ _ h => h⟩
  | _, _, .init Γ d i args c k hd h1 h2 h3 h4 hty hargs hch hk, env, hΓ, ρ, w, kf, hkK, n₀,
      regs₀, m₀ => by
    rw [genCode]
    refine RetTriple.bind_read ?_
    simp only [hloop]
    split
    · rename_i heq; simp at heq
    · simp only [rty, hty, pure_bind, hd]
      have good : ∀ (kf' : Nat) (v : IVal), kf' ≤ K →
          RetTriple ctx T call (genLet env (.ctor i args) .obj >>= fun r => genCode
            { vars := env.vars.insert d.fvarId (r, RTy.obj), jps := env.jps, ctors := env.ctors.insert d.fvarId i.name } c)
            (fun n r m => CodePreT R Pg kf ρ env (.let d c) w n₀ regs₀ m₀ n r m ∧
              kf = kf' + 1 ∧ evalLet Pg kf' ρ d.value = .ok v ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) c = .ok w) (CodePost R m₀ w) := by
        intro kf' v hk'K
        refine RetTriple.bind (Triple.conseq (Triple.frame
            (VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧
              evalCode Pg kf' ((d.fvarId, v) :: ρ) c = .ok w)
            (sim_ctor_init (R := R) (Pg := Pg) (kf := kf') (ρ := ρ) (env := env) (w := v)
              (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) hcall
              (fun j hj => hΓ.objArg (hargs _ (Array.getElem_mem_toList _))) h1 h2 h3 h4)) ?_
            (fun _ _ _ _ h => h)) fun r => ?_
        · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hnb, hfc, hinv, -⟩, -, hl, hk'⟩
          rw [hd] at hl
          exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, hl⟩, hnb, hfc⟩, hvs, hnb, hfc, hk'⟩
        · refine RetTriple.of_forall (ι := Pointer × List IVal)
            (Pi := fun j => ChainPre R Pg kf' env ρ ((d.fvarId, .ctor i j.2 []) :: ρ) d.fvarId r j.1
              i j.2 [] c w n₀ regs₀ m₀)
            (Q := fun _ => CodePost R m₀ w)
            (fun j => sim_chain (Γ' := Γ.set d.fvarId .obj) (K := K) rfl (hΓ.of_vars rfl)
              (fun kf'' ρ' n₁ regs₁ m₁ hkk => sim_codeT hT hcall hloop hret hctx K hcs hk _
                (hΓ.of_vars rfl) ρ' w kf'' hkk n₁ regs₁ m₁) hch [] rfl j.1 j.2 kf' ρ _ n₀ regs₀
                m₀ hk'K) ?_
          rintro n regs m ⟨⟨hn0, hr, hag, hinv, P, vs, hrP, rfl, hI⟩, hvs, hnb, hfc, hk'⟩
          refine ⟨(P, vs), ⟨⟨hn0, hr, hag, hrP, hI⟩, hvs, hnb, hfc, ?_, fun y hy => ?_, hk'⟩,
            fun _ _ h => h⟩
          · rw [IEnv.find?_cons]; simp
          · rw [IEnv.find?_cons]
            have : (d.fvarId == y) = false := by simpa using Ne.symm hy
            simp only [this, Bool.false_eq_true, ite_false]
      refine RetTriple.of_forall (ι := Nat × IVal)
        (Pi := fun j n r m => CodePreT R Pg kf ρ env (.let d c) w n₀ regs₀ m₀ n r m ∧
          kf = j.1 + 1 ∧ evalLet Pg j.1 ρ d.value = .ok j.2 ∧
          evalCode Pg j.1 ((d.fvarId, j.2) :: ρ) c = .ok w)
        (Q := fun _ => CodePost R m₀ w) (fun j => ?_) ?_
      · obtain ⟨kf', v⟩ := j
        by_cases hk'K : kf' ≤ K
        · exact good kf' v hk'K
        · exact RetTriple.conseq (good 0 v (Nat.zero_le K))
            (fun n r m hp => absurd hp.2.1 (by omega)) (fun _ _ h => h)
      · rintro n r m hp
        have hsrc := hp.2.2.2.2.2.2.2
        obtain ⟨kf', v, hkf, hl', hk'⟩ := evalCode_let_inv hsrc
        exact ⟨(kf', v), ⟨hp, hkf, hl', hk'⟩, fun _ _ h => h⟩

end PureVeir.Proof
