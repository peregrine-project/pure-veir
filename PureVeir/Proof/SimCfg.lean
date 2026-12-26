module

public import PureVeir.Proof.SimApplyN
public import PureVeir.Proof.SimBlockT
public import PureVeir.Proof.SimScalar
public import PureVeir.Proof.SimInitU
public import PureVeir.Proof.ArgsT
public import PureVeir.Proof.SimFapT
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Simulation of code with several blocks

`CodeOK R Pg sl Δ rt Γ c`: `c` is built, under one typing `Γ` of its variables, from `let`s of the object
fragment (`LetOK`, the straight-line simulation development), `fvar` and `pap`, fixed-width literals, `uproj` and `sproj` at scalar
binders, `return`, `cases` on an object discriminant (any number of constructor alternatives
and a default) or on a scalar, join points with object parameters (`jp`), jumps (`jmp`),
`unreach`, and self tail calls.

This file has the fragment, the precondition and the rules that the cases share; the simulation
is the statement `SimCfgStatement` (`SimCfgCases/Stmt.lean`), one case lemma per constructor of
`CodeOKB` (`SimCfgCases/*.lean`) and the induction `sim_cfg_split` with its instances `sim_cfgB`,
`sim_cfg` (`SimCfgCases/Sim.lean`).

The precondition `CPre` of the code `c` with λpure result `w`, from the memory `m₀` at the start
of the function: the variable state, fresh names, first-class values, the heap invariant, the
extension of `m₀`, the evaluation of `c` to `w` (at a fuel `≤ K`, the bound below which the
callees satisfy `CallSpec`), `SrcOK` (every `cases` that the run reaches on an object has a
constructor as discriminant; see below), and `JpOK`: every join point of the emitter's environment that the
λpure environment binds has a block in `bs` which, entered with arguments related to values
`vs`, behaves as the join point's body on `vs` (the hypothesis that the jump uses; it is
established where the join point is compiled).

`SrcOK`: a `cases` on an object reads the tag of the object (`lean_obj_tag`); the semantics
reads `tagOf v`, which for a number `n` is `n`. A number realised by a boxed `UInt64`
(`BoxedU64At`, tag 0) would select another alternative. `toImpure` does not produce a `cases`
on a number at an object type (`Nat` matches are lowered to `Nat.decEq`), so the premise is a
typing fact of the source; it is stated as a property of the source run, by recursion on the
fuel like `evalCode`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The first-class part of the environment -/

def _root_.PureVeir.Impure.IVal.isJp : IVal → Bool
  | .jp .. => true
  | _ => false

theorem _root_.PureVeir.Impure.IVal.firstClass_iff {v : IVal} : IVal.FirstClass v ↔ v.isJp = false := by
  cases v <;> simp [IVal.FirstClass, IVal.isJp]

/-- The bindings of `ρ` to first-class values (join points removed). -/
def fcEnv (ρ : IEnv) : IEnv := ρ.filter fun p => !p.2.isJp

theorem fcEnv_cons (x : FVarId) (v : IVal) (ρ : IEnv) :
    fcEnv ((x, v) :: ρ) = if v.isJp then (fcEnv ρ) else (x, v) :: (fcEnv ρ) := by
  unfold fcEnv; rw [List.filter_cons]; cases v.isJp <;> simp

theorem fcEnv_cons_fc {x : FVarId} {v : IVal} {ρ : IEnv} (hv : IVal.FirstClass v) :
    fcEnv ((x, v) :: ρ) = (x, v) :: (fcEnv ρ) := by
  rw [fcEnv_cons, IVal.firstClass_iff.mp hv]; rfl

theorem fcEnv_cons_jp {x : FVarId} {ρ' : IEnv} {ps : List FVarId} {b : Code .impure} {ρ : IEnv} :
    fcEnv ((x, .jp ρ' ps b) :: ρ) = (fcEnv ρ) := by
  rw [fcEnv_cons]; rfl

theorem fcEnv_append (ρ₁ ρ₂ : IEnv) : fcEnv (ρ₁ ++ ρ₂) = (fcEnv ρ₁) ++ (fcEnv ρ₂) := by
  unfold fcEnv; exact List.filter_append _ _

theorem fcEnv_find : ∀ (ρ : IEnv) (x : FVarId) (v : IVal), ρ.find? x = some v →
    IVal.FirstClass v → (fcEnv ρ).find? x = some v
  | [], x, v, h, _ => by simp [IEnv.find?] at h
  | (y, u) :: ρ, x, v, h, hv => by
    rw [IEnv.find?_cons] at h
    by_cases hy : (y == x) = true
    · rw [if_pos hy] at h; cases h
      rw [fcEnv_cons_fc hv, IEnv.find?_cons, if_pos hy]
    · rw [if_neg hy] at h
      rw [fcEnv_cons]
      split
      · exact fcEnv_find ρ x v h hv
      · rw [IEnv.find?_cons, if_neg hy]; exact fcEnv_find ρ x v h hv

theorem fcEnv_find_none : ∀ (ρ : IEnv) (x : FVarId), ρ.find? x = none → (fcEnv ρ).find? x = none
  | [], x, _ => rfl
  | (y, u) :: ρ, x, h => by
    rw [IEnv.find?_cons] at h
    by_cases hy : (y == x) = true
    · rw [if_pos hy] at h; cases h
    · rw [if_neg hy] at h
      rw [fcEnv_cons]
      split
      · exact fcEnv_find_none ρ x h
      · rw [IEnv.find?_cons, if_neg hy]; exact fcEnv_find_none ρ x h

/-- The lookup of a variable whose value is first-class is the same in `(fcEnv ρ)`. -/
theorem fcEnv_agree {ρ : IEnv} {x : FVarId} (h : ∀ v, ρ.find? x = some v → IVal.FirstClass v) :
    (fcEnv ρ).find? x = ρ.find? x := by
  cases hx : ρ.find? x with
  | none => exact fcEnv_find_none ρ x hx
  | some v => exact fcEnv_find ρ x v hx (h v hx)

theorem fcEnv_rhoFC : ∀ (ρ : IEnv), RhoFC (fcEnv ρ)
  | [], x, v, h => by simp [fcEnv, IEnv.find?] at h
  | (y, u) :: ρ, x, v, h => by
    rw [fcEnv_cons] at h
    split at h
    · exact fcEnv_rhoFC ρ x v h
    · rename_i hu
      rw [IEnv.find?_cons] at h
      split at h
      · cases h; exact IVal.firstClass_iff.mpr (by simpa using hu)
      · exact fcEnv_rhoFC ρ x v h

/-- The variable of an argument, if any, is bound to a first-class value. -/
def ArgFC (ρ : IEnv) : Arg .impure → Prop
  | .fvar x => ∀ v, ρ.find? x = some v → IVal.FirstClass v
  | _ => True

def ArgsFC (ρ : IEnv) (args : Array (Arg .impure)) : Prop := ∀ a ∈ args.toList, ArgFC ρ a

/-- The variables that a `let` value reads are bound to first-class values. -/
def LetFC (ρ : IEnv) : LetValue .impure → Prop
  | .ctor _ args _ => ArgsFC ρ args
  | .fap _ args _ => ArgsFC ρ args
  | .pap _ args _ => ArgsFC ρ args
  | .oproj _ x _ => ∀ v, ρ.find? x = some v → IVal.FirstClass v
  | .uproj i x _ => (∀ v, ρ.find? x = some v → IVal.FirstClass v) ∧ UprojLayout ρ x i
  | .sproj _ _ x _ => ∀ v, ρ.find? x = some v → IVal.FirstClass v
  | .fvar f args => (∀ v, ρ.find? f = some v → IVal.FirstClass v) ∧ ArgsFC ρ args
  | _ => True

theorem argVal_fc {ρ : IEnv} {a : Arg .impure} (h : ArgFC ρ a) : argVal (fcEnv ρ) a = argVal ρ a := by
  cases a with
  | fvar x => simp only [argVal]; rw [fcEnv_agree h]
  | erased => rfl
  | type e h => rfl

theorem argVals_fc {ρ : IEnv} {args : Array (Arg .impure)} (h : ArgsFC ρ args) :
    argVals (fcEnv ρ) args = argVals ρ args := by
  unfold argVals
  have : ∀ l : List (Arg .impure), (∀ a ∈ l, ArgFC ρ a) → l.mapM (argVal (fcEnv ρ)) = l.mapM (argVal ρ) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.mapM_cons, argVal_fc (hl a (by simp)), ih (fun b hb => hl b (by simp [hb]))]
  exact this _ h

theorem evalLet_fc {Pg : IProg} {kf : Nat} {ρ : IEnv} {e : LetValue .impure} (h : LetFC ρ e) :
    evalLet Pg kf (fcEnv ρ) e = evalLet Pg kf ρ e := by
  cases kf with
  | zero => simp [evalLet]
  | succ kf =>
    cases e with
    | ctor i args => simp only [LetFC] at h; simp only [evalLet, argVals_fc h]
    | fap f args => simp only [LetFC] at h; simp only [evalLet, argVals_fc h]
    | pap f args => simp only [LetFC] at h; simp only [evalLet, argVals_fc h]
    | oproj i x => simp only [LetFC] at h; simp only [evalLet, fcEnv_agree h]
    | uproj i x => simp only [LetFC] at h; simp only [evalLet, fcEnv_agree h.1]
    | sproj n o x => simp only [LetFC] at h; simp only [evalLet, fcEnv_agree h]
    | fvar f args => simp only [LetFC] at h; simp only [evalLet, argVals_fc h.2, fcEnv_agree h.1]
    | _ => simp [evalLet]

/-! ## The source run -/

/-- The closure of an `fvar` is a partial application with fewer arguments than its arity; the
    constructor objects that the `let` makes or reads belong to no further kind (`NoKinds.varPlain`, `NoKinds.plain`). -/
def FvarOK (R : RtCtx) (Pg : IProg) (ρ : IEnv) (ty : Expr) : LetValue .impure → Prop
  | .fvar f args => FvarChain Pg ρ f args
  | .sproj n off x _ => (∀ w, rtyOf ty = .ok (.u w) → SprojLayout R ρ x n off w) ∧ VarPlain R ρ x
  | .uproj _ x _ => VarPlain R ρ x
  | .oproj _ x _ => VarPlain R ρ x
  | .ctor i _ _ => CtorPlain R i
  | _ => True

/-- A variable bound to a first-class value is as plain in `fcEnv ρ` as in `ρ`. -/
theorem VarPlain.fc {R : RtCtx} {ρ : IEnv} {x : FVarId} (h : VarPlain R ρ x)
    (hfc : ∀ v, ρ.find? x = some v → IVal.FirstClass v) : VarPlain R (fcEnv ρ) x := by
  intro ci os sc hx
  rw [fcEnv_agree hfc] at hx
  exact h ci os sc hx

theorem FvarOK.letPlain {R : RtCtx} {Pg : IProg} {ρ : IEnv} {ty : Expr} {e : LetValue .impure}
    (h : FvarOK R Pg ρ ty e) (hfc : LetFC ρ e) : LetPlain R (fcEnv ρ) e := by
  unfold LetPlain; split
  · exact VarPlain.fc h hfc
  · exact h
  · trivial

/-- The type names of `cases` on scalars (the discriminant is a number). -/
def scalarTypeNames : List Name := [``Bool, ``UInt8, ``UInt16, ``UInt32, ``UInt64, ``USize]

/-- The value is a constructor value with fields. -/
def valHasFields : IVal → Bool
  | .ctor i _ _ => ctorHasFields i
  | .num _ => false
  | .str _ => false
  | .erased => false
  | .pap _ _ => false
  | .jp _ _ _ => false

/-- **The typing fact on the scrutinee**: the alternatives of its tag have fields
    exactly when the value has. True of every typed program; λpure compares tags only. -/
def WellTagged (cs : Cases .impure) (v : IVal) : Prop :=
  ∀ a ∈ cs.alts.toList, ∀ i, altCtor? a = some i → tagOf v = some i.cidx →
    ctorHasFields i = valHasFields v

/-- Along the run of `c` (outside callees): every `cases` has a constructor as discriminant,
    and the variables that `let`s, jumps and `return` read are bound to first-class values. With the
    flag `bitTag`, the discriminant of a `cases` that is compiled to the bit form is `WellTagged`. -/
def SrcOK (R : RtCtx) (Pg : IProg) (self : Name) : Nat → IEnv → Code .impure → Prop
  | 0, _, _ => True
  | n + 1, ρ, .let d k => LetFC ρ d.value ∧ FvarOK R Pg ρ d.type d.value ∧
      (∀ args, d.value = .fap self args → k = .return d.fvarId → ∀ vs, argVals ρ args = .ok vs →
        ∀ dd body, Pg.decl? self = some dd → dd.value = .code body →
          SrcOK R Pg self n (bindParams [] (declParams dd) vs) body) ∧
      ∀ v, evalLet Pg n ρ d.value = .ok v → SrcOK R Pg self n ((d.fvarId, v) :: ρ) k
  | n + 1, ρ, .jp d k => SrcOK R Pg self n ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k
  | n + 1, ρ, .jmp j args => ArgsFC ρ args ∧ ∀ vs ρ' ps body, argVals ρ args = .ok vs →
      ρ.find? j = some (.jp ρ' ps body) → SrcOK R Pg self n (bindParams ρ' ps vs) body
  | n + 1, ρ, .cases c =>
      (R.bitTag = true → bitPlan c ≠ none → ∀ v, ρ.find? c.discr = some v → WellTagged c v) ∧
      (∀ v, ρ.find? c.discr = some v →
        (∃ i os sc, v = .ctor i os sc ∧ CtorPlain R i) ∨
          (c.typeName ∈ scalarTypeNames ∧ ∃ k, v = .num k) ∨ (∃ k, v = .num k) ∨
          tagOf v = none) ∧
      ∀ t code, (ρ.find? c.discr).bind tagOf = some t → altForTag c.alts.toList t = some code →
        SrcOK R Pg self n ρ code
  | _ + 1, ρ, .return x => ∀ v, ρ.find? x = some v → IVal.FirstClass v
  | n + 1, ρ, .sset x i off y _ k _ => ∀ ρ', setScalar ρ x y (i + off) = .ok ρ' → SrcOK R Pg self n ρ' k
  | n + 1, ρ, .uset x i y k _ => ∀ ρ', setScalar ρ x y i = .ok ρ' → SrcOK R Pg self n ρ' k
  -- The variable of `inc`/`dec` is bound to a first-class value
  | n + 1, ρ, .inc x _ _ _ k _ => (∃ v, ρ.find? x = some v ∧ IVal.FirstClass v) ∧ SrcOK R Pg self n ρ k
  | n + 1, ρ, .dec x _ _ _ _ k _ => (∃ v, ρ.find? x = some v ∧ IVal.FirstClass v) ∧ SrcOK R Pg self n ρ k
  | _ + 1, _, _ => True

/-- `SrcOK` at a smaller fuel: the runs at the smaller fuel are runs at the larger one
    (`evalLet_mono`). -/
theorem SrcOK.anti {R : RtCtx} {Pg : IProg} {self : Name} : ∀ (n : Nat) (ρ : IEnv) (c : Code .impure) (j : Nat),
    SrcOK R Pg self n ρ c → j ≤ n → SrcOK R Pg self j ρ c
  | 0, ρ, c, j, h, hj => by
    obtain rfl : j = 0 := by omega
    exact h
  | n + 1, ρ, c, 0, h, _ => by simp [SrcOK]
  | n + 1, ρ, c, j + 1, h, hj => by
    cases c with
    | «let» d k =>
      simp only [SrcOK] at h ⊢
      obtain ⟨h1, h2, h3, h4⟩ := h
      refine ⟨h1, h2, fun args ha hk vs hvs dd body hd hb =>
        SrcOK.anti n _ _ j (h3 args ha hk vs hvs dd body hd hb) (by omega), fun v hv => ?_⟩
      exact SrcOK.anti n _ _ j (h4 v (evalLet_mono Pg hv (fun h => by cases h) (by omega))) (by omega)
    | jp d k =>
      simp only [SrcOK] at h ⊢
      exact SrcOK.anti n _ _ j h (by omega)
    | jmp jj args =>
      simp only [SrcOK] at h ⊢
      exact ⟨h.1, fun vs ρ' ps body hv hf => SrcOK.anti n _ _ j (h.2 vs ρ' ps body hv hf) (by omega)⟩
    | cases cs =>
      simp only [SrcOK] at h ⊢
      exact ⟨h.1, h.2.1, fun t code ht hc => SrcOK.anti n _ _ j (h.2.2 t code ht hc) (by omega)⟩
    | «return» x => simp only [SrcOK] at h ⊢; exact h
    | sset x i off y ty k hh =>
      simp only [SrcOK] at h ⊢
      exact fun ρ' hρ => SrcOK.anti n _ _ j (h ρ' hρ) (by omega)
    | uset x i y k hh =>
      simp only [SrcOK] at h ⊢
      exact fun ρ' hρ => SrcOK.anti n _ _ j (h ρ' hρ) (by omega)
    | inc x m c p k hh =>
      simp only [SrcOK] at h ⊢
      exact ⟨h.1, SrcOK.anti n _ _ j h.2 (by omega)⟩
    | dec x m c p o k hh =>
      simp only [SrcOK] at h ⊢
      exact ⟨h.1, SrcOK.anti n _ _ j h.2 (by omega)⟩
    | _ => simp [SrcOK]

/-- The post-condition of code with λpure result `w`, at the result representation `rt` (the straight-line simulation
    `CodePost` is the case `rt = .obj`). -/
def CodePostR (R : RtCtx) (rt : RTy) (m₀ : MemoryState) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => Extends m₀ m ∧ HeapInv m ∧ Rv R m rt w rv

/-- The join points of the emitter's environment that `ρ` binds: their blocks behave as their
    bodies, for registers that agree with `regs` below `n` and memories extending `m`. -/
def JpOK (R : RtCtx) (Pg : IProg) (self : Name) (rt : RTy) (K : Nat) (T : MTy → TypeAttr) (call : CallOracle)
    (bs : List MBlock) (m₀ : MemoryState) (env : Compiler.Env) (ρ : IEnv) (n : Nat) (regs : Regs)
    (m : MemoryState) : Prop :=
  ∀ j l ps ρ' xs body, env.jps[j]? = some (l, ps) → ρ.find? j = some (.jp ρ' xs body) →
    ∃ b, blockOf bs l = some b ∧ ps.length = xs.length ∧
      b.args.length = xs.length ∧
      ∀ regs' m' vs rvs kf w, AgreeBelow n regs regs' → Extends m m' → HeapInv m' →
        Extends m₀ m' → RvListT R m' ps vs rvs → kf ≤ K →
        evalCode Pg kf (bindParams ρ' xs vs) body = .ok w → SrcOK R Pg self kf (bindParams ρ' xs vs) body →
        ∀ regs'', bindInto regs' b.args rvs = some regs'' → ∀ f,
          OkOrFail (runFrom T call bs f b.ops.toList b.term regs'' m') fun s => CodePostR R rt m₀ w s.1 s.2

theorem JpOK.mono {R : RtCtx} {Pg : IProg} {K : Nat} {bs : List MBlock} {m₀ : MemoryState}
    {env : Compiler.Env} {ρ : IEnv} {n n' : Nat} {regs regs' : Regs} {m m' : MemoryState}
    (h : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n regs m) (hn : n ≤ n') (ha : AgreeBelow n regs regs')
    (he : Extends m m') : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n' regs' m' := by
  intro j l ps ρ' xs body hj hρ
  obtain ⟨b, hb, hl, hal, hrun⟩ := h j l ps ρ' xs body hj hρ
  exact ⟨b, hb, hl, hal, fun regs₁ m₁ vs rvs kf w ha₁ he₁ =>
    hrun regs₁ m₁ vs rvs kf w (ha.trans (ha₁.mono hn)) (he.trans he₁)⟩

/-- The loop header of the self tail calls (if the function has one) behaves as the body on
    arguments related to values `vs`, for the fuels below `K` of `callDecl` of the function. -/
def LoopOK (R : RtCtx) (Pg : IProg) (K : Nat) (ctx : FnCtx) (T : MTy → TypeAttr)
    (call : CallOracle) (bs : List MBlock) (m₀ : MemoryState) : Prop :=
  ∀ l, ctx.loop = some l → ∃ b, blockOf bs l = some b ∧ b.args.length = ctx.selfParams.length ∧
    ∀ regs m vs rvs kf w, kf < K → HeapInv m → Extends m₀ m → RvListT R m ctx.selfParams vs rvs →
      callDecl Pg kf ctx.self vs = .ok w →
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body → kf = j + 1 →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) vs) body) →
      ∀ regs'', bindInto regs b.args rvs = some regs'' → ∀ f,
        OkOrFail (runFrom T call bs f b.ops.toList b.term regs'' m) fun s => CodePostR R ctx.selfRet m₀ w s.1 s.2

/-- The companion symbols of the declarations resolve in every extension of `m₀`: the pointer
    that `addressof @f._clo` yields is the start of the object of that symbol (the premise of
    the run-time model `alloc_pap_spec`, for the closures that the code allocates). -/
def PapMem (R : RtCtx) (Pg : IProg) (m₀ : MemoryState) : Prop :=
  ∀ f d, ObjSig Pg f d → ∀ m, Extends m₀ m → ∀ fp, m.pointerToGlobal (R.cloSym f) = some fp →
    m.globalAt? fp = some (R.cloSym f)

theorem PapMem.mono {R : RtCtx} {Pg : IProg} {m₀ m₁ : MemoryState} (h : PapMem R Pg m₀)
    (he : Extends m₀ m₁) : PapMem R Pg m₁ :=
  fun f d hd m hm => h f d hd m (he.trans hm)

/-- The precondition of code `c` with result `w`. -/
def CPre (R : RtCtx) (Pg : IProg) (K : Nat) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle)
    (m₀ : MemoryState) (env : Compiler.Env) (ρ : IEnv) (c : Code .impure) (w : IVal) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => VarState R m env (fcEnv ρ) regs ∧ NamesBelow env n ∧ HeapInv m ∧
    Extends m₀ m ∧ (∃ kf, kf ≤ K ∧ evalCode Pg kf ρ c = .ok w ∧ SrcOK R Pg ctx.self kf ρ c) ∧
    JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n regs m ∧ LoopOK R Pg K ctx T call bs m₀

/-! ## The tag of a constructor value -/

theorem heapHolds_ne_zero {m : MemoryState} {a k : Nat} (hinv : HeapInv m) (h : HeapHolds m a k)
    (hk : 0 < k) : a ≠ 0 := by
  obtain ⟨o, ho, -, -, h1, h2, -⟩ := h
  have := (hinv.2 o ho).2 (by omega)
  omega

/-- A number in object position: the box of the number, or for a number of
    `2^63` or more a runtime number object, whose header tag is 250 (`LeanMPZ`). -/
theorem tagAt_of_rv_num {R : RtCtx} {m : MemoryState} {P : Pointer} {k : Nat} (hinv : HeapInv m)
    (h : Rv R m .obj (.num k) (.addr (.val P))) :
    TagAt m P.address.toNat k ∨ (2 ^ 63 ≤ k ∧ TagAt m P.address.toNat 250) := by
  change RObj R m (.num k) P.address.toNat at h
  rw [RObj] at h
  rcases h with h | ⟨hk, hA⟩
  · exact .inl (.inl h)
  · obtain ⟨hh, hev, hsc⟩ := R.nat.tag hA
    exact .inr ⟨hk, .inr ⟨hev, heapHolds_ne_zero hinv hh (by omega), hsc⟩⟩

/-- Alternatives whose constructor tags are below 250 select the same alternative for all tags
    of 250 or more (the default). -/
theorem altForTag_big {l : List (Alt .impure)}
    (hl : ∀ a ∈ l, ∀ k, ctorTag? a = some k → k < 250) {t t' : Nat} (ht : 250 ≤ t) (ht' : 250 ≤ t') :
    altForTag l t = altForTag l t' := by
  rw [altForTag_eq, altForTag_eq]
  have e : ∀ u, 250 ≤ u →
      l.findSome? (fun a => if ctorTag? a = some u then some a.getCode else none) = none := by
    intro u hu
    rw [List.findSome?_eq_none_iff]
    intro a ha
    by_cases hc : ctorTag? a = some u
    · have := hl a ha u hc; omega
    · simp [hc]
  rw [e t ht, e t' ht']

theorem tagAt_of_rv {R : RtCtx} {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {P : Pointer} (hinv : HeapInv m)
    (h : Rv R m .obj (.ctor i os sc) (.addr (.val P)))
    (hp : CtorPlain R i := by exact NoKinds.plain _) : TagAt m P.address.toNat i.cidx := by
  change RObj R m (.ctor i os sc) P.address.toNat at h
  rw [RObj_ctor (hp _ _)] at h
  rcases h with ⟨-, -, -, -, -, hc, ha⟩ | ⟨hh, -, -, -, -⟩
  · exact .inl ⟨hc, ha⟩
  · refine .inr ⟨hh.2.2.2, ?_, tagByte hh⟩
    exact heapHolds_ne_zero hinv hh.2.2.1.2.1 (by simp)

/-! ## The fragment -/

/-- The `let` values of this file: the straight-line simulation, `fvar` (any number of arguments) and `pap`. -/
inductive LetOK2 (Pg : IProg) : LetValue .impure → Prop
  | base (e : LetValue .impure) : LetOK Pg e → LetOK2 Pg e
  | fvar (f : FVarId) (args : Array (Arg .impure)) : LetOK2 Pg (.fvar f args)
  | pap (f : Name) (args : Array (Arg .impure)) (d : Decl .impure) :
      ObjSig Pg f d → args.size < d.params.size → LetOK2 Pg (.pap f args)

theorem LetOK2.fap_sig {Pg : IProg} {f : Name} {args : Array (Arg .impure)} {e : LetValue .impure}
    (h : LetOK2 Pg e) (he : e = .fap f args) : ∃ d, ObjSig Pg f d := by
  cases h with
  | base e h0 =>
    cases h0 <;> (try cases he)
    rename_i d hd _
    exact ⟨d, hd⟩
  | fvar => cases he
  | pap => cases he

/-- An argument at representation `t` under the typing `Γ`. -/
def ArgTyΓ (Γ : Ctx) (a : Arg .impure) (t : RTy) : Prop :=
  (∀ x, a = .fvar x → Γ x = some t) ∧ ((∀ x, a ≠ .fvar x) → t = .obj)

theorem ArgTyΓ.toEnv {Γ : Ctx} {env : Compiler.Env} {a : Arg .impure} {t : RTy}
    (h : ArgTyΓ Γ a t) (he : EnvTy Γ env) : ArgTy env a t := by
  refine ⟨fun x hx s t' hs => ?_, h.2⟩
  have h1 := he x s t' hs; rw [h.1 x hx] at h1; exact (Option.some.inj h1).symm

/-- The variables that a `let` value passes as objects have type `obj` in `Γ`. -/
def LetArgsOK (Γ : Ctx) : LetValue .impure → Prop
  | .ctor _ args _ => ∀ a ∈ args.toList, ArgObjΓ Γ a
  | .fap _ args _ => ∀ a ∈ args.toList, ArgObjΓ Γ a
  | .pap _ args _ => ∀ a ∈ args.toList, ArgObjΓ Γ a
  | .fvar f args => Γ f = some .obj ∧ ∀ a ∈ args.toList, ArgObjΓ Γ a
  | _ => True

theorem LetArgsOK.allObj (e : LetValue .impure) : LetArgsOK (fun _ => some .obj) e := by
  cases e <;> simp [LetArgsOK, ArgObjΓ]

theorem LetArgsOK.toObj {Γ : Ctx} {e : LetValue .impure} (h : LetArgsOK Γ e) : LetArgsObj Γ e := by
  cases e <;> first | exact h | trivial

theorem EnvTy.insert_same {Γ : Ctx} {env env' : Compiler.Env} (h : EnvTy Γ env) {x : FVarId}
    {r : String} {t : RTy} (hx : Γ x = some t) (he : env'.vars = env.vars.insert x (r, t)) :
    EnvTy Γ env' := by
  intro y s t' hy
  rw [he] at hy
  simp only [Std.HashMap.getElem?_insert] at hy
  split at hy
  · rename_i hxy
    have h2 := Option.some.inj hy
    have : t' = t := by cases h2; rfl
    rw [this, ← hx]
    simp only [beq_iff_eq] at hxy
    rw [hxy]
  · exact h y s t' hy

theorem envTy_foldVars {Γ : Ctx} : ∀ (l : List (Param .impure × (String × RTy)))
    (M : Std.HashMap FVarId (String × RTy)), (∀ e ∈ l, Γ e.1.fvarId = some e.2.2) →
    EnvTy Γ { vars := M } → EnvTy Γ { vars := foldVars l M }
  | [], M, _, h => h
  | e :: l, M, hl, h => by
    have := envTy_foldVars l (M.insert e.1.fvarId e.2) (fun e' he' => hl e' (by simp [he']))
      (EnvTy.insert_same (env := { vars := M }) h (hl e (by simp)) rfl)
    simpa [foldVars] using this

/-- A chain of scalar stores into the fresh object of `x` (constructor `i`), the keys `keys`
    already written, ending in the code `k`: the straight-line simulation `SsetChain` with `uset` links (the `usize`
    slots `size ≤ j < size + usize`). The layout facts are static. -/
inductive InitChain (R : RtCtx) (Γ : Ctx) (x : FVarId) (i : CtorInfo) :
    List Nat → Code .impure → Code .impure → Prop
  | nil (keys : List Nat) (k : Code .impure) : InitChain R Γ x i keys k k
  | sset (keys : List Nat) (n off : Nat) (y : FVarId) (ty : Expr) (kk : Nat)
      (rest k : Code .impure) (h : Purity.impure = .impure) :
      rtyOf ty = .ok (.u (8 * kk)) → (kk = 1 ∨ kk = 2 ∨ kk = 4 ∨ kk = 8) →
      Γ y = some (.u (8 * kk)) → n = ctorWords i → scalarWidth R i (n + off) = kk →
      off + kk ≤ i.ssize →
      (∀ k' ∈ keys, k' ≠ n + off → scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
        scalarOff i (n + off) + kk ≤ scalarOff i k') →
      InitChain R Γ x i ((n + off) :: keys) rest k →
      InitChain R Γ x i keys (.sset x n off y ty rest h) k
  | uset (keys : List Nat) (j : Nat) (y : FVarId) (rest k : Code .impure)
      (h : Purity.impure = .impure) :
      Γ y = some (.u 64) → i.size ≤ j → j < ctorWords i →
      (∀ k' ∈ keys, k' ≠ j → scalarOff i k' + scalarWidth R i k' ≤ scalarOff i j ∨
        scalarOff i j + 8 ≤ scalarOff i k') →
      InitChain R Γ x i (j :: keys) rest k →
      InitChain R Γ x i keys (.uset x j y rest h) k

/-- Code of the fragment of this file, under a typing `Γ` of its variables (the `FVarId`s of a
    declaration are distinct, so one `Γ` serves the whole body; the object fragment takes
    `Γ := fun _ => some .obj`; `rt` is the representation of the result). -/
inductive CodeOKB (rcOn : Bool) (R : RtCtx) (Pg : IProg) (sl : Option (Name × List RTy))
    (Δ : FVarId → Option (List RTy)) (rt : RTy) (Γ : Ctx) :
    Code .impure → Prop
  | ret (x : FVarId) : Γ x = some rt → CodeOKB rcOn R Pg sl Δ rt Γ (.return x)
  | let (d : LetDecl .impure) (k : Code .impure) :
      LetOK2 Pg d.value → LetArgsOK Γ d.value → rtyOf d.type = .ok .obj →
      Γ d.fvarId = some .obj → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d k)
  | cases (cs : Cases .impure) : Γ cs.discr = some .obj → cs.typeName ∉ scalarTypeNames →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 250) →
      (∀ (j : Nat) (h : j < cs.alts.size), CodeOKB rcOn R Pg sl Δ rt Γ cs.alts[j].getCode) →
      CodeOKB rcOn R Pg sl Δ rt Γ (.cases cs)
  | jp (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → Δ d.fvarId = some ps →
      (∀ j (h1 : j < d.params.size) (h2 : j < ps.length), Γ d.params[j].fvarId = some ps[j]) →
      CodeOKB rcOn R Pg sl Δ rt Γ d.value → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.jp d k)
  | jmp (j : FVarId) (args : Array (Arg .impure)) :
      (∀ ps, Δ j = some ps → ∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) →
      CodeOKB rcOn R Pg sl Δ rt Γ (.jmp j args)
  | unreach (e : Expr) : CodeOKB rcOn R Pg sl Δ rt Γ (.unreach e)
  /-- `cases` on a scalar of width `w` (a `switch` on the register). -/
  | casesU (cs : Cases .impure) (w : Nat) : Γ cs.discr = some (.u w) →
      cs.typeName ∈ scalarTypeNames →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ (j : Nat) (h : j < cs.alts.size), CodeOKB rcOn R Pg sl Δ rt Γ cs.alts[j].getCode) →
      CodeOKB rcOn R Pg sl Δ rt Γ (.cases cs)
  /-- An initialisation chain: `let x := ctor i ys` (a fresh object with fields), then stores of
      scalars into its scalar area (`SsetChain`), then `k`. -/
  | init (d : LetDecl .impure) (c k : Code .impure) (i : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor i args → i.cidx < 256 → i.size < 256 →
      ctorBytes i.size i.usize i.ssize < 2 ^ 64 →
      (i.size == 0 && i.usize == 0 && i.ssize == 0) = false → rtyOf d.type = .ok .obj →
      Γ d.fvarId = some .obj → (∀ a ∈ args.toList, ArgObjΓ Γ a) →
      InitChain R Γ d.fvarId i [] c k → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d c)
  /-- `uproj i x` at a binder `u64`. -/
  | letUproj (d : LetDecl .impure) (k : Code .impure) (i : Nat) (x : FVarId) :
      d.value = .uproj i x → rtyOf d.type = .ok (.u 64) →
      Γ d.fvarId = some (.u 64) → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d k)
  /-- `sproj n off x` at a binder `u8`, `u16`, `u32` or `u64`. -/
  | letSproj (d : LetDecl .impure) (k : Code .impure) (n off : Nat) (x : FVarId) (w : Nat) :
      d.value = .sproj n off x → rtyOf d.type = .ok (.u w) → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) →
      Γ d.fvarId = some (.u w) → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d k)
  /-- A fixed-width literal at a scalar binder `uN`. -/
  | letLit (d : LetDecl .impure) (k : Code .impure) (l : LitValue) (kk w : Nat) :
      d.value = .lit l → litUInt l = some (kk, w) → rtyOf d.type = .ok (.u w) →
      Γ d.fvarId = some (.u w) → CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d k)
  /-- `let x := fap f ys` for a callee whose parameters and result have any representations
      (`SigT`), at a binder of the callee's result representation; not a self tail call in loop
      mode (`f` differs from the name in `sl`). -/
  | letFapT (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (dd : Decl .impure) (ps : List RTy) (rt' : RTy) :
      d.value = .fap f args → FSig Pg f dd ps rt' → args.size = ps.length →
      (∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) → rtyOf d.type = .ok rt' →
      Γ d.fvarId = some rt' → (∀ s pps, sl = some (s, pps) → f ≠ s) →
      CodeOKB rcOn R Pg sl Δ rt Γ k → CodeOKB rcOn R Pg sl Δ rt Γ (.let d k)
  /-- `inc x n` (`n` calls `pg_inc(x)`) and `dec x` on an object variable. -/
  | inc (x : FVarId) (n : Nat) (c p : Bool) (k : Code .impure) (h : Purity.impure = .impure) :
      rcOn = true → Γ x = some .obj → (!c && p) = false → CodeOKB rcOn R Pg sl Δ rt Γ k →
      CodeOKB rcOn R Pg sl Δ rt Γ (.inc x n c p k h)
  | dec (x : FVarId) (n : Nat) (c p : Bool) (o : Option Nat) (k : Code .impure)
      (h : Purity.impure = .impure) :
      rcOn = true → Γ x = some .obj → CodeOKB rcOn R Pg sl Δ rt Γ k →
      CodeOKB rcOn R Pg sl Δ rt Γ (.dec x n c p o k h)
  /-- A self tail call in loop mode (`sl = some (self, parameter representations)`), at a binder
      of any type. -/
  | letSelf (d : LetDecl .impure) (s : Name) (ps : List RTy) (args : Array (Arg .impure)) :
      sl = some (s, ps) → d.value = .fap s args → args.size = ps.length →
      (∀ p ∈ args.toList.zip ps, ArgTyΓ Γ p.1 p.2) → CodeOKB rcOn R Pg sl Δ rt Γ (.let d (.return d.fvarId))

/-- The fragment of the straight-line simulation development … the n-ary application development: `CodeOKB` without `inc`/`dec` (`CodeOKB true`). -/
abbrev CodeOK (R : RtCtx) (Pg : IProg) (sl : Option (Name × List RTy))
    (Δ : FVarId → Option (List RTy)) (rt : RTy) (Γ : Ctx) : Code .impure → Prop :=
  CodeOKB false R Pg sl Δ rt Γ

theorem rv_u_num {R : RtCtx} {m : MemoryState} {w n : Nat} {rv : RuntimeValue}
    (h : Rv R m (.u w) (.num n) rv) : ∃ b : BitVec w, rv = .int w (.val b) ∧ b.toNat = n := by
  match rv, h with
  | .int w' (.val b), h =>
    obtain ⟨rfl, hb⟩ := h
    exact ⟨b, rfl, hb⟩

theorem rv_u_ctor {R : RtCtx} {m : MemoryState} {w : Nat} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {rv : RuntimeValue} (h : Rv R m (.u w) (.ctor i os sc) rv) : False := by
  match rv, h with
  | .int _ (.val _), h => exact h

/-! ## Inversion of the source -/

/-- A value with a tag is a constructor or a number. -/
theorem tagOf_some {v : IVal} {t : Nat} (h : tagOf v = some t) :
    (∃ i os sc, v = .ctor i os sc) ∨ ∃ k, v = .num k := by
  cases v with
  | ctor i os sc => exact .inl ⟨i, os, sc, rfl⟩
  | num k => exact .inr ⟨k, rfl⟩
  | _ => simp [tagOf] at h

theorem evalCode_cases_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {cs : Cases .impure} {w : IVal}
    (h : evalCode Pg kf ρ (.cases cs) = .ok w) :
    ∃ kf' v t code, kf = kf' + 1 ∧ ρ.find? cs.discr = some v ∧ tagOf v = some t ∧
      altForTag cs.alts.toList t = some code ∧ evalCode Pg kf' ρ code = .ok w := by
  match kf, h with
  | 0, h => simp [evalCode] at h
  | kf + 1, h =>
    rw [evalCode] at h
    cases hv : ρ.find? cs.discr with
    | none => rw [hv] at h; cases h
    | some v =>
      rw [hv] at h
      cases ht : tagOf v with
      | none => simp [ht] at h
      | some t =>
        simp only [Option.bind_some, ht] at h
        cases ha : altForTag cs.alts.toList t with
        | none => rw [ha] at h; cases h
        | some code => rw [ha] at h; exact ⟨kf, v, t, code, rfl, rfl, ht, ha, h⟩

/-- A `let` binding a first-class value keeps the join points. -/
theorem JpOK.cons {R : RtCtx} {Pg : IProg} {K : Nat} {bs : List MBlock} {m₀ : MemoryState}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState} {x : FVarId}
    {v : IVal} (h : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n regs m) (hjps : env'.jps = env.jps)
    (hv : IVal.FirstClass v) : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env' ((x, v) :: ρ) n regs m := by
  intro j l ps ρ' xs body hj hρ
  rw [hjps] at hj
  rw [IEnv.find?_cons] at hρ
  split at hρ
  · cases hρ; exact absurd hv id
  · exact h j l ps ρ' xs body hj hρ

/-! ## The rules -/

theorem sim_ret_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} {x : FVarId}
    (hobj : ∀ s t, env.vars[x]? = some (s, t) → t = ctx.selfRet) :
    CTriple ctx T call (genCode env (.return x) R.bitTag) (CPre R Pg K ctx T call m₀ env ρ (.return x) w)
      (CodePostR R ctx.selfRet m₀ w) := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  have ht := hobj v t hst; subst ht
  refine CTriple.bind_read ?_
  have hco : ∀ t' : RTy, coerce v t' t' = (pure v : GenM String) := by
    intro t'; cases t' <;> simp [coerce]
  simp only [hco, pure_bind]
  refine CTriple.conseq (CTriple.ret v _ (CodePostR R ctx.selfRet m₀ w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hvs, -, hinv, hext, ⟨kf, -, hsrc, hsok⟩, -⟩
  have hx := evalCode_return_inv hsrc
  have hfc : IVal.FirstClass w := by
    cases kf with
    | zero => simp [evalCode] at hsrc
    | succ kf => simp only [SrcOK] at hsok; exact hsok w hx
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x w (fcEnv_find _ _ _ hx hfc) hfc
  rw [hst] at hs; cases hs
  exact ⟨rv, hr, hext, hinv, hrel⟩

/-! ## Jumps -/

/-- The join points of the emitter's environment have the parameter representations that `Δ`
    assigns to them. -/
def JpsTy (Δ : FVarId → Option (List RTy)) (env : Compiler.Env) : Prop :=
  ∀ (j : FVarId) (l : String) (ps : List RTy), env.jps[j]? = some (l, ps) → Δ j = some ps

theorem CTriple.br (l : String) (args : List MArg)
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ bs n regs m, P bs n regs m → ∀ f,
      OkOrFail (runFrom T call bs (f + 1) [] (.br l args) regs m) fun s => Q s.1 s.2) :
    CTriple ctx T call (terminate (.br l args)) P Q := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  refine ⟨Nat.le_refl _, [], .br l args, [], by simp [closeBlock], LabelsIn.nil _ _,
    fun bs _ regs m hp f => ?_⟩
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f => exact h bs _ regs m hp f

/-- A block closed by `unreachable`, under a precondition that does not hold. -/
theorem CTriple.unreachable {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h : ∀ bs n regs m, P bs n regs m → False) :
    CTriple ctx T call (terminate .unreachable) P Q := by
  intro fs ms fs' ms' hr
  rw [terminate_run] at hr
  cases hr
  exact ⟨Nat.le_refl _, [], .unreachable, [], by simp [closeBlock], LabelsIn.nil _ _,
    fun bs _ regs m hp f => (h bs _ regs m hp).elim⟩

/-- `unreach`: λpure is stuck, so the precondition (a run to a value) does not hold. -/
theorem sim_unreach_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} (e : Expr) :
    CTriple ctx T call (genCode env (.unreach e) R.bitTag) (CPre R Pg K ctx T call m₀ env ρ (.unreach e) w)
      (CodePostR R ctx.selfRet m₀ w) := by
  rw [genCode]
  refine CTriple.unreachable fun bs n regs m hp => ?_
  obtain ⟨kf, -, hev, -⟩ := hp.2.2.2.2.1
  cases kf with
  | zero => simp [evalCode] at hev
  | succ kf => simp [evalCode] at hev

theorem CTriple.throwM {e : String} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} :
    CTriple ctx T call (Compiler.throwM e : GenM Unit) P Q := by
  intro fs ms fs' ms' h; cases h

theorem bindInto_length {regs r : Regs} : ∀ {as : List MArg} {vs : List RuntimeValue},
    bindInto regs as vs = some r → as.length = vs.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [bindInto] at h
  | _ :: _, [], h => by simp [bindInto] at h
  | (s, _) :: as, v :: vs, h => by
    simp only [bindInto] at h
    cases hb : bindInto regs as vs with
    | none => rw [hb] at h; cases h
    | some r' => simp [bindInto_length hb]

theorem bindInto_some (regs : Regs) : ∀ (as : List MArg) (vs : List RuntimeValue),
    as.length = vs.length → ∃ r, bindInto regs as vs = some r
  | [], [], _ => ⟨regs, rfl⟩
  | (s, _) :: as, v :: vs, h => by
    obtain ⟨r, hr⟩ := bindInto_some regs as vs (by simpa using h)
    exact ⟨r.set s v, by simp [bindInto, hr]⟩

theorem evalCode_jmp_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {j : FVarId}
    {args : Array (Arg .impure)} {w : IVal} (h : evalCode Pg kf ρ (.jmp j args) = .ok w) :
    ∃ kf' vs ρ' xs body, kf = kf' + 1 ∧ argVals ρ args = .ok vs ∧
      ρ.find? j = some (.jp ρ' xs body) ∧ xs.length = vs.length ∧
      evalCode Pg kf' (bindParams ρ' xs vs) body = .ok w := by
  match kf, h with
  | 0, h => simp [evalCode] at h
  | kf + 1, h =>
    rw [evalCode] at h
    cases hv : argVals ρ args with
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      simp only [Res.bind_ok] at h
      split at h
      · rename_i ρ' ps body hj
        split at h
        · rename_i hl
          exact ⟨kf, vs, ρ', ps, body, rfl, rfl, hj, by simpa using hl, h⟩
        · cases h
      · cases h

theorem sim_jmp_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} {j : FVarId} {args : Array (Arg .impure)}
    (hargs : ∀ l ps, env.jps[j]? = some (l, ps) → ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2) :
    CTriple ctx T call (genCode env (.jmp j args) R.bitTag) (CPre R Pg K ctx T call m₀ env ρ (.jmp j args) w)
      (CodePostR R ctx.selfRet m₀ w) := by
  rw [genCode]
  split
  · rename_i l ps hjp
    have hty : ∀ p ∈ args.toList.zip ps, ArgTy env p.1 p.2 := hargs l ps hjp
    split
    · exact CTriple.throw
    · rename_i hlen
      have hlen' : ps.length = args.size := by simpa using hlen
      simp only [pure_bind]
      let L := args.toList.zip ps
      have hL2 : L.map (·.2) = ps := List.map_snd_zip (by simp [hlen'])
      have hlmap : L.map (·.1) = args.toList := List.map_fst_zip (by simp [hlen'])
      refine CTriple.of_forall (ι := Nat × Regs × MemoryState × List IVal × IEnv × List FVarId ×
          Code .impure × Nat)
        (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
          CPre R Pg K ctx T call m₀ env ρ (.jmp j args) w bs n r m ∧ ArgsFC ρ args ∧
          argVals ρ args = .ok i.2.2.2.1 ∧ ρ.find? j = some (.jp i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.2.2.2.1) ∧
          i.2.2.2.2.2.1.length = i.2.2.2.1.length ∧ i.2.2.2.2.2.2.2 + 1 ≤ K ∧
          evalCode Pg i.2.2.2.2.2.2.2 (bindParams i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.1)
            i.2.2.2.2.2.2.1 = .ok w ∧
          SrcOK R Pg ctx.self i.2.2.2.2.2.2.2 (bindParams i.2.2.2.2.1 i.2.2.2.2.2.1 i.2.2.2.1) i.2.2.2.2.2.2.1)
        (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
      · obtain ⟨n₀, regs₀, m₁, vs, ρ', xs, body, kf'⟩ := i
        let Φ : List MBlock → Prop := fun bs => JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n₀ regs₀ m₁ ∧
          HeapInv m₁ ∧ Extends m₀ m₁ ∧ argVals ρ args = .ok vs ∧ ρ.find? j = some (.jp ρ' xs body) ∧
          xs.length = vs.length ∧
          kf' + 1 ≤ K ∧ evalCode Pg kf' (bindParams ρ' xs vs) body = .ok w ∧
          SrcOK R Pg ctx.self kf' (bindParams ρ' xs vs) body
        refine CTriple.bind (Q' := fun bs names n r m =>
            ArgsPostT R m₁ vs n₀ regs₀ (L.map (·.2)) names n r m ∧ Φ bs) (fun bs => ?_) (fun names => ?_)
        · by_cases hφ : VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
              argVals (fcEnv ρ) args = .ok vs
          · refine Triple.conseq (Triple.frame (Φ bs) (argsList_specT hφ.1 hφ.2.1 (fcEnv_rhoFC ρ) L vs
              n₀ regs₀ (by rw [hlmap]; exact hφ.2.2) hty)) ?_ (fun _ _ _ _ h => h)
            rintro n r m ⟨rfl, rfl, rfl, ⟨-, -, hinv, hext, -, hjpok, -⟩, -, hav, hj', hxs, hk, he, hs⟩
            exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩, hjpok, hinv, hext, hav, hj', hxs, hk,
              he, hs⟩
          · refine Triple.conseq (argsList_shapeT L _ hty) ?_ (fun _ _ _ _ h => h)
            rintro n r m ⟨rfl, rfl, rfl, ⟨hvs, hnb, -, -, -, -⟩, hafc, hav, -⟩
            exact hφ ⟨hvs, hnb, by rw [argVals_fc hafc]; exact hav⟩
        · refine CTriple.br _ _ fun bs n r m hp f => ?_
          obtain ⟨⟨hmeq, hn0, hag, hnl, hnames⟩, hjpok, hinv, hext, hav, hj', hxs, hk, he, hs⟩ := hp
          subst hmeq
          have hvl : vs.length = names.length := by
            rw [hnl]; simp only [L, List.length_map, List.length_zip, Array.length_toList, hlen']
            have := (argVals_get hav).1
            omega
          obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := r) (R := R) (m := m) names vs (L.map (·.2))
            hvl.symm (by rw [← hnl]; exact hvl.symm) (fun j h1 h2 h3 => (hnames j h1 h2 h3).2.2)
          rw [hL2] at hrl
          obtain ⟨b, hb, -, hbl, hrun⟩ := hjpok j l ps ρ' xs body hjp hj'
          obtain ⟨r'', hr''⟩ := bindInto_some r b.args rvs (by rw [hbl, hxs]; exact hrl.1)
          rw [runFrom_br (ops := []) (by rfl) hm ⟨hb, hr''⟩]
          exact hrun r m vs rvs kf' w hag (Extends.refl _) hinv hext hrl
            (by omega) he hs r'' hr'' f
      · rintro bs n r m hp
        obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hsok⟩, -⟩ := id hp
        obtain ⟨kf', vs, ρ', xs, body, rfl, hav, hj', hxs, he⟩ := evalCode_jmp_inv hsrc
        simp only [SrcOK] at hsok
        exact ⟨(n, r, m, vs, ρ', xs, body, kf'), ⟨rfl, rfl, rfl, hp, hsok.1, hav, hj', hxs, hkf, he,
          hsok.2 vs ρ' xs body hav hj'⟩, fun _ _ h => h⟩
  · exact CTriple.throwM

/-! ## Join points -/

theorem digitFree_p : DigitFree "p" := by simp [DigitFree]
theorem digitFree_jp : DigitFree "jp" := by simp [DigitFree]

theorem mapM_fresh_run {α : Type} (pfx : String) :
    ∀ (l : List α) (fs : FnState) (ms : ModState),
      (l.mapM fun _ => PureVeir.Compiler.fresh pfx) ctx fs ms =
        .ok (((List.range' fs.next l.length).map (nm pfx), { fs with next := fs.next + l.length }), ms)
  | [], fs, ms => by simp only [List.mapM_nil, List.length_nil, List.range'_zero, List.map_nil, Nat.add_zero]; rfl
  | a :: l, fs, ms => by
    rw [List.mapM_cons, run_bind_ok (fresh_run pfx fs ms)]
    rw [run_bind_ok (mapM_fresh_run pfx l _ ms)]
    simp only [List.length_cons, List.range'_succ, List.map_cons]
    rw [show fs.next + 1 + l.length = fs.next + (l.length + 1) by omega]
    rfl

theorem mapM_rty_run : ∀ (l : List (Param .impure)), (∀ p ∈ l, rtyOf p.type = .ok .obj) →
    ∀ (fs : FnState) (ms : ModState),
      (l.mapM fun p => rty p.type) ctx fs ms = .ok ((l.map fun _ => RTy.obj, fs), ms)
  | [], _, fs, ms => rfl
  | p :: l, h, fs, ms => by
    rw [List.mapM_cons]
    have hp : rty p.type = (pure RTy.obj : GenM RTy) := by
      simp only [rty, h p (by simp)]
    rw [hp, run_bind_ok (pure_run RTy.obj fs ms),
      run_bind_ok (mapM_rty_run l (fun q hq => h q (by simp [hq])) fs ms)]
    rfl

theorem mapM_rty_runT : ∀ (l : List (Param .impure)) (ps : List RTy),
    l.mapM (fun p => rtyOf p.type) = .ok ps →
    ∀ (fs : FnState) (ms : ModState), (l.mapM fun p => rty p.type) ctx fs ms = .ok ((ps, fs), ms)
  | [], ps, h, fs, ms => by simp only [List.mapM_nil] at h; cases h; rfl
  | p :: l, ps, h, fs, ms => by
    rw [List.mapM_cons] at h
    cases hp : rtyOf p.type with
    | error e => rw [hp] at h; cases h
    | ok t =>
      rw [hp] at h
      cases hl : l.mapM (fun p => rtyOf p.type) with
      | error e => rw [hl] at h; cases h
      | ok ts =>
        rw [hl] at h
        cases h
        rw [List.mapM_cons]
        have hp' : rty p.type = (pure t : GenM RTy) := by simp only [rty, hp]
        rw [hp', run_bind_ok (pure_run t fs ms), run_bind_ok (mapM_rty_runT l ts hl fs ms)]
        rfl

/-- Binding the block arguments `q(k+j)`. -/
theorem bindInto_names_q {q : String} (hq : DigitFree q) (regs : Regs) :
    ∀ (n k : Nat) (ts : List MTy) (rvs : List RuntimeValue)
    (r : Regs), ts.length = n → bindInto regs (((List.range' k n).map (nm q)).zip ts) rvs = some r →
      (∀ j (hj : j < n), r (nm q (k + j)) = rvs[j]?) ∧ AgreeBelow k regs r
  | 0, k, [], [], r, _, h => by
    simp only [List.range'_zero, List.map_nil, List.zip_nil_left, bindInto, Option.some.injEq] at h
    subst h; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), AgreeBelow.refl _ _⟩
  | 0, k, [], _ :: _, r, _, h => by simp [bindInto] at h
  | n + 1, k, t :: ts, [], r, _, h => by simp [List.range'_succ, bindInto] at h
  | n + 1, k, t :: ts, rv :: rvs, r, hts, h => by
    simp only [List.range'_succ, List.map_cons, List.zip_cons_cons, bindInto] at h
    cases hb : bindInto regs (((List.range' (k + 1) n).map (nm q)).zip ts) rvs with
    | none => rw [hb] at h; cases h
    | some r₁ =>
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
      obtain ⟨h1, h2⟩ := bindInto_names_q hq regs n (k + 1) ts rvs r₁ (by simpa using hts) hb
      refine ⟨fun j hj => ?_, fun s hs => ?_⟩
      · cases j with
        | zero => simp
        | succ j =>
          have hne : nm q (k + (j + 1)) ≠ nm q k := fun he => by
            have := fresh_ne hq hq he; omega
          rw [Regs.set_other _ _ hne, show k + (j + 1) = k + 1 + j by omega, h1 j (by omega)]
          simp
      · rw [Regs.set_other _ _ (hs.ne hq (Nat.le_refl _))]
        exact h2 s (hs.mono (Nat.le_succ _))

theorem bindInto_names (regs : Regs) (n k : Nat) (ts : List MTy) (rvs : List RuntimeValue)
    (r : Regs) (hts : ts.length = n)
    (h : bindInto regs (((List.range' k n).map (nm "p")).zip ts) rvs = some r) :
    (∀ j (hj : j < n), r (nm "p" (k + j)) = rvs[j]?) ∧ AgreeBelow k regs r :=
  bindInto_names_q digitFree_p regs n k ts rvs r hts h

theorem find?_append_jp {x : FVarId} {ρ' : IEnv} {ps : List FVarId} {b : Code .impure} :
    ∀ (A ρ : IEnv), (∀ p ∈ A, IVal.FirstClass p.2) →
      IEnv.find? (A ++ ρ) x = some (.jp ρ' ps b) → IEnv.find? ρ x = some (.jp ρ' ps b)
  | [], ρ, _, h => h
  | (y, u) :: A, ρ, hA, h => by
    rw [List.cons_append, IEnv.find?_cons] at h
    split at h
    · cases h; exact absurd (hA _ (List.mem_cons_self ..)) id
    · exact find?_append_jp A ρ (fun p hp => hA p (List.mem_cons_of_mem _ hp)) h

theorem fcEnv_of_fc : ∀ (A : IEnv), (∀ p ∈ A, IVal.FirstClass p.2) → fcEnv A = A
  | [], _ => rfl
  | (y, u) :: A, h => by
    rw [fcEnv_cons_fc (h _ (List.mem_cons_self ..)), fcEnv_of_fc A fun p hp => h p (List.mem_cons_of_mem _ hp)]

theorem zip_fc {xs : List FVarId} {vs : List IVal} (h : ∀ v ∈ vs, IVal.FirstClass v) :
    ∀ p ∈ (xs.zip vs).reverse, IVal.FirstClass p.2 := by
  intro p hp
  rw [List.mem_reverse] at hp
  exact h _ (List.of_mem_zip hp).2

theorem RvList.firstClass {R : RtCtx} {m : MemoryState} {vs : List IVal} {rvs : List RuntimeValue}
    (h : RvList R m vs rvs) : ∀ v ∈ vs, IVal.FirstClass v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (h.2 j hj (by rw [← h.1]; exact hj)).firstClass

/-- The join points of the enclosing code, seen from the body of a join point. -/
theorem JpOK.params {R : RtCtx} {Pg : IProg} {K : Nat} {bs : List MBlock} {m₀ : MemoryState}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState}
    {xs : List FVarId} {vs : List IVal} (h : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n regs m)
    (hjps : env'.jps = env.jps) (hvs : ∀ v ∈ vs, IVal.FirstClass v) :
    JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env' (bindParams ρ xs vs) n regs m := by
  intro j l ps ρ' ys body hj hρ
  rw [hjps] at hj
  exact h j l ps ρ' ys body hj (find?_append_jp _ ρ (zip_fc hvs) hρ)

theorem sim_jp_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} {d : FunDecl .impure} {k : Code .impure}
    {Ek Eb : Compiler.Env → Prop} {Δ : FVarId → Option (List RTy)} {ps : List RTy}
    (hK : ∀ l, Ek { env with jps := env.jps.insert d.fvarId (l, ps) })
    (hB : ∀ names : List String,
      Eb { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars })
    (hjobj : JpsTy Δ env) (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps)
    (hΔ : Δ d.fvarId = some ps)
    (ihk : ∀ env', Ek env' → JpsTy Δ env' → ∀ ρ w,
      CTriple ctx T call (genCode env' k R.bitTag) (CPre R Pg K ctx T call m₀ env' ρ k w)
        (CodePostR R ctx.selfRet m₀ w))
    (ihb : ∀ env', Eb env' → JpsTy Δ env' → ∀ ρ w,
      CTriple ctx T call (genCode env' d.value R.bitTag) (CPre R Pg K ctx T call m₀ env' ρ d.value w)
        (CodePostR R ctx.selfRet m₀ w)) :
    CTriple ctx T call (genCode env (.jp d k) R.bitTag) (CPre R Pg K ctx T call m₀ env ρ (.jp d k) w)
      (CodePostR R ctx.selfRet m₀ w) := by
  intro fs ms fs' ms' h
  rw [genCode] at h
  obtain ⟨l, fs1, ms1, hl, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hl; cases hl
  obtain ⟨ps0, fs1', ms1', hpsr, h⟩ := GenM.bind_ok h
  rw [mapM_rty_runT _ _ hps] at hpsr; cases hpsr
  obtain ⟨u, fs2, ms2, hk, h⟩ := GenM.bind_ok h
  obtain ⟨names, fs3, ms3, hn, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  -- the environments
  let len := d.params.toList.length
  have hpl : ps.length = len := mapM_rtyOf_length _ _ hps
  let l := "jp" ++ toString fs.next
  let envK : Compiler.Env := { env with jps := env.jps.insert d.fvarId (l, ps) }
  let ρK : IEnv := (d.fvarId, .jp ρ (jpParams d) d.value) :: ρ
  let pnames := (List.range' fs2.next len).map (nm "p")
  let envB : Compiler.Env := { env with vars := foldVars (d.params.toList.zip (pnames.zip ps)) env.vars }
  have hobjK : Ek envK := hK l
  have hjK : JpsTy Δ envK := by
    intro j l' ps' hj
    simp only [envK, Std.HashMap.getElem?_insert] at hj
    split at hj
    · rename_i hdj
      cases hj; simp only [beq_iff_eq] at hdj; rw [← hdj]; exact hΔ
    · exact hjobj j l' ps' hj
  have hobjB : Eb envB := hB pnames
  have hjB : JpsTy Δ envB := hjobj
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk envK hobjK hjK ρK w _ _ _ _ hk
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ := ihb envB hobjB hjB ρ w _ _ _ _ h
  let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
  have hlenp : pnames.length = len := by simp [pnames]
  refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, ?_⟩
  · simp only at hnK hnB ⊢; omega
  · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
  · -- labels: the join point label, the blocks of `k`, the blocks of the body
    simp only at hnK hlK hnB hlB ⊢
    have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
      ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
    have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
    refine this.perm ?_
    have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
    simpa using this
  · intro bs hres regs m hp f
    obtain ⟨hvs, hnb, hinv, hext, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp⟩ := hp
    obtain ⟨kf', rfl⟩ : ∃ kf', kf = kf' + 1 := by
      cases kf with
      | zero => simp [evalCode] at hsrc
      | succ kf' => exact ⟨kf', rfl⟩
    rw [evalCode] at hsrc
    simp only [SrcOK] at hsok
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    refine hsemK bs hresK regs m ⟨?_, ?_, hinv, hext, ⟨kf', by omega, hsrc, hsok⟩, ?_, hlp⟩ f
    · show VarState R m envK (fcEnv ρK) regs
      rw [fcEnv_cons_jp]; exact hvs
    · exact hnb.mono (Nat.le_succ _)
    · -- the join points of `k`: the new one, and those of the enclosing code
      intro j l' ps' ρ' xs body hj hρ
      simp only [envK, Std.HashMap.getElem?_insert] at hj
      by_cases hjd : (d.fvarId == j) = true
      · rw [if_pos hjd] at hj
        cases hj
        simp only [ρK, IEnv.find?_cons, hjd, ite_true, Option.some.injEq, IVal.jp.injEq] at hρ
        obtain ⟨rfl, rfl, rfl⟩ := hρ
        have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by rw [hpl]; simp [jpParams, len], by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs kf₁ w' hag hext' hinv' hext₀' hrv hkf₁ heval hsok' regs'' hbind f
        have hargl : jpB.args.length = rvs.length := bindInto_length hbind
        have hlr : rvs.length = len := by
          have := hargl
          simp only [jpB, pnames, List.length_zip, List.length_map, List.length_range', hpl] at this
          omega
        have hlv : vs.length = len := by rw [hrv.1]; exact hlr
        obtain ⟨hreg, hagB⟩ := bindInto_names regs' len fs2.next (ps.map RTy.mty) rvs regs''
          (by simp [hpl]) hbind
        obtain ⟨-, newB', termB', moreB', hbB', -, hsemB'⟩ :=
          ihb envB hobjB hjB (bindParams ρ (jpParams d) vs) w' _ _ _ _ h
        obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbB.symm.trans hbB')
        have hops : jpB.ops.toList = newB := by simp [jpB]
        rw [hops]
        have hag0 : AgreeBelow fs.next regs regs'' :=
          (hag.mono (Nat.le_succ _)).trans (hagB.mono (by simp only at hnK; omega))
        have hfcv := hrv.firstClass
        refine hsemB' bs hresB regs'' m' ⟨?_, ?_, hinv', hext₀', ⟨kf₁, hkf₁, heval, hsok'⟩, ?_, hlp⟩ f
        · have hvs0 : VarState R m' { vars := env.vars } (fcEnv ρ) regs'' :=
            hvs.mono hnb hext' hag0
          have := varState_paramsT (R := R) (m := m') (regs := regs'') d.params.toList pnames ps vs rvs
            (by simp [pnames, len]) (by rw [hpl]) (by rw [hlv]) (by rw [hlr])
            (fun j hj => by
              have hj' : j < rvs.length := by omega
              have hjv : j < vs.length := by omega
              have hjt : j < ps.length := by omega
              refine ⟨nm "p" (fs2.next + j), rvs[j], ps[j], by
                simp only [pnames, List.getElem?_map]
                rw [List.getElem?_range' (by simpa [len] using hj)]; simp, by simp [hj'], by simp [hjt], ?_,
                vs[j], by simp [hjv], hrv.2.2 j hjv hj' hjt⟩
              rw [hreg j hj]; simp [hj'])
            env.vars (fcEnv ρ) hvs0
          unfold bindParams
          rw [fcEnv_append, fcEnv_of_fc _ (zip_fc hfcv)]
          exact this
        · have := namesBelow_foldVars (n := fs2.next + len) (d.params.toList.zip (pnames.zip ps))
            env.vars (fun e he => by
              have he2 := (List.of_mem_zip (List.of_mem_zip he).2).1
              simp only [pnames, List.mem_map, List.mem_range'_1] at he2
              obtain ⟨c, hc, hce⟩ := he2
              rw [← hce]; exact ⟨"p", c, digitFree_p, by omega, rfl⟩)
            (hnb.mono (by simp only at hnK ⊢; omega))
          exact this
        · exact ((hjp.params (env' := envB) rfl hfcv).mono (by simp only at hnK ⊢; omega) hag0 hext')
      · rw [if_neg hjd] at hj
        simp only [ρK, IEnv.find?_cons, hjd, Bool.false_eq_true, ite_false] at hρ
        exact (hjp.mono (Nat.le_succ _) (AgreeBelow.refl _ _) (Extends.refl _)) j l' ps' ρ' xs body hj hρ

/-! ## Self tail calls -/

theorem sim_self_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} {d : LetDecl .impure} {x : FVarId} {f : Name}
    {args : Array (Arg .impure)} {loop : String}
    (hty : ∀ p ∈ args.toList.zip ctx.selfParams, ArgTy env p.1 p.2) (hval : d.value = .fap f args)
    (hf : f = ctx.self) (hx : x = d.fvarId) (hlen : args.size = ctx.selfParams.length)
    (hloop : ctx.loop = some loop) :
    CTriple ctx T call ((args.toList.zip ctx.selfParams).mapM (fun (at_ : Arg .impure × RTy) => do
        return (← argAs env at_.1 at_.2, at_.2.mty)) >>= fun vs =>
        terminate (.br loop vs) >>= fun _ => pure ())
      (CPre R Pg K ctx T call m₀ env ρ (.let d (.return x)) w) (CodePostR R ctx.selfRet m₀ w) := by
  let L := args.toList.zip ctx.selfParams
  have hL2 : L.map (·.2) = ctx.selfParams := List.map_snd_zip (by simp [hlen])
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState × List IVal × Nat)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2.1 ∧
      CPre R Pg K ctx T call m₀ env ρ (.let d (.return x)) w bs n r m ∧ ArgsFC ρ args ∧
      argVals ρ args = .ok i.2.2.2.1 ∧ i.2.2.2.2 < K ∧ callDecl Pg i.2.2.2.2 ctx.self i.2.2.2.1 = .ok w ∧
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body → i.2.2.2.2 = j + 1 →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) i.2.2.2.1) body))
    (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun i => ?_) ?_
  · obtain ⟨n₀, regs₀, m₁, vs, kf⟩ := i
    let Φ : List MBlock → Prop := fun bs => LoopOK R Pg K ctx T call bs m₀ ∧ HeapInv m₁ ∧
      Extends m₀ m₁ ∧ argVals ρ args = .ok vs ∧ kf < K ∧ callDecl Pg kf ctx.self vs = .ok w ∧
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body → kf = j + 1 →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) vs) body)
    refine CTriple.bind (Q' := fun bs names n r m =>
        ArgsPostT R m₁ vs n₀ regs₀ (L.map (·.2)) names n r m ∧ Φ bs) (fun bs => ?_) (fun names => ?_)
    · by_cases hφ : VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
          argVals (fcEnv ρ) args = .ok vs ∧ L.map (·.1) = args.toList
      · refine Triple.conseq (Triple.frame (Φ bs) (argsList_specT hφ.1 hφ.2.1 (fcEnv_rhoFC ρ) L vs
          n₀ regs₀ (by rw [hφ.2.2.2]; exact hφ.2.2.1) hty)) ?_ (fun _ _ _ _ h => h)
        rintro n r m ⟨rfl, rfl, rfl, ⟨-, -, hinv, hext, -, -, hlp⟩, -, hav, hk, hcd, hsc⟩
        exact ⟨⟨rfl, rfl, rfl, Nat.le_refl _, AgreeBelow.refl _ _⟩, hlp, hinv, hext, hav, hk, hcd, hsc⟩
      · refine Triple.conseq (argsList_shapeT L _ hty) ?_ (fun _ _ _ _ h => h)
        rintro n r m ⟨rfl, rfl, rfl, ⟨hvs, hnb, -, -, -, -⟩, hafc, hav, -, hcd, -⟩
        exact hφ ⟨hvs, hnb, by rw [argVals_fc hafc]; exact hav, List.map_fst_zip (by simp [hlen])⟩
    · rw [bind_pure_unit]
      refine CTriple.br _ _ fun bs n r m hp f => ?_
      obtain ⟨⟨hmeq, hn0, hag, hnl, hnames⟩, hlp, hinv, hext, hav, hk, hcd, hsc⟩ := hp
      subst hmeq
      have hvl : vs.length = names.length := by
        rw [hnl]; simp only [L, List.length_map, List.length_zip, Array.length_toList, hlen]
        have := (argVals_get hav).1
        omega
      obtain ⟨rvs, hm, hrl⟩ := regs_mapMT (regs := r) (R := R) (m := m) names vs (L.map (·.2))
        hvl.symm (by rw [← hnl]; exact hvl.symm) (fun j h1 h2 h3 => (hnames j h1 h2 h3).2.2)
      rw [hL2] at hrl
      obtain ⟨b, hb, hbl, hrun⟩ := hlp loop hloop
      obtain ⟨r'', hr''⟩ := bindInto_some r b.args rvs (by
        rw [hbl, ← hlen, ← hrl.1]; exact (argVals_get hav).1.symm)
      rw [runFrom_br (ops := []) (by rfl) hm ⟨hb, hr''⟩]
      exact hrun r m vs rvs kf w hk hinv hext hrl hcd hsc r'' hr'' f
  · rintro bs n r m hp
    obtain ⟨-, -, -, -, ⟨kf, hkf, hsrc, hsok⟩, -⟩ := id hp
    obtain ⟨kf', v, rfl, hl, hk'⟩ := evalCode_let_inv hsrc
    have hxw := evalCode_return_inv hk'
    rw [hx, IEnv.find?_cons] at hxw
    simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hxw
    subst hxw
    rw [hval] at hl
    obtain ⟨kf'', vs, rfl, hav, hcd⟩ := evalLet_fap hl
    have hself : ∀ dd body, Pg.decl? f = some dd → dd.value = .code body →
        SrcOK R Pg ctx.self (kf'' + 1) (bindParams [] (declParams dd) vs) body := by
      have h' := hsok
      simp only [SrcOK] at h'
      subst hf
      exact fun dd body hd hb => h'.2.2.1 args hval (by rw [hx]) vs hav dd body hd hb
    simp only [SrcOK, hval, LetFC] at hsok
    subst hf
    exact ⟨(n, r, m, vs, kf''), ⟨rfl, rfl, rfl, hp, hsok.1, hav, show kf'' < K by omega, hcd,
      fun dd body j hd hb hj => SrcOK.anti _ _ _ _ (hself dd body hd hb) (by change kf'' = j + 1 at hj; omega)⟩,
      fun _ _ h => h⟩

/-! ## Initialisation chains: `let x := ctor i ys; sset x …; …; k` -/

theorem JpOK.env {R : RtCtx} {Pg : IProg} {K : Nat} {bs : List MBlock} {m₀ : MemoryState}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState}
    (h : JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρ n regs m) (hjps : env'.jps = env.jps) :
    JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env' ρ n regs m := by
  intro j l ps ρ' xs body hj hρ
  rw [hjps] at hj
  exact h j l ps ρ' xs body hj hρ

theorem evalCode_uset_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {x y : FVarId} {j : Nat}
    {k : Code .impure} {h : Purity.impure = .impure} {w : IVal}
    (he : evalCode Pg kf ρ (.uset x j y k h) = .ok w) :
    ∃ kf' ρ', kf = kf' + 1 ∧ setScalar ρ x y j = .ok ρ' ∧ evalCode Pg kf' ρ' k = .ok w := by
  match kf, he with
  | 0, he => simp [evalCode] at he
  | kf + 1, he =>
    rw [evalCode] at he
    cases hs : setScalar ρ x y j with
    | ok ρ' => rw [hs] at he; exact ⟨kf, ρ', rfl, rfl, he⟩
    | stuck => rw [hs] at he; cases he
    | timeout => rw [hs] at he; cases he

/-- The precondition of a chain of stores into the fresh object of `x` (register `r`, pointer
    `P`, scalar fields `sc` written so far), with the λpure environment `ρc` of the chain: the
    other variables are related in `mb`, the memory before the allocation. -/
def ChainPreC (R : RtCtx) (Pg : IProg) (K : Nat) (ctx : FnCtx) (T : MTy → TypeAttr)
    (call : CallOracle) (m₀ : MemoryState) (env : Compiler.Env) (ρc : IEnv) (x : FVarId)
    (r : String) (P : Pointer) (i : CtorInfo) (vs : List IVal) (sc : List (Nat × Nat))
    (c : Code .impure) (w : IVal) (nb : Nat) (regsb : Regs) (mb : MemoryState) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ChainSt R nb regsb mb r P i vs sc n regs m ∧
    (∀ y v, y ≠ x → (fcEnv ρc).find? y = some v → IVal.FirstClass v →
      ∃ s t rv, env.vars[y]? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
    NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
    (∃ kf, kf ≤ K ∧ evalCode Pg kf ρc c = .ok w ∧ SrcOK R Pg ctx.self kf ρc c) ∧
    JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρc nb regsb mb ∧ LoopOK R Pg K ctx T call bs m₀ ∧
    Extends m₀ mb

/-- A chain of scalar stores into the fresh object of `x`, then the code `k`. -/
theorem sim_chain_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {Γ : Ctx}
    {env env1 : Compiler.Env} {x : FVarId} {r : String} {i : CtorInfo} {k : Code .impure}
    {w : IVal} (henv1 : env1.vars = env.vars.insert x (r, .obj)) (hjps1 : env1.jps = env.jps)
    (hΓ : EnvTy Γ env1)
    (ihk : ∀ ρ, CTriple ctx T call (genCode env1 k R.bitTag) (CPre R Pg K ctx T call m₀ env1 ρ k w)
      (CodePostR R ctx.selfRet m₀ w)) :
    ∀ {keys : List Nat} {c : Code .impure}, InitChain R Γ x i keys c k →
      ∀ (sc : List (Nat × Nat)), keys = sc.map (·.1) →
      ∀ (P : Pointer) (vs : List IVal) (ρc : IEnv) (nb : Nat) (regsb : Regs) (mb : MemoryState),
        CTriple ctx T call (genCode env1 c R.bitTag)
          (ChainPreC R Pg K ctx T call m₀ env ρc x r P i vs sc c w nb regsb mb) (CodePostR R ctx.selfRet m₀ w)
  | _, _, .nil keys _, sc, _, P, vs, ρc, nb, regsb, mb => by
    refine CTriple.conseq (ihk ρc) ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨⟨hnb, hr, hag, hrP, -, hext, hinv, hrel, -⟩, hvx, hnbe, hx, hev, hjp, hlp,
      hext₀⟩
    refine ⟨fun y v hy hv => ?_, ?_, hinv, hext₀.trans hext, hev,
      (hjp.mono hnb hag hext).env hjps1, hlp⟩
    · by_cases hyx : y = x
      · subst hyx
        have := fcEnv_find ρc y _ hx trivial
        rw [this] at hy; cases hy
        exact ⟨r, .obj, .addr (.val P), by rw [henv1]; simp, hrP, hrel⟩
      · obtain ⟨s, t, rv, hs, hr', hrel'⟩ := hvx y v hyx hy hv
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        refine ⟨s, t, rv, by rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs, ?_,
          Rv_mono_ext hext hrel'⟩
        rw [hag s (hnbe y s t hs)]; exact hr'
    · intro y s t hy
      rw [henv1, Std.HashMap.getElem?_insert] at hy
      split at hy
      · cases hy; exact hr
      · exact (hnbe y s t hy).mono hnb
  | _, _, .sset keys n off y ty kk rest _ h hty hkk hΓy hn hwid hss hdisj hrest, sc, hkeys, P,
      vs, ρc, nb, regsb, mb => by
    rw [genCode_sset]
    have hx1 : env1.vars[x]? = some (r, .obj) := by rw [henv1]; simp
    have hΓx : Γ x = some .obj := hΓ x r .obj hx1
    have hyx : y ≠ x := fun he => by subst he; rw [hΓx] at hΓy; cases hΓy
    let φ : List MBlock → Nat → Prop := fun bs mv =>
      (∀ y' v, y' ≠ x → (fcEnv ρc).find? y' = some v → IVal.FirstClass v →
        ∃ s t rv, env.vars[y']? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
      NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
      (∃ kf, kf ≤ K ∧ evalCode Pg kf ρc (.sset x n off y ty rest h) = .ok w ∧
        SrcOK R Pg ctx.self kf ρc (.sset x n off y ty rest h)) ∧
      JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρc nb regsb mb ∧ LoopOK R Pg K ctx T call bs m₀ ∧
      Extends m₀ mb ∧ ρc.find? y = some (.num mv)
    have hstep : ∀ bs, Triple ctx T call (ssetGen env1 x n off y ty)
        (ChainPreC R Pg K ctx T call m₀ env ρc x r P i vs sc (.sset x n off y ty rest h) w nb regsb
          mb bs)
        (fun _ n' regs m => ∃ mv : Nat,
          ChainSt R nb regsb mb r P i vs ((n + off, mv) :: sc) n' regs m ∧ φ bs mv) := by
      intro bs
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
        refine Triple.conseq (Triple.exists (ι := Nat) fun mv => Triple.frame (φ bs mv)
          (sim_sset_init (R := R) (n₀ := nb) (regs₀ := regsb) (mb := mb) (P := P) (vs := vs)
            (sc := sc) (mv := mv) hx1 hyl hty hkk hn hwid hss hdisj')) ?_
          (fun _ _ _ _ h => h)
        rintro n' regs m ⟨hcs, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀⟩
        obtain ⟨kf', ρ', -, hset, -⟩ := evalCode_sset_inv hsrc
        obtain ⟨ci, objs, sc', mv, hx', hy', -⟩ := setScalar_inv hset
        refine ⟨mv, ⟨hcs, ?_⟩, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀, hy'⟩
        obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvx y _ hyx (fcEnv_find ρc y _ hy' trivial) trivial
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
    refine CTriple.bind hstep fun _ => ?_
    refine CTriple.of_forall (ι := Nat × Nat × IEnv)
      (Pi := fun j bs n' r' m' => ChainPreC R Pg K ctx T call m₀ env j.2.2 x r P i vs
        ((n + off, j.1) :: sc) rest w nb regsb mb bs n' r' m')
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun j => ?_) ?_
    · exact sim_chain_cfg henv1 hjps1 hΓ ihk hrest ((n + off, j.1) :: sc) (by simp [hkeys]) P vs
        j.2.2 nb regsb mb
    · rintro bs n' regs m ⟨mv, hcs, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀, hyv⟩
      obtain ⟨kf', ρ', rfl, hset, hrest'⟩ := evalCode_sset_inv hsrc
      have hsok' := hsok
      simp only [SrcOK] at hsok'
      have hρ' := hset
      obtain ⟨ci, objs, sc', mv', hx', hy', rfl⟩ := setScalar_inv hρ'
      rw [hxv] at hx'; cases hx'
      rw [hyv] at hy'; cases hy'
      refine ⟨(mv, kf', (x, .ctor i vs ((n + off, mv) :: sc)) :: ρc),
        ⟨hcs, fun y' v hy' hfy hv => ?_, hnbe, ?_, ⟨kf', by omega, hrest', hsok' _ hset⟩,
          hjp.cons rfl trivial, hlp, hext₀⟩, fun _ _ h => h⟩
      · rw [fcEnv_cons_fc (x := x) (v := IVal.ctor i vs ((n + off, mv) :: sc)) (ρ := ρc) trivial,
          IEnv.find?_cons] at hfy
        have : (x == y') = false := by simpa using Ne.symm hy'
        simp only [this, Bool.false_eq_true, ite_false] at hfy
        exact hvx y' v hy' hfy hv
      · rw [IEnv.find?_cons]; simp

  | _, _, .uset keys jj y rest _ h hΓy hsz hjw hdisj hrest, sc, hkeys, P, vs, ρc, nb, regsb, mb => by
    rw [genCode_uset]
    have hx1 : env1.vars[x]? = some (r, .obj) := by rw [henv1]; simp
    have hΓx : Γ x = some .obj := hΓ x r .obj hx1
    have hyx : y ≠ x := fun he => by subst he; rw [hΓx] at hΓy; cases hΓy
    let φ : List MBlock → Nat → Prop := fun bs mv =>
      (∀ y' v, y' ≠ x → (fcEnv ρc).find? y' = some v → IVal.FirstClass v →
        ∃ s t rv, env.vars[y']? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
      NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
      (∃ kf, kf ≤ K ∧ evalCode Pg kf ρc (.uset x jj y rest h) = .ok w ∧
        SrcOK R Pg ctx.self kf ρc (.uset x jj y rest h)) ∧
      JpOK R Pg ctx.self ctx.selfRet K T call bs m₀ env ρc nb regsb mb ∧ LoopOK R Pg K ctx T call bs m₀ ∧
      Extends m₀ mb ∧ ρc.find? y = some (.num mv)
    have hstep : ∀ bs, Triple ctx T call (usetGen env1 x jj y)
        (ChainPreC R Pg K ctx T call m₀ env ρc x r P i vs sc (.uset x jj y rest h) w nb regsb
          mb bs)
        (fun _ n' regs m => ∃ mv : Nat,
          ChainSt R nb regsb mb r P i vs ((jj, mv) :: sc) n' regs m ∧ φ bs mv) := by
      intro bs
      cases hyl : env1.vars[y]? with
      | none =>
        unfold usetGen
        refine Triple.bind_var fun st _ => Triple.bind_var fun st' hst' => ?_
        rw [hyl] at hst'; cases hst'
      | some st =>
        obtain ⟨sy, t⟩ := st
        have ht : t = .u 64 := by
          have := hΓ y sy t hyl; rw [hΓy] at this; exact (Option.some.inj this).symm
        subst ht
        have hdisj' : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ jj →
            scalarOff i k' + scalarWidth R i k' ≤ scalarOff i jj ∨
              scalarOff i jj + 8 ≤ scalarOff i k' := by
          intro k' v' hf hne
          refine hdisj k' ?_ hne
          rw [hkeys]
          obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hf
          have := List.mem_of_find?_eq_some he
          have hk' : e.1 = k' := by simpa using List.find?_some he
          exact List.mem_map.mpr ⟨e, this, hk'⟩
        refine Triple.conseq (Triple.exists (ι := Nat) fun mv => Triple.frame (φ bs mv)
          (sim_uset_init (R := R) (n₀ := nb) (regs₀ := regsb) (mb := mb) (P := P) (vs := vs)
            (sc := sc) (mv := mv) hx1 hyl hsz hjw hdisj')) ?_
          (fun _ _ _ _ h => h)
        rintro n' regs m ⟨hcs, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀⟩
        obtain ⟨kf', ρ', -, hset, -⟩ := evalCode_uset_inv hsrc
        obtain ⟨ci, objs, sc', mv, hx', hy', -⟩ := setScalar_inv hset
        refine ⟨mv, ⟨hcs, ?_⟩, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀, hy'⟩
        obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvx y _ hyx (fcEnv_find ρc y _ hy' trivial) trivial
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        have hs1 : env1.vars[y]? = some (s, t') := by
          rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs
        rw [hyl] at hs1
        injection hs1 with hs1; injection hs1 with hs2 hs3; subst hs2; subst hs3
        match rv, hrel with
        | .int w' (.val b), hrel =>
          obtain ⟨rfl, hb⟩ := hrel
          have hbv : b = BitVec.ofNat 64 mv := by rw [← hb]; simp
          subst hbv
          have hlt := (BitVec.ofNat 64 mv).isLt
          rw [hb] at hlt
          exact ⟨hnbe y _ _ hs, hr, hlt⟩
    refine CTriple.bind hstep fun _ => ?_
    refine CTriple.of_forall (ι := Nat × Nat × IEnv)
      (Pi := fun j bs n' r' m' => ChainPreC R Pg K ctx T call m₀ env j.2.2 x r P i vs
        ((jj, j.1) :: sc) rest w nb regsb mb bs n' r' m')
      (Q := fun _ => CodePostR R ctx.selfRet m₀ w) (fun j => ?_) ?_
    · exact sim_chain_cfg henv1 hjps1 hΓ ihk hrest ((jj, j.1) :: sc) (by simp [hkeys]) P vs
        j.2.2 nb regsb mb
    · rintro bs n' regs m ⟨mv, hcs, hvx, hnbe, hxv, ⟨kf, hkf, hsrc, hsok⟩, hjp, hlp, hext₀, hyv⟩
      obtain ⟨kf', ρ', rfl, hset, hrest'⟩ := evalCode_uset_inv hsrc
      have hsok' := hsok
      simp only [SrcOK] at hsok'
      have hρ' := hset
      obtain ⟨ci, objs, sc', mv', hx', hy', rfl⟩ := setScalar_inv hρ'
      rw [hxv] at hx'; cases hx'
      rw [hyv] at hy'; cases hy'
      refine ⟨(mv, kf', (x, .ctor i vs ((jj, mv) :: sc)) :: ρc),
        ⟨hcs, fun y' v hy' hfy hv => ?_, hnbe, ?_, ⟨kf', by omega, hrest', hsok' _ hset⟩,
          hjp.cons rfl trivial, hlp, hext₀⟩, fun _ _ h => h⟩
      · rw [fcEnv_cons_fc (x := x) (v := IVal.ctor i vs ((jj, mv) :: sc)) (ρ := ρc) trivial,
          IEnv.find?_cons] at hfy
        have : (x == y') = false := by simpa using Ne.symm hy'
        simp only [this, Bool.false_eq_true, ite_false] at hfy
        exact hvx y' v hy' hfy hv
      · rw [IEnv.find?_cons]; simp

/-- The body of the `inc`/`dec` loop. -/
def callBody (f p : String) : Nat → PUnit → GenM (ForInStep PUnit) := fun _ _ => do
  let r ← fresh
  emit (MOp.call r MTy.ptr f [(p, MTy.ptr)])
  pure (ForInStep.yield PUnit.unit)

/-- The register `p` (made before `n₀`) holds an address on which the oracle's call of
    `f`, in every heap extending `m₁`, extends the heap. -/
def CallNop (call : CallOracle) (f p : String) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) : Prop :=
  ∃ rv, regs₀ p = some rv ∧ OldName n₀ p ∧ ∀ m, Extends m₁ m → HeapInv m →
    OkOrFail (call (sym f) #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1

/-- The invariant of the loop of calls. -/
def CallInv (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) (n : Nat) (regs : Regs) (m : MemoryState) :
    Prop :=
  n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ Extends m₁ m ∧ HeapInv m

/-- A list of calls `f(p)` whose oracle extends the heap: the registers change only at
    names made after `n₀`, the heap extends `m₁`. -/
theorem Triple.callLoop (f p : String) (n₀ : Nat) (regs₀ : Regs) (m₁ : MemoryState) :
    ∀ l : List Nat, Triple ctx T call (forIn l PUnit.unit (callBody f p))
      (fun n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ CallNop call f p n₀ regs₀ m₁)
      (fun _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ CallNop call f p n₀ regs₀ m₁)
  | [] => by
    simp only [List.forIn_nil]
    exact Triple.conseq (Triple.pure _ _) (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  | a :: l => by
    simp only [List.forIn_cons]
    refine Triple.bind (Q := fun r n regs m => r = .yield PUnit.unit ∧
      CallInv n₀ regs₀ m₁ n regs m ∧ CallNop call f p n₀ regs₀ m₁) ?_ ?_
    · unfold callBody
      refine Triple.bind (Q := fun r n regs m => ∃ j, r = "v" ++ toString j ∧ n₀ ≤ j ∧ n = j + 1 ∧
          AgreeBelow n₀ regs₀ regs ∧ Extends m₁ m ∧ HeapInv m ∧ CallNop call f p n₀ regs₀ m₁)
        (Triple.conseq (Triple.fresh _)
          (fun n r m h => ⟨n, rfl, h.1.1, rfl, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩)
          (fun _ _ _ _ h => h))
        fun r => ?_
      refine Triple.bind (Q := fun _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧
          CallNop call f p n₀ regs₀ m₁)
        ?_ fun _ => Triple.conseq (Triple.pure _ _) (fun n r m h => ⟨rfl, h⟩) (fun _ _ _ _ h => h)
      refine Triple.conseq (Triple.emit _ _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨j, rfl, hj, rfl, ha, hext, hinv, hN⟩
      obtain ⟨rv, hp, hold, hc⟩ := id hN
      rw [execOp_call1 (by rw [ha p hold]; exact hp)]
      refine (hc m hext hinv).bind fun r hr => ?_
      obtain ⟨m', rs⟩ := r
      obtain ⟨hext', hinv'⟩ := hr
      simp only []
      cases heq : rs.toList with
      | cons q t =>
        cases t with
        | nil => exact OkOrFail.ok ⟨⟨by omega, ha.trans (AgreeBelow.set digitFree_v hj _),
            hext.trans hext', hinv'⟩, hN⟩
        | cons _ _ => exact OkOrFail.fail0
      | nil => exact OkOrFail.fail0
    · rintro (b | b)
      · exact Triple.conseq (Triple.pure _ _) (fun n r m h => absurd h.1 (by simp))
          (fun _ _ _ _ h => h)
      · exact Triple.conseq (Triple.callLoop f p n₀ regs₀ m₁ l) (fun n r m h => h.2)
          (fun _ _ _ _ h => h)

/-- The hypothesis on the calls of `pg_inc` and `pg_dec` on the persistent route: on an
    address related to a λpure value, the call extends the heap (every header of the route has
    count 0, so the count is not changed; `RCOwn.incM_RObj`, `decStepM_RObj`). -/
structure RCNop (R : RtCtx) (call : CallOracle) : Prop where
  inc : ∀ m v rv, HeapInv m → Rv R m .obj v rv →
    OkOrFail (call (sym "pg_inc") #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1
  dec : ∀ m v rv, HeapInv m → Rv R m .obj v rv →
    OkOrFail (call (sym "pg_dec") #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1

/-- `inc`/`dec` of an object variable bound to `q`: `N` calls of `f` whose oracle extends
    the heap, then the code `k`. -/
theorem sim_rc_cfg {R : RtCtx} {Pg : IProg} {K : Nat} {m₀ : MemoryState} {env : Compiler.Env}
    {ρ : IEnv} {w : IVal} {x : FVarId} {q : String} {N : Nat} {f : String} {c k : Code .impure}
    (hrc : ∀ m v rv, HeapInv m → Rv R m .obj v rv →
      OkOrFail (call (sym f) #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1)
    (hq : env.vars[x]? = some (q, .obj))
    (hev : ∀ kf, evalCode Pg kf ρ c = .ok w → SrcOK R Pg ctx.self kf ρ c → ∃ kf', kf = kf' + 1 ∧
      evalCode Pg kf' ρ k = .ok w ∧ (∃ v, ρ.find? x = some v ∧ IVal.FirstClass v) ∧
      SrcOK R Pg ctx.self kf' ρ k)
    (ihk : CTriple ctx T call (genCode env k R.bitTag) (CPre R Pg K ctx T call m₀ env ρ k w)
      (CodePostR R ctx.selfRet m₀ w)) :
    CTriple ctx T call (forIn [:N] PUnit.unit (callBody f q) >>= fun _ => genCode env k R.bitTag)
      (CPre R Pg K ctx T call m₀ env ρ c w) (CodePostR R ctx.selfRet m₀ w) := by
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CPre R Pg K ctx T call m₀ env ρ c w bs n r m) (Q := fun _ => CodePostR R ctx.selfRet m₀ w)
    (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let Φ : List MBlock → Prop := fun bs => CPre R Pg K ctx T call m₀ env ρ c w bs n₀ regs₀ m₁
  refine CTriple.bind (Q' := fun bs _ n regs m => CallInv n₀ regs₀ m₁ n regs m ∧ Φ bs)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine Triple.conseq (Triple.frame (Φ bs) (Triple.callLoop f q n₀ regs₀ m₁ _)) ?_
      (fun _ _ _ _ h => ⟨h.1.1, h.2⟩)
    rintro n regs m ⟨rfl, rfl, rfl, h⟩
    refine ⟨⟨⟨Nat.le_refl _, AgreeBelow.refl _ _, Extends.refl _, h.2.2.1⟩, ?_⟩, h⟩
    obtain ⟨hvs, hnb, hinv, -, ⟨kf, -, hkf, hsrc⟩, -⟩ := h
    obtain ⟨kf', rfl, -, ⟨v, hv, hfc⟩, -⟩ := hev kf hkf hsrc
    obtain ⟨s', t', rv, hs', hr, hrel⟩ := hvs x v (fcEnv_find ρ x v hv hfc) hfc
    rw [hq] at hs'
    cases hs'
    exact ⟨rv, hr, hnb x q .obj hq, fun m he hi => hrc m v rv hi (Rv_mono_ext he hrel)⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨⟨hle, hag, hem, hinv'⟩, hvs, hnb, hinv, hext, ⟨kf, hkK, hkf, hsrc⟩, hjp, hlp⟩
    obtain ⟨kf', rfl, hk', -, hsk⟩ := hev kf hkf hsrc
    exact ⟨hvs.mono hnb hem hag, hnb.mono hle, hinv', hext.trans hem, ⟨kf', by omega, hk', hsk⟩,
      hjp.mono hle hag hem, hlp⟩

end PureVeir.Proof
