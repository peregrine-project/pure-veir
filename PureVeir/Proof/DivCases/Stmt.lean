module

public import PureVeir.Proof.DivCases.CTripleD
public import PureVeir.Proof.SimCfgCases.Sim

/-!
# The divergence counterpart of the code-level simulation as one statement

`SimCfgStatement` (`SimCfgCases/Stmt.lean`, CertiRocq's `sim_exp_statement`) is the forward
simulation of compiled code: from a λpure run of the code that ends, the model's blocks fail or
return a related value. Its counterpart for runs that do not end, in the same form:

* `CfgHypD`: the section hypotheses. The oracle `call` is below an oracle `callT` in VeIR's flat
  order (each result is `ub none` or `callT`'s; a Kleene iterate of VeIR's knot is below the
  knot), `callT` satisfies pure-veir's `CfgHyp` at every fuel bound, a direct call of a
  declaration of the program whose λpure call is out of fuel at every fuel diverges or fails
  against `call` (the premise of lean-to-lambdabox's `EmitDivStepsC` on the iterate), and with
  reference counting on, `pg_inc` and `pg_dec` return one value (`RCOne`), and an application
  of a closure that does not end diverges or fails at the runtime's entry point (`ApplyDivM`;
  the clauses of the divergence development; its clause `CloGlobals` is dropped in the divergence development, where the
  triples admit the failure of an `addressof` of a symbol without a global);
* `LoopTails`: the loop header's tails on arguments on which the declaration's λpure call is out
  of fuel at every fuel (the tails assumed in the parametrised coinduction `DivTailG`; the
  declaration-level step discharges them by accumulation, `DivTailG.accum`);
* `JpOKD`, `LoopOKD`, `CPreD`: the join points whose body does not end on the arguments of a
  jump, the loop header's block, and the precondition (the variable state, the λpure run of the
  code out of fuel at every fuel, the source checks at every fuel);
* `CfgSimD … c`: for every emitter environment typed by `Γ` and `Δ` and every λpure environment
  `ρ`, the generated code of `c` is a `CTripleD` from `CPreD`;
* `SimCfgDivStatement`: every instance of `CfgHypD` and every derivation of `CodeOKB` give
  `CfgSimD`.

The case lemmas are in `DivCases/Cases.lean`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The runtime's reference-counting entry points `pg_inc`, `pg_dec` return one value when they
return. -/
def RCOne (call : CallOracle) : Prop :=
  ∀ f, (f = "pg_inc" ∨ f = "pg_dec") → ∀ a m m' (rs : Array RuntimeValue),
    call (sym f) a m = .ok (m', rs) → rs.size = 1

/-- The closure symbol of every object declaration has a global in every memory that extends `m₀`
(`addressof`, `pap`). No longer a
clause of `CfgHypD`: VeIR's start memory has the global of a companion only for
the targets of a `pap` that the emitter compiles, so the clause fails for a declaration of object
signature that is no such target. -/
def CloGlobals (R : RtCtx) (Pg : IProg) (m₀ : MemoryState) : Prop :=
  ∀ f d, ObjSig Pg f d → ∀ m, Extends m₀ m → (m.pointerToGlobal (R.cloSym f)).isSome

/-- **The application of a closure to one argument that does not end diverges or fails** at
`pg_apply_1` (the protocol of `FnCtx.applyN = false`; the divergence development): the counterpart, for the
runtime's application, of the clause on the direct calls of declarations. -/
def ApplyDiv1 (R : RtCtx) (Pg : IProg) (call : CallOracle) : Prop :=
  ∀ (m : MemoryState) (g : Name) (us : List IVal) (u : IVal) (c x : Pointer), HeapInv m →
    RObj R m (.pap g us) c.address.toNat → RObj R m u x.address.toNat →
    (∀ n, applyVal Pg n (.pap g us) [u] = .timeout) →
    DivOrFailI (call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m)

/-- **The application of a closure to `k ≥ 1` arguments that does not end diverges or fails** at
`pg_apply_w<k>` (the protocol of `FnCtx.applyN = true`; the divergence development). -/
def ApplyDivN (R : RtCtx) (Pg : IProg) (call : CallOracle) : Prop :=
  ∀ (m : MemoryState) (v : IVal) (vs : List IVal) (c : Pointer) (xs : List Pointer), HeapInv m →
    RObj R m v c.address.toNat → RObjs R m vs xs → vs ≠ [] →
    (∀ n, applyVal Pg n v vs = .timeout) →
    DivOrFailI (call (sym (applyWrapName vs.length)) (applyNArgs c xs) m)

/-- The clause of the application protocol of the context. -/
def ApplyDivM : Bool → RtCtx → IProg → CallOracle → Prop
  | false => ApplyDiv1
  | true => ApplyDivN

/-- `ApplyDiv1` at the memories that extend `m₀`: VeIR's runs from a start
memory with well-formed globals call only at such memories, and at other memories an application
can resolve a closure's code pointer to another function. -/
def ApplyDiv1X (R : RtCtx) (Pg : IProg) (call : CallOracle) (m₀ : MemoryState) : Prop :=
  ∀ (m : MemoryState) (g : Name) (us : List IVal) (u : IVal) (c x : Pointer), Extends m₀ m →
    HeapInv m → RObj R m (.pap g us) c.address.toNat → RObj R m u x.address.toNat →
    (∀ n, applyVal Pg n (.pap g us) [u] = .timeout) →
    DivOrFailI (call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m)

/-- `ApplyDivN` at the memories that extend `m₀`. -/
def ApplyDivNX (R : RtCtx) (Pg : IProg) (call : CallOracle) (m₀ : MemoryState) : Prop :=
  ∀ (m : MemoryState) (v : IVal) (vs : List IVal) (c : Pointer) (xs : List Pointer), Extends m₀ m →
    HeapInv m → RObj R m v c.address.toNat → RObjs R m vs xs → vs ≠ [] →
    (∀ n, applyVal Pg n v vs = .timeout) →
    DivOrFailI (call (sym (applyWrapName vs.length)) (applyNArgs c xs) m)

/-- The clause of the application protocol of the context at the memories that extend `m₀`. -/
def ApplyDivMX : Bool → RtCtx → IProg → CallOracle → MemoryState → Prop
  | false => ApplyDiv1X
  | true => ApplyDivNX

theorem ApplyDivM.toX {N : Bool} {R : RtCtx} {Pg : IProg} {call : CallOracle}
    (h : ApplyDivM N R Pg call) (m₀ : MemoryState) : ApplyDivMX N R Pg call m₀ := by
  cases N
  · exact fun m g us u c x _ => h m g us u c x
  · exact fun m v vs c xs _ => h m v vs c xs

theorem ApplyDivMX.mono {N : Bool} {R : RtCtx} {Pg : IProg} {call : CallOracle}
    {m₀ m₁ : MemoryState} (h : ApplyDivMX N R Pg call m₀) (he : Extends m₀ m₁) :
    ApplyDivMX N R Pg call m₁ := by
  cases N
  · exact fun m g us u c x hm => h m g us u c x (he.trans hm)
  · exact fun m v vs c xs hm => h m v vs c xs (he.trans hm)

/-- **The section hypotheses of the divergence simulation**: `call` is below an oracle `callT`
in VeIR's flat order, `callT` satisfies `CfgHyp` at every fuel bound, the direct calls of
declarations whose λpure call does not end diverge or fail against `call`, and
with reference counting on, `callT`'s `pg_inc` and `pg_dec` return one value (`RCOne`; the
forward clause `RCNop` leaves the number of results open, and a model call with another number of
results fails at an operation the divergence simulation cannot blame on the oracle), and the
application of a closure that does not end diverges or fails at the runtime's entry point
(`ApplyDivMX`). The clauses on `call` hold at the memories that extend `m₀` (and at every memory
for `pg_alloc`; the divergence development): VeIR's iterates agree with an oracle that meets `CfgHyp` only at
memories whose globals are well formed, since at other memories a closure's code pointer can
resolve to another function. -/
def CfgHypD (rcOn : Bool) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx)
    (Pg : IProg) (sl : Option (Name × List RTy)) (rt : RTy) (m₀ : MemoryState) : Prop :=
  ∃ callT : CallOracle,
    (∀ s vs m, (s = sym "pg_alloc" ∨ Extends m₀ m) → call s vs m = .ub none ∨
      call s vs m = callT s vs m) ∧
    (∀ K, CfgHyp rcOn ctx T callT R Pg sl rt K m₀) ∧
    (∀ f d ps rt' (vs : List IVal) (args : List RuntimeValue) m, FSig Pg f d ps rt' →
      Extends m₀ m → HeapInv m →
      RvListT R m ps vs args → (∀ n, callDecl Pg n f vs = .timeout) →
      DivOrFailI (call (sym (mangle (nameStr f))) args.toArray m)) ∧
    (rcOn = true → RCOne callT) ∧ ApplyDivMX ctx.applyN R Pg call m₀

/-- **The loop header's tails** on arguments on which the declaration's λpure call does not end. -/
def LoopTails (R : RtCtx) (Pg : IProg) (ctx : FnCtx) (m₀ : MemoryState) (bs : List MBlock) :
    TailSet :=
  fun ops term regs m => ∃ l b, ctx.loop = some l ∧ blockOf bs l = some b ∧ ops = b.ops.toList ∧
    term = b.term ∧ ∃ regs' vs rvs, HeapInv m ∧ Extends m₀ m ∧ RvListT R m ctx.selfParams vs rvs ∧
      (∀ kf, callDecl Pg kf ctx.self vs = .timeout) ∧
      (∀ dd body j, Pg.decl? ctx.self = some dd → dd.value = .code body →
        SrcOK R Pg ctx.self j (bindParams [] (declParams dd) vs) body) ∧
      bindInto regs' b.args rvs = some regs

/-- The join points of the emitter's environment that `ρ` binds: their blocks do not return on
arguments on which their bodies do not end. -/
def JpOKD (R : RtCtx) (Pg : IProg) (self : Name) (T : MTy → TypeAttr) (call : CallOracle)
    (G : TailSet) (bs : List MBlock) (m₀ : MemoryState) (env : Compiler.Env) (ρ : IEnv) (n : Nat)
    (regs : Regs) (m : MemoryState) : Prop :=
  ∀ j l ps ρ' xs body, env.jps[j]? = some (l, ps) → ρ.find? j = some (.jp ρ' xs body) →
    ∃ b, blockOf bs l = some b ∧ ps.length = xs.length ∧ b.args.length = xs.length ∧
      ∀ regs' m' vs rvs, AgreeBelow n regs regs' → Extends m m' → HeapInv m' → Extends m₀ m' →
        RvListT R m' ps vs rvs → (∀ kf, evalCode Pg kf (bindParams ρ' xs vs) body = .timeout) →
        (∀ kf, SrcOK R Pg self kf (bindParams ρ' xs vs) body) →
        ∀ regs'', bindInto regs' b.args rvs = some regs'' →
          DivTailG T call bs G b.ops.toList b.term regs'' m'

/-- The loop header of the self tail calls is a block of `bs` with one parameter per parameter of
the declaration. -/
def LoopOKD (ctx : FnCtx) (bs : List MBlock) : Prop :=
  ∀ l, ctx.loop = some l → ∃ b, blockOf bs l = some b ∧ b.args.length = ctx.selfParams.length

/-- **The precondition of code `c` whose λpure run does not end.** -/
def CPreD (R : RtCtx) (Pg : IProg) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle)
    (m₀ : MemoryState) (env : Compiler.Env) (ρ : IEnv) (c : Code .impure) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => VarState R m env (fcEnv ρ) regs ∧ NamesBelow env n ∧ HeapInv m ∧
    Extends m₀ m ∧ (∀ kf, evalCode Pg kf ρ c = .timeout) ∧ (∀ kf, SrcOK R Pg ctx.self kf ρ c) ∧
    JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρ n regs m ∧ LoopOKD ctx bs

/-- **The divergence simulation of the code `c`**: for every emitter environment typed by `Γ`
and `Δ` and every λpure environment `ρ`, the generated code's blocks do not return from a state of
`CPreD`, up to the loop header's tails. -/
def CfgSimD (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx) (Pg : IProg)
    (m₀ : MemoryState) (Δ : FVarId → Option (List RTy)) (Γ : Ctx) (c : Code .impure) : Prop :=
  ∀ (env : Compiler.Env), EnvTy Γ env → JpsTy Δ env → ∀ (ρ : IEnv),
    CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env c) (CPreD R Pg ctx T call m₀ env ρ c)

/-- **The statement of the divergence simulation**: for every instance of the section hypotheses,
the code of every derivation of `CodeOKB` does not return where its λpure run does not end. -/
def SimCfgDivStatement : Prop :=
  ∀ (rcOn : Bool) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx) [NoKinds R]
    (Pg : IProg) (sl : Option (Name × List RTy)) (rt : RTy) (m₀ : MemoryState),
    CfgHypD rcOn ctx T call R Pg sl rt m₀ →
    ∀ (Δ : FVarId → Option (List RTy)) (Γ : Ctx) (c : Code .impure),
      CodeOKB rcOn R Pg sl Δ rt Γ c → CfgSimD ctx T call R Pg m₀ Δ Γ c

/-! ## The shape of a generator from the forward simulation -/

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **A precondition that never holds**: the shape of the blocks that `g` emits is that of the
forward `CTriple` (which does not depend on the oracle). -/
theorem CTripleD.of_cTriple_false {callT : CallOracle} {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : CTriple ctx T callT g P Q) {G : List MBlock → TailSet}
    {P' : List MBlock → Nat → Regs → MemoryState → Prop} (hP : ∀ bs n r m, ¬ P' bs n r m) :
    CTripleD ctx T call G g P' :=
  CTripleD.falsePre hP fun fs ms fs' ms' hr => by
    obtain ⟨hn, new, term, more, hb, hl, -⟩ := h fs ms fs' ms' hr
    exact ⟨hn, new, term, more, hb, hl⟩

/-- A λpure code that is out of fuel at every fuel is not `return`. -/
theorem evalCode_return_ne_timeout {Pg : IProg} {ρ : IEnv} {x : FVarId} :
    ¬ ∀ kf, evalCode Pg kf ρ (.return x) = .timeout := fun h => by
  have := h 1
  simp only [evalCode] at this
  cases hx : ρ.find? x <;> rw [hx] at this <;> cases this

/-- A λpure code that is out of fuel at every fuel is not `unreachable`. -/
theorem evalCode_unreach_ne_timeout {Pg : IProg} {ρ : IEnv} {e : Expr} :
    ¬ ∀ kf, evalCode Pg kf ρ (.unreach e) = .timeout := fun h => by
  have := h 1
  simp only [evalCode] at this
  cases this

end PureVeir.Proof
