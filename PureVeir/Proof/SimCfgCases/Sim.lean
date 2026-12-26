module

public import PureVeir.Proof.SimCfgCases.Inc
public import PureVeir.Proof.SimCfgCases.Dec
public import PureVeir.Proof.SimCfgCases.Ret
public import PureVeir.Proof.SimCfgCases.Jmp
public import PureVeir.Proof.SimCfgCases.Unreach
public import PureVeir.Proof.SimCfgCases.Jp
public import PureVeir.Proof.SimCfgCases.Cases
public import PureVeir.Proof.SimCfgCases.CasesU
public import PureVeir.Proof.SimCfgCases.Let
public import PureVeir.Proof.SimCfgCases.LetLit
public import PureVeir.Proof.SimCfgCases.Uproj
public import PureVeir.Proof.SimCfgCases.Sproj
public import PureVeir.Proof.SimCfgCases.Init
public import PureVeir.Proof.SimCfgCases.Fap
public import PureVeir.Proof.SimCfgCases.Self

/-!
# The code-level simulation by induction on the fragment

`sim_cfg_split : SimCfgStatement` (CertiRocq's `sim_exp`, `LLVM_sim_exp.v:97`): induction on the
derivation of `CodeOKB`, each case one lemma of a module of `SimCfgCases/` (as `LLVM_sim_cases_*.v`).
`sim_cfgB_of SIM` is pure-veir's simulation of code from any proof `SIM` of the statement (the
form in which the declaration theorems of `SimDeclCfgT.lean` use it); `sim_cfgB` and `sim_cfg`
are its instances at `sim_cfg_split`, with the statements of the control-flow simulation development … the owned-only development.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The code-level simulation** (`sim_exp`), by induction on the fragment, one case lemma per
constructor. -/
theorem sim_cfg_split : SimCfgStatement := by
  intro rcOn ctx T call R Pg sl rt K m₀ H Δ Γ c hc
  induction hc with
  | inc x N c p k hh hon hx hm _ ih => exact sim_case_inc H hon hx hm ih
  | dec x N c p o k hh hon hx _ ih => exact sim_case_dec H hon hx ih
  | ret x hx => exact sim_case_ret H hx
  | jmp j args hargs => exact sim_case_jmp hargs
  | unreach e => exact sim_case_unreach e
  | jp d k ps hps hΔ hΓp _ _ ihb ihk => exact sim_case_jp hps hΔ hΓp ihb ihk
  | cases cs hΓd hnS hw _ ih => exact sim_case_cases H hΓd hnS hw ih
  | «let» d k hv hla hty hΓx _ ih => exact sim_case_let H hv hla hty hΓx ih
  | letLit d k l kk wd hval hlit hty hΓx _ ih => exact sim_case_letLit hval hlit hty hΓx ih
  | letUproj d k i x hval hty hΓx _ ih => exact sim_case_uproj H hval hty hΓx ih
  | letSproj d k nn off x wd hval hty hw8 hΓx _ ih => exact sim_case_sproj H hval hty hw8 hΓx ih
  | casesU cs wd hΓd hS hw _ ih => exact sim_case_casesU hΓd hS hw ih
  | init d c k i args hval h1 h2 h3 h4 hty hΓx hargs hch _ ih =>
    exact sim_case_init H hval h1 h2 h3 h4 hty hΓx hargs hch ih
  | letFapT d k f args dd ps rt' hval hsig hn hargs hty hΓx hfne _ ih =>
    exact sim_case_fap H hval hsig hn hargs hty hΓx hfne ih
  | letSelf d s ps args hsl' hval hn hargs => exact sim_case_self H hsl' hval hn hargs

/-- **pure-veir's simulation of code from the statement**: the hypotheses of `sim_cfgB` (the control-flow simulation development … the owned-only development), with the allocation clause `AllocSpecN` for VeIR's allocation, give an
instance of `CfgHyp`, and `SIM` the simulation. -/
theorem sim_cfgB_of (SIM : SimCfgStatement) {rcOn : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hA : AllocSpecN (call (sym "pg_alloc"))) (hrc : rcOn = true → RCNop R call)
    (hsp : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨ ∀ d, ¬ ObjSig Pg ctx.self d)
    {rt : RTy} (hret : ctx.selfRet = rt) {sl : Option (Name × List RTy)}
    (hsl : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps)
    (hsl0 : sl = none → ctx.loop = none)
    (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < K → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < K → ApplySpecM ctx.applyN R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (m₀ : MemoryState) (hpm : PapMem R Pg m₀)
    {Δ : FVarId → Option (List RTy)} {Γ : Ctx} {c : Code .impure} (hc : CodeOKB rcOn R Pg sl Δ rt Γ c) :
    ∀ (env : Compiler.Env), EnvTy Γ env → JpsTy Δ env → ∀ (ρ : IEnv) (w : IVal),
      CTriple ctx T call (genCode env c R.bitTag) (CPre R Pg K ctx T call m₀ env ρ c w) (CodePostR R ctx.selfRet m₀ w) :=
  SIM rcOn ctx T call R Pg sl rt K m₀ ⟨⟨pa, hT⟩, ⟨sg, hT8⟩, ⟨sg16, hT16⟩, ⟨sg32, hT32⟩, ⟨sg64, hT64⟩,
    hA, hrc, hsp, hret, hsl, hsl0, hctx, hcs, hcsT, hap, hRar, hRclo, har16, hpm⟩ Δ Γ c hc

/-- Code of the fragment, as a `CTriple`, under `CallSpec` of the callees
below `K`; the instance of `sim_cfgB_of` at `sim_cfg_split`. -/
theorem sim_cfgB {rcOn : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hrc : rcOn = true → RCNop R call)
    (hsp : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨ ∀ d, ¬ ObjSig Pg ctx.self d)
    {rt : RTy} (hret : ctx.selfRet = rt) {sl : Option (Name × List RTy)}
    (hsl : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps)
    (hsl0 : sl = none → ctx.loop = none)
    (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < K → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < K → ApplySpecM ctx.applyN R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (m₀ : MemoryState) (hpm : PapMem R Pg m₀)
    {Δ : FVarId → Option (List RTy)} {Γ : Ctx} {c : Code .impure} (hc : CodeOKB rcOn R Pg sl Δ rt Γ c) :
    ∀ (env : Compiler.Env), EnvTy Γ env → JpsTy Δ env → ∀ (ρ : IEnv) (w : IVal),
      CTriple ctx T call (genCode env c R.bitTag) (CPre R Pg K ctx T call m₀ env ρ c w) (CodePostR R ctx.selfRet m₀ w) :=
  sim_cfgB_of sim_cfg_split hT (allocSpecN_of_eq hcall) hrc hsp hret hsl hsl0 hctx K hcs hcsT hap hRar hT8 hT64 hT16
    hT32 hRclo har16 m₀ hpm hc

/-- The fragment without `inc`/`dec`. -/
theorem sim_cfg {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hsp : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨ ∀ d, ¬ ObjSig Pg ctx.self d)
    {rt : RTy} (hret : ctx.selfRet = rt) {sl : Option (Name × List RTy)}
    (hsl : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps)
    (hsl0 : sl = none → ctx.loop = none)
    (hctx : ctx.prog = Pg) (K : Nat)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < K → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < K → ApplySpecM ctx.applyN R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16)
    (m₀ : MemoryState) (hpm : PapMem R Pg m₀)
    {Δ : FVarId → Option (List RTy)} {Γ : Ctx} {c : Code .impure} (hc : CodeOK R Pg sl Δ rt Γ c) :
    ∀ (env : Compiler.Env), EnvTy Γ env → JpsTy Δ env → ∀ (ρ : IEnv) (w : IVal),
      CTriple ctx T call (genCode env c R.bitTag) (CPre R Pg K ctx T call m₀ env ρ c w) (CodePostR R ctx.selfRet m₀ w) :=
  sim_cfgB (rcOn := false) hT hcall (fun h => Bool.noConfusion h) hsp hret hsl hsl0 hctx K hcs hcsT hap hRar hT8 hT64 hT16 hT32
    hRclo har16 m₀ hpm hc

end PureVeir.Proof
