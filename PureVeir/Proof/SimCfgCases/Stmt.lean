module

public import PureVeir.Proof.SimCfg

/-!
# The code-level simulation as one statement

CertiRocq's LLVM back end (`theories/CodegenLLVM/`, branch `vir-llvm-backend`) states its main
simulation as one statement over its section context (`LLVM_toplevel_link.sim_exp_statement`),
proves one lemma per construct of the source in `LLVM_sim_cases_{read,constr,call}.v`, each "an
implication between `LLVM_sim.sim_stmt` instances (premise: the induction hypothesis for the
continuation)", and ties them by induction in `LLVM_sim_exp.v` (`sim_exp`).

pure-veir's code-level simulation is the induction on the typing derivation `CodeOKB` of a
compiled body (`SimCfgCases/Sim.lean`). This file gives its three parts:

* `CfgHyp`: the section hypotheses of the simulation (the type map `T`, the allocation clause of
  the oracle `call` (`pg_alloc` meets `AllocSpecN`, an allocator that places each new
  object at an address of its choice disjoint from the live objects), the RC entry points when
  `rcOn`, the self tail calls, the callees below the bound `K` (`CallSpec`, `CallSpecT`,
  `ApplySpecM`), arities and companions, `PapMem` of the start memory `m₀`);
* `CfgSim … c` (`sim_stmt` at the code `c`): for every emitter environment typed by `Γ` and `Δ`,
  every λpure environment `ρ` and result `w`, the generated code of `c` is a `CTriple` from `CPre`
  to `CodePostR`;
* `SimCfgStatement` (`sim_exp_statement`): every instance of `CfgHyp` and every derivation of
  `CodeOKB` give `CfgSim`.

The case lemmas, one module per constructor of `CodeOKB`, are `SimCfgCases/{Ret, Jmp, Unreach, Jp,
Cases, CasesU, Let, LetLit, Uproj, Sproj, Init, Fap, Self, RC}.lean`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **The section hypotheses of the code-level simulation** (those of `sim_cfgB`, with VeIR's
allocation generalised to the clause `AllocSpecN`): the type map, the allocation clause of the
oracle, the RC entry points (when `rcOn`), the loop mode `sl` of the self
tail calls, the callees below the bound `K`, the arities and companions of `R`, and `PapMem` of the
start memory `m₀`. -/
structure CfgHyp (rcOn : Bool) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx)
    (Pg : IProg) (sl : Option (Name × List RTy)) (rt : RTy) (K : Nat) (m₀ : MemoryState) :
    Prop where
  ptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa
  int8 : ∃ sg : IntegerType.Signedness, (T (.i 8)).val = .integerType ⟨8, sg⟩
  int16 : ∃ sg : IntegerType.Signedness, (T (.i 16)).val = .integerType ⟨16, sg⟩
  int32 : ∃ sg : IntegerType.Signedness, (T (.i 32)).val = .integerType ⟨32, sg⟩
  int64 : ∃ sg : IntegerType.Signedness, (T (.i 64)).val = .integerType ⟨64, sg⟩
  alloc : AllocSpecN (call (sym "pg_alloc"))
  rc : rcOn = true → RCNop R call
  selfParams : ∀ l, ctx.loop = some l → (∀ t ∈ ctx.selfParams, t = .obj) ∨
    ∀ d, ¬ ObjSig Pg ctx.self d
  ret : ctx.selfRet = rt
  loop : ∀ s ps, sl = some (s, ps) → ctx.self = s ∧ ctx.loop.isSome ∧ ctx.selfParams = ps
  noLoop : sl = none → ctx.loop = none
  prog : ctx.prog = Pg
  cs : ∀ g d, ObjSig Pg g d → ∀ k, k < K → CallSpec R Pg call g k
  csT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < K → CallSpecT R Pg call g ps rt' k
  ap : ∀ k, k < K → ApplySpecM ctx.applyN R Pg call k
  arity : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar
  clo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo")
  ar16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16
  papMem : PapMem R Pg m₀

/-- **The simulation of the code `c`** (`sim_stmt`): for every emitter environment typed by `Γ`
and `Δ`, every λpure environment `ρ` and result `w`, the generated code is a `CTriple` from the
precondition `CPre` (the run of `c` from `ρ` to `w`, the variable state, the join points, the
loop header) to `CodePostR` (the result related to `w` at the function's result representation).
The code is generated with the flag `bitTag` of the context `R`. -/
def CfgSim (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx) (Pg : IProg)
    (K : Nat) (m₀ : MemoryState) (Δ : FVarId → Option (List RTy)) (Γ : Ctx) (c : Code .impure) :
    Prop :=
  ∀ (env : Compiler.Env), EnvTy Γ env → JpsTy Δ env → ∀ (ρ : IEnv) (w : IVal),
    CTriple ctx T call (genCode env c R.bitTag) (CPre R Pg K ctx T call m₀ env ρ c w)
      (CodePostR R ctx.selfRet m₀ w)

/-- **The statement of the code-level simulation** (`sim_exp_statement`): for every instance of
the section hypotheses, the code of every derivation of the fragment `CodeOKB` is simulated. -/
def SimCfgStatement : Prop :=
  ∀ (rcOn : Bool) (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (R : RtCtx) (Pg : IProg)
    (sl : Option (Name × List RTy)) (rt : RTy) (K : Nat) (m₀ : MemoryState),
    CfgHyp rcOn ctx T call R Pg sl rt K m₀ →
    ∀ (Δ : FVarId → Option (List RTy)) (Γ : Ctx) (c : Code .impure),
      CodeOKB rcOn R Pg sl Δ rt Γ c → CfgSim ctx T call R Pg K m₀ Δ Γ c

end PureVeir.Proof
