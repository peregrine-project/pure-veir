module

public import PureVeir.Proof.ReuseInv.View
public import PureVeir.Proof.RCJoin
public import PureVeir.Proof.Contract.RC
public import PureVeir.Proof.RCBorrowJoin
public import PureVeir.Proof.RCBorrowJY
public import PureVeir.Proof.RCBorrowFrag
public import PureVeir.Proof.RCBorrowY

/-!
# The owned-only, the borrowing and the closure-counting fragment theorems with the generalised post-condition

Every fragment theorem of the counted simulation concludes, for the code `c` of a derivation, a
triple whose post-condition is the λpure result of `c` with `CntPostE`. Since `CntPost` implies
`CntPostV` (`CntPost.toV`), each gives the triple with the generalised post-condition
`CntPostVE` (`CTriple.toV`, `CTripleJ.toV`); with the callee specifications (`CallSpecC.toV`,
`CallSpecCB.toV`, `ApplySpecC.toV`) this restates the proved theorems in the generalised form:

* the owned-only development: `sim_frag_cntL_V` (`RCFragL`), `sim_frag_cntJ_V` (`RCFragJ`, with the closure-counting `pap` and
  `app`);
* the runtime-contract development over the owned-only development: `sim_frag_cntJC_V`;
* the borrowing development: `sim_frag_cntB_V`, `sim_frag_cntY_V`, `sim_frag_cntJB_V`, `sim_frag_cntJY_V`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

/-- A triple with the owned-only post-condition has the generalised one. -/
theorem CTriple.toV {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {R : RtCtx} {M : MemoryState} {Tx : List Nat} {Bk : Nat} {E : IVal → Prop}
    (h : CTriple ctx T call g P (fun rv m => ∃ w, E w ∧ CntPostE R M Tx Bk w rv m)) :
    CTriple ctx T call g P (fun rv m => ∃ w, E w ∧ CntPostVE R M Tx Bk w rv m) :=
  CTriple.conseq h (fun _ _ _ _ h => h) fun _ _ ⟨w, he, hp⟩ => ⟨w, he, hp.toV⟩

theorem CTripleJ.toV {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {R : RtCtx} {M : MemoryState} {Tx : List Nat} {Bk : Nat} {E : IVal → Prop}
    (h : CTripleJ ctx T call Φ g P (fun rv m => ∃ w, E w ∧ CntPostE R M Tx Bk w rv m)) :
    CTripleJ ctx T call Φ g P (fun rv m => ∃ w, E w ∧ CntPostVE R M Tx Bk w rv m) :=
  CTripleJ.conseq h (fun _ _ _ _ h => h) fun _ _ ⟨w, he, hp⟩ => ⟨w, he, hp.toV⟩

section
variable {R : RtCtx} {Pg : IProg} {Tx : List Nat}

/-- `sim_frag_cntL` (the owned-only development, `RCFragL` (calls)) with the generalised post-condition. -/
theorem sim_frag_cntL_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) {Tx : List Nat} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragL R Pg call Tx env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTriple.toV (sim_frag_cntL hT8 hT hT16 hTp fi hinc hdec hfree hcall hret hprog hloop hc Bk)

/-- `sim_frag_cntJ` (the owned-only development, `RCFragJ` (join points; the closure-counting `pap`/`app`)) with the generalised post-condition. -/
theorem sim_frag_cntJ_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJ R Pg call Tx Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTripleJ.toV (sim_frag_cntJ hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hret hprog hloop hN hc Bk)

/-- `sim_frag_cntJC` (the runtime-contract runtime contract over the owned-only `RCFragJ`) with the generalised post-condition. -/
theorem sim_frag_cntJC_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hC : RCContract call)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJ R Pg call Tx Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTripleJ.toV (sim_frag_cntJC hT8 hT hT16 hT64 hTp hC hret hprog hloop hN hc Bk)

/-- `sim_frag_cntJB` (the borrowing development, `RCFragJB`) with the generalised post-condition. -/
theorem sim_frag_cntJB_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJB R Pg call Tx Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTripleJ.toV (sim_frag_cntJB hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hret hprog hloop hN hc Bk)

/-- `sim_frag_cntJY` (the borrowing development, `RCFragJY` (borrowed parameters kept)) with the generalised post-condition. -/
theorem sim_frag_cntJY_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {Yv : List FVarId} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJY R Pg call Tx Yv Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOKY R Pg M Tx Yv T call Js) (genCode env c)
        (CntPreYE R M env ρ O V Yv Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTripleJ.toV (sim_frag_cntJY hT8 hT hT16 hT64 hTp fi hinc hdec hfree hcall hret hprog hloop hN hc Bk)

/-- `sim_frag_cntB` (the borrowing development, `RCFragB`) with the generalised post-condition. -/
theorem sim_frag_cntB_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) {Tx : List Nat} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragB R Pg call Tx env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTriple.toV (sim_frag_cntB hT8 hT hT16 hTp fi hinc hdec hfree hcall hret hprog hloop hc Bk)

/-- `sim_frag_cntY` (the borrowing development, `RCFragY`) with the generalised post-condition. -/
theorem sim_frag_cntY_V {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) {Tx : List Nat} {Yv : List FVarId} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragY R Pg call Tx Yv env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreYE R M env ρ O V Yv Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) :=
  fun hc Bk => CTriple.toV (sim_frag_cntY hT8 hT hT16 hTp fi hinc hdec hfree hcall hret hprog hloop hc Bk)

end

end PureVeir.Proof
