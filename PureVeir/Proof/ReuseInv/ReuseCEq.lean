module

public import PureVeir.Proof.ReuseInv.ReuseDecl
public import PureVeir.Proof.ReuseInv.GenEq
public import PureVeir.Proof.InlineDec.Sim
public meta import PureVeir.Proof.ReuseInv.ReuseC
public meta import PureVeir.Proof.InlineDec.Split
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
import all Init.Data.Repr

/-!
# The emitted checked reuse is the literal for every shape

* `reuseFnC_eq`: for every tag `t` and number of fields `n`, the emitter `reuseFnC` (the route
  `compileProgRCBR` with `chk`) returns `reuseLitC t n`.
* `reuseFnC_callSpecV`: the emitted function is a callee of the generalised specification
  `CallSpecCV` (`reuseLitC_callSpecV_decl`).
* `reuseLitC_inl_runSpecV`: the post-condition of `CallSpecCV` holds of `inlineDec (reuseLitC t n)`,
  the function that the measured route emits (`compileProgRCBR` maps `inlineDec` over the module),
  on memories with `NLA`, under `inlOK` (checked below for `t < 4`, `n ≤ 8`) and an oracle that
  keeps `NLA` (`inlineDec_okOrFail`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem k1_str : s!"k{1}" = "k1" := by decide
theorem k2_str : s!"k{2}" = "k2" := by decide
theorem k3_str : s!"k{3}" = "k3" := by decide
theorem k4_str : s!"k{4}" = "k4" := by decide

-- The kernel check of the five blocks needs more than the default heartbeats.
set_option maxHeartbeats 2000000 in
/-- **The emitted checked reuse is `reuseLitC`**, for every tag and number of fields. -/
theorem reuseFnC_eq (P : PureVeir.Impure.IProg) (t n : Nat) :
    reuseFnC P t n = .ok (reuseLitC t n) := by
  unfold reuseFnC runFn
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run,
    g_terminate_run, g_startBlock_run, except_ok_bind, g_mapM_fresh_run, loop_fill_run, List.length_range]
  simp only [Nat.reduceAdd, x0_str, ReaderT.run_pure, StateT.run_pure, zipIdx_xs0, fill_fold0]
  simp only [pure, Except.pure, except_ok_bind]
  have e7 : 1 + n + 1 + 1 + 1 + 1 + 1 + n = 2 * n + 6 := by omega
  have e6 : 1 + n + 1 + 1 + 1 + 1 + 1 = n + 6 := by omega
  have e5 : 1 + n + 1 + 1 + 1 + 1 = n + 5 := by omega
  have e4 : 1 + n + 1 + 1 + 1 = n + 4 := by omega
  have e3 : 1 + n + 1 + 1 = n + 3 := by omega
  have e2 : 1 + n + 1 = n + 2 := by omega
  have e1 : 1 + n = n + 1 := by omega
  have f3 : 2 * n + 6 + 1 + 1 + 1 = 2 * n + 9 := by omega
  have f2 : 2 * n + 6 + 1 + 1 = 2 * n + 8 := by omega
  have f1 : 2 * n + 6 + 1 = 2 * n + 7 := by omega
  simp only [e7]
  simp only [e6]
  simp only [e5]
  simp only [e4]
  simp only [e3]
  simp only [e2]
  simp only [e1]
  simp only [f3]
  simp only [f2]
  simp only [f1]
  simp only [reuseLitC, reuseChkOps, reuseFill, reuseHW, x0_str, k1_str, k2_str, k3_str, k4_str,
    Except.ok.injEq, MFunc.mk.injEq, true_and, push_append2, push_append4, List.map_map,
    ← List.range_eq_range']
  refine ⟨by simp only [Function.comp_def]; rw [List.map_const', List.length_range], ?_⟩
  rfl

/-- **The function that the route with `chk` emits for `_rcb_reuse.t.n` is a callee of
    `CallSpecCV`**, with the λpure declaration `reuseDeclV`. -/
theorem reuseFnC_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg P : IProg} {ci : CtorInfo} {n fr : Nat} {fn : MFunc}
    (hfn : reuseFnC P ci.cidx n = .ok fn)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) fn args m)
    (hd : Pg.decl? (RCB.reuseName ci.cidx n) = some (reuseDeclV ci n))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ vs', vs = tokVal n :: vs' ∧ RCVals vs') := by
  rw [reuseFnC_eq] at hfn
  cases hfn
  exact reuseLitC_callSpecV_decl hT8 hT hT16 hTp fi hdec hfree hcall hre hd hn hn256 hci hcn hus hss

-- The inline path of `pg_dec` applies to the checked reuse for the tags `t < 4` and `n ≤ 8`.
#guard (List.range 4).all fun t => (List.range 9).all fun n => inlOK (reuseLitC t n)

/-- **The checked reuse after `inlineDec`**: the post-condition of `reuseLitC_runSpecV` holds of the
    run of `inlineDec (reuseLitC t n)` on a memory with `NLA`. -/
theorem reuseLitC_inl_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hc : OracleNLA call)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n : Nat} (fr : Nat)
    (hok : inlOK (reuseLitC ci.cidx n) = true)
    (hdecl : ∀ vs : List IVal, vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (tokVal n :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hm : NLA m) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hvl : vs.length = as.length) (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ vs', vs = tokVal n :: vs' ∧ RCVals vs') :
    OkOrFail (runFuncCFG T call (fr + 4) (inlineDec (reuseLitC ci.cidx n))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.reuseName ci.cidx n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 :=
  inlineDec_okOrFail hok fi hdec hc _ _ hm
    (reuseLitC_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256 hci hcn hus hss
      U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre)

end PureVeir.Proof
