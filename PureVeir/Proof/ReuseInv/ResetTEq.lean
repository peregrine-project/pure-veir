module

public import PureVeir.Proof.ReuseInv.ResetT
public meta import PureVeir.Proof.ReuseInv.ResetT
public meta import PureVeir.Proof.InlineDec.Split
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
import all Init.Data.Repr

/-!
# The emitted reset to a token is the literal for every shape

* `resetFnT_eq`: for every number of fields `n`, the emitter `resetFnT` returns `resetTLit n`
  (`decFieldsOps_eq`: its decrements are the first `rmOps` with the mask `0`).
* `resetFnT_callSpecV`: the emitted function is a callee of `CallSpecCV`.
* `resetTLit_inl_runSpecV`: the post-condition holds of `inlineDec (resetTLit n)` on memories
  with `NLA` (`inlOK` checked below for `n ≤ 8`).
* `ctorDeclRR_reuse`, `ctorDeclRR_reset`: the λpure declarations that `RCB.rrProg … true` adds are
  `reuseDeclV` and `resetDeclV`.
* `RCFragLV.reuseG`, `RCFragLV.resetG`: the two rules over any declaration with the constructor's
  (the token's) meaning, such as the declarations after the RC pass.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem decFieldsOps_eq : ∀ (ks : List Nat) (c : Nat),
    decFieldsOps "x0" ks c = rmOps "pg_dec" false 0 ks c
  | [], _ => rfl
  | k :: ks, c => by
    simp only [decFieldsOps, rmOps, Nat.zero_testBit, ite_true, decFieldsOps_eq ks (c + 3)]

theorem g_modifyOps_run (ctx : FnCtx) (st : FnState) (ms : ModState) (l : Array MOp) :
    (((modify fun s : FnState => { s with ops := s.ops ++ l } : GenM Unit).run ctx).run st).run ms =
      .ok (((), { st with ops := st.ops ++ l }), ms) := rfl

theorem push_mid {α : Type} (A B : List α) (a b : α) :
    ((#[] ++ A.toArray).push a).push b ++ B.toArray = (A ++ a :: b :: B).toArray := by
  apply Array.ext'; simp

-- The kernel check of the five blocks needs more than the default heartbeats.
set_option maxHeartbeats 4000000 in
/-- **The emitted reset to a token is `resetTLit`**, for every number of fields. -/
theorem resetFnT_eq (P : PureVeir.Impure.IProg) (n : Nat) :
    resetFnT P n = .ok (resetTLit n) := by
  unfold resetFnT runFn
  simp only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run,
    g_terminate_run, g_startBlock_run, except_ok_bind, g_mapM_fresh_run, loop_fill_run,
    List.length_range, g_modifyOps_run]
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
  simp only [decFieldsOps_eq, push_mid]
  simp only [resetTLit, reuseChkOps, reuseFill, reuseHW, x0_str, k1_str, k2_str, k3_str, k4_str,
    Except.ok.injEq, MFunc.mk.injEq, true_and, push_append4, List.map_map,
    ← List.range_eq_range']
  refine ⟨by simp only [Function.comp_def]; rw [List.map_const', List.length_range], ?_⟩
  rfl

/-- **The function that `resetFnT` emits for `_rcb_resett.n` is a callee of `CallSpecCV`**,
    with the λpure declaration `resetDeclV`. -/
theorem resetFnT_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg P : IProg} {n fr : Nat} {fn : MFunc} (hfn : resetFnT P n = .ok fn)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.resetTName n)))) args m =
      runFuncCFG T call (fr + 4) fn args m)
    (hd : Pg.decl? (RCB.resetTName n) = some (resetDeclV n)) (hn : 0 < n) (hn256 : n < 256) :
    CallSpecCV R Pg call (RCB.resetTName n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci : CtorInfo) (os : List IVal), vs = .ctor ci os [] :: List.replicate n .erased ∧
        ci.size = n ∧ ci.cidx < 245) := by
  rw [resetFnT_eq] at hfn
  cases hfn
  exact resetTLit_callSpecV hT8 hT hT16 hTp fi hdec hfree hcall hre hd hn hn256

/-- The declarations that `RCB.rrProg … true` adds are those of the rules: `reuseDeclV` for the
    checked reuse and `resetDeclV` for the reset to a token. -/
theorem ctorDeclRR_reuse (t n : Nat) :
    RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n = reuseDeclV (RCB.reuseCI t n) n := rfl

theorem ctorDeclRR_reset (n : Nat) :
    RCB.ctorDeclRR (RCB.resetTName n) (RCB.tokenCI n) n = resetDeclV n := rfl

-- The inline path of `pg_dec` applies to the reset to a token for `n ≤ 8`.
#guard (List.range 9).all fun n => inlOK (resetTLit n)

/-- **The reset to a token after `inlineDec`**: the post-condition of `resetTLit_runSpecV` holds of
    the run of `inlineDec (resetTLit n)` on a memory with `NLA`. -/
theorem resetTLit_inl_runSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hc : OracleNLA call)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {n : Nat} (fr : Nat) (hok : inlOK (resetTLit n) = true)
    (hdecl : ∀ v0 : IVal, ∃ kn, callDecl Pg kn (RCB.resetTName n) (v0 :: List.replicate n .erased) =
      .ok (tokVal n))
    (hn : 0 < n) (hn256 : n < 256)
    (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
    (D : List Nat) (hm : NLA m) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hvl : vs.length = as.length) (hlen : as.length = n + 1)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (has : ∀ a ∈ as, a < 2 ^ 64) (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    (hbud : total G (as ++ Tx) + ((fun _ => 0) vs + k) < 2 ^ 32)
    (hpre : ∃ (ci : CtorInfo) (os : List IVal), vs = .ctor ci os [] :: List.replicate n .erased ∧
      ci.size = n ∧ ci.cidx < 245) :
    OkOrFail (runFuncCFG T call (fr + 4) (inlineDec (resetTLit n))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, callDecl Pg kf (RCB.resetTName n) vs = .ok w) ∧ IVal.FirstClass w ∧
        ∃ p, r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ ExtendsV R Tx m₀ m₀' ∧
          RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32 :=
  inlineDec_okOrFail hok fi hdec hc _ _ hm
    (resetTLit_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256
      U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre)

/-! ## The rules over declarations with the constructor's meaning -/

/-- **The fragment rule of the checked reuse over any declaration with the constructor's meaning**
    (`hsig`, `hdecl`): for example the declaration after the RC pass, which adds `dec p0` and the
    header initialisation of the result (no-ops of the λpure semantics). -/
theorem RCFragLV.reuseG {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {ci : CtorInfo} {n fr : Nat} {fd : Decl .impure}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitC ci.cidx n) args m)
    (hsig : SigT Pg (RCB.reuseName ci.cidx n) fd (List.replicate (n + 1) .obj) .obj)
    (hdecl : ∀ vs : List IVal, vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (tokVal n :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0)
    {env : Compiler.Env} {ρ : IEnv} {w : FVarId} {ys O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .fap (RCB.reuseName ci.cidx n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (w :: ys).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (w :: ys) (tokVal n :: vs))
    (hrc : RCVals vs) (hobj : ∀ x ∈ w :: ys, ∃ q, env.vars[x]? = some (q, .obj))
    (hlen : ys.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R Pg call Tx env ρ ((w :: ys) ++ O) V B (.let d k) := by
  have hspec := reuseLitC_callSpecV (R := R) hT8 hT hT16 hTp fi hdec hfree hcall hre hdecl hn hn256
    hci hcn hus hss
  rw [show n + 1 = (List.replicate (n + 1) RTy.obj).length by simp] at hspec
  exact RCFragLV.callV env ρ (w :: ys) O V V' B (fun _ => 0) _ Bk d k _ args (tokVal n :: vs)
    fd (List.replicate (n + 1) .obj) J hval hty hargs hrel hobj hsig
    (fun t ht => (List.mem_replicate.mp ht).2) (by simp [hlen]) hspec ⟨vs, rfl, hrc⟩ hV' hdO hdV
    (by omega) hkeep hJ hk

/-- **The fragment rule of the reset to a token over any declaration with the token's meaning**. -/
theorem RCFragLV.resetG {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {n fr : Nat} {fd : Decl .impure}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.resetTName n)))) args m =
      runFuncCFG T call (fr + 4) (resetTLit n) args m)
    (hsig : SigT Pg (RCB.resetTName n) fd (List.replicate (n + 1) .obj) .obj)
    (hdecl : ∀ v0 : IVal, ∃ kn, callDecl Pg kn (RCB.resetTName n) (v0 :: List.replicate n .erased) =
      .ok (tokVal n))
    (hn : 0 < n) (hn256 : n < 256)
    {env : Compiler.Env} {ρ : IEnv} {x : FVarId} {bs O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {ci : CtorInfo}
    {os : List IVal}
    (hval : d.value = .fap (RCB.resetTName n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (x :: bs).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (x :: bs)
      (.ctor ci os [] :: List.replicate n .erased))
    (hcn : ci.size = n) (hci : ci.cidx < 245)
    (hobj : ∀ y ∈ x :: bs, ∃ q, env.vars[y]? = some (q, .obj))
    (hlen : bs.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R Pg call Tx env ρ ((x :: bs) ++ O) V B (.let d k) := by
  have hspec : CallSpecCV R Pg call (RCB.resetTName n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci : CtorInfo) (os : List IVal), vs = .ctor ci os [] :: List.replicate n .erased ∧
        ci.size = n ∧ ci.cidx < 245) := by
    refine ⟨fun U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has hch hcl hbud hpre => ?_⟩
    rw [hre]
    exact resetTLit_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256
      U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre
  rw [show n + 1 = (List.replicate (n + 1) RTy.obj).length by simp] at hspec
  exact RCFragLV.callV env ρ (x :: bs) O V V' B (fun _ => 0) _ Bk d k _ args
    (.ctor ci os [] :: List.replicate n .erased) fd (List.replicate (n + 1) .obj) J hval hty
    hargs hrel hobj hsig (fun t ht => (List.mem_replicate.mp ht).2) (by simp [hlen])
    hspec ⟨ci, os, rfl, hcn, hci⟩ hV' hdO hdV (by omega) hkeep hJ hk

end PureVeir.Proof
