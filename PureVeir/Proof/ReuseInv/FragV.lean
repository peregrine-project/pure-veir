module

public import PureVeir.Proof.ReuseInv.CallV
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The generalised fragment with calls

* `RCFragLV`: the owned-only `RCFragL` with the call rule `callV` for callees of the generalised
  specification `CallSpecCV` (which may update in place objects held only by them).
* `sim_frag_cntLV`: **The owned-only simulation theorem for it, with the generalised post-condition**
  `CntPostVE`.
* `RCFragL.toLV`: the owned-only derivations are derivations of `RCFragLV`.
* `CntPostVE.noJp`: the result of the post-condition has no join point.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem CntPostVE.noJp {R : RtCtx} [NoKinds R] {M : MemoryState} {Tx : List Nat} {Bk : Nat} {w : IVal}
    {rv : RuntimeValue} {m : MemoryState} (h : CntPostVE R M Tx Bk w rv m) : NoJp w := by
  obtain ⟨U, p, rfl, -, m₀, D, G, -, -, ⟨hr, -⟩, -⟩ := h
  exact RObj.noJp w _ hr

/-- **The generalised fragment with constructors and calls**: the owned-only `RCFragL` with a second call
    rule `callV` for callees with the generalised specification `CallSpecCV`, whose continuation
    forgets the variables `J` (`junkEnv`; they do not occur in it, `NotIn`) and keeps the others
    under `KeepOK`. -/
inductive RCFragLV (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) :
    Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragLV R Pg call Tx env ρ [x] V B (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V) → N ≤ B → (!cc && pp) = false →
      RCFragLV R Pg call Tx env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragLV R Pg call Tx env ρ O V B (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragLV R Pg call Tx env ρ O' V' (B + N) k →
      RCFragLV R Pg call Tx env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V) → d.fvarId ∉ O → d.fvarId ∉ V →
      (∀ r, RCFragLV R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragLV R Pg call Tx env ρ O V B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Os Vs : Nat → List FVarId) (Bs : Nat → Nat) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      RCFragLV R Pg call Tx env ρ O V B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size),
        RCFragLV R Pg call Tx env (ρs j) (Os j) (Vs j) (Bs j) cs.alts[j].getCode) →
      RCFragLV R Pg call Tx env ρ O V B (.cases cs)
  | perm (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragLV R Pg call Tx env ρ O' V B c → RCFragLV R Pg call Tx env ρ O V B c
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V →
      1 ≤ B →
      (∀ r, RCFragLV R Pg call Tx (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragLV R Pg call Tx env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))
  | call (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      CallSpecC R Pg call f ps.length Bf Pre → Pre vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragLV R Pg call Tx env ρ (xs ++ O) V B (.let d k)
  | callV (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (J : List FVarId) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      CallSpecCV R Pg call f ps.length Bf Pre → Pre vs → (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O →
      d.fvarId ∉ V' → Bf vs + Bk ≤ B → KeepOK env ρ J O → (∀ x ∈ J, NotIn x k) →
      (∀ r w, IVal.FirstClass w → RCFragLV R Pg call Tx
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragLV R Pg call Tx env ρ (xs ++ O) V B (.let d k)
  | lit (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V →
      1 ≤ B →
      (∀ r, RCFragLV R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragLV R Pg call Tx env ρ O V B (.let d k)
  | erased (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → 1 ≤ B →
      (∀ r, RCFragLV R Pg call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragLV R Pg call Tx env ρ O V B (.let d k)
  | ctor0 (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      d.fvarId ∉ O → d.fvarId ∉ V → 1 ≤ B →
      (∀ r, RCFragLV R Pg call Tx (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragLV R Pg call Tx env ρ O V B (.let d k)

/-- **Every derivation of the owned-only `RCFragL` is one of `RCFragLV`.** -/
theorem RCFragL.toLV {R : RtCtx} {Pg : IProg} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {B : Nat} {c : Code .impure} (h : RCFragL R Pg call Tx env ρ O V B c) :
    RCFragLV R Pg call Tx env ρ O V B c := by
  induction h with
  | ret => exact .ret _ _ _ _ _ _ _ ‹_› ‹_› ‹_›
  | inc _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 _ ih => exact .inc _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 ih
  | dec _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 _ ih => exact .dec _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 ih
  | oproj _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 _ ih =>
    exact .oproj _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ih
  | cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ _ ih0 ih =>
    exact .cases _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 ih0 ih
  | perm _ _ _ _ _ _ _ h1 _ ih => exact .perm _ _ _ _ _ _ _ h1 ih
  | ctor _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ ih =>
    exact .ctor _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih
  | call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 _ ih =>
    exact .call _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 ih
  | lit _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 _ ih => exact .lit _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ih
  | erased _ _ _ _ _ _ _ h1 h2 h3 h4 h5 _ ih => exact .erased _ _ _ _ _ _ _ h1 h2 h3 h4 h5 ih
  | ctor0 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 _ ih =>
    exact .ctor0 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7 h8 ih

/-- **The owned-only simulation for the fragment with constructors and calls, with the generalised
    post-condition and callees of the generalised specification**: `sim_frag_cntL` for
    `RCFragLV`; the start view `M` is universal, since a `callV` continuation starts from the
    view after the call. The frame lemma of the λpure interpreter needs the builtins to respect
    join-point values (`FrameHyp`, `hPg`). -/
theorem sim_frag_cntLV {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hPg : ∀ x, FrameHyp x Pg) {Tx : List Nat} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragLV R Pg call Tx env ρ O V B c → ∀ M Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostVE R M Tx Bk w rv m) := by
  intro env ρ O V B c hc
  induction hc with
  | ret env ρ V B x q w hq hx hfc =>
    intro M Bk
    exact CTriple.liftU fun U => CTriple.conseq (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        (h.budget (by omega)).toV⟩)
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro M Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTriple.liftU fun U => sim_inc_cnt hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTriple.conseq (ih M Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro M Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTriple.liftU fun U => sim_dec_cnt hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTriple.conseq (ih M Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro M Bk
    refine CTriple.liftU fun U => sim_oproj_cnt hTp hval hty hq hx htag hw hfc hacc hyO hyV fun r =>
      CTriple.conseq (ih r M Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ _ ih0 ih =>
    intro M Bk
    refine CTriple.liftU fun U => sim_cases_cnt hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTriple.conseq (CTriple.frameStatic (code₀ = code₀) (ih0 M Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTriple.conseq (CTriple.falsePre (ih j hj M 0) _) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm env ρ O O' V B c hp _ ih =>
    intro M Bk
    exact CTriple.conseq (ih M Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB _ ih =>
    intro M Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_ctor_cnt hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r M Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | call env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen hspec hpre hV'
      hyO hyV hB _ ih =>
    intro M Bk'
    refine CTriple.liftU fun U => CTriple.conseq (sim_call_cnt (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostVE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV
      (by omega) fun r w hfc => ih r w hfc M Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | callV env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps J hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV hB hkeep hJ _ ih =>
    intro M Bk'
    refine CTriple.liftU fun U => CTriple.conseq (sim_call_cntV (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun M' w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: junkEnv J ρ) k = .ok w') ∧
        CntPostVE R M' Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV'
      hyO hyV (by omega) hkeep fun M' r w hfc => ih r w hfc M' Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, M', hMM, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost.restart hMM⟩
    have hkf' : evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w' :=
      evalCode_junk hPg kf [(d.fvarId, w)] ρ w' hpost.noJp J hJ hkf
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf' (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit env ρ O V B d k n hval hn hty hyO hyV hB _ ih =>
    intro M Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_boxLet_cnt (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r M Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased env ρ O V B d k hval hty hyO hyV hB _ ih =>
    intro M Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_boxLet_cnt (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r M Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hB _ ih =>
    intro M Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_ctor0_cnt hval hty hsz h0 hc hyO hyV (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r M Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hs0 : ci.size = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1.1
    have hnil : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci [] []) := by
      rw [hval]
      simp [evalLet, argVals, hnil, hs0]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'

end PureVeir.Proof
