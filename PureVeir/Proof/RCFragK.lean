module

public import PureVeir.Proof.RCCtorRule
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The fragment with constructors under the counted heap

* `RCFragK`: the fragment `RCFragC` (return, `inc`, `dec`, projections, `cases`, permutations)
  extended by constructors with object fields followed by the pass's init store
  (`sim_ctor_cnt`).
* `sim_frag_cntK`: the ownership simulation under the counted heap for `RCFragK`.
* `compileDecl_cntK_correct`: the per-declaration theorem for a body in `RCFragK`.
* `rcCode_ctor`, `sim_rcCode_ctor`: the pass's output for `let y := ctor x; return y` (with `x`
  owned) is in `RCFragK`, and the simulation applies to it.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The fragment with constructors**: `RCFragC` and `let y := ctor i xs; RC.mkInit y w; k` with
    object fields `xs` (at least one, no scalar fields) owned, each occurrence holding one
    reference that moves into the new object; `y` owned after the store; one unit of the budget
    used. -/
inductive RCFragK (R : RtCtx) (Tx : List Nat) :
    Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragK R Tx env ρ [x] V B (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V) → N ≤ B → (!cc && pp) = false →
      RCFragK R Tx env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragK R Tx env ρ O V B (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragK R Tx env ρ O' V' (B + N) k →
      RCFragK R Tx env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V) → d.fvarId ∉ O → d.fvarId ∉ V →
      (∀ r, RCFragK R Tx { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragK R Tx env ρ O V B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V) →
      (∀ (j : Nat) (h : j < cs.alts.size), RCFragK R Tx env ρ O V B cs.alts[j].getCode) →
      RCFragK R Tx env ρ O V B (.cases cs)
  | perm (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragK R Tx env ρ O' V B c → RCFragK R Tx env ρ O V B c
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V →
      1 ≤ B →
      (∀ r, RCFragK R Tx (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragK R Tx env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))

/-- The arguments of a constructor, object variables bound in `ρ`, evaluate to their values. -/
theorem argVals_fvars {ρ : IEnv} {P : IVal → Prop} :
    ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v ∧ P v) xs vs →
      (xs.map Arg.fvar).mapM (argVal ρ) = .ok vs := by
  intro xs vs h
  induction h with
  | nil => rfl
  | cons hr _ ih =>
    simp only [List.map_cons, List.mapM_cons, argVal, hr.1, Res.ofOption, ih]
    rfl

/-- **The ownership simulation under the counted heap for the fragment with constructors**: from a
    state with the invariant, the compiled code returns an address related on the view to the
    λpure result, holding one reference, with the callers' references `Tx` and the counting
    invariant; the new objects are counted from their allocation. -/
theorem sim_frag_cntK {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {M : MemoryState} :
    ∀ {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragK R Tx env ρ O V B c → ∀ Bk,
      CTriple ctx T call (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro env ρ O V B c hc
  induction hc with
  | ret env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTriple.liftU fun U => CTriple.conseq (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTriple.liftU fun U => sim_inc_cnt hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTriple.liftU fun U => sim_dec_cnt hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_oproj_cnt hTp hval hty hq hx htag hw hfc hacc hyO hyV fun r =>
      CTriple.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih =>
    intro Bk
    refine CTriple.liftU fun U => sim_cases_cnt hT8 hq hx hw halt hacc fun j hj =>
      CTriple.conseq (CTriple.frameStatic (cs.alts[j].getCode = code₀) (ih j hj Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
    rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, he⟩
    rw [he] at hkf
    exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
  | perm env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTriple.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftU fun U => sim_ctor_cnt hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf

/-- **A declaration of the fragment with constructors under the counted heap**: as
    `compileDecl_cnt_correct`, with the body in `RCFragK` (allocation by `pg_alloc`). -/
theorem compileDecl_cntK_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal}
    (hF : ∀ k, RCFragK R Tx { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (declParams d) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k _ => sim_frag_cntK (ctx := declFnCtx Pg d tys N) hT8 hT hT16 hTp fi hinc hdec hfree hcall rfl
      (hF k) Bk)
    hlen hlenA has hv hinv hgl hrel hch hcl hb f

/-! ## The pass's output for a constructor -/

/-- **The pass's output for a constructor** with one owned field (the route with counted headers,
    `Ctx.init`): `rcCode` turns `let y := ctor x; return y` into
    `let y := ctor x; RC.mkInit y w; return y`, `w` the counted header word. -/
theorem rcCode_ctor (C : RC.Ctx) (hjps : C.jps = []) (hinit : C.init = true) {x : FVarId}
    {d : LetDecl .impure} {ci : CtorInfo} (hval : d.value = .ctor ci #[.fvar x])
    (hyx : d.fvarId ≠ x) (hx : C.isObj x = true) (hy : C.isObj d.fvarId = true) (hsz : ci.size = 1) :
    RC.rcCode C [x] (.let d (.return d.fvarId)) =
      .let d (RC.mkInit d.fvarId (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize))
        (.return d.fvarId)) := by
  have hxy : (x == d.fvarId) = false := by simpa using Ne.symm hyx
  have hyx' : (d.fvarId == x) = false := by simpa using hyx
  have hed : [x].eraseDups = [x] := rfl
  have hfv : RC.fv C.jpFV (Code.return d.fvarId) = [d.fvarId] := by rw [RC.fv]
  simp [RC.rcCode, RC.live, RC.fv, RC.consumed, RC.ownedArgs, RC.settle, RC.decs, RC.incs,
    RC.count, hval, hy, hx, hxy, hyx', RC.mkInc, RC.mkDec, List.filter, List.countP, List.countP.go,
    RC.initAfter, RC.initHdr, hinit, hsz, List.zipIdx, hed, hfv]

/-- **`RCFragK` is inhabited by the pass's output for a constructor** with one owned field. -/
theorem rcFragK_ctor {R : RtCtx} {Tx : List Nat} {env : Compiler.Env} {ρ : IEnv} {x : FVarId}
    {q : String} {d : LetDecl .impure} {ci : CtorInfo} {v : IVal}
    (hval : d.value = .ctor ci #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (hyx : d.fvarId ≠ x) (hsz : ci.size = 1) (htag : ci.cidx < 245) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) {B : Nat} (hB : 1 ≤ B) :
    RCFragK R Tx env ρ [x] [] B (.let d (RC.mkInit d.fvarId
      (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) (.return d.fvarId))) := by
  have h := RCFragK.ctor (R := R) (Tx := Tx) env ρ [x] [] [] B d (.return d.fvarId) ci #[.fvar x] [v]
    hval hty rfl (.cons ⟨hx, hfc⟩ .nil) (fun y hy => by
      rw [List.mem_singleton] at hy; subst hy; exact ⟨q, hq⟩) (by simp [hsz]) htag (by omega)
    (by omega) hus hss (by simp) (by simp) hB (fun r =>
      .ret _ _ _ _ d.fvarId r (.ctor ci [v] []) (by simp [ctorEnv]) (by simp [IEnv.find?_cons]) trivial)
  simpa using h

/-- **The ownership simulation applies to the pass's output for a constructor** with one owned
    field: the compiled code of `rcCode C [x] (let y := ctor x; return y)` allocates the object,
    stores its counted header (count `1`), and returns its address, which holds the one reference;
    the reference of `x` is now the object's field. -/
theorem sim_rcCode_ctor {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {M : MemoryState}
    (C : RC.Ctx) (hjps : C.jps = []) (hinit : C.init = true) {env : Compiler.Env} {ρ : IEnv}
    {x : FVarId} {q : String} {d : LetDecl .impure} {ci : CtorInfo} {v : IVal}
    (hval : d.value = .ctor ci #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hxo : C.isObj x = true) (hy : C.isObj d.fvarId = true)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some v) (hfc : IVal.FirstClass v)
    (hyx : d.fvarId ≠ x) (hsz : ci.size = 1) (htag : ci.cidx < 245) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) {B : Nat} (hB : 1 ≤ B) :
    CTriple ctx T call (genCode env (RC.rcCode C [x] (.let d (.return d.fvarId))))
      (CntPreE R M env ρ [x] [] Tx B)
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (RC.rcCode C [x] (.let d (.return d.fvarId))) =
        .ok w) ∧ CntPostE R M Tx 0 w rv m) := by
  rw [rcCode_ctor C hjps hinit hval hyx hxo hy hsz]
  exact sim_frag_cntK hT8 hT hT16 hTp fi hinc hdec hfree hcall hret
    (rcFragK_ctor hval hty hq hx hfc hyx hsz htag hus hss hB) 0

end PureVeir.Proof
