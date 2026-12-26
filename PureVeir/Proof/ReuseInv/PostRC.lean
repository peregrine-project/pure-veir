module

public import PureVeir.Proof.ReuseInv.ResetTEq
public import PureVeir.Proof.RCBorrowPass

/-!
# The rules for the program of the route with `chk`

The rules `RCFragLV.reuseG` and `RCFragLV.resetG` assume a declaration with the constructor's (the
token's) meaning. For the λpure program of the route with `chk`, `RCB.rrProg … true` followed by
the RC pass `RCB.rcProgB`, these hypotheses hold:

* `callDecl_rcProgB_ctorDeclRR`: after the RC pass, a declaration `ctorDeclRR f ci n` still returns
  the constructor of its fields (the pass inserts only `inc`/`dec`, no-ops of `evalCode`:
  `evalCode_eraseRC_return`, `evalCode_eraseRC_ctor`); `sigT_rcProgB_ctorDeclRR`: its signature;
* `rrProg_decl_resetT`, `rrProg_decl_reuse`: `rrProg … true` adds these declarations for its shapes;
* `RCFragLV.reset_route`, `RCFragLV.reuse_route`: **the two rules over the program of the route**.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- Code whose erasure is `return x` returns the value of `x`, after the inserted `inc`/`dec`. -/
theorem evalCode_eraseRC_return (Q : IProg) (x : FVarId) : ∀ (c : Code .impure),
    RC.eraseRC c = .return x → ∃ N, ∀ (ρ : IEnv) (v : IVal), ρ.find? x = some v →
      evalCode Q N ρ c = .ok v
  | .return y, h => by
    unfold RC.eraseRC at h
    cases h
    exact ⟨1, fun ρ v hv => by simp [evalCode, hv, Res.ofOption]⟩
  | .inc y n c p k hk, h => by
    simp only [RC.eraseRC] at h
    obtain ⟨N, hN⟩ := evalCode_eraseRC_return Q x k h
    exact ⟨N + 1, fun ρ v hv => by simp only [evalCode]; exact hN ρ v hv⟩
  | .dec y n c p o k hk, h => by
    simp only [RC.eraseRC] at h
    obtain ⟨N, hN⟩ := evalCode_eraseRC_return Q x k h
    exact ⟨N + 1, fun ρ v hv => by simp only [evalCode]; exact hN ρ v hv⟩
  | .let d k, h => by simp only [RC.eraseRC] at h; cases h
  | .jp d k, h => by simp only [RC.eraseRC] at h; cases h
  | .jmp j as, h => by unfold RC.eraseRC at h; cases h
  | .cases cs, h => by simp only [RC.eraseRC] at h; cases h
  | .unreach t, h => by unfold RC.eraseRC at h; cases h
  | .uset y i z k hk, h => by simp only [RC.eraseRC] at h; cases h
  | .sset y i o z t k hk, h => by simp only [RC.eraseRC] at h; cases h
  | .oset y i z k hk, h => by unfold RC.eraseRC at h; cases h
  | .setTag y t k hk, h => by unfold RC.eraseRC at h; cases h
  | .del y k hk, h => by unfold RC.eraseRC at h; cases h

/-- Code whose erasure is `let r := ctor_ci args; return r` returns that constructor, after the
    inserted `inc`/`dec`. -/
theorem evalCode_eraseRC_ctor (Q : IProg) (r : FVarId) (bn : Name) (ty : Expr) (ci : CtorInfo)
    (args : Array (Arg .impure)) (ρ : IEnv) (vs : List IVal)
    (hav : argVals ρ args = .ok vs) (hvl : vs.length = ci.size) : ∀ (c : Code .impure),
    RC.eraseRC c = .let { fvarId := r, binderName := bn, type := ty, value := .ctor ci args }
      (.return r) → ∃ N, evalCode Q N ρ c = .ok (.ctor ci vs [])
  | .let d k, h => by
    simp only [RC.eraseRC, Code.let.injEq] at h
    obtain ⟨rfl, hk⟩ := h
    obtain ⟨N, hN⟩ := evalCode_eraseRC_return Q r k hk
    have hf : IEnv.find? ((r, IVal.ctor ci vs []) :: ρ) r = some (.ctor ci vs []) := by
      simp [IEnv.find?_cons]
    have hk' := hN _ _ hf
    cases N with
    | zero => simp [evalCode] at hk'
    | succ m =>
      refine ⟨m + 2, ?_⟩
      simp only [evalCode, evalLet, hav, bind, Res.bind, hvl, beq_self_eq_true, ite_true]
      exact hk'
  | .inc y n c p k hk, h => by
    simp only [RC.eraseRC] at h
    obtain ⟨N, hN⟩ := evalCode_eraseRC_ctor Q r bn ty ci args ρ vs hav hvl k h
    exact ⟨N + 1, by simp only [evalCode]; exact hN⟩
  | .dec y n c p o k hk, h => by
    simp only [RC.eraseRC] at h
    obtain ⟨N, hN⟩ := evalCode_eraseRC_ctor Q r bn ty ci args ρ vs hav hvl k h
    exact ⟨N + 1, by simp only [evalCode]; exact hN⟩
  | .return y, h => by unfold RC.eraseRC at h; cases h
  | .jp d k, h => by simp only [RC.eraseRC] at h; cases h
  | .jmp j as, h => by unfold RC.eraseRC at h; cases h
  | .cases cs, h => by simp only [RC.eraseRC] at h; cases h
  | .unreach t, h => by unfold RC.eraseRC at h; cases h
  | .uset y i z k hk, h => by simp only [RC.eraseRC] at h; cases h
  | .sset y i o z t k hk, h => by simp only [RC.eraseRC] at h; cases h
  | .oset y i z k hk, h => by unfold RC.eraseRC at h; cases h
  | .setTag y t k hk, h => by unfold RC.eraseRC at h; cases h
  | .del y k hk, h => by unfold RC.eraseRC at h; cases h

/-- **After the RC pass, a declaration `ctorDeclRR f ci n` still returns the constructor of its
    fields** (the pass inserts only `inc`/`dec`, `RCBorrowPass.eraseDecl_rcDeclB`). -/
theorem callDecl_rcProgB_ctorDeclRR {P : IProg} {S : RCB.Sig} {init projB : Bool} {f : Name}
    {ci : CtorInfo} {n : Nat} (hd : P.decl? f = some (RCB.ctorDeclRR f ci n)) (hcn : ci.size = n)
    (v0 : IVal) (vs : List IVal) (hvl : vs.length = n) :
    ∃ kn, callDecl (RCB.rcProgB P S init projB) kn f (v0 :: vs) = .ok (.ctor ci vs []) := by
  let d := RCB.ctorDeclRR f ci n
  have hd' : (RCB.rcProgB P S init projB).decl? f = some (RCB.rcDeclB P S d init projB) := by
    simp [RCB.rcProgB, hd, d]
  have hval := RCBorrowPass.eraseDecl_rcDeclB P S d init projB
  obtain ⟨b', hb'⟩ : ∃ b', (RCB.rcDeclB P S d init projB).value = .code b' := by
    unfold RCB.rcDeclB; simp [d, RCB.ctorDeclRR]
  have hpar : (RCB.rcDeclB P S d init projB).params = d.params := by
    unfold RCB.rcDeclB; simp [d, RCB.ctorDeclRR]
  -- the body after the pass erases to the body before
  let r : FVarId := ⟨Name.mkStr (RCB.reuseName ci.cidx n) "r"⟩
  let qs : List FVarId := (List.range n).map fun i => reuseParam ci.cidx n (i + 1)
  let args : Array (Arg .impure) := (qs.map fun q => Arg.fvar q).toArray
  let ldv : LetDecl .impure := { fvarId := r, binderName := `r, type := RCB.objTy, value := .ctor ci args }
  have hbody : d.value = .code (.let ldv (.return r)) := by
    simp only [d, RCB.ctorDeclRR, args, qs, reuseParam, List.map_map, ldv]; rfl
  have herase : RC.eraseRC b' = .let ldv (.return r) := by
    have h1 := congrArg Decl.value hval
    unfold RCPass.eraseDecl at h1
    rw [hb', hbody] at h1
    simp only at h1
    rw [Option.some.inj (congrArg some (DeclValue.code.inj h1))]
    simp only [RC.eraseRC]
    unfold RC.eraseRC; rfl
  -- the parameters
  have hps : declParams (RCB.rcDeclB P S d init projB) = reuseParam ci.cidx n 0 :: qs := by
    unfold declParams
    rw [hpar]
    simp only [d, RCB.ctorDeclRR, List.toList_toArray, List.map_map, qs]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def, reuseParam]
  have hnd : qs.Nodup := by
    refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
    have := reuseParam_inj h; omega
  have hql : qs.length = vs.length := by simp [qs, hvl]
  have hav0 := argVals_bindParams [(reuseParam ci.cidx n 0, v0)] qs vs hnd hql
  have hav : argVals (bindParams [] (declParams (RCB.rcDeclB P S d init projB)) (v0 :: vs)) args =
      .ok vs := by
    rw [hps, bindParams_cons]
    simpa only [argVals, args, List.toList_toArray] using hav0
  obtain ⟨N, hN⟩ := evalCode_eraseRC_ctor (RCB.rcProgB P S init projB) r `r RCB.objTy ci args _ vs
    hav (by omega) b' herase
  refine ⟨N + 1, ?_⟩
  have hsz : ((RCB.rcDeclB P S d init projB).params.size == (v0 :: vs).length) = true := by
    rw [hpar]; simp [d, RCB.ctorDeclRR, hvl]
  simp only [callDecl, hd', hb', hsz, ite_true]
  exact hN

/-- The signature of `ctorDeclRR f ci n` after the RC pass: `n + 1` object parameters, an object
    result. -/
theorem sigT_rcProgB_ctorDeclRR {P : IProg} {S : RCB.Sig} {init projB : Bool} {f : Name}
    {ci : CtorInfo} {n : Nat} (hd : P.decl? f = some (RCB.ctorDeclRR f ci n)) :
    SigT (RCB.rcProgB P S init projB) f (RCB.rcDeclB P S (RCB.ctorDeclRR f ci n) init projB)
      (List.replicate (n + 1) .obj) .obj := by
  have key : ∀ l : List Nat, (l.map fun i =>
      ({ fvarId := ⟨.num (RCB.reuseName ci.cidx n ++ `p) i⟩, binderName := `p, type := RCB.objTy,
          borrow := false } : Param .impure)).mapM (fun p => rtyOf p.type) =
        .ok (List.replicate l.length .obj) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  refine ⟨by simp [RCB.rcProgB, hd], ?_, ?_, ?_⟩
  · unfold RCB.rcDeclB; simp [RCB.ctorDeclRR]
  · have hpar : (RCB.rcDeclB P S (RCB.ctorDeclRR f ci n) init projB).params =
        (RCB.ctorDeclRR f ci n).params := by
      unfold RCB.rcDeclB; simp [RCB.ctorDeclRR]
    rw [hpar]
    have := key (List.range (n + 1))
    rw [List.length_range] at this
    simpa only [RCB.ctorDeclRR, List.toList_toArray] using this
  · unfold RCB.rcDeclB; simp [RCB.ctorDeclRR]; rfl

/-- The hypothesis `hdecl` of `RCFragLV.reuseG` for the program after the RC pass. -/
theorem hdecl_reuse_rcProgB {P : IProg} {S : RCB.Sig} {init projB : Bool} {t n : Nat}
    (hd : P.decl? (RCB.reuseName t n) = some (RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n)) :
    ∀ vs : List IVal, vs.length = n → ∃ kn, callDecl (RCB.rcProgB P S init projB) kn
      (RCB.reuseName (RCB.reuseCI t n).cidx n) (tokVal n :: vs) = .ok (.ctor (RCB.reuseCI t n) vs []) :=
  fun vs hvl => callDecl_rcProgB_ctorDeclRR hd rfl _ vs hvl

/-- The hypothesis `hdecl` of `RCFragLV.resetG` for the program after the RC pass. -/
theorem hdecl_reset_rcProgB {P : IProg} {S : RCB.Sig} {init projB : Bool} {n : Nat}
    (hd : P.decl? (RCB.resetTName n) = some (RCB.ctorDeclRR (RCB.resetTName n) (RCB.tokenCI n) n)) :
    ∀ v0 : IVal, ∃ kn, callDecl (RCB.rcProgB P S init projB) kn (RCB.resetTName n)
      (v0 :: List.replicate n .erased) = .ok (tokVal n) :=
  fun v0 => callDecl_rcProgB_ctorDeclRR hd rfl v0 _ (by simp)

/-- **The declaration that `rrProg … true` adds for a reset shape** (when the input has none of
    that name). -/
theorem rrProg_decl_resetT {P : IProg} {roots : List Name} {n : Nat}
    (hP : P.decl? (RCB.resetTName n) = none) (hs : (n, none) ∈ (RCB.rrProg P roots true).2) :
    (RCB.rrProg P roots true).1.decl? (RCB.resetTName n) =
      some (RCB.ctorDeclRR (RCB.resetTName n) (RCB.tokenCI n) n) := by
  unfold RCB.rrProg at hs ⊢
  simp only [hP, Option.map_none, ite_true] at hs ⊢
  generalize (List.flatMap _ _ : List (Nat × Option Nat)).eraseDups = L at hs ⊢
  rw [List.find?_map]
  have hp : ∀ s : Nat × Option Nat,
      ((match s with
        | (n, none) => RCB.ctorDeclRR (RCB.resetTName n) (RCB.tokenCI n) n
        | (n, some t) => RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n).name ==
          RCB.resetTName n) = true → s = (n, none) := by
    rintro ⟨k, _ | t⟩ h
    · simp [RCB.ctorDeclRR, RCB.resetTName] at h; rw [h]
    · simp [RCB.ctorDeclRR, RCB.resetTName, RCB.reuseName] at h
  cases hf : L.find? _ with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (n, none) hs
    simp [RCB.ctorDeclRR] at this
  | some s =>
    have := List.find?_some hf
    rw [hp s this]
    rfl

/-- **The declaration that `rrProg … true` adds for a reuse shape.** -/
theorem rrProg_decl_reuse {P : IProg} {roots : List Name} {t n : Nat}
    (hP : P.decl? (RCB.reuseName t n) = none) (hs : (n, some t) ∈ (RCB.rrProg P roots true).2) :
    (RCB.rrProg P roots true).1.decl? (RCB.reuseName t n) =
      some (RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n) := by
  unfold RCB.rrProg at hs ⊢
  simp only [hP, Option.map_none, ite_true] at hs ⊢
  generalize (List.flatMap _ _ : List (Nat × Option Nat)).eraseDups = L at hs ⊢
  rw [List.find?_map]
  have hp : ∀ s : Nat × Option Nat,
      ((match s with
        | (n, none) => RCB.ctorDeclRR (RCB.resetTName n) (RCB.tokenCI n) n
        | (n, some t) => RCB.ctorDeclRR (RCB.reuseName t n) (RCB.reuseCI t n) n).name ==
          RCB.reuseName t n) = true → s = (n, some t) := by
    rintro ⟨k, _ | t'⟩ h
    · simp [RCB.ctorDeclRR, RCB.resetTName, RCB.reuseName] at h
    · simp [RCB.ctorDeclRR, RCB.reuseName] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  cases hf : L.find? _ with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (n, some t) hs
    simp [RCB.ctorDeclRR] at this
  | some s =>
    have := List.find?_some hf
    rw [hp s this]
    rfl

/-- **The fragment rule of the reset to a token over the program of the route with `chk`**:
    `RCB.rrProg P roots true` followed by the RC pass, for a reset shape of the pass, when `P` has no
    declaration of that name. -/
theorem RCFragLV.reset_route {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {P : IProg} {roots : List Name} {S : RCB.Sig} {init projB : Bool} {Tx : List Nat}
    {n fr : Nat}
    (hP : P.decl? (RCB.resetTName n) = none) (hs : (n, none) ∈ (RCB.rrProg P roots true).2)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.resetTName n)))) args m =
      runFuncCFG T call (fr + 4) (resetTLit n) args m)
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
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R (RCB.rcProgB (RCB.rrProg P roots true).1 S init projB)
      call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R (RCB.rcProgB (RCB.rrProg P roots true).1 S init projB) call Tx env ρ
      ((x :: bs) ++ O) V B (.let d k) := by
  have hd := rrProg_decl_resetT hP hs
  exact RCFragLV.resetG hT8 hT hT16 hTp fi hdec hfree hcall hre (sigT_rcProgB_ctorDeclRR hd)
    (hdecl_reset_rcProgB hd) hn hn256 hval hty hargs hrel hcn hci hobj hlen hV' hdO hdV hB hkeep hJ hk

/-- **The fragment rule of the checked reuse over the program of the route with `chk`.** -/
theorem RCFragLV.reuse_route {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {P : IProg} {roots : List Name} {S : RCB.Sig} {init projB : Bool} {Tx : List Nat}
    {t n fr : Nat}
    (hP : P.decl? (RCB.reuseName t n) = none) (hs : (n, some t) ∈ (RCB.rrProg P roots true).2)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName t n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitC t n) args m)
    (hn : 0 < n) (hn256 : n < 256) (ht : t < 245)
    {env : Compiler.Env} {ρ : IEnv} {w : FVarId} {ys O V V' J : List FVarId} {B Bk : Nat}
    {d : LetDecl .impure} {k : Code .impure} {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .fap (RCB.reuseName t n) args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = (w :: ys).map Arg.fvar)
    (hrel : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) (w :: ys) (tokVal n :: vs))
    (hrc : RCVals vs) (hobj : ∀ x ∈ w :: ys, ∃ q, env.vars[x]? = some (q, .obj))
    (hlen : ys.length = n) (hV' : ∀ y ∈ V', y ∈ O) (hdO : d.fvarId ∉ O) (hdV : d.fvarId ∉ V')
    (hB : Bk ≤ B) (hkeep : KeepOK env ρ J O) (hJ : ∀ x ∈ J, NotIn x k)
    (hk : ∀ r w, IVal.FirstClass w → RCFragLV R (RCB.rcProgB (RCB.rrProg P roots true).1 S init projB)
      call Tx { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: junkEnv J ρ)
      (d.fvarId :: O) V' Bk k) :
    RCFragLV R (RCB.rcProgB (RCB.rrProg P roots true).1 S init projB) call Tx env ρ
      ((w :: ys) ++ O) V B (.let d k) := by
  have hd := rrProg_decl_reuse hP hs
  exact RCFragLV.reuseG (ci := RCB.reuseCI t n) hT8 hT hT16 hTp fi hdec hfree hcall hre
    (sigT_rcProgB_ctorDeclRR hd) (hdecl_reuse_rcProgB hd) hn hn256 ht rfl rfl rfl hval hty hargs hrel
    hrc hobj hlen hV' hdO hdV hB hkeep hJ hk

end PureVeir.Proof
