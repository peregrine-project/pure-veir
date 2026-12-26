module

public import PureVeir.Proof.ReuseInv.ReuseC
public import PureVeir.Proof.ReuseInv.FragV

/-!
# The checked reuse in the generalised fragment

* `reuseDeclV ci n`: a λpure declaration of `_rcb_reuse.t.n` whose body is the constructor of its
  fields, `let r := ctor_ci p1 … pn; return r` (the token `p0` is not read);
  `callDecl_reuseDeclV`: it returns `.ctor ci vs []` for every token value.
* `reuseLitC_callSpecV_decl`: with this declaration the checked reuse `reuseLitC` is a callee of
  the generalised specification `CallSpecCV` (`reuseLitC_callSpecV`).
* `RCFragLV.reuse`: **the fragment rule of the checked reuse** in `RCFragLV`, the `callV` rule
  for `let d := _rcb_reuse.t.n w ys; k` with the token `w` related to `tokVal n`.

The declarations that `RCB.rrProg` adds for `_rcb_reuse.t.n` have the body `return p0`
(`RCB.rrDecl`), not `reuseDeclV`; the pass emits `reuseFn` (without the count check), not
`reuseLitC`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The λpure declaration of the checked reuse -/

/-- A parameter bound after `ps` is found below them. -/
theorem find?_bindParams_notMem {q : FVarId} : ∀ (ρ : IEnv) (qs : List FVarId) (vs : List IVal),
    q ∉ qs → IEnv.find? (bindParams ρ qs vs) q = IEnv.find? ρ q
  | _, [], _, _ => rfl
  | ρ, q' :: qs, [], _ => by simp [bindParams]
  | ρ, q' :: qs, v :: vs, hq => by
    rw [List.mem_cons, not_or] at hq
    rw [bindParams_cons, find?_bindParams_notMem _ qs vs hq.2, IEnv.find?_cons]
    have : (q' == q) = false := by simpa using Ne.symm hq.1
    rw [this]; rfl

/-- The arguments `qs` of distinct bound parameters evaluate to their values. -/
theorem argVals_bindParams (ρ : IEnv) : ∀ (qs : List FVarId) (vs : List IVal), qs.Nodup →
    qs.length = vs.length →
    (qs.map fun q => Arg.fvar q).mapM (argVal (bindParams ρ qs vs)) = Res.ok vs
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | q :: qs, v :: vs, hnd, hl => by
    rw [List.nodup_cons] at hnd
    have ih := argVals_bindParams ((q, v) :: ρ) qs vs hnd.2 (by simpa using hl)
    rw [bindParams_cons, List.map_cons, List.mapM_cons]
    have hq : argVal (bindParams ((q, v) :: ρ) qs vs) (.fvar q) = .ok v := by
      simp only [argVal, find?_bindParams_notMem _ _ vs hnd.1, IEnv.find?_cons, beq_self_eq_true,
        ite_true, Res.ofOption]
    rw [hq, ih]; rfl

/-- The parameter names of `_rcb_reuse.t.n`. -/
def reuseParam (t n i : Nat) : FVarId := ⟨.num (RCB.reuseName t n ++ `p) i⟩

theorem reuseParam_inj {t n i j : Nat} (h : reuseParam t n i = reuseParam t n j) : i = j := by
  simp only [reuseParam, FVarId.mk.injEq] at h
  exact (Name.num.inj h).2

/-- **The λpure declaration of the checked reuse** `_rcb_reuse.t.n` for the constructor `ci`
    (`t = ci.cidx`): `n + 1` object parameters `p0 … pn` and the body
    `let r := ctor_ci p1 … pn; return r`; the token `p0` is not read. -/
def reuseDeclV (ci : CtorInfo) (n : Nat) : Decl .impure :=
  let f := RCB.reuseName ci.cidx n
  let ps : Array (Param .impure) := ((List.range (n + 1)).map fun i =>
    ({ fvarId := reuseParam ci.cidx n i, binderName := `p, type := RCB.objTy, borrow := false } :
      Param .impure)).toArray
  let r : FVarId := ⟨Name.mkStr f "r"⟩
  let args : Array (Arg .impure) :=
    (((List.range n).map fun i => reuseParam ci.cidx n (i + 1)).map fun q => Arg.fvar q).toArray
  let ld : LetDecl .impure :=
    { fvarId := r, binderName := `r, type := RCB.objTy, value := LetValue.ctor ci args }
  { name := f, levelParams := [], type := RCB.objTy, params := ps, safe := true,
    inlineAttr? := none, value := .code (.let ld (.return r)) }

/-- **The λpure declaration of the checked reuse returns the constructor of its fields**, for
    every token value. -/
theorem callDecl_reuseDeclV {Pg : IProg} {ci : CtorInfo} {n : Nat}
    (hd : Pg.decl? (RCB.reuseName ci.cidx n) = some (reuseDeclV ci n)) (hcn : ci.size = n)
    (v0 : IVal) (vs : List IVal) (hvl : vs.length = n) :
    callDecl Pg 3 (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []) := by
  let qs : List FVarId := (List.range n).map fun i => reuseParam ci.cidx n (i + 1)
  have hps : declParams (reuseDeclV ci n) = reuseParam ci.cidx n 0 :: qs := by
    simp only [declParams, reuseDeclV, List.toList_toArray, List.map_map, qs]
    rw [List.range_succ_eq_map]
    simp [Function.comp_def]
  have hnd : qs.Nodup := by
    refine List.Pairwise.map _ (fun i j hij h => hij ?_) List.nodup_range
    have := reuseParam_inj h; omega
  have hql : qs.length = vs.length := by simp [qs, hvl]
  have hav := argVals_bindParams [(reuseParam ci.cidx n 0, v0)] qs vs hnd hql
  simp only [callDecl, hd]
  rw [hps]
  simp only [reuseDeclV, List.size_toArray, List.length_map, List.length_range, List.length_cons, hvl,
    beq_self_eq_true, ite_true, bindParams_cons]
  simp only [qs] at hav ⊢
  simp only [evalCode, evalLet, argVals, hav, bind, Res.bind,
    hvl, hcn, beq_self_eq_true, ite_true, IEnv.find?_cons, Res.ofOption]

/-- The signature of `reuseDeclV ci n`: `n + 1` object parameters and an object result. -/
theorem sigT_reuseDeclV {Pg : IProg} {ci : CtorInfo} {n : Nat}
    (hd : Pg.decl? (RCB.reuseName ci.cidx n) = some (reuseDeclV ci n)) :
    SigT Pg (RCB.reuseName ci.cidx n) (reuseDeclV ci n) (List.replicate (n + 1) .obj) .obj := by
  have key : ∀ l : List Nat, (l.map fun i =>
      ({ fvarId := reuseParam ci.cidx n i, binderName := `p, type := RCB.objTy, borrow := false } :
        Param .impure)).mapM (fun p => rtyOf p.type) = .ok (List.replicate l.length .obj) := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.map_cons, List.mapM_cons, ih]
      rfl
  refine ⟨hd, ⟨_, rfl⟩, ?_, rfl⟩
  have := key (List.range (n + 1))
  rw [List.length_range] at this
  simpa only [reuseDeclV, List.toList_toArray] using this

/-- **The checked reuse with its λpure declaration is a callee of `CallSpecCV`**
    (`reuseLitC_callSpecV` with `callDecl_reuseDeclV`). -/
theorem reuseLitC_callSpecV_decl {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {ci : CtorInfo} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitC ci.cidx n) args m)
    (hd : Pg.decl? (RCB.reuseName ci.cidx n) = some (reuseDeclV ci n))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ vs', vs = tokVal n :: vs' ∧ RCVals vs') :=
  reuseLitC_callSpecV hT8 hT hT16 hTp fi hdec hfree hcall hre
    (fun vs hvl => ⟨3, callDecl_reuseDeclV hd hcn _ vs hvl⟩) hn hn256 hci hcn hus hss

/-- **The fragment rule of the checked reuse** `let d := _rcb_reuse.t.n w ys; k` (the `callV` rule
    with `reuseLitC_callSpecV_decl`): the token `w`, related to `tokVal n`, and the fields `ys`
    are consumed; the result is the constructor of the fields. -/
theorem RCFragLV.reuse {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg : IProg} {Tx : List Nat} {ci : CtorInfo} {n fr : Nat}
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) (reuseLitC ci.cidx n) args m)
    (hd : Pg.decl? (RCB.reuseName ci.cidx n) = some (reuseDeclV ci n))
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
  have hspec := reuseLitC_callSpecV_decl (R := R) hT8 hT hT16 hTp fi hdec hfree hcall hre hd hn hn256
    hci hcn hus hss
  rw [show n + 1 = (List.replicate (n + 1) RTy.obj).length by simp] at hspec
  exact RCFragLV.callV env ρ (w :: ys) O V V' B (fun _ => 0) _ Bk d k _ args (tokVal n :: vs)
    (reuseDeclV ci n) (List.replicate (n + 1) .obj) J hval hty hargs hrel hobj (sigT_reuseDeclV hd)
    (fun t ht => (List.mem_replicate.mp ht).2) (by simp [hlen]) hspec ⟨vs, rfl, hrc⟩ hV' hdO hdV
    (by omega) hkeep hJ hk

end PureVeir.Proof
