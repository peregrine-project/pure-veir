module

public import PureVeir.Proof.RCBorrowYRules1
public import PureVeir.Proof.RCBorrowYRules2
public import PureVeir.Proof.RCBorrowYRules3
public import PureVeir.Proof.RCBorrowKnot
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The counted simulation with borrowed parameters kept throughout

`RCFragY R Pg call Tx Yv`: the owned-only fragment `RCFragL` (with borrowed calls, `RCFragB`) where the
borrowed parameters `Yv` of the declaration are accessible throughout the body: a borrowed
parameter is a reference that the caller keeps alive (its address is a box or among the callers'
references `Tx`, counted by the caller's frame), so `dec` and calls of the callee keep it, and a
call may pass it on to a borrowed parameter. `sim_frag_cntY` (the rules `sim_*_cntY` of
`RCBorrowYRules1`–`3`), `compileDecl_cntY_correct`, `callSpecCBY_of_decl`, and the knot
(`callSpecCBY_knot`, `compileDecl_knotY_correct`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem listRel_mem_right' {α β : Type} {r : α → β → Prop} {xs : List α} {as : List β}
    (h : ListRel r xs as) {x : α} (hx : x ∈ xs) : ∃ a ∈ as, r x a := by
  induction h with
  | nil => cases hx
  | cons hr _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨a, ha, h⟩ := ih hx; exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

variable {ctx : FnCtx}

theorem CTriple.liftUY {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTriple ctx T call g (CntPreY R M U env ρ O V Yv Tx B) Q) :
    CTriple ctx T call g (CntPreYE R M env ρ O V Yv Tx B) Q :=
  CTriple.of_forall (ι := List CEnt) (Pi := fun U => CntPreY R M U env ρ O V Yv Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

/-- **The fragment with borrowed variables `Yv`**: `RCFragB` where the borrowed variables (the
    borrowed parameters of the declaration) are accessible throughout: `dec` and calls keep them
    (their addresses are boxes or references that the callers keep), a call may pass them to
    borrowed parameters, and no `let` rebinds them. -/
inductive RCFragY (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (Yv : List FVarId) :
    Compiler.Env → IEnv → List FVarId → List FVarId → Nat → Code .impure → Prop
  | ret (env : Compiler.Env) (ρ : IEnv) (V : List FVarId) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) : env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      RCFragY R Pg call Tx Yv env ρ [x] V B (.return x)
  | inc (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → N ≤ B → (!cc && pp) = false →
      RCFragY R Pg call Tx Yv env ρ (List.replicate N x ++ O) V (B - N) k →
      RCFragY R Pg call Tx Yv env ρ O V B (.inc x N cc pp k h)
  | dec (env : Compiler.Env) (ρ : IEnv) (O' V V' : List FVarId) (B : Nat) (x : FVarId) (N : Nat)
      (cc pp : Bool) (o : Option Nat) (k : Code .impure) (h : Purity.impure = .impure) (q : String) :
      env.vars[x]? = some (q, .obj) → (∀ y ∈ V', y ∈ O') → RCFragY R Pg call Tx Yv env ρ O' V' (B + N) k →
      RCFragY R Pg call Tx Yv env ρ (List.replicate N x ++ O') V B (.dec x N cc pp o k h)
  | oproj (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      (x ∈ O ∨ x ∈ V ∨ x ∈ Yv) → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      (∀ r, RCFragY R Pg call Tx Yv { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) O (d.fvarId :: V) B k) →
      RCFragY R Pg call Tx Yv env ρ O V B (.let d k)
  | cases (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Os Vs : Nat → List FVarId) (Bs : Nat → Nat) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ → (cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv) →
      RCFragY R Pg call Tx Yv env ρ O V B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size),
        RCFragY R Pg call Tx Yv env (ρs j) (Os j) (Vs j) (Bs j) cs.alts[j].getCode) →
      RCFragY R Pg call Tx Yv env ρ O V B (.cases cs)
  | perm (env : Compiler.Env) (ρ : IEnv) (O O' V : List FVarId) (B : Nat) (c : Code .impure) :
      O.Perm O' → RCFragY R Pg call Tx Yv env ρ O' V B c → RCFragY R Pg call Tx Yv env ρ O V B c
  | ctor (env : Compiler.Env) (ρ : IEnv) (xs O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      1 ≤ B →
      (∀ r, RCFragY R Pg call Tx Yv (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragY R Pg call Tx Yv env ρ (xs ++ O) V B (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k))
  | callB (env : Compiler.Env) (ρ : IEnv) (xs O V V' : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (vs : List IVal) (fd : Decl .impure) (ps : List RTy) (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs → (∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) →
      (∀ y ∈ V', y ∈ O) → d.fvarId ∉ O → d.fvarId ∉ V' → d.fvarId ∉ Yv →
      Bf vs + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → RCFragY R Pg call Tx Yv
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Bk k) →
      RCFragY R Pg call Tx Yv env ρ (selT fl xs ++ O) V B (.let d k)
  | lit (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V →
      d.fvarId ∉ Yv →
      1 ≤ B →
      (∀ r, RCFragY R Pg call Tx Yv { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragY R Pg call Tx Yv env ρ O V B (.let d k)
  | erased (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv →
      1 ≤ B →
      (∀ r, RCFragY R Pg call Tx Yv { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (d.fvarId :: O) V (B - 1) k) →
      RCFragY R Pg call Tx Yv env ρ O V B (.let d k)
  | ctor0 (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      d.fvarId ∉ O → d.fvarId ∉ V → d.fvarId ∉ Yv → 1 ≤ B →
      (∀ r, RCFragY R Pg call Tx Yv (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (d.fvarId :: O) V (B - 1) k) →
      RCFragY R Pg call Tx Yv env ρ O V B (.let d k)



/-- **The ownership simulation under the counted heap for the fragment with borrowed variables**:
    as `sim_frag_cntB`, with the borrowed variables `Yv` accessible throughout (the rules
    `sim_*_cntY`). -/
theorem sim_frag_cntY {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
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
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro env ρ O V B c hc
  induction hc with
  | ret env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTriple.liftUY fun U => CTriple.conseq (sim_ret_cntY (U := U) (V := V) (Yv := Yv) (B := B + Bk) hret hq hx hfc)
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTriple.liftUY fun U => sim_inc_cntY hT fi hinc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTriple.liftUY fun U => sim_dec_cntY hT8 hT hT16 hTp fi hdec hfree (V := V) hq hV' ?_
    rw [e]
    refine CTriple.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    intro Bk
    refine CTriple.liftUY fun U => sim_oproj_cntY hTp hval hty hq hx htag hw hfc hacc hyO hyV hyY fun r =>
      CTriple.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs hq hx hw halt hacc _ _ ih0 ih =>
    intro Bk
    refine CTriple.liftUY fun U => sim_cases_cntY hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTriple.conseq (CTriple.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTriple.conseq (CTriple.falsePre (ih j hj 0) _) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTriple.conseq (ih Bk) (fun _ _ _ _ ⟨U, h⟩ => ⟨U, h.perm hp⟩) (fun _ _ h => h)
  | ctor env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftUY fun U => sim_ctor_cntY hcall hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV hyY (by omega : 1 ≤ B + Bk) fun r => ?_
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
  | callB env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hfl
      hspec hpre hbor hV' hyO hyV hyY hB _ ih =>
    intro Bk'
    refine CTriple.liftUY fun U => CTriple.conseq (sim_callB_cntY (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hfl hspec hpre
      hbor hyY hV' hyO hyV (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit env ρ O V B d k n hval hn hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftUY fun U => sim_boxLet_cntY (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased env ρ O V B d k hval hty hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftUY fun U => sim_boxLet_cntY (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV hyY (by omega) fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hyY hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTriple.liftUY fun U => sim_ctor0_cntY hval hty hsz h0 hc hyO hyV hyY (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTriple.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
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



/-- **A declaration with borrowed parameters under the counted heap from a simulation of its
    body** (the owned-only `compileDecl_cnt_of` with the flags `fl`): the owned parameters
    (`selT fl (declParams d)`) hold the references of their arguments (`selT fl as`), the borrowed
    ones (`selF fl (declParams d)`) are accessible variables whose arguments are boxes or among the
    caller's references `Tx`; the counted heap `CHeap U m G (selT fl as ++ Tx)`. The function
    returns an address related to the λpure result on a view, holding one reference, with the
    counting invariant for the references `Tx`. -/
theorem compileDecl_cntY_of {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B Bk : Nat} {vs : List IVal} {fl : List Bool}
    (hC : ∀ k (M : MemoryState), CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreYE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] (selF fl (declParams d)) Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    (hb : total G (selT fl as ++ Tx) + B < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  let ps := tys
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := RTy.obj, loop := none, applyN := N }
  let args : List RuntimeValue := as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hargs : args.length = d.params.size := by simp [args, hlenA]
  have hrelv : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m₀ tys[j] vs[j] args[j] := by
    intro j h1 h2 h3
    rw [hobj _ (List.getElem_mem h3)]
    have h2' : j < as.length := by simpa [args] using h2
    have ha : args[j] = .addr (.val ⟨UInt64.ofNat as[j]⟩) := by simp [args]
    rw [ha]
    change RObj R m₀ vs[j] (UInt64.ofNat as[j]).toNat
    have e : (UInt64.ofNat as[j]).toNat = as[j] :=
      UInt64.toNat_ofNat_of_lt (show as[j] < 2 ^ 64 from has _ (List.getElem_mem h2'))
    rw [e]; exact hrel j h1 h2'
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m₀) (tys := tys) hlen hargs htl
    hrelv 0
  obtain ⟨regs0', hb0', hr0⟩ := bindArgs_names d.params.size 0 (tys.map RTy.mty) args (by simp [htl])
    hargs
  rw [hb0] at hb0'
  cases hb0'
  have hO := varAddr_params (regs := regs0) htl hobj hnd hlenA has hr0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R m₀ Tx Bk w rv m') := by
    refine CTriple.bindS (S := fun names => ∃ k, names = (List.range' k d.params.size).map (nm "x"))
      (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun fs ms a fs' ms' h => by
        rw [mapM_fresh_run (ctx := ctx) "x" ps fs ms] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨fs.next, by rw [← h.1.1, show ps.length = d.params.size from htl]⟩)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names hS => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · obtain ⟨k, rfl⟩ := hS
      refine CTriple.conseq (hC k m₀) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, ⟨by simpa using hnb0, selT fl as, selF fl as ++ [], listRel_selT fl hO,
        by rw [List.append_nil, List.append_nil]; exact listRel_selF fl hO,
        m₀, D, G, hv.depth _, hinv, ⟨hvs0, Extends.refl _, hgl⟩,
        hch.frame (DFrame.depth [] m _) (by simp) (by simp), hcl, hb, fun p hp => ?_⟩, ?_⟩
      · rw [List.append_nil] at hp
        rcases hbor p hp with h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))
      · intro y hy
        obtain ⟨a, ha, hya⟩ := listRel_mem_right' (listRel_selF fl hO) hy
        exact ⟨a, hya, hbor a ha⟩
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
    rfl
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip
      (tys.map RTy.mty) := by
    simp only [params, ps, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ f
  have hb0'' : bindArgs params (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) =
      some regs0 := by rw [hparams]; exact hb0
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, hb0''] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  refine hs0.bind fun s hs => ?_
  obtain ⟨w, hev, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl', hb', -⟩ := hs
  refine OkOrFail.ok ⟨w, hev, s.1, rfl, U', p, hp, hplt, m₀'.popFrame m.depth, D', G', hv'.popFrame _,
    heapInv_popFrame hinv' _, ⟨Rv_mono_ext (extends_popFrame _ _) hrw, hext.trans (extends_popFrame _ _)⟩,
    hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb', fun _ h => by cases h⟩

/-- **A declaration with borrowed parameters of the fragment under the counted heap**: as the owned-only
    `compileDecl_cntL_correct`, with the flags `fl` of its parameters: the owned ones hold the
    references of their arguments, the borrowed arguments are boxes or among the caller's
    references `Tx` and stay with the caller; the body in `RCFragY` with the owned parameters
    owned and the borrowed ones accessible. -/
theorem compileDecl_cntY_correct {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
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
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal} {fl : List Bool}
    (hF : ∀ k, RCFragY R Pg call Tx (selF fl (declParams d)) { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cntY_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k _ => sim_frag_cntY (ctx := declFnCtx Pg d tys N) hT8 hT hT16 hTp fi hinc hdec hfree hcall rfl rfl rfl
      (hF k) Bk)
    hlen hlenA has hv hinv hgl hrel hbor hch hcl hb f

/-- **`CallSpecCB` from the declaration theorem**: a declaration `f` with code (object parameters,
    distinct, no self tail call) and parameter flags `fl`, compiled by `compileDecl` to `fn` and called
    through an oracle that runs `fn`, whose body is in `RCFragY` (owned parameters owned, borrowed
    ones accessible) with budget `Bf vs` for every input `vs` with `Pre vs`, satisfies `CallSpecCB`
    with the flags `fl`. -/
theorem callSpecCBY_of_decl {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragY R Pg call Tx (selF fl (declParams fd)) { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs) body) :
    CallSpecCB R Pg call' f fl Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hbor hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntY_correct hT8 hT hT16 hTp fi hinc hdec hfree hcall hbody htys hobj hr hself hnd hc
    (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) (by omega) has hv hinv hgl hrel hbor
    hch hcl hbud fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-! ## The knot -/

/-- **The knot for a recursive declaration under the counted heap**: a declaration `f` with code
    (object parameters, distinct, no self tail call), compiled by `compileDecl` to `fn`, listed in
    `fns` with its fuel, whose body is in `RCFragY` with budget `Bf vs` for every input `vs` with
    `Pre vs` and every
    oracle that satisfies `f`'s specification (so the derivation may call `f`), satisfies its
    specification `CallSpecC` at every level of the knot. -/
theorem callSpecCBY_knot [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragY R Pg c Tx (selF fl (declParams fd)) { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs)
        body) :
    ∀ n, CallSpecCB R Pg (knotRC T fi fns n) f fl Bf Pre := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCBY_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) hfl (hF _ ih)

/-- **A recursive declaration under the counted heap, at every level of the knot**: the function
    that `compileDecl` emits, run with level `n` of the knot (its recursive calls answered by level
    `n - 1`, the runtime functions by level `n` itself), on arguments each holding one reference,
    returns an address related to the λpure result holding one reference, with the counting
    invariant for the caller's references (as `compileDecl_cntY_correct`). -/
theorem compileDecl_knotY_correct [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {fl : List Bool} (hfl : fl.length = fd.params.size)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecCB R Pg c f fl Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragY R Pg c Tx (selF fl (declParams fd)) { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (selT fl (declParams fd)) [] (Bf vs)
        body)
    (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = fd.params.size) (hlenA : as.length = fd.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, a % 2 = 1 ∨ a ∈ Tx)
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    {Bk : Nat} (hb : total G (selT fl as ++ Tx) + (Bf vs + Bk) < 2 ^ 32) (hpre : Pre vs) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  exact compileDecl_cntY_correct (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hbody htys
    hobj hr hself hnd hc
    (hF _ (callSpecCBY_knot hT8 hT hT16 hTp fi hd hbody htys hobj hr hself hnd hc fns hf hn1 hn2 hn3 hn4 hfl hF n)
      Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hbor hch hcl hb f'

/-- A declaration of a group `gs` of (mutually) recursive declarations for the knot: compiled by
    `compileDecl` to a function listed in `fns`, its symbol not a runtime symbol, its parameter flags `fls g`,
    and its body in `RCFragY` with budget `Bf g vs` for every input `vs` with `Pre g vs` and every
    oracle that satisfies the
    specifications of the whole group. -/
def KnotDeclY (T : MTy → TypeAttr) (R : RtCtx) (Pg : IProg) (N : Bool)
    (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (fls : Name → List Bool)
    (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop) (g : Name) : Prop :=
  ∃ (fd : Decl .impure) (fn : MFunc) (body : Code .impure) (tys : List RTy) (ms ms' : ModState)
    (fuel : Nat),
    Pg.decl? g = some fd ∧ fd.value = .code body ∧
    fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf fd.type = .ok .obj ∧ hasSelfTail fd.name body = false ∧ (declParams fd).Nodup ∧
    Compiler.compileDecl Pg ms fd N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    (fls g).length = fd.params.size ∧
    ∀ c : CallOracle, (∀ g' ∈ gs, CallSpecCB R Pg c g' (fls g') (Bf g') (Pre g')) →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
        (∀ v ∈ vs, IVal.FirstClass v) → Pre g vs → ∀ k,
        RCFragY R Pg c Tx (selF (fls g) (declParams fd)) { vars := foldVars (fd.params.toList.zip
          (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
          (bindParams [] (declParams fd) vs) (selT (fls g) (declParams fd)) [] (Bf g vs) body

/-- **The knot for a group of mutually recursive declarations under the counted heap**: every
    declaration of the group satisfies its specification at every level of the knot. -/
theorem callSpecCBY_knot_group [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} (fns : List (ByteArray × Nat × MFunc)) (gs : List Name)
    (fls : Name → List Bool) (Bf : Name → List IVal → Nat) (Pre : Name → List IVal → Prop)
    (hK : ∀ g ∈ gs, KnotDeclY T R Pg N fns gs fls Bf Pre g) :
    ∀ n, ∀ g ∈ gs, CallSpecCB R Pg (knotRC T fi fns n) g (fls g) (Bf g) (Pre g) := by
  intro n
  induction n with
  | zero =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, -, -, -, -, -, -, -, -, -, hn1, hn2, hn3, hn4, -, -⟩ :=
      hK g hg
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    intro g hg
    obtain ⟨fd, fn, body, tys, ms, ms', fuel, hd, hbody, htys, hobj, hr, hself, hnd, hc, hf, hn1, hn2,
      hn3, hn4, har, hF⟩ := hK g hg
    obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
    exact callSpecCBY_of_decl (call := knotRC T fi fns n) hT8 hT hT16 hTp fi hi hde hfr hal hd hbody htys hobj
      hr hself hnd hc (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) har (hF _ ih)


end PureVeir.Proof
