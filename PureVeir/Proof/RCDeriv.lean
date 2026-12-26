module

public import PureVeir.Proof.RCCost
public import PureVeir.Proof.RCProgKnot

/-!
# Source derivations from an evaluation

For the fragment `DSyn` (`return`, object projections, erased values, constructors with object
fields, nullary constructors, calls of declarations with object parameters all owned, `cases` on objects), every
body that evaluates has the source judgment `SrcLJ` along its evaluation, with the budget
`costCode` of that evaluation (`srcLJ_of_evalDE`, and `srcLJ_of_evalD` when the evaluation is in
the program of the derivation): the alternatives not taken are not derived (`SrcLJ.casesT`), the
continuation of a call is derived only for the call's result (`SrcLJ.callR`), and the callees are
taken with the budget `costF`. The values are those built from constructors (`CVal`).

For the RC pass, the evaluation is in the source program and the derivation over the pass's
output; their calls agree on constructor values (`callDecl_rcProg_link`, from `RCPass.erase_aux`).
The calls of a program of the fragment return constructor values (`cval_evalD`).
`knotDeclJA_of_evalD` gives the knot's per-declaration hypothesis and `callSpecC_knot_evalD` the
knot for a whole program of the fragment, from the compilation runs and the syntax alone.
-/

@[expose] public section

namespace PureVeir.Proof

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- **Constructor values**: built from constructors with tags below 245, partial applications and
    erased values (no numbers, strings or join points). -/
inductive CVal : IVal → Prop
  | ctor (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat)) :
      ci.cidx < 245 → (∀ o ∈ objs, CVal o) → CVal (.ctor ci objs sc)
  | pap (f : Name) (us : List IVal) : (∀ u ∈ us, CVal u) → CVal (.pap f us)
  | erased : CVal .erased

theorem CVal.firstClass {v : IVal} (h : CVal v) : IVal.FirstClass v := by
  cases h <;> trivial

/-- **The fragment**: the syntax of the rules `ret`, `oproj`, `ctor`, `callR`, `casesT` of
    `SrcLJ`, with every binder new in the environment. -/
inductive DSyn (Pg : IProg) (C : RC.Ctx) : Compiler.Env → Code .impure → Prop
  | ret (env : Compiler.Env) (x : FVarId) : DSyn Pg C env (.return x)
  | oproj (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) (i : Nat) (x : FVarId) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true →
      (∀ r, DSyn Pg C { env with vars := env.vars.insert d.fvarId (r, .obj) } k) →
      DSyn Pg C env (.let d k)
  | ctor (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) (ci : CtorInfo)
      (args : Array (Arg .impure)) (xs : List FVarId) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      xs.length = ci.size → ci.cidx < 245 → ci.size < 256 → 0 < ci.size → ci.usize = 0 →
      ci.ssize = 0 → env.vars[d.fvarId]? = none → C.isObj d.fvarId = true →
      (∀ r, DSyn Pg C (ctorEnv env d.fvarId r ci) k) →
      DSyn Pg C env (.let d k)
  | erased (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true →
      (∀ r, DSyn Pg C { env with vars := env.vars.insert d.fvarId (r, .obj) } k) →
      DSyn Pg C env (.let d k)
  | ctor0 (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) (ci : CtorInfo)
      (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = [] → ci.size = 0 →
      ci.usize = 0 → ci.ssize = 0 → ci.cidx < 245 → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true →
      (∀ r, DSyn Pg C (ctorEnv env d.fvarId r ci) k) →
      DSyn Pg C env (.let d k)
  | call (env : Compiler.Env) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (xs : List FVarId) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → (∀ b ∈ fl, b = true) →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true →
      (∀ r, DSyn Pg C { env with vars := env.vars.insert d.fvarId (r, .obj) } k) →
      DSyn Pg C env (.let d k)
  | cases (env : Compiler.Env) (cs : Cases .impure) :
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ a ∈ cs.alts.toList, DSyn Pg C env a.getCode) →
      DSyn Pg C env (.cases cs)

/-- The environments agree: every variable of `ρ` is an object of `env` with a constructor value. -/
def EnvInv (env : Compiler.Env) (ρ : IEnv) : Prop :=
  ∀ x v, ρ.find? x = some v → CVal v ∧ ∃ q, env.vars[x]? = some (q, .obj)

theorem EnvInv.insert {env : Compiler.Env} {ρ : IEnv} (h : EnvInv env ρ) (y : FVarId) (r : String)
    {w : IVal} (hw : CVal w) :
    EnvInv { env with vars := env.vars.insert y (r, .obj) } ((y, w) :: ρ) := by
  intro x v hx
  rw [IEnv.find?_cons] at hx
  by_cases hxy : x = y
  · subst hxy
    simp only [beq_self_eq_true, ite_true, Option.some.injEq] at hx
    subst hx
    exact ⟨hw, r, by simp⟩
  · have hb : (y == x) = false := beq_false_of_ne (Ne.symm hxy)
    simp only [hb, Bool.false_eq_true, ite_false] at hx
    obtain ⟨hv, q, hq⟩ := h x v hx
    refine ⟨hv, q, ?_⟩
    rw [Std.HashMap.getElem?_insert]
    simp only [hb, Bool.false_eq_true, ite_false]
    exact hq

theorem EnvInv.ctorEnv {env : Compiler.Env} {ρ : IEnv} (h : EnvInv env ρ) (y : FVarId) (r : String)
    (ci : CtorInfo) {w : IVal} (hw : CVal w) : EnvInv (ctorEnv env y r ci) ((y, w) :: ρ) :=
  h.insert y r hw

theorem argVals_fvars_inv {ρ : IEnv} :
    ∀ {xs : List FVarId} {vs : List IVal}, (xs.map Arg.fvar).mapM (argVal ρ) = .ok vs →
      ListRel (fun x v => ρ.find? x = some v) xs vs
  | [], vs, h => by
    simp only [List.map_nil, List.mapM_nil] at h
    cases h; exact .nil
  | x :: xs, vs, h => by
    simp only [List.map_cons, List.mapM_cons] at h
    cases hx : ρ.find? x with
    | none => simp [argVal, hx, Res.ofOption] at h; cases h
    | some v =>
      simp only [argVal, hx, Res.ofOption] at h
      cases hr : (xs.map Arg.fvar).mapM (argVal ρ) with
      | ok vs' =>
        rw [hr] at h
        cases h
        exact .cons hx (argVals_fvars_inv hr)
      | stuck => rw [hr] at h; cases h
      | timeout => rw [hr] at h; cases h

theorem callDecl_det {Pg : IProg} {n n' : Nat} {f : Name} {vs : List IVal} {w w' : IVal}
    (h : callDecl Pg n f vs = .ok w) (h' : callDecl Pg n' f vs = .ok w') : w = w' := by
  have e1 := callDecl_mono Pg h (by simp) (Nat.le_max_left n n')
  have e2 := callDecl_mono Pg h' (by simp) (Nat.le_max_right n n')
  rw [e1] at e2
  cases e2; rfl

theorem listRel_envInv {env : Compiler.Env} {ρ : IEnv} (hinv : EnvInv env ρ) :
    ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs ∧
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) ∧ ∀ v ∈ vs, CVal v
  | [], [], .nil => ⟨.nil, (fun _ h => by cases h), (fun _ h => by cases h)⟩
  | x :: xs, v :: vs, .cons hx h => by
    obtain ⟨h1, h2, h3⟩ := listRel_envInv hinv h
    obtain ⟨hv, q, hq⟩ := hinv x v hx
    refine ⟨.cons ⟨hx, hv.firstClass⟩ h1, ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨q, hq⟩
      · exact h2 z hz
    · intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      · exact hv
      · exact h3 u hu

theorem args_size_eq {args : Array (Arg .impure)} {xs : List FVarId} (h : args.toList = xs.map Arg.fvar) :
    args.size = xs.length := by
  rw [← Array.length_toList, h, List.length_map]

/-- **Source derivations from an evaluation.** For a body of the fragment `DSyn` whose evaluation
    at fuel `n` returns, in an environment of constructor values (`EnvInv`), the source judgment
    holds with the budget `costCode` of the evaluation, under the specifications of the callees
    with the budgets `costF` and preconditions `Pre` that hold for every call that returns on
    constructor values, when the calls of the program's declarations return constructor values on
    constructor values (`hres`). The evaluation is in the program `Pe` (for the pass: the program
    before it), the derivation in `Pg` (the pass's output), whose calls return what `Pe`'s return
    (`hlink`). -/
theorem srcLJ_of_evalDE {R : RtCtx} {Pe Pg : IProg} {call : Veir.CallOracle} {C : RC.Ctx}
    {Pre : Name → List IVal → Prop}
    (hres : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CVal v) → callDecl Pe n f vs = .ok w →
      CVal w)
    (hlink : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CVal v) → callDecl Pg n f vs = .ok w →
      ∃ n', callDecl Pe n' f vs = .ok w)
    (hspec : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecC R Pg call f ps.length (costF Pe f) (Pre f))
    (hpre : ∀ f fd ps vs n w, SigT Pg f fd ps .obj → callDecl Pe n f vs = .ok w → (∀ v ∈ vs, CVal v) →
      Pre f vs) :
    ∀ n env ρ c w, DSyn Pg C env c → EnvInv env ρ → evalCode Pe n ρ c = .ok w →
      SrcLJ R Pg call C [] env ρ (costCode Pe n ρ c) c := by
  intro n
  induction n with
  | zero => intro env ρ c w _ _ he; simp [evalCode] at he
  | succ n ih =>
    intro env ρ c w hd hinv he
    cases hd with
    | ret env x =>
      simp only [evalCode] at he
      cases hx : ρ.find? x with
      | none => rw [hx] at he; cases he
      | some v =>
        obtain ⟨hv, q, hq⟩ := hinv x v hx
        exact .ret C [] env ρ _ x q v hq hx hv.firstClass
    | oproj env d k i x hval hty hy hCy hk =>
      simp only [evalCode] at he
      cases hl : evalLet Pe n ρ d.value with
      | stuck => rw [hl] at he; cases he
      | timeout => rw [hl] at he; cases he
      | ok v =>
        rw [hl, Res.bind_ok] at he
        have hl0 := hl
        cases n with
        | zero => simp [evalLet] at hl
        | succ n' =>
          rw [hval] at hl
          simp only [evalLet] at hl
          split at hl
          · rename_i ci objs sc hx
            obtain ⟨hcv, q, hq⟩ := hinv x _ hx
            cases hcv with
            | ctor _ _ _ hlt hobjs =>
              have hw : objs[i]? = some v := by
                cases h : objs[i]? with
                | none => rw [h] at hl; cases hl
                | some u => rw [h] at hl; cases hl; rfl
              have hvc : CVal v := hobjs v (List.mem_of_getElem? hw)
              rw [costCode_let]
              simp only [hl0]
              simp only [costLet, hval]
              refine .oproj C [] env ρ _ d k i x q ci objs sc v hval hty hq hx hlt hw hvc.firstClass hy
                hCy (by omega) fun r => ?_
              rw [Nat.add_sub_cancel_left]
              exact ih _ _ _ _ (hk r) (hinv.insert _ r hvc) he
          · cases hl
    | ctor env d k ci args xs hval hty hargs hsz hlt hsz256 hpos hus hss hy hCy hk =>
      simp only [evalCode] at he
      cases hl : evalLet Pe n ρ d.value with
      | stuck => rw [hl] at he; cases he
      | timeout => rw [hl] at he; cases he
      | ok v =>
        rw [hl, Res.bind_ok] at he
        have hl0 := hl
        cases n with
        | zero => simp [evalLet] at hl
        | succ n' =>
          rw [hval] at hl
          simp only [evalLet, argVals, hargs] at hl
          cases hvs : (xs.map Arg.fvar).mapM (argVal ρ) with
          | stuck => rw [hvs] at hl; cases hl
          | timeout => rw [hvs] at hl; cases hl
          | ok vs =>
            rw [hvs, Res.bind_ok] at hl
            split at hl
            · cases hl
              obtain ⟨hxv, hxo, hvc⟩ := listRel_envInv hinv (argVals_fvars_inv hvs)
              have hcv : CVal (.ctor ci vs []) := .ctor ci vs [] hlt hvc
              have hsz' := args_size_eq hargs
              rw [costCode_let]
              simp only [hl0]
              simp only [costLet, hval]
              refine .ctor C [] env ρ xs _ d k ci args vs hval hty hargs hxv hxo hsz hlt hsz256 hpos hus
                hss hy hCy (by omega) fun r => ?_
              rw [show args.size + 1 + costCode Pe (n' + 1) ((d.fvarId, .ctor ci vs []) :: ρ) k - xs.length - 1 =
                costCode Pe (n' + 1) ((d.fvarId, .ctor ci vs []) :: ρ) k by omega]
              exact ih _ _ _ _ (hk r) (hinv.ctorEnv _ r ci hcv) he
            · cases hl
    | erased env d k hval hty hy hCy hk =>
      simp only [evalCode] at he
      cases hl : evalLet Pe n ρ d.value with
      | stuck => rw [hl] at he; cases he
      | timeout => rw [hl] at he; cases he
      | ok v =>
        rw [hl, Res.bind_ok] at he
        have hl0 := hl
        cases n with
        | zero => simp [evalLet] at hl
        | succ n' =>
          rw [hval] at hl
          simp only [evalLet] at hl
          cases hl
          rw [costCode_let]
          simp only [hl0]
          simp only [costLet, hval]
          refine .erased C [] env ρ _ d k hval hty hy hCy (by omega) fun r => ?_
          rw [Nat.add_sub_cancel_left]
          exact ih _ _ _ _ (hk r) (hinv.insert _ r .erased) he
    | ctor0 env d k ci args hval hty hargs hsz hus hss hlt hy hCy hk =>
      simp only [evalCode] at he
      cases hl : evalLet Pe n ρ d.value with
      | stuck => rw [hl] at he; cases he
      | timeout => rw [hl] at he; cases he
      | ok v =>
        rw [hl, Res.bind_ok] at he
        have hl0 := hl
        cases n with
        | zero => simp [evalLet] at hl
        | succ n' =>
          rw [hval] at hl
          simp only [evalLet, argVals, hargs, List.mapM_nil, Res.bind_ok, List.length_nil, hsz] at hl
          cases hl
          have hcv : CVal (.ctor ci [] []) := .ctor ci [] [] hlt (fun _ h => by cases h)
          have hsz0 : args.size = 0 := by rw [← Array.length_toList, hargs]; rfl
          rw [costCode_let]
          simp only [hl0]
          simp only [costLet, hval, hsz0]
          refine .ctor0 C [] env ρ _ d k ci args hval hty (by rw [hsz0, hsz]) (by simp [hsz, hus, hss])
            (by omega) hy hCy (by omega) fun r => ?_
          rw [show 0 + 1 + costCode Pe (n' + 1) ((d.fvarId, .ctor ci [] []) :: ρ) k - 1 =
            costCode Pe (n' + 1) ((d.fvarId, .ctor ci [] []) :: ρ) k by omega]
          exact ih _ _ _ _ (hk r) (hinv.ctorEnv _ r ci hcv) he
    | call env d k f args xs fd ps fl hval hty hargs hsig hps hlen hpar hfl hy hCy hk =>
      simp only [evalCode] at he
      cases hl : evalLet Pe n ρ d.value with
      | stuck => rw [hl] at he; cases he
      | timeout => rw [hl] at he; cases he
      | ok v =>
        rw [hl, Res.bind_ok] at he
        have hl0 := hl
        cases n with
        | zero => simp [evalLet] at hl
        | succ n' =>
          rw [hval] at hl
          simp only [evalLet, argVals, hargs] at hl
          cases hvs : (xs.map Arg.fvar).mapM (argVal ρ) with
          | stuck => rw [hvs] at hl; cases hl
          | timeout => rw [hvs] at hl; cases hl
          | ok vs =>
            rw [hvs, Res.bind_ok] at hl
            obtain ⟨hxv, hxo, hvc⟩ := listRel_envInv hinv (argVals_fvars_inv hvs)
            have hcv : CVal v := hres _ _ _ _ _ _ hsig hvc hl
            have hsz' := args_size_eq hargs
            have hcost : costCall Pe n' f vs = costF Pe f vs := costCall_eq_costF Pe (by rw [hl]; simp)
            rw [costCode_let]
            simp only [hl0]
            simp only [costLet, hval, argVals, hargs, hvs, hcost]
            refine .callR C [] env ρ xs _ (costF Pe f) (Pre f)
              (costCode Pe (n' + 1) ((d.fvarId, v) :: ρ) k) d k f args vs fd ps fl hval hty hargs hxv hxo
              hsig hps hlen hpar hfl (hspec f fd ps hsig) (hpre f fd ps vs n' v hsig hl hvc) hy hCy (by omega) ?_
            rintro r w' - ⟨n'', hc⟩
            obtain ⟨n3, hc3⟩ := hlink _ _ _ _ _ _ hsig hvc hc
            obtain rfl := callDecl_det hl hc3
            exact ih _ _ _ _ (hk r) (hinv.insert _ r hcv) he
    | cases env cs htags hall =>
      simp only [evalCode] at he
      split at he
      · rename_i t ht
        split at he
        · rename_i code hc
          cases hx : ρ.find? cs.discr with
          | none => rw [hx] at ht; cases ht
          | some v =>
            rw [hx] at ht
            obtain ⟨hcv, q, hq⟩ := hinv _ v hx
            cases hcv with
            | ctor ci os sc hlt _ =>
              simp only [Option.bind_some, tagOf, Option.some.injEq] at ht
              subst ht
              obtain ⟨a, ha, hac⟩ := altForTag_mem hc
              have hd := hall a ha
              rw [hac] at hd
              simp only [costCode, hx, Option.bind_some, tagOf, hc]
              exact .casesT C [] env ρ _ cs q ci os sc code hq hx htags hc (ih _ _ _ _ hd hinv he)
            | pap f us _ => simp [tagOf] at ht
            | erased => simp [tagOf] at ht
        · cases he
      · cases he

/-- `srcLJ_of_evalDE` with the evaluation in the program of the derivation. -/
theorem srcLJ_of_evalD {R : RtCtx} {Pg : IProg} {call : Veir.CallOracle} {C : RC.Ctx}
    {Pre : Name → List IVal → Prop}
    (hres : ∀ n f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CVal v) → callDecl Pg n f vs = .ok w →
      CVal w)
    (hspec : ∀ f fd ps, SigT Pg f fd ps .obj → CallSpecC R Pg call f ps.length (costF Pg f) (Pre f))
    (hpre : ∀ f fd ps vs n w, SigT Pg f fd ps .obj → callDecl Pg n f vs = .ok w → (∀ v ∈ vs, CVal v) →
      Pre f vs) :
    ∀ n env ρ c w, DSyn Pg C env c → EnvInv env ρ → evalCode Pg n ρ c = .ok w →
      SrcLJ R Pg call C [] env ρ (costCode Pg n ρ c) c :=
  srcLJ_of_evalDE hres (fun n _ _ _ _ _ _ _ h => ⟨n, h⟩) hspec hpre

/-! ## Through the pass: the evaluation before it, the derivation after it -/

theorem eraseVals_id {l : List IVal} (h : ∀ v ∈ l, RCPass.eraseVal v = v) : RCPass.eraseVals l = l := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    simp only [RCPass.eraseVals, h v (List.mem_cons_self), ih fun u hu => h u (List.mem_cons_of_mem _ hu)]

theorem eraseVal_cval {v : IVal} (h : CVal v) : RCPass.eraseVal v = v := by
  induction h with
  | ctor ci objs sc _ _ ih => simp only [RCPass.eraseVal, eraseVals_id ih]
  | pap f us _ ih => simp only [RCPass.eraseVal, eraseVals_id ih]
  | erased => rfl

theorem eqs_of_eraseVals : ∀ {os objs : List IVal},
    (∀ o ∈ objs, ∀ {w : IVal}, RCPass.eraseVal w = o → w = o) → RCPass.eraseVals os = objs → os = objs
  | [], objs, _, h => by simp only [RCPass.eraseVals] at h; exact h
  | a :: os, objs, ih, h => by
    simp only [RCPass.eraseVals] at h
    subst h
    rw [List.cons.injEq]
    exact ⟨ih _ List.mem_cons_self rfl, eqs_of_eraseVals (fun o ho => ih o (List.mem_cons_of_mem _ ho)) rfl⟩

/-- A value whose erasure is a constructor value is that value. -/
theorem eq_of_eraseVal_cval {u : IVal} (h : CVal u) : ∀ {w : IVal}, RCPass.eraseVal w = u → w = u := by
  induction h with
  | ctor ci objs sc _ _ ih =>
    intro w hw
    cases w with
    | ctor i os sc' =>
      simp only [RCPass.eraseVal, IVal.ctor.injEq] at hw
      obtain ⟨rfl, hos, rfl⟩ := hw
      rw [eqs_of_eraseVals ih hos]
    | _ => simp [RCPass.eraseVal] at hw
  | pap f us _ ih =>
    intro w hw
    cases w with
    | pap g vs =>
      simp only [RCPass.eraseVal, IVal.pap.injEq] at hw
      obtain ⟨rfl, hvs⟩ := hw
      rw [eqs_of_eraseVals ih hvs]
    | _ => simp [RCPass.eraseVal] at hw
  | erased =>
    intro w hw
    cases w <;> simp [RCPass.eraseVal] at hw ⊢

theorem eraseDecl_rcDecl_init (P : IProg) (d : Decl .impure) (init : Bool) :
    RCPass.eraseDecl (RC.rcDecl P d init) = RCPass.eraseDecl d := by
  unfold RC.rcDecl RCPass.eraseDecl
  cases hv : d.value with
  | code b => simp only [RCPass.eraseRC_decs, RCPass.eraseRC_rcCode]
  | extern e => simp only [hv]

theorem eraseProg_rcProg_init (P : IProg) (init : Bool) :
    RCPass.eraseProg (RC.rcProg P init) = RCPass.eraseProg P := by
  unfold RCPass.eraseProg RC.rcProg
  congr 1
  funext f
  cases h : P.decl? f <;> simp [h, eraseDecl_rcDecl_init]

/-- **A call of the pass's program returns what the call of the source program returns**, on
    constructor values, when the latter is a constructor value (`hres`). -/
theorem callDecl_rcProg_link {P : IProg} (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    {n : Nat} {f : Name} {vs : List IVal} {w : IVal} (hvs : ∀ v ∈ vs, CVal v)
    (hres : ∀ n w, callDecl P n f vs = .ok w → CVal w)
    (h : callDecl (RC.rcProg P true) n f vs = .ok w) : callDecl P n f vs = .ok w := by
  have hE := (RCPass.erase_aux (RC.rcProg P true) ⟨hP.prims⟩ n).2.2.1 f vs w h
  rw [eraseProg_rcProg_init, RCPass.eraseProg_of_noRC hno, eraseVals_id fun v hv => eraseVal_cval (hvs v hv)]
    at hE
  have e : w = RCPass.eraseVal w := eq_of_eraseVal_cval (hres _ _ hE) rfl
  rw [← e] at hE
  exact hE

theorem find?_bindParams_mem {ps : List FVarId} {vs : List IVal} {x : FVarId} {v : IVal}
    (h : IEnv.find? (bindParams [] ps vs) x = some v) : x ∈ ps ∧ v ∈ vs := by
  unfold IEnv.find? bindParams at h
  cases hf : List.find? (·.1 == x) ((ps.zip vs).reverse ++ []) with
  | none => rw [hf] at h; cases h
  | some p =>
    rw [hf] at h
    simp only [Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hx : p.1 = x := by simpa using List.find?_some hf
    simp only [List.append_nil, List.mem_reverse] at hm
    subst hx h
    exact ⟨(List.of_mem_zip hm).1, (List.of_mem_zip hm).2⟩

theorem envInv_param {d : Decl .impure} {tys : List RTy} {k : Nat} (htl : tys.length = d.params.size)
    (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup) {vs : List IVal}
    (hvs : ∀ v ∈ vs, CVal v) : EnvInv (paramEnv d tys k) (bindParams [] (declParams d) vs) := by
  intro x v h
  obtain ⟨hx, hv⟩ := find?_bindParams_mem h
  exact ⟨hvs v hv, paramEnv_inEnv htl hobj hnd x hx⟩

theorem cvals_of_find {ρ : IEnv} (hρ : ∀ x v, ρ.find? x = some v → CVal v) :
    ∀ {xs : List FVarId} {vs : List IVal}, ListRel (fun x v => ρ.find? x = some v) xs vs →
      ∀ u ∈ vs, CVal u
  | [], [], .nil => fun _ h => by cases h
  | _ :: _, _ :: _, .cons hx h => fun u hu => by
    rcases List.mem_cons.1 hu with rfl | hu
    · exact hρ _ _ hx
    · exact cvals_of_find hρ h u hu

/-- **Calls return constructor values**: in a program whose declarations with object signatures
    have bodies in the fragment `DSyn` (for some environment and context), every call of such a
    declaration on constructor values that returns, returns a constructor value; the same for
    every body of the fragment in an environment of constructor values. -/
theorem cval_evalD {P Pg : IProg}
    (hprog : ∀ f fd ps, SigT Pg f fd ps .obj → ∃ d b env C, P.decl? f = some d ∧ d.value = .code b ∧
      DSyn Pg C env b) :
    ∀ n, (∀ ρ c w env C, DSyn Pg C env c → (∀ x v, ρ.find? x = some v → CVal v) →
        evalCode P n ρ c = .ok w → CVal w) ∧
      (∀ f fd ps vs w, SigT Pg f fd ps .obj → (∀ v ∈ vs, CVal v) → callDecl P n f vs = .ok w →
        CVal w) := by
  intro n
  induction n with
  | zero =>
    refine ⟨fun _ _ _ _ _ _ _ h => by simp [evalCode] at h, fun _ _ _ _ _ _ _ h => by
      simp [callDecl] at h⟩
  | succ n ih =>
    obtain ⟨ihC, ihD⟩ := ih
    have hext : ∀ {ρ : IEnv} {y : FVarId} {v : IVal}, (∀ x u, ρ.find? x = some u → CVal u) → CVal v →
        ∀ x u, IEnv.find? ((y, v) :: ρ) x = some u → CVal u := by
      intro ρ y v hρ hv x u hx
      rw [IEnv.find?_cons] at hx
      split at hx
      · cases hx; exact hv
      · exact hρ x u hx
    refine ⟨?_, ?_⟩
    · intro ρ c w env C hd hρ he
      cases hd with
      | ret env x =>
        simp only [evalCode] at he
        cases hx : ρ.find? x with
        | none => rw [hx] at he; cases he
        | some v => rw [hx] at he; cases he; exact hρ x _ hx
      | oproj env d k i x hval hty hy hCy hk =>
        simp only [evalCode] at he
        cases hl : evalLet P n ρ d.value with
        | stuck => rw [hl] at he; cases he
        | timeout => rw [hl] at he; cases he
        | ok v =>
          rw [hl, Res.bind_ok] at he
          cases n with
          | zero => simp [evalLet] at hl
          | succ n' =>
            rw [hval] at hl
            simp only [evalLet] at hl
            split at hl
            · rename_i ci objs sc hx
              have hcv := hρ x _ hx
              cases hcv with
              | ctor _ _ _ _ hobjs =>
                have hw : objs[i]? = some v := by
                  cases h : objs[i]? with
                  | none => rw [h] at hl; cases hl
                  | some u => rw [h] at hl; cases hl; rfl
                exact ihC _ _ _ _ _ (hk "") (hext hρ (hobjs v (List.mem_of_getElem? hw))) he
            · cases hl
      | ctor env d k ci args xs hval hty hargs hsz hlt hsz256 hpos hus hss hy hCy hk =>
        simp only [evalCode] at he
        cases hl : evalLet P n ρ d.value with
        | stuck => rw [hl] at he; cases he
        | timeout => rw [hl] at he; cases he
        | ok v =>
          rw [hl, Res.bind_ok] at he
          cases n with
          | zero => simp [evalLet] at hl
          | succ n' =>
            rw [hval] at hl
            simp only [evalLet, argVals, hargs] at hl
            cases hvs : (xs.map Arg.fvar).mapM (argVal ρ) with
            | stuck => rw [hvs] at hl; cases hl
            | timeout => rw [hvs] at hl; cases hl
            | ok vs =>
              rw [hvs, Res.bind_ok] at hl
              split at hl
              · cases hl
                have hvc : ∀ u ∈ vs, CVal u := cvals_of_find hρ (argVals_fvars_inv hvs)
                exact ihC _ _ _ _ _ (hk "") (hext hρ (.ctor ci vs [] hlt hvc)) he
              · cases hl
      | erased env d k hval hty hy hCy hk =>
        simp only [evalCode] at he
        cases hl : evalLet P n ρ d.value with
        | stuck => rw [hl] at he; cases he
        | timeout => rw [hl] at he; cases he
        | ok v =>
          rw [hl, Res.bind_ok] at he
          cases n with
          | zero => simp [evalLet] at hl
          | succ n' =>
            rw [hval] at hl
            simp only [evalLet] at hl
            cases hl
            exact ihC _ _ _ _ _ (hk "") (hext hρ .erased) he
      | ctor0 env d k ci args hval hty hargs hsz hus hss hlt hy hCy hk =>
        simp only [evalCode] at he
        cases hl : evalLet P n ρ d.value with
        | stuck => rw [hl] at he; cases he
        | timeout => rw [hl] at he; cases he
        | ok v =>
          rw [hl, Res.bind_ok] at he
          cases n with
          | zero => simp [evalLet] at hl
          | succ n' =>
            rw [hval] at hl
            simp only [evalLet, argVals, hargs, List.mapM_nil, Res.bind_ok, List.length_nil, hsz] at hl
            cases hl
            exact ihC _ _ _ _ _ (hk "") (hext hρ (.ctor ci [] [] hlt (fun _ h => by cases h))) he
      | call env d k f args xs fd ps fl hval hty hargs hsig hps hlen hpar hfl hy hCy hk =>
        simp only [evalCode] at he
        cases hl : evalLet P n ρ d.value with
        | stuck => rw [hl] at he; cases he
        | timeout => rw [hl] at he; cases he
        | ok v =>
          rw [hl, Res.bind_ok] at he
          cases n with
          | zero => simp [evalLet] at hl
          | succ n' =>
            rw [hval] at hl
            simp only [evalLet, argVals, hargs] at hl
            cases hvs : (xs.map Arg.fvar).mapM (argVal ρ) with
            | stuck => rw [hvs] at hl; cases hl
            | timeout => rw [hvs] at hl; cases hl
            | ok vs =>
              rw [hvs, Res.bind_ok] at hl
              have hvc : ∀ u ∈ vs, CVal u := cvals_of_find hρ (argVals_fvars_inv hvs)
              have hl' := callDecl_mono P hl (by simp) (Nat.le_succ n')
              exact ihC _ _ _ _ _ (hk "") (hext hρ (ihD _ _ _ _ _ hsig hvc hl')) he
      | cases env cs htags hall =>
        simp only [evalCode] at he
        split at he
        · split at he
          · rename_i code hc
            obtain ⟨a, ha, hac⟩ := altForTag_mem hc
            have hd := hall a ha
            rw [hac] at hd
            exact ihC _ _ _ _ _ hd hρ he
          · cases he
        · cases he
    · intro f fd ps vs w hsig hvs h
      obtain ⟨d, b, env, C, hd, hb, hds⟩ := hprog f fd ps hsig
      simp only [callDecl, hd, hb] at h
      split at h
      · exact ihC _ _ _ _ _ hds (fun x v hx => hvs v (find?_bindParams_mem hx).2) h
      · cases h

/-- **The group's hypothesis from the evaluation**: for a declaration of the source program `P`
    whose body is in the fragment `DSyn` (for every numbering `k` of its parameter registers),
    `KnotDeclJA` of the pass's output with the budgets `costF P` and the precondition "the call
    returns, on constructor values" holds, when every declaration with an object signature is in
    the group with its arity (`hgs`) and the calls of `P` return constructor values on constructor
    values (`hres`). The source derivation is `srcLJ_of_evalDE` along the evaluation in `P`. -/
theorem knotDeclJA_of_evalD {T : MTy → Veir.TypeAttr} {R : RtCtx} {P : IProg} {N : Bool}
    {fns : List (ByteArray × Nat × MFunc)} {gs : List Name} {ar : Name → Nat}
    {Ax : Veir.CallOracle → Prop}
    {g : Name} {d : Decl .impure} {b : Code .impure} {tys : List RTy} {fn : MFunc}
    {ms ms' : ModState} {fuel : Nat}
    (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P) (hdP : P.decl? g = some d)
    (hd : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true)) (hb : d.value = .code b)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d)
    (hself : hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) = false)
    (hc : Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) N = .ok (fn, ms'))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn))
    (hn1 : sym (mangle (nameStr g)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr g)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr g)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr g)) ≠ sym "pg_alloc")
    (har : d.params.size = ar g)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs ∧ ar f = ps.length)
    (hres : ∀ n f fd ps vs w, SigT (RC.rcProg P true) f fd ps .obj → (∀ v ∈ vs, CVal v) →
      callDecl P n f vs = .ok w → CVal w)
    (hdsyn : ∀ k, DSyn (RC.rcProg P true) (RC.declCtx P d true) (paramEnv d tys k) b) :
    KnotDeclJA T R (RC.rcProg P true) N fns gs ar (costF P)
      (fun f vs => (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CVal v) Ax g := by
  refine knotDeclJA_of_src hd hb htys hobj hr hnd hC hfv hself hc hf hn1 hn2 hn3 hn4 har ?_
  intro c hspecs _ vs hlen _ hpre k
  obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
  have htl : tys.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
  cases n with
  | zero => simp [callDecl] at hcall
  | succ n =>
    have hcall' := hcall
    simp only [callDecl, hdP, hb, hlen, beq_self_eq_true, ite_true] at hcall'
    have hcost : costF P g vs = costCode P n (bindParams [] (declParams d) vs) b := by
      rw [← costCall_eq_costF P (n := n + 1) (by rw [hcall]; simp)]
      simp only [costCall, hdP, hb, hlen, beq_self_eq_true, ite_true]
    rw [hcost]
    exact srcLJ_of_evalDE (Pe := P)
      (Pre := fun f vs => (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CVal v) hres
      (fun n f fd ps vs' w' hs hvs' h =>
        ⟨n, callDecl_rcProg_link hP hno hvs' (fun n w h => hres n f fd ps vs' w hs hvs' h) h⟩)
      (fun f fd ps hs => by
        obtain ⟨hm, ha⟩ := hgs f fd ps hs
        rw [← ha]
        exact hspecs f hm)
      (fun f fd ps vs' n w hs h hvs' => ⟨⟨n, w, h⟩, hvs'⟩)
      n _ _ b w (hdsyn k) (envInv_param htl hobj hnd hvs) hcall'

/-- The facts of a declaration of the source program `P` that `knotDeclJA_of_evalD` takes besides
    the program's: its signature, its compilation run and knot entry, and its body in `DSyn`. -/
def EvalDeclD (P : IProg) (N : Bool) (fns : List (ByteArray × Nat × MFunc)) (ar : Name → Nat)
    (g : Name) : Prop :=
  ∃ (d : Decl .impure) (b : Code .impure) (tys : List RTy) (fn : MFunc) (ms ms' : ModState)
    (fuel : Nat),
    P.decl? g = some d ∧ d.value = .code b ∧
    d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
    rtyOf d.type = .ok .obj ∧ (declParams d).Nodup ∧
    (∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true) ∧
    (∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d) ∧
    hasSelfTail d.name (altTail (RC.declCtx P d true) (declParams d) b) = false ∧
    Compiler.compileDecl (RC.rcProg P true) ms (RC.rcDecl P d true) N = .ok (fn, ms') ∧
    fns.find? (fun q => q.1 == sym (mangle (nameStr g))) = some (sym (mangle (nameStr g)), fuel, fn) ∧
    sym (mangle (nameStr g)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr g)) ≠ sym "pg_dec" ∧
    sym (mangle (nameStr g)) ≠ sym "pg_free" ∧ sym (mangle (nameStr g)) ≠ sym "pg_alloc" ∧
    d.params.size = ar g ∧
    ∀ k, DSyn (RC.rcProg P true) (RC.declCtx P d true) (paramEnv d tys k) b

open Veir Veir.Data in
/-- **The knot for a whole program of the fragment, from the evaluation**: for a group `gs` holding
    every declaration of the source program `P` with an object signature, each with the facts
    `EvalDeclD` (compilation run, knot entry, body in `DSyn`), every declaration of the group
    satisfies `CallSpecC` at every level of the knot, with the budget `costF P` of its evaluation
    and the precondition "the call returns, on constructor values". No source derivation is a
    hypothesis: `knotDeclJA_of_evalD` builds them along the evaluation. -/
theorem callSpecC_knot_evalD [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} (hN : N = false) {R : RtCtx} [NoKinds R] {P : IProg} (hP : RCPass.PrimErase P)
    (hno : RCPass.NoRC P) (fns : List (ByteArray × Nat × MFunc)) (gs : List Name) (ar : Name → Nat)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs ∧ ar f = ps.length)
    (hK : ∀ g ∈ gs, EvalDeclD P N fns ar g) :
    ∀ n, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) (knotRC T fi fns n) g (ar g) (costF P g)
      (fun vs => (∃ n w, callDecl P n g vs = .ok w) ∧ ∀ v ∈ vs, CVal v) := by
  have hprog : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → ∃ d b env C, P.decl? f = some d ∧
      d.value = .code b ∧ DSyn (RC.rcProg P true) C env b := by
    intro f fd ps hs
    obtain ⟨d, b, tys, -, -, -, -, hd, hb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hds⟩ :=
      hK f (hgs f fd ps hs).1
    exact ⟨d, b, _, _, hd, hb, hds 0⟩
  have hres := fun n => (cval_evalD (P := P) hprog n).2
  refine callSpecC_knot_groupJA hT8 hT hT16 hT64 hTp fi fns gs ar (costF P)
    (fun f vs => (∃ n w, callDecl P n f vs = .ok w) ∧ ∀ v ∈ vs, CVal v) (fun _ => True) hN ?_
    (fun _ _ => trivial)
  intro g hg
  obtain ⟨d, b, tys, fn, ms, ms', fuel, hdP, hb, htys, hobj, hr, hnd, hC, hfv, hself, hc, hf, hn1, hn2,
    hn3, hn4, har, hds⟩ := hK g hg
  have hd : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
    show (P.decl? g).map _ = _
    rw [hdP]; rfl
  exact knotDeclJA_of_evalD hP hno hdP hd hb htys hobj hr hnd hC hfv hself hc hf hn1 hn2 hn3 hn4 har hgs
    (fun n f fd ps vs w hs hvs h => hres n f fd ps vs w hs hvs h) hds

end PureVeir.Proof
