module

public import PureVeir.Proof.RCPassFrag
public import PureVeir.Proof.RCPassJoin
public import PureVeir.Proof.RcMain.JoinP
import all Lean.Compiler.LCNF.Basic

/-!
# The pass's output with builtin calls is in the counted fragment

A copy of `PureVeir/Proof/RCPassJoin.lean` (at pure-veir deb06d7; without its lemmas on
environments, which are imported) in the namespace `RcMain`, for the fragment `RcMain.RCFragJ` of
`JoinP.lean`. Changes: the rules `primO`, `primS`, `casesN` of the source judgment `SrcLJ` with
their lemmas (`passFragJ_primO`, `passFragJ_primS`, `passFragJ_casesN`), and the rule `jp` without
the premise `∃ vs, Pre vs`. The pass borrows the arguments of a builtin (`C.params f = none`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {R : RtCtx} {Pg : IProg} {call : CallOracle} {Tx : List Nat} {Js : List JpC}

/-- A derivation of `RCFragL` holds with any larger budget. -/
theorem RCFragJ.mono_budget {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragJ R Pg call Tx Js env ρ O V B c) :
    ∀ {B'}, B ≤ B' → RCFragJ R Pg call Tx Js env ρ O V B' c := by
  induction h with
  | ret Js env ρ V B x q w hq hx hfc => intro B' _; exact .ret _ env ρ V B' x q w hq hx hfc
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro B' hB
    exact .inc _ env ρ O V B' x N cc pp k h q hq hacc (by omega) hm (ih (by omega))
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro B' hB
    exact .dec _ env ρ O' V V' B' x N cc pp o k h q hq hV' (ih (by omega))
  | oproj Js env ρ O V B d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro B' hB
    exact .oproj _ env ρ O V B' d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV
      fun r => ih r hB
  | cases Js env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt hacc _ hall ih0 _ =>
    intro B' hB
    exact .cases _ env ρ O V B' cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt hacc (ih0 hB) hall
  | casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    intro B' hB
    exact .casesT _ env ρ O V B' cs q ci os sc code₀ hq hx hw halt hacc (ih0 hB)
  | perm Js env ρ O O' V B c hp _ ih =>
    intro B' hB
    exact .perm _ env ρ O O' V B' c hp (ih hB)
  | ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB1 _ ih =>
    intro B' hB
    exact .ctor _ env ρ xs O V B' d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
      hyO hyV (by omega) fun r => ih r (by omega)
  | pap Js env ρ xs O V B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV
      hB1 _ ih =>
    intro B' hB
    exact .pap _ env ρ xs O V B' d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV (by omega) fun r => ih r (by omega)
  | call Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .call _ env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV (by omega) hk
  | callR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .callR _ env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen
      hspec hpre hV' hyO hyV (by omega) hk
  | app Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB1 hk _ =>
    intro B' hB
    exact .app _ env ρ O V V' B' Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV'
      hyO hyV (by omega) hk
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB1 hk _ =>
    intro B' hB
    exact .appR _ env ρ O V V' B' Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV'
      hyO hyV (by omega) hk
  | appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .appN _ env ρ O V V' B' Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec
      hchain hV' hyO hyV (by omega) hk
  | appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .appNR _ env ρ O V V' B' Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec
      hchain hV' hyO hyV (by omega) hk
  | lit Js env ρ O V B d k n hval hn hty hyO hyV hB1 _ ih =>
    intro B' hB
    exact .lit _ env ρ O V B' d k n hval hn hty hyO hyV (by omega) fun r => ih r (by omega)
  | erased Js env ρ O V B d k hval hty hyO hyV hB1 _ ih =>
    intro B' hB
    exact .erased _ env ρ O V B' d k hval hty hyO hyV (by omega) fun r => ih r (by omega)
  | ctor0 Js env ρ O V B d k ci args hval hty hsz hz htag hyO hyV hB1 _ ih =>
    intro B' hB
    exact .ctor0 _ env ρ O V B' d k ci args hval hty hsz hz htag hyO hyV (by omega)
      fun r => ih r (by omega)

  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV _ ih =>
    intro B' hB'
    exact .slit Js env ρ O V B' d k l n w hval hl hty hyO hyV fun r => ih r hB'
  | sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc hyO hyV
      _ ih =>
    intro B' hB'
    exact .sproj Js env ρ O V B' d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc
      hyO hyV fun r => ih r hB'
  | uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV _ ih =>
    intro B' hB'
    exact .uproj Js env ρ O V B' d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV
      fun r => ih r hB'
  | scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt _ hall ih0 _ =>
    intro B' hB'
    exact .scases Js env ρ O V B' cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt (ih0 hB') hall
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro B' hB'
    exact .scasesT Js env ρ O V B' cs q w kv code₀ hq hx hw halt (ih0 hB')
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' =>
    intro B' hB'
    exact .jmp Js env ρ V B' s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre (by omega)
      henv hown hρ'
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown _ hb ihk _ =>
    intro B' hB'
    exact .jp Js env ρ O V B' d k ps own Bj Pre hps hpo hnd hown (fun l => ihk l hB') hb
  | casesN Js env ρ O V B cs q kv code₀ hq hx hw halt hacc _ ih0 =>
    intro B' hB'
    exact .casesN Js env ρ O V B' cs q kv code₀ hq hx hw halt hacc (ih0 hB')
  | primO Js env ρ O V B d k f args xs vs ps w hval hty hargs hxt hxv hsig hspec hcd hyO hyV hB _ ih =>
    intro B' hB'
    exact .primO Js env ρ O V B' d k f args xs vs ps w hval hty hargs hxt hxv hsig hspec hcd hyO hyV
      (by omega) fun r => ih r (by omega)
  | primS Js env ρ O V B d k f args xs vs ps wd w hval hty hargs hxt hxv hsig hspec hcd hyO hyV _ ih =>
    intro B' hB'
    exact .primS Js env ρ O V B' d k f args xs vs ps wd w hval hty hargs hxt hxv hsig hspec hcd hyO hyV
      fun r => ih r hB'

/-- `RCFragJ` up to a permutation of the owned list. -/
theorem RCFragJ.of_perm {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId} {B : Nat}
    {c : Code .impure} (hp : O.Perm O') (h : RCFragJ R Pg call Tx Js env ρ O' V B c) :
    RCFragJ R Pg call Tx Js env ρ O V B c :=
  .perm _ env ρ O O' V B c hp h

/-- **The increments of the pass**: each variable of `l` is owned or accessible and an object;
    the increments use up `incsSum l` of the budget and add the references `incsList l`. -/
theorem fragJ_incs {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.1 ∈ O ∨ p.1 ∈ V) → (∀ p ∈ l, ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragJ R Pg call Tx Js env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragJ R Pg call Tx Js env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragJ_incs l (fun p hp => hacc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hobj p (List.mem_cons_of_mem _ hp)) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc _ env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self)
        (by omega) rfl ?_
      refine fragJ_incs l (fun p hp => ?_) (fun p hp => hobj p (List.mem_cons_of_mem _ hp))
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragJ.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

/-- **The decrements of the pass**: each decremented variable is an object; after the first
    decrement the accessible borrowed variables are `W`, which must be owned. -/
theorem fragJ_decs {env : Compiler.Env} {ρ : IEnv} {k : Code .impure} :
    ∀ (xs : List FVarId) {O V W : List FVarId} {B : Nat},
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → (xs = [] → W = V) →
      (xs ≠ [] → ∀ y ∈ W, y ∈ O) → RCFragJ R Pg call Tx Js env ρ O W B k →
      RCFragJ R Pg call Tx Js env ρ (xs ++ O) V B (RC.decs xs k)
  | [], O, V, W, B, _, hW, _, h => by
    rw [hW rfl] at h; simpa [RC.decs] using h
  | x :: xs, O, V, W, B, hobj, _, hWO, h => by
    obtain ⟨q, hq⟩ := hobj x List.mem_cons_self
    simp only [RC.decs, RC.mkDec]
    refine .dec _ env ρ (xs ++ O) V W B x 1 true false none _ rfl q hq
      (fun y hy => List.mem_append_right _ (hWO (List.cons_ne_nil _ _) y hy)) ?_
    exact fragJ_decs xs (fun z hz => hobj z (List.mem_cons_of_mem _ hz)) (fun _ => rfl)
      (fun _ => hWO (List.cons_ne_nil _ _)) (h.mono_budget (by omega))

/-- **The source judgment**: the semantic premises of `RCFragL` on code before the pass (the
    values of the variables, the constructors of the discriminants, the callee specifications,
    the budget), without owned or borrowed lists and without `inc`/`dec`. The budget is an upper
    bound on the increments and allocations of the pass's output: one per projection and per
    allocated object, and one per argument of a constructor or call; a call needs the callee's
    budget besides. `C` is the pass's context (the callee's parameter flags, the object
    variables); every binder is new in the environment. In `cases`, alternatives not taken are
    derived for some environment and budget (`ρs`, `Bs`), as in `RCFragL`; `casesT` and `scasesT`
    need the taken alternative only, and `callR`, `appR`, `appNR` the continuation for the results
    only. -/
inductive SrcLJ (R : RtCtx) (Pg : IProg) (call : CallOracle) :
    RC.Ctx → List JpC → Compiler.Env → IEnv → Nat → Code .impure → Prop
  | ret (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (x : FVarId) (q : String) (w : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      SrcLJ R Pg call C Js env ρ B (.return x)
  | oproj (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat))
      (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (B - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | cases (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure) (q : String)
      (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Bs : Nat → Nat) (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcLJ R Pg call C Js env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        SrcLJ R Pg call C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcLJ R Pg call C Js env ρ B (.cases cs)
  /-- `cases` with a derivation of the taken alternative only (`RCFragJ.casesT`). -/
  | casesT (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcLJ R Pg call C Js env ρ B code₀ →
      SrcLJ R Pg call C Js env ρ B (.cases cs)
  | ctor (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length + 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (B - xs.length - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | pap (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (fd : Decl .impure) (ps : List RTy)
      (rt : RTy) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .pap f args → rtyOf d.type = .ok .obj → SigT Pg f fd ps rt →
      R.cloSym f = sym (mangle (nameStr f) ++ "._clo") → R.arity f = ps.length → R.arity f < 2 ^ 16 →
      args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length < ps.length →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length + 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .pap f vs) :: ρ) (B - xs.length - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | call (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → (∀ b ∈ fl, b = true) →
      CallSpecC R Pg call f ps.length Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  /-- A call whose continuation is derived for the call's results only (`RCFragJ.callR`). -/
  | callR (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat) (Bf : List IVal → Nat)
      (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure) (f : Name)
      (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → (∀ b ∈ fl, b = true) →
      CallSpecC R Pg call f ps.length Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | app (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h x : FVarId) (vh vx : IVal) :
      d.value = .fvar h #[.fvar x] → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh → ρ.find? x = some vx → IVal.FirstClass vx →
      ApplySpecC R Pg call Bf Pre → Pre vh vx →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vh vx + 2 + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  /-- `app` with the continuation derived for the application's results only. -/
  | appR (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h x : FVarId) (vh vx : IVal) :
      d.value = .fvar h #[.fvar x] → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh → ρ.find? x = some vx → IVal.FirstClass vx →
      ApplySpecC R Pg call Bf Pre → Pre vh vx →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vh vx + 2 + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | appN (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (A Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vh : IVal)
      (vs : List IVal) :
      d.value = .fvar h args → args.toList = xs.map Arg.fvar → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ApplySpecC R Pg call Bf Pre → ChainC Pg Bf Pre A vh vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length * A + xs.length + 1 + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  /-- `appN` with the continuation derived for the application's results only. -/
  | appNR (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (Bf : IVal → IVal → Nat) (Pre : IVal → IVal → Prop) (A Bk : Nat) (d : LetDecl .impure)
      (k : Code .impure) (h : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) (vh : IVal)
      (vs : List IVal) :
      d.value = .fvar h args → args.toList = xs.map Arg.fvar → rtyOf d.type = .ok .obj →
      (∃ q, env.vars[h]? = some (q, .obj)) → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ρ.find? h = some vh → IVal.FirstClass vh →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ApplySpecC R Pg call Bf Pre → ChainC Pg Bf Pre A vh vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length * A + xs.length + 1 + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh vs = .ok w) → SrcLJ R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | lit (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (B - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | erased (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (B - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | ctor0 (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure) (k : Code .impure)
      (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (B - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | slit (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (l : LitValue) (n w : Nat) :
      d.value = .lit l → litUInt l = some (n, w) → rtyOf d.type = .ok (.u w) →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num n) :: ρ) B k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | sproj (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n off : Nat) (x : FVarId) (q : String) (w : Nat) (ci : CtorInfo)
      (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .sproj n off x → rtyOf d.type = .ok (.u w) → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n + off)).map (·.2) = some v →
      n = ctorWords ci → scalarWidth R ci (n + off) = w / 8 → off + w / 8 ≤ ci.ssize →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num v) :: ρ) B k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | uproj (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) (x : FVarId) (q : String) (ci : CtorInfo)
      (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .uproj n x → rtyOf d.type = .ok (.u 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n)).map (·.2) = some v → n < ctorWords ci →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u 64) }
        ((d.fvarId, .num v) :: ρ) B k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | scases (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (w kv : Nat) (code₀ : Code .impure) (ρs : Nat → IEnv) (Bs : Nat → Nat)
      (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      SrcLJ R Pg call C Js env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        SrcLJ R Pg call C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcLJ R Pg call C Js env ρ B (.cases cs)
  /-- `scases` with a derivation of the taken alternative only (`RCFragJ.scasesT`). -/
  | scasesT (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (w kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      SrcLJ R Pg call C Js env ρ B code₀ →
      SrcLJ R Pg call C Js env ρ B (.cases cs)
  /-- `cases` on a boxed number, with a derivation of the taken alternative only. -/
  | casesN (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList kv = some code₀ →
      SrcLJ R Pg call C Js env ρ B code₀ →
      SrcLJ R Pg call C Js env ρ B (.cases cs)
  /-- A builtin call with an object result. -/
  | primO (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (xs : List FVarId) (vs : List IVal) (ps : List RTy) (w : IVal) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      PrimSig Pg f ps .obj → PrimSpecC R Pg call f ps .obj → (∃ n, callDecl Pg n f vs = .ok w) →
      C.params f = none → env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (B - 1) k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  /-- A builtin call with a scalar result. -/
  | primS (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (f : Name) (args : Array (Arg .impure))
      (xs : List FVarId) (vs : List IVal) (ps : List RTy) (wd : Nat) (w : IVal) :
      d.value = .fap f args → rtyOf d.type = .ok (.u wd) → args.toList = xs.map Arg.fvar →
      ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      PrimSig Pg f ps (.u wd) → PrimSpecC R Pg call f ps (.u wd) → (∃ n, callDecl Pg n f vs = .ok w) →
      C.params f = none → env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJ R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u wd) }
        ((d.fvarId, w) :: ρ) B k) →
      SrcLJ R Pg call C Js env ρ B (.let d k)
  | jmp (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (s : JpC) (j : FVarId)
      (args : Array (Arg .impure)) (xs : List FVarId) (vs : List IVal) (ps : List RTy) :
      s ∈ Js → env.jps[j]? = some (s.l, ps) → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ρ.find? j = some (.jp s.ρ' s.xs s.body) → s.xs.length = vs.length → s.Pre vs →
      s.Bj vs + xs.length ≤ B →
      (∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t)) →
      (∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj)) →
      (∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
        ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e) →
      C.jpFV j = s.own → (∀ b ∈ C.jpObj j, b = true) → s.own.Nodup →
      SrcLJ R Pg call C Js env ρ B (.jmp j args)
  | jp (C : RC.Ctx) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : FunDecl .impure)
      (k : Code .impure) (ps : List RTy) (Bj : List IVal → Nat) (Pre : List IVal → Prop) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, C.isObj p = true) →
      (∀ z ∈ RC.live C d.value, z ∉ jpParams d → z ∈ RC.live C (.jp d k)) →
      (∀ (own : List FVarId) (body : Code .impure) (l : String), own.Nodup →
        (∀ z ∈ own, InEnv env z) → (∀ z ∈ own, z ∉ jpParams d) →
        SrcLJ R Pg call { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
          ((⟨d.fvarId, l, env, ρ, jpParams d, body, own, Bj, Pre⟩ : JpC) :: Js)
          { env with jps := env.jps.insert d.fvarId (l, ps) }
          ((d.fvarId, .jp ρ (jpParams d) body) :: ρ) B k) →
      (∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
        SrcLJ R Pg call C Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (Bj vs) d.value) →
      SrcLJ R Pg call C Js env ρ B (.jp d k)


/-- The statement of `rcCode_fragJ` for one piece of code: under the pass's invariant on the owned
    list `Δ`, the pass's output is in `RCFragL`. -/
def PassFragJ (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (C : RC.Ctx)
    (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (c : Code .impure) : Prop :=
  ∀ (Δ V : List FVarId), Δ.Nodup → (∀ z ∈ Δ, InEnv env z) → (∀ z ∈ V, InEnv env z) →
    EnvObjS C env → (∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ) →
    RCFragJ R Pg call Tx Js env ρ Δ V B (RC.rcCode C Δ c)

/-- **The tail of a block**: the decrements `D`, then the pass's output with the owned list `Δk`
    (the owned references `O` are those of `D` and `Δk`). -/
theorem fragJ_tail {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {k : Code .impure}
    (ih : PassFragJ R Pg call Tx C Js env ρ B k) {D Δk O V : List FVarId} (hO : O.Perm (D ++ Δk))
    (hΔk : Δk.Nodup) (hΔe : ∀ z ∈ Δk, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObjS C env)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ∈ Δk) :
    RCFragJ R Pg call Tx Js env ρ O V B (RC.decs D (RC.rcCode C Δk k)) := by
  refine RCFragJ.of_perm hO (fragJ_decs D hD (W := if D = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) ?_)
  refine ih Δk _ hΔk hΔe ?_ hEO hlive
  intro z hz
  split at hz
  · exact hV z hz
  · cases hz

/-- The tail after a `let` whose result `y` is owned and live: the decrements of the dead `D`,
    then the pass's output with the owned list `Δ` restricted to the live variables, and `y`. -/
theorem fragJ_tailY_live {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJ R Pg call Tx C Js env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C k).contains x))
    (hΔ : Δ.Nodup) (hΔe : ∀ z ∈ Δ, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env' z) (hEO : EnvObjS C env) (hyn : env.vars[y]? = none)
    (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragJ R Pg call Tx Js env' ρ' (y :: Orest) V B
      (RC.decs D (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++ [y]) k)) := by
  refine fragJ_tail ih ?_ (nodup_append_single (hΔ.filter _) fun h =>
      (hΔe y (List.mem_filter.1 h).1).ne hyn rfl) ?_ (fun z hz => (hD z hz).insert hv) hV
    (hEO.insert hv hyobj) ?_
  · refine (List.Perm.cons y hO).trans ?_
    refine (List.perm_append_singleton _ _).symm.trans ?_
    rw [List.append_assoc]
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact (hΔe z (List.mem_filter.1 h).1).insert hv
    · rw [List.mem_singleton] at h; subst h; exact InEnv.self hv
  · intro z hz hzo
    by_cases hzy : z = y
    · subst hzy; exact List.mem_append_right _ List.mem_cons_self
    · exact List.mem_append_left _ (List.mem_filter.2 ⟨hlive z hz hzo hzy, List.contains_iff_mem.2 hz⟩)

/-- The tail after a `let` whose result `y` is owned and dead: `dec y`, the decrements of the
    dead `D`, then the pass's output with the owned list `Δ` restricted to the live variables. -/
theorem fragJ_tailY_dead {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJ R Pg call Tx C Js env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C k).contains x))
    (hΔ : Δ.Nodup) (hΔe : ∀ z ∈ Δ, InEnv env z) (hD : ∀ z ∈ D, InEnv env z)
    (hV : ∀ z ∈ V, InEnv env' z) (hEO : EnvObjS C env) (hyobj : C.isObj y = true)
    (hyL : y ∉ RC.live C k)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragJ R Pg call Tx Js env' ρ' (y :: Orest) V B
      (RC.mkDec y (RC.decs D (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x)) k))) := by
  show RCFragJ R Pg call Tx Js env' ρ' (y :: Orest) V B
    (RC.decs (y :: D) (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x)) k))
  refine fragJ_tail ih (List.Perm.cons y hO) (hΔ.filter _) (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert hv)
    ?_ hV (hEO.insert hv hyobj) ?_
  · intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self hv
    · exact (hD z h).insert hv
  · intro z hz hzo
    have hzy : z ≠ y := fun e => hyL (e ▸ hz)
    exact List.mem_filter.2 ⟨hlive z hz hzo hzy, List.contains_iff_mem.2 hz⟩

theorem fragJ_altTail {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (ih : PassFragJ R Pg call Tx C Js env ρ B c) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObjS C env)
    (hlive : ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ) :
    RCFragJ R Pg call Tx Js env ρ Δ V B (altTail C Δ c) :=
  fragJ_tail ih (perm_filter_not _ Δ) (hΔ.filter _) (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV hEO
    (fun z hz hzo => List.mem_filter.2 ⟨hlive z hz hzo, List.contains_iff_mem.2 hz⟩)

/-! ## Dead alternatives -/

theorem deadTail_decs (c : Code .impure) : ∀ (D : List FVarId), deadTail (RC.decs D c) = deadTail c
  | [] => rfl
  | x :: D => by
    show deadTail (RC.mkDec x (RC.decs D c)) = _
    simp only [RC.mkDec, deadTail]; exact deadTail_decs c D

/-- The pass keeps a dead alternative dead (`rcCode` leaves `unreach` and `dec` unchanged). -/
theorem deadTail_rcCode {C : RC.Ctx} : ∀ (Δ : List FVarId) (c : Code .impure), deadTail c = true →
    deadTail (RC.rcCode C Δ c) = true
  | Δ, .unreach e, _ => by rw [RC.rcCode]; rfl
  | Δ, .dec x n cc pp o k h, hd => by
    rw [RC.rcCode]
    all_goals first | exact hd | (intros; contradiction)
  | _, .let .., hd | _, .fun .., hd | _, .jp .., hd | _, .jmp .., hd | _, .cases .., hd
  | _, .return .., hd | _, .oset .., hd | _, .uset .., hd | _, .sset .., hd | _, .setTag .., hd
  | _, .inc .., hd | _, .del .., hd => by simp [deadTail] at hd

theorem deadTail_altTail {C : RC.Ctx} {Δ : List FVarId} {c : Code .impure} (h : deadTail c = true) :
    deadTail (altTail C Δ c) = true := by
  unfold altTail
  rw [deadTail_decs]
  exact deadTail_rcCode _ c h

theorem passFragJ_cases {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFragJ R Pg call Tx C Js env ρ B code₀)
    {Jss : Nat → List JpC}
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
      PassFragJ R Pg call Tx C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFragJ R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJ.cases _ env ρ Δ V B _ q ci os sc (altTail C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs Jss
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · rw [hd]; exact .inl (hlive _ live_cases_discr (InEnv.objS (env := env) ⟨q, hq⟩ hEO))
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJ_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj hdt
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts[j].getCode =
        altTail C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e] at hdt ⊢
    have hdt' : deadTail cs.alts[j].getCode = false := by
      cases h : deadTail cs.alts[j].getCode
      · rfl
      · rw [deadTail_altTail h] at hdt; cases hdt
    exact fragJ_altTail (ih j hj' hdt') hΔ hΔe hV hEO fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-- The pass on `cases` with a derivation of the taken alternative only (`RCFragJ.casesT`). -/
theorem passFragJ_casesT {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFragJ R Pg call Tx C Js env ρ B code₀) :
    PassFragJ R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJ.casesT _ env ρ Δ V B _ q ci os sc (altTail C Δ code₀)
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · rw [hd]; exact .inl (hlive _ live_cases_discr (InEnv.objS (env := env) ⟨q, hq⟩ hEO))
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJ_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)

theorem passFragJ_ret {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {x : FVarId} {q : String}
    {w : IVal} (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    PassFragJ R Pg call Tx C Js env ρ B (.return x) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hobj : C.isObj x = true := (hEO x q .obj hq).1 rfl
  have hxΔ : x ∈ Δ := hlive x live_return hobj
  rw [RC.rcCode]
  simp only [hobj, ite_true]
  unfold RC.settle
  rw [incs_zero _ _ (by
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
    by_cases hz : z = x
    · subst hz; simp [count_single_self]
    · simp [count_single_ne hz])]
  have hperm : Δ.Perm (Δ.filter (fun z => RC.count [x] z == 0) ++ [x]) := by
    refine List.perm_iff_count.2 fun a => ?_
    rw [List.count_append, count_filter_eq]
    by_cases hax : a = x
    · subst hax
      simp [count_single_self, hΔ.count_of_mem hxΔ]
    · have : (x == a) = false := beq_false_of_ne fun e => hax e.symm
      simp [count_single_ne hax, List.count_cons, this]
  refine RCFragJ.of_perm hperm (fragJ_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (W := if Δ.filter (fun z => RC.count [x] z == 0) = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) (.ret _ env ρ _ B x q w hq hx hfc))

theorem passFragJ_oproj {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {i : Nat} {x : FVarId} {q : String} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj) (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245) (hw : objs[i]? = some w) (hfc : IVal.FirstClass w)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, w) :: ρ) (B - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxΔ : x ∈ Δ := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.oproj i x) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false, Bool.true_and, hyobj]
  refine RCFragJ.oproj _ env ρ Δ V B d _ i x q ci objs sc w hval hty hq hx htag hw hfc (.inl hxΔ) hyΔ hyV
    fun r => ?_
  have hV' : ∀ z ∈ d.fvarId :: V, InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z := by
    intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self rfl
    · exact (hV z h).insert rfl
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true]
    refine .inc _ _ _ Δ (d.fvarId :: V) B d.fvarId 1 true false _ rfl r (by simp) (.inr List.mem_cons_self)
      hB rfl ?_
    exact fragJ_tailY_live rfl (ih r) (perm_filter_not _ Δ) hΔ hΔe
      (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.false_eq_true, ite_false, List.append_nil]
    refine (fragJ_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl) hV' (hEO.insert rfl hyobj) ?_).mono_budget
      (by omega)
    intro z hz hzo
    have hzy : z ≠ d.fvarId := fun e => hyL (e ▸ hz)
    exact List.mem_filter.2 ⟨hlive' z hz hzo hzy, List.contains_iff_mem.2 hz⟩

/-- The owned list after the increments of a consuming `let`, rearranged: the consumed `xs`,
    then the dead and the live owned variables. -/
theorem fragJ_consume {env : Compiler.Env} {ρ : IEnv} {Δ V xs : List FVarId} {B : Nat}
    {L : List FVarId} {c : Code .impure} (hΔ : Δ.Nodup) (hxs : ∀ x ∈ xs, x ∈ Δ)
    (hΔe : ∀ z ∈ Δ, InEnv env z)
    (h : ∀ B', B - xs.length ≤ B' →
      RCFragJ R Pg call Tx Js env ρ (xs ++ (Δ.filter (fun x => !L.contains x && !xs.eraseDups.contains x) ++
        Δ.filter (fun x => L.contains x))) V B' c) (hB : xs.length ≤ B) :
    RCFragJ R Pg call Tx Js env ρ Δ V B (RC.incs (xs.eraseDups.filterMap fun x => if Δ.contains x = true then
        some (x, (RC.count xs x + if L.contains x = true then 1 else 0) - 1) else none) c) := by
  obtain ⟨hpre, hsum⟩ := pre_facts (L := L) hΔ hxs
  refine fragJ_incs _ (fun p hp => .inl (hpre p hp)) (fun p hp => hΔe _ (hpre p hp)) (by omega) ?_
  exact RCFragJ.of_perm (pre_perm hΔ hxs) (h _ (by omega))

theorem passFragJ_ctor {C : RC.Ctx} (hinit : C.init = true) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsz : xs.length = ci.size)
    (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length + 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
      (B - xs.length - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; exact ownedArgs_fvars (fl := []) (by simp) hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_ctor hinit hyobj hpos, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.ctor _ env ρ xs _ V B' d _ ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
    hyO hyV (by omega) fun r => ?_
  have hV' : ∀ z ∈ V, InEnv (ctorEnv env d.fvarId r ci) z := fun z hz => (hV z hz).insert rfl
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (fragJ_tailY_live rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive').mono_budget
      (by omega)
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact (fragJ_tailY_dead rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive').mono_budget
      (by omega)

/-- The pass's header store of a new closure. -/
theorem initAfter_pap {C : RC.Ctx} {y : FVarId} {f : Name} {args : Array (Arg .impure)}
    {k : Code .impure} (hinit : C.init = true) (hy : C.isObj y = true) :
    RC.initAfter C y (.pap f args) k = RC.mkInit y (RC.initWord cloTag 0 (cloObjOff args.size)) k := by
  unfold RC.initAfter RC.initHdr
  simp [hinit, hy]

/-- **The pass's derivation for a partial application**: the pass consumes the captured arguments
    (as for a constructor) and inserts the counted header store of the closure. -/
theorem passFragJ_pap {C : RC.Ctx} (hinit : C.init = true) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {f : Name}
    {fd : Decl .impure} {ps : List RTy} {rt : RTy} {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .pap f args) (hty : rtyOf d.type = .ok .obj) (hsig : SigT Pg f fd ps rt)
    (hclo : R.cloSym f = sym (mangle (nameStr f) ++ "._clo")) (hRf : R.arity f = ps.length)
    (har : R.arity f < 2 ^ 16) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hlt : xs.length < ps.length)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length + 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .pap f vs) :: ρ) (B - xs.length - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; exact ownedArgs_fvars (fl := []) (by simp) hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_pap hinit hyobj, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.pap _ env ρ xs _ V B' d _ f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt
    hyO hyV (by omega) fun r => ?_
  have hV' : ∀ z ∈ V, InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => (hV z hz).insert rfl
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (fragJ_tailY_live rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive').mono_budget
      (by omega)
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact (fragJ_tailY_dead rfl (ih r) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive').mono_budget
      (by omega)

theorem passFragJ_call {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : ∀ b ∈ fl, b = true)
    (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_fvars hfl hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.call _ env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps hval hty hargs hxv hxo hsig hps
    hlen hspec hpre (fun _ h => by cases h) hyO (by simp) (by omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- `passFragJ_call` with the continuation derived for the call's results only. -/
theorem passFragJ_callR {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : ∀ b ∈ fl, b = true)
    (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hcons : RC.consumed C d.value = xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_fvars hfl hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x) ++
      Δ.filter (fun x => (RC.live C k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.callR _ env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps hval hty hargs hxv hxo hsig hps
    hlen hspec hpre (fun _ h => by cases h) hyO (by simp) (by omega) fun r w hw hcd => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x && !xs.eraseDups.contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- **The pass's derivation for a closure application** `let y := h x`: the pass consumes `h` and
    `x` (`RC.consumed`), the result is owned. -/
theorem passFragJ_app {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {h x : FVarId} {vh vx : IVal}
    (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx)
    (hfx : IVal.FirstClass vx) (hspec : ApplySpecC R Pg call Bf Pre) (hpre : Pre vh vx)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vh vx + 2 + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxs : ∀ z ∈ [h, x], ∃ q, env.vars[z]? = some (q, .obj) := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hqh
    · exact hqx
  have hxobj : ∀ z ∈ [h, x], C.isObj z = true := fun z hz => InEnv.objS (hxs z hz) hEO
  have hcons : RC.consumed C d.value = [h, x] := by
    rw [hval]
    have hargs : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
    simp only [RC.consumed, hxobj h (by simp), ite_true]
    rw [ownedArgs_fvars (fl := []) (by simp) hargs (fun z hz => hxobj z (by simp at hz; simp [hz]))]
    rfl
  have hxΔ : ∀ z ∈ [h, x], z ∈ Δ := fun z hz =>
    hlive z (live_letVars_mem (by
      rw [hval]
      have hargs : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
      simp only [RC.letVars, argsVars_fvars hargs]
      simpa using hz)) (hxobj z hz)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fvar h #[.fvar x]) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by simp; omega)
  have hyO : d.fvarId ∉ Δ.filter (fun z => !(RC.live C k).contains z && ![h, x].eraseDups.contains z) ++
      Δ.filter (fun z => (RC.live C k).contains z) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.app _ env ρ _ V [] B' Bf Pre Bk d _ h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre
    (fun _ h => by cases h) hyO (by simp) (by simp at hB'; omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun z => !(RC.live C k).contains z && ![h, x].eraseDups.contains z),
      InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- `passFragJ_app` with the continuation derived for the application's results only. -/
theorem passFragJ_appR {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {h x : FVarId} {vh vx : IVal}
    (hval : d.value = .fvar h #[.fvar x]) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh) (hρx : ρ.find? x = some vx)
    (hfx : IVal.FirstClass vx) (hspec : ApplySpecC R Pg call Bf Pre) (hpre : Pre vh vx)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vh vx + 2 + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh [vx] = .ok w) → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxs : ∀ z ∈ [h, x], ∃ q, env.vars[z]? = some (q, .obj) := by
    intro z hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    · exact hqh
    · exact hqx
  have hxobj : ∀ z ∈ [h, x], C.isObj z = true := fun z hz => InEnv.objS (hxs z hz) hEO
  have hcons : RC.consumed C d.value = [h, x] := by
    rw [hval]
    have hargs : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
    simp only [RC.consumed, hxobj h (by simp), ite_true]
    rw [ownedArgs_fvars (fl := []) (by simp) hargs (fun z hz => hxobj z (by simp at hz; simp [hz]))]
    rfl
  have hxΔ : ∀ z ∈ [h, x], z ∈ Δ := fun z hz =>
    hlive z (live_letVars_mem (by
      rw [hval]
      have hargs : (#[.fvar x] : Array (Arg .impure)).toList = [x].map Arg.fvar := rfl
      simp only [RC.letVars, argsVars_fvars hargs]
      simpa using hz)) (hxobj z hz)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fvar h #[.fvar x]) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by simp; omega)
  have hyO : d.fvarId ∉ Δ.filter (fun z => !(RC.live C k).contains z && ![h, x].eraseDups.contains z) ++
      Δ.filter (fun z => (RC.live C k).contains z) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.appR _ env ρ _ V [] B' Bf Pre Bk d _ h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre
    (fun _ h => by cases h) hyO (by simp) (by simp at hB'; omega) fun r w hw hcd => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun z => !(RC.live C k).contains z && ![h, x].eraseDups.contains z),
      InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- **The pass on a closure application with `k` arguments**: the pass consumes `h` and every
    argument (`RC.consumed`), with the increments for repetitions and for arguments live after the
    `let`; the output is in `RCFragJ` by `RCFragJ.appN`. -/
theorem passFragJ_appN {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop} {A Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {h : FVarId} {args : Array (Arg .impure)} {xs : List FVarId} {vh : IVal}
    {vs : List IVal}
    (hval : d.value = .fvar h args) (hargs : args.toList = xs.map Arg.fvar) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh)
    (hρx : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hspec : ApplySpecC R Pg call Bf Pre) (hchain : ChainC Pg Bf Pre A vh vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length * A + xs.length + 1 + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxs : ∀ z ∈ h :: xs, ∃ q, env.vars[z]? = some (q, .obj) := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hqh
    · exact hqx z hz
  have hxobj : ∀ z ∈ h :: xs, C.isObj z = true := fun z hz => InEnv.objS (hxs z hz) hEO
  have hcons : RC.consumed C d.value = h :: xs := by
    rw [hval]
    simp only [RC.consumed, hxobj h List.mem_cons_self, ite_true]
    rw [ownedArgs_fvars (fl := []) (by simp) hargs (fun z hz => hxobj z (List.mem_cons_of_mem _ hz))]
    rfl
  have hxΔ : ∀ z ∈ h :: xs, z ∈ Δ := fun z hz =>
    hlive z (live_letVars_mem (by
      rw [hval]
      simp only [RC.letVars, argsVars_fvars hargs]
      exact hz)) (hxobj z hz)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fvar h args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by simp; omega)
  have hyO : d.fvarId ∉ Δ.filter (fun z => !(RC.live C k).contains z && !(h :: xs).eraseDups.contains z) ++
      Δ.filter (fun z => (RC.live C k).contains z) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.appN _ env ρ _ V [] B' Bf Pre A Bk d _ h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx
    hspec hchain (fun _ h => by cases h) hyO (by simp) (by simp at hB'; omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun z => !(RC.live C k).contains z && !(h :: xs).eraseDups.contains z),
      InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- `passFragJ_appN` with the continuation derived for the application's results only. -/
theorem passFragJ_appNR {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {Bf : IVal → IVal → Nat} {Pre : IVal → IVal → Prop} {A Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {h : FVarId} {args : Array (Arg .impure)} {xs : List FVarId} {vh : IVal}
    {vs : List IVal}
    (hval : d.value = .fvar h args) (hargs : args.toList = xs.map Arg.fvar) (hty : rtyOf d.type = .ok .obj)
    (hqh : ∃ q, env.vars[h]? = some (q, .obj)) (hqx : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hρh : ρ.find? h = some vh) (hfh : IVal.FirstClass vh)
    (hρx : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hspec : ApplySpecC R Pg call Bf Pre) (hchain : ChainC Pg Bf Pre A vh vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length * A + xs.length + 1 + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → (∃ n, applyVal Pg n vh vs = .ok w) → PassFragJ R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxs : ∀ z ∈ h :: xs, ∃ q, env.vars[z]? = some (q, .obj) := by
    intro z hz
    rcases List.mem_cons.1 hz with rfl | hz
    · exact hqh
    · exact hqx z hz
  have hxobj : ∀ z ∈ h :: xs, C.isObj z = true := fun z hz => InEnv.objS (hxs z hz) hEO
  have hcons : RC.consumed C d.value = h :: xs := by
    rw [hval]
    simp only [RC.consumed, hxobj h List.mem_cons_self, ite_true]
    rw [ownedArgs_fvars (fl := []) (by simp) hargs (fun z hz => hxobj z (List.mem_cons_of_mem _ hz))]
    rfl
  have hxΔ : ∀ z ∈ h :: xs, z ∈ Δ := fun z hz =>
    hlive z (live_letVars_mem (by
      rw [hval]
      simp only [RC.letVars, argsVars_fvars hargs]
      exact hz)) (hxobj z hz)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hlive' : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, initAfter_none (show RC.initHdr (.fvar h args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJ_consume hΔ hxΔ hΔe (fun B' hB' => ?_) (by simp; omega)
  have hyO : d.fvarId ∉ Δ.filter (fun z => !(RC.live C k).contains z && !(h :: xs).eraseDups.contains z) ++
      Δ.filter (fun z => (RC.live C k).contains z) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJ.appNR _ env ρ _ V [] B' Bf Pre A Bk d _ h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx
    hspec hchain (fun _ h => by cases h) hyO (by simp) (by simp at hB'; omega) fun r w hw hcd => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun z => !(RC.live C k).contains z && !(h :: xs).eraseDups.contains z),
      InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C k
  · have hc : (RC.live C k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJ_tailY_live rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyn hyobj hlive'
  · have hc : (RC.live C k).contains d.fvarId = false := by
      cases h : (RC.live C k).contains d.fvarId
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJ_tailY_dead rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔe hD hV' hEO hyobj hyL hlive'

/-- A `let` that allocates or binds without consuming (a literal, an erased value, a nullary
    constructor): the pass's output after the binding, with `y` owned at the head. -/
theorem fragJ_bindTail {C : RC.Ctx} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJ R Pg call Tx C Js env' ρ' B k) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hEO : EnvObjS C env)
    (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C k, C.isObj z = true → z ≠ y → z ∈ Δ) :
    RCFragJ R Pg call Tx Js env' ρ' (y :: Δ) V B
      (if (C.isObj y && !(RC.live C k).contains y) = true then
        RC.mkDec y (RC.decs (Δ.filter fun x => !(RC.live C k).contains x)
          (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++
            if (C.isObj y && (RC.live C k).contains y) = true then [y] else []) k))
      else RC.decs (Δ.filter fun x => !(RC.live C k).contains x)
          (RC.rcCode C (Δ.filter (fun x => (RC.live C k).contains x) ++
            if (C.isObj y && (RC.live C k).contains y) = true then [y] else []) k)) := by
  have hV' : ∀ z ∈ V, InEnv env' z := fun z hz => (hV z hz).insert hv
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C k).contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : y ∈ RC.live C k
  · have hc : (RC.live C k).contains y = true := List.contains_iff_mem.2 hyL
    simp only [hc, hyobj, ite_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true,
      ite_false]
    exact fragJ_tailY_live hv ih (perm_filter_not _ Δ) hΔ hΔe hD hV' hEO hyn hyobj hlive
  · have hc : (RC.live C k).contains y = false := by
      cases h : (RC.live C k).contains y
      · rfl
      · exact absurd (List.contains_iff_mem.1 h) hyL
    simp only [hc, hyobj, Bool.not_false, Bool.and_true, ite_true, Bool.and_false, Bool.false_eq_true,
      ite_false, List.append_nil]
    exact fragJ_tailY_dead hv ih (perm_filter_not _ Δ) hΔ hΔe hD hV' hEO hyobj hyL hlive

theorem passFragJ_lit {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat}
    (hval : d.value = .lit (.nat n)) (hn : n < 2 ^ 63) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .num n) :: ρ) (B - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.lit (.nat n)) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true]
  refine RCFragJ.lit _ env ρ Δ V B d _ n hval hn hty hyΔ hyV hB fun r => ?_
  exact fragJ_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragJ_erased {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure}
    (hval : d.value = .erased) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .erased) :: ρ) (B - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr .erased = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true]
  refine RCFragJ.erased _ env ρ Δ V B d _ hval hty hyΔ hyV hB fun r => ?_
  exact fragJ_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragJ_ctor0 {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (hz : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (htag : ci.cidx < 2 ^ 63)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
      (B - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hs0 : ci.size = 0 := by simp at hz; exact hz.1.1
  have hargs0 : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
  have hcons : RC.consumed C d.value = [] := by
    rw [hval]; simp [RC.consumed, RC.ownedArgs, hargs0]
  have hhdr : RC.initHdr (.ctor ci args) = none := by
    simp only [RC.initHdr, hz, ite_true]
  rw [RC.rcCode]
  simp only [hcons]
  simp only [hval, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.and_true]
  refine RCFragJ.ctor0 _ env ρ Δ V B d _ ci args hval hty hsz hz htag hyΔ hyV hB fun r => ?_
  exact fragJ_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo


/-! ## `jmp` -/

/-- The increments of the pass, with the variables of the zero increments not necessarily owned. -/
theorem fragJ_incs' {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.2 ≠ 0 → p.1 ∈ O ∨ p.1 ∈ V) → (∀ p ∈ l, p.2 ≠ 0 → ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragJ R Pg call Tx Js env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragJ R Pg call Tx Js env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragJ_incs' l (fun p hp h0 => hacc p (List.mem_cons_of_mem _ hp) h0)
        (fun p hp h0 => hobj p (List.mem_cons_of_mem _ hp) h0) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · rename_i hn
      have hn0 : n ≠ 0 := by simpa using hn
      obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self hn0
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc _ env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self hn0)
        (by omega) rfl ?_
      refine fragJ_incs' l (fun p hp h0 => ?_) (fun p hp h0 => hobj p (List.mem_cons_of_mem _ hp) h0)
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) h0 with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragJ.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

theorem count_incsList_map (f : FVarId → Nat) (a : FVarId) :
    ∀ {D : List FVarId}, D.Nodup →
      List.count a (incsList (D.map fun x => (x, f x))) = if a ∈ D then f a else 0
  | [], _ => by simp [incsList]
  | b :: D, hD => by
    have hbD : b ∉ D := (List.nodup_cons.1 hD).1
    have ih := count_incsList_map f a (List.nodup_cons.1 hD).2
    simp only [List.map_cons, incsList, List.flatMap_cons, List.count_append, List.count_replicate] at ih ⊢
    rw [ih]
    by_cases hab : b = a
    · subst hab; simp [hbD]
    · have : (b == a) = false := beq_false_of_ne hab
      have : a ≠ b := fun h => hab h.symm
      simp [*]

/-- **The settling of a jump**: with the owned references `Δ` (no repetitions) containing the
    needed `need`, the references after the decrements and increments of `settle` are `need`. -/
theorem settle_perm {Δ need : List FVarId} (hΔ : Δ.Nodup) (hn : ∀ x ∈ need, x ∈ Δ) :
    (incsList (Δ.map fun x => (x, RC.count need x - 1)) ++
      Δ.filter (fun x => !(RC.count need x == 0))).Perm need := by
  refine List.perm_iff_count.2 fun a => ?_
  rw [List.count_append, count_incsList_map _ _ hΔ, count_filter_eq]
  have hRC : RC.count need a = List.count a need := rfl
  rw [hRC]
  by_cases ha : a ∈ Δ
  · have hc : List.count a Δ = 1 := hΔ.count_of_mem ha
    simp only [ha, ite_true, hc]
    by_cases h0 : List.count a need = 0
    · simp [h0]
    · simp only [h0, beq_iff_eq, Bool.not_eq_true', decide_eq_false_iff_not, not_false_eq_true,
        ite_true]
      have : (List.count a need == 0) = false := by simpa using h0
      simp only [this, Bool.not_false, ite_true]
      omega
  · have h0 : List.count a need = 0 := List.count_eq_zero.2 fun h => ha (hn a h)
    have : List.count a Δ = 0 := List.count_eq_zero.2 ha
    simp [ha, h0, this]

theorem length_le_of_nodup_sub {l₁ l₂ : List FVarId} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hs : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  have hp : (l₂.filter (fun x => l₁.contains x)).Perm l₁ := by
    refine List.perm_iff_count.2 fun a => ?_
    rw [count_filter_eq]
    by_cases ha : a ∈ l₁
    · rw [if_pos (List.contains_iff_mem.2 ha), h₂.count_of_mem (hs a ha), h₁.count_of_mem ha]
    · have : l₁.contains a = false := by
        cases h : l₁.contains a
        · rfl
        · exact absurd (List.contains_iff_mem.1 h) ha
      rw [this, List.count_eq_zero.2 ha]; rfl
  rw [← hp.length_eq]; exact List.length_filter_le _ _

theorem live_jmp_arg {C : RC.Ctx} {j : FVarId} {args : Array (Arg .impure)} {z : FVarId}
    (hz : z ∈ RC.argsVars args) : z ∈ RC.live C (.jmp j args) := by
  unfold RC.live; rw [RC.fv]; exact List.mem_append_left _ hz

theorem live_jmp_fv {C : RC.Ctx} {j : FVarId} {args : Array (Arg .impure)} {z : FVarId}
    (hz : z ∈ C.jpFV j) : z ∈ RC.live C (.jmp j args) := by
  unfold RC.live; rw [RC.fv]; exact List.mem_append_right _ hz

theorem passFragJ_jmp {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {s : JpC} {j : FVarId}
    {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy}
    (hs : s ∈ Js) (hjp : env.jps[j]? = some (s.l, ps)) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hρj : ρ.find? j = some (.jp s.ρ' s.xs s.body)) (hxl : s.xs.length = vs.length) (hpre : s.Pre vs)
    (hB : s.Bj vs + xs.length ≤ B)
    (henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) → env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e)
    (hfv : C.jpFV j = s.own) (hfl : ∀ b ∈ C.jpObj j, b = true) (hnd : s.own.Nodup) :
    PassFragJ R Pg call Tx C Js env ρ B (.jmp j args) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hown' : ∀ z ∈ s.own, InEnv env z := fun z hz => by
    obtain ⟨q, hq⟩ := hown z hz; exact ⟨q, henv z q .obj hq⟩
  have hneed : RC.ownedArgs C (C.jpObj j) args ++ C.jpFV j = xs ++ s.own := by
    rw [ownedArgs_fvars hfl hargs hxobj, hfv]
  have hsub : ∀ x ∈ xs ++ s.own, x ∈ Δ := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact hlive x (live_jmp_arg (by rw [argsVars_fvars hargs]; exact hx)) (hxobj x hx)
    · exact hlive x (live_jmp_fv (by rw [hfv]; exact hx)) ((hown' x hx).objS hEO)
  rw [RC.rcCode]
  unfold RC.settle
  rw [hneed]
  -- the decrements of the owned variables not needed
  refine RCFragJ.of_perm (List.filter_append_perm (fun x => RC.count (xs ++ s.own) x == 0) Δ).symm
    (fragJ_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
      (W := if Δ.filter (fun x => RC.count (xs ++ s.own) x == 0) = [] then V else [])
      (fun h => by simp [h]) (fun h => by simp [h]) ?_)
  -- the increments
  have hperm := settle_perm hΔ hsub
  have hlen' := hperm.length_eq
  rw [List.length_append, List.length_append, incsList_length] at hlen'
  have hownle : s.own.length ≤ (Δ.filter fun x => !(RC.count (xs ++ s.own) x == 0)).length := by
    refine length_le_of_nodup_sub hnd (hΔ.filter _) fun z hz => List.mem_filter.2 ⟨hsub z
      (List.mem_append_right _ hz), ?_⟩
    have : 0 < List.count z (xs ++ s.own) := List.count_pos_iff.2 (List.mem_append_right _ hz)
    have e : RC.count (xs ++ s.own) z = List.count z (xs ++ s.own) := rfl
    have hne : List.count z (xs ++ s.own) ≠ 0 := by omega
    rw [e]; simpa using hne
  refine fragJ_incs' _ (fun p hp h0 => .inl ?_) (fun p hp h0 => ?_) (by omega) ?_
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    refine List.mem_filter.2 ⟨hx, ?_⟩
    have : RC.count (xs ++ s.own) x ≠ 0 := by simp at h0; omega
    simpa using this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    exact hΔe x hx
  · refine RCFragJ.of_perm hperm ?_
    exact .jmp Js env ρ _ _ s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre
      (by omega) henv hown hρ'

/-! ## `jp` -/

/-- The free variables are monotone in those of the join points. -/
theorem fv_mono : ∀ (c : Code .impure) (J₁ J₂ : FVarId → List FVarId), (∀ j z, z ∈ J₁ j → z ∈ J₂ j) →
    ∀ z, z ∈ RC.fv J₁ c → z ∈ RC.fv J₂ c
  | .let d k, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ hm
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hm
      exact List.mem_append_right _ (List.mem_filter.2 ⟨fv_mono k J₁ J₂ hJ z h1, h2⟩)
  | .jp d k, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    refine fv_mono k _ _ (fun j y hy => ?_) z hm
    split at hy
    · rename_i hj
      rw [if_pos hj]
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
      exact List.mem_filter.2 ⟨fv_mono d.value J₁ J₂ hJ y h1, h2⟩
    · rename_i hj
      rw [if_neg hj]; exact hJ j y hy
  | .jmp j args, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_append.1 hm with hm | hm
    · exact List.mem_append_left _ hm
    · exact List.mem_append_right _ (hJ j z hm)
  | .cases cs, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · obtain ⟨⟨a, h⟩, ha, hz⟩ := List.mem_flatMap.1 hm
      exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, h⟩, ha, fv_mono a.getCode J₁ J₂ hJ z hz⟩)
  | .return x, _, _, _, z, hm => by rw [RC.fv] at hm ⊢; exact hm
  | .unreach _, _, _, _, z, hm => by rw [RC.fv] at hm; simp at hm
  | .uset x i y k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    simp only [List.mem_cons] at hm ⊢
    rcases hm with hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (fv_mono k J₁ J₂ hJ z hm))
  | .sset x i off y ty k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    simp only [List.mem_cons] at hm ⊢
    rcases hm with hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (fv_mono k J₁ J₂ hJ z hm))
  | .inc x n cc pp k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fv_mono k J₁ J₂ hJ z hm)
  | .dec x n cc pp o k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fv_mono k J₁ J₂ hJ z hm)
  | .oset x i y k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hm ⊢
    rcases hm with hm | hm | hm
    · exact .inl hm
    · exact .inr (.inl hm)
    · exact .inr (.inr (fv_mono k J₁ J₂ hJ z hm))
  | .setTag x i k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fv_mono k J₁ J₂ hJ z hm)
  | .del x k hh, J₁, J₂, hJ, z, hm => by
    rw [RC.fv] at hm ⊢
    rcases List.mem_cons.1 hm with hm | hm
    · exact hm ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (fv_mono k J₁ J₂ hJ z hm)
  | .fun _ _ p, _, _, _, _, _ => nomatch p
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem h; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem any_fvarId_iff {d : FunDecl .impure} {z : FVarId} :
    (d.params.toList.any fun p => p.fvarId == z) = true ↔ z ∈ jpParams d := by
  simp only [List.any_eq_true, beq_iff_eq, jpParams, List.mem_map]

/-- The variables of the body's environment: the parameters (objects) and those of the
    definition. -/
theorem envB_cases {d : FunDecl .impure} {names : List String} {ps : List RTy}
    {M : Std.HashMap FVarId (String × RTy)}
    (hn : names.length = d.params.size) (hp : ps.length = d.params.size) (hnd : (jpParams d).Nodup)
    (hpo : ∀ t ∈ ps, t = .obj) {z : FVarId} {q : String} {t : RTy}
    (h : (foldVars (d.params.toList.zip (names.zip ps)) M)[z]? = some (q, t)) :
    (z ∈ jpParams d ∧ t = .obj) ∨ (z ∉ jpParams d ∧ M[z]? = some (q, t)) := by
  have hfst := jpParams_fst (d := d) (names := names) (ps := ps) hn hp
  by_cases hz : z ∈ jpParams d
  · refine .inl ⟨hz, ?_⟩
    rw [← hfst] at hz hnd
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    rw [foldVars_get _ M hnd e he] at h
    have ht : e.2.2 ∈ ps := (List.of_mem_zip (List.of_mem_zip he).2).2
    have := Option.some.inj h
    rw [← hpo _ ht, this]
  · refine .inr ⟨hz, ?_⟩
    rw [← foldVars_get_not _ M z (by rw [hfst]; exact hz)]; exact h

theorem envB_param {d : FunDecl .impure} {names : List String} {ps : List RTy}
    {M : Std.HashMap FVarId (String × RTy)}
    (hn : names.length = d.params.size) (hp : ps.length = d.params.size) (hnd : (jpParams d).Nodup)
    (hpo : ∀ t ∈ ps, t = .obj) :
    ∀ z ∈ jpParams d, ∃ q, (foldVars (d.params.toList.zip (names.zip ps)) M)[z]? = some (q, .obj) := by
  intro z hz
  have hfst := jpParams_fst (d := d) (names := names) (ps := ps) hn hp
  rw [← hfst] at hz hnd
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
  refine ⟨e.2.1, ?_⟩
  rw [foldVars_get _ M hnd e he]
  have ht : e.2.2 ∈ ps := (List.of_mem_zip (List.of_mem_zip he).2).2
  rw [← hpo _ ht]

theorem passFragJ_jp {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {Bj : List IVal → Nat} {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hCp : ∀ p ∈ jpParams d, C.isObj p = true)
    (hlv : ∀ z ∈ RC.live C d.value, z ∉ jpParams d → z ∈ RC.live C (.jp d k))
    (ihk : ∀ (own : List FVarId) (body : Code .impure) (l : String), own.Nodup →
      (∀ z ∈ own, InEnv env z) → (∀ z ∈ own, z ∉ jpParams d) →
      PassFragJ R Pg call Tx
        { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
        ((⟨d.fvarId, l, env, ρ, jpParams d, body, own, Bj, Pre⟩ : JpC) :: Js)
        { env with jps := env.jps.insert d.fvarId (l, ps) } ((d.fvarId, .jp ρ (jpParams d) body) :: ρ) B k)
    (ihb : ∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
      PassFragJ R Pg call Tx C Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
        (bindParams ρ (jpParams d) vs) (Bj vs) d.value) :
    PassFragJ R Pg call Tx C Js env ρ B (.jp d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hobjP : RC.objParams C d.params = jpParams d := by
    unfold RC.objParams jpParams
    exact objParams_all _ fun p hp => hCp _ (List.mem_map.2 ⟨p, hp, rfl⟩)
  have hpl : ps.length = d.params.size := by
    have := mapM_rtyOf_length _ _ hps; simpa using this
  rw [RC.rcCode, hobjP]
  try dsimp only
  generalize hb: List.filter (fun x => !d.params.toList.any fun x_1 => x_1.fvarId == x) (RC.live C d.value) = b
  generalize hown : List.filter (fun x => b.contains x) Δ = own
  have hbm : ∀ z, z ∈ b ↔ z ∈ RC.live C d.value ∧ z ∉ jpParams d := by
    intro z; rw [← hb, List.mem_filter, Bool.not_eq_true', ← Bool.not_eq_true, any_fvarId_iff]
  have hom : ∀ z, z ∈ own ↔ z ∈ Δ ∧ z ∈ b := by
    intro z; rw [← hown, List.mem_filter, List.contains_iff_mem]
  have hownd : own.Nodup := by rw [← hown]; exact hΔ.filter _
  have hownE : ∀ z ∈ own, InEnv env z := fun z hz => hΔe z ((hom z).1 hz).1
  have hownP : ∀ z ∈ own, z ∉ jpParams d := fun z hz => ((hbm z).1 ((hom z).1 hz).2).2
  refine RCFragJ.jp Js env ρ Δ V B _ _ ps own Bj Pre hps hpo hnd hownP (fun l => ?_)
    (fun names vs hn hpre => ?_)
  · -- the continuation, with the join point in the context of the pass
    refine ihk own _ l hownd hownE hownP Δ V hΔ hΔe hV hEO ?_
    intro z hz hzo
    refine hlive z ?_ hzo
    unfold RC.live at hz ⊢
    rw [RC.fv]
    refine fv_mono k _ _ (fun j y hy => ?_) z hz
    unfold RC.Ctx.jpFV at hy
    simp only [List.find?_cons] at hy
    by_cases hj : d.fvarId = j
    · subst hj
      have : (d.fvarId == d.fvarId) = true := beq_self_eq_true _
      simp only [this, Option.map_some, Option.getD_some] at hy
      simp only [this, ite_true]
      have hy' := ((hom y).1 hy).2
      rw [← hb] at hy'
      exact hy'
    · have h1 : (d.fvarId == j) = false := beq_false_of_ne hj
      have h2 : (j == d.fvarId) = false := beq_false_of_ne fun e => hj e.symm
      simp only [h1, Bool.false_eq_true, ite_false] at hy
      simp only [h2, Bool.false_eq_true, ite_false]
      exact hy
  · -- the body
    have hpE := envB_param (M := env.vars) hn hpl hnd hpo
    refine fragJ_tail (ihb names vs hn hpre) (D := (jpParams d).filter fun x => !(RC.live C d.value).contains x)
      (Δk := own ++ (jpParams d).filter fun x => (RC.live C d.value).contains x) ?_ ?_ ?_ ?_ (fun z hz => by cases hz)
      ?_ ?_
    · refine (List.Perm.append_right own (perm_filter_not (fun x => (RC.live C d.value).contains x)
        (jpParams d))).trans ?_
      rw [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · refine List.nodup_append.2 ⟨hownd, hnd.filter _, fun a ha c hc e => ?_⟩
      subst e
      exact hownP a ha (List.mem_filter.1 hc).1
    · intro z hz
      rcases List.mem_append.1 hz with hz | hz
      · obtain ⟨q, hq⟩ := hownE z hz
        refine ⟨q, ?_⟩
        show (foldVars _ env.vars)[z]? = _
        rw [foldVars_get_not _ _ _ (by rw [jpParams_fst (d := d) hn hpl]; exact hownP z hz)]; exact hq
      · exact hpE z (List.mem_filter.1 hz).1
    · intro z hz; exact hpE z (List.mem_filter.1 hz).1
    · intro z q t hz
      rcases envB_cases hn hpl hnd hpo hz with ⟨hzp, rfl⟩ | ⟨_, hz'⟩
      · exact ⟨fun _ => hCp z hzp, fun _ => rfl⟩
      · exact hEO z q t hz'
    · intro z hz hzo
      by_cases hzp : z ∈ jpParams d
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨hzp, List.contains_iff_mem.2 hz⟩)
      · refine List.mem_append_left _ ((hom z).2 ⟨hlive z (hlv z hz hzp) hzo, (hbm z).2 ⟨hz, hzp⟩⟩)


/-! ## Scalars -/

theorem passFragJ_slit {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {l : LitValue} {n w : Nat}
    (hval : d.value = .lit l) (hl : litUInt l = some (n, w)) (hty : rtyOf d.type = .ok (.u w))
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
      ((d.fvarId, .num n) :: ρ) B k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hhdr : RC.initHdr (.lit l) = none := by cases l <;> rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.and_true, hyobj, Bool.false_and, Bool.false_eq_true,
    ite_false, List.append_nil]
  refine RCFragJ.slit Js env ρ Δ V B d _ l n w hval hl hty hyΔ hyV fun r => ?_
  refine fragJ_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hV z hz).insertS rfl ((hV z hz).ne hyn))
    (hEO.insertS rfl hyobj) ?_
  intro z hz hzo
  have hzy : z ≠ d.fvarId := fun e => by subst e; rw [hyobj] at hzo; cases hzo
  exact List.mem_filter.2 ⟨hlive z (live_let_mem hz hzy) hzo, List.contains_iff_mem.2 hz⟩

/-- The pass on a scalar projection: `x` is borrowed (live at the `let`, so owned), the dead
    owned variables are released after it. -/
theorem passFragJ_sproj {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n off : Nat} {x : FVarId} {q : String} {w : Nat} {ci : CtorInfo}
    {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .sproj n off x) (hty : rtyOf d.type = .ok (.u w))
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n + off)).map (·.2) = some v)
    (hn : n = ctorWords ci) (hwid : scalarWidth R ci (n + off) = w / 8)
    (hss : off + w / 8 ≤ ci.ssize)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
      ((d.fvarId, .num v) :: ρ) B k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxΔ : x ∈ Δ := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hhdr : RC.initHdr (.sproj n off x) = none := rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.and_true, hyobj, Bool.false_and, Bool.false_eq_true,
    ite_false, List.append_nil]
  refine RCFragJ.sproj Js env ρ Δ V B d _ n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss
    (.inl hxΔ) hyΔ hyV fun r => ?_
  refine fragJ_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hV z hz).insertS rfl ((hV z hz).ne hyn))
    (hEO.insertS rfl hyobj) ?_
  intro z hz hzo
  have hzy : z ≠ d.fvarId := fun e => by subst e; rw [hyobj] at hzo; cases hzo
  exact List.mem_filter.2 ⟨hlive z (live_let_mem hz hzy) hzo, List.contains_iff_mem.2 hz⟩

/-- The pass on a `usize` projection: `x` is borrowed (live at the `let`, so owned), the dead
    owned variables are released after it. -/
theorem passFragJ_uproj {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat} {x : FVarId} {q : String} {ci : CtorInfo}
    {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .uproj n x) (hty : rtyOf d.type = .ok (.u 64))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n)).map (·.2) = some v) (hn : n < ctorWords ci)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u 64) }
      ((d.fvarId, .num v) :: ρ) B k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hxΔ : x ∈ Δ := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  have hhdr : RC.initHdr (.uproj n x) = none := rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.and_true, hyobj, Bool.false_and, Bool.false_eq_true,
    ite_false, List.append_nil]
  refine RCFragJ.uproj Js env ρ Δ V B d _ n x q ci objs sc v hval hty hq hx hv hn
    (.inl hxΔ) hyΔ hyV fun r => ?_
  refine fragJ_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hV z hz).insertS rfl ((hV z hz).ne hyn))
    (hEO.insertS rfl hyobj) ?_
  intro z hz hzo
  have hzy : z ≠ d.fvarId := fun e => by subst e; rw [hyobj] at hzo; cases hzo
  exact List.mem_filter.2 ⟨hlive z (live_let_mem hz hzy) hzo, List.contains_iff_mem.2 hz⟩

theorem passFragJ_scases {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {w kv : Nat} {code₀ : Code .impure} {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀)
    (ih0 : PassFragJ R Pg call Tx C Js env ρ B code₀)
    {Jss : Nat → List JpC}
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
      PassFragJ R Pg call Tx C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFragJ R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJ.scases _ env ρ Δ V B _ q w kv (altTail C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs Jss
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJ_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj hdt
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts[j].getCode =
        altTail C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e] at hdt ⊢
    have hdt' : deadTail cs.alts[j].getCode = false := by
      cases h : deadTail cs.alts[j].getCode
      · rfl
      · rw [deadTail_altTail h] at hdt; cases hdt
    exact fragJ_altTail (ih j hj' hdt') hΔ hΔe hV hEO fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-- The pass on scalar `cases` with a derivation of the taken alternative only. -/
theorem passFragJ_scasesT {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {w kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀)
    (ih0 : PassFragJ R Pg call Tx C Js env ρ B code₀) :
    PassFragJ R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJ.scasesT _ env ρ Δ V B _ q w kv (altTail C Δ code₀)
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJ_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)

/-! ## Builtin calls and `cases` on a boxed number -/

/-- The pass on a builtin call with an object result: the arguments are borrowed, the dead owned
    variables are released after the call. -/
theorem passFragJ_primO {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    {ps : List RTy} {w : IVal}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hsig : PrimSig Pg f ps .obj) (hspec : PrimSpecC R Pg call f ps .obj)
    (hcd : ∃ n, callDecl Pg n f vs = .ok w) (hCf : C.params f = none)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, w) :: ρ) (B - 1) k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, hCf, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.fap f args) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.and_true]
  refine RCFragJ.primO _ env ρ Δ V B d _ f args xs vs ps w hval hty hargs hxt hxv hsig hspec hcd hyΔ hyV
    hB fun r => ?_
  exact fragJ_bindTail rfl (ih r) hΔ hΔe hV hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

/-- The pass on a builtin call with a scalar result. -/
theorem passFragJ_primS {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal}
    {ps : List RTy} {wd : Nat} {w : IVal}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok (.u wd))
    (hargs : args.toList = xs.map Arg.fvar)
    (hxt : ListRel (fun x t => ∃ q, env.vars[x]? = some (q, t)) xs ps)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hsig : PrimSig Pg f ps (.u wd)) (hspec : PrimSpecC R Pg call f ps (.u wd))
    (hcd : ∃ n, callDecl Pg n f vs = .ok w) (hCf : C.params f = none)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = false)
    (ih : ∀ r, PassFragJ R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .u wd) }
      ((d.fvarId, w) :: ρ) B k) :
    PassFragJ R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔe hV hEO hlive
  have hyΔ : d.fvarId ∉ Δ := fun h => (hΔe _ h).ne hyn rfl
  have hyV : d.fvarId ∉ V := fun h => (hV _ h).ne hyn rfl
  rw [RC.rcCode]
  simp only [hval, RC.consumed, hCf, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.fap f args) = none from rfl),
    List.contains_nil, Bool.not_false, Bool.and_true, hyobj, Bool.false_and, Bool.false_eq_true,
    ite_false, List.append_nil]
  refine RCFragJ.primS Js env ρ Δ V B d _ f args xs vs ps wd w hval hty hargs hxt hxv hsig hspec hcd hyΔ
    hyV fun r => ?_
  refine fragJ_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insertS rfl
      ((hΔe z (List.mem_filter.1 hz).1).ne hyn))
    (fun z hz => (hV z hz).insertS rfl ((hV z hz).ne hyn))
    (hEO.insertS rfl hyobj) ?_
  intro z hz hzo
  have hzy : z ≠ d.fvarId := fun e => by subst e; rw [hyobj] at hzo; cases hzo
  exact List.mem_filter.2 ⟨hlive z (live_let_mem hz hzy) hzo, List.contains_iff_mem.2 hz⟩

/-- The pass on `cases` on a boxed number, with a derivation of the taken alternative only. -/
theorem passFragJ_casesN {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList kv = some code₀)
    (ih0 : PassFragJ R Pg call Tx C Js env ρ B code₀) :
    PassFragJ R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔe hV hEO hlive
  rw [rcCode_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTail C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C c, C.isObj z = true → z ∈ Δ := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJ.casesN _ env ρ Δ V B _ q kv (altTail C Δ code₀)
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_map, halt]; rfl
  · rw [hd]; exact .inl (hlive _ live_cases_discr (InEnv.objS (env := env) ⟨q, hq⟩ hEO))
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJ_altTail ih0 hΔ hΔe hV hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)

/-! ## The theorem -/

/-- **The pass's output with join points is in the counted fragment**: for source code with the
    source judgment `SrcLJ` (with the pass's context `C` and the enclosing join points `Js`), the
    output `rcCode C Δ c` of the pass with counted headers is in `RCFragJ` for every owned list `Δ`
    without repetitions that holds every live object variable of `c`, and every accessible list
    `V` of variables of the environment, all of whose variables are objects. -/
theorem rcCode_fragJ {C : RC.Ctx} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (h : SrcLJ R Pg call C Js env ρ B c) : C.init = true → PassFragJ R Pg call Tx C Js env ρ B c := by
  induction h with
  | ret C Js env ρ B x q w hq hx hfc => intro _; exact passFragJ_ret hq hx hfc
  | oproj C Js env ρ B d k i x q ci objs sc w hval hty hq hx htag hw hfc hyn hyobj hB _ ih =>
    intro hinit; exact passFragJ_oproj hval hty hq hx htag hw hfc hyn hyobj hB fun r => ih r hinit
  | cases C Js env ρ B cs q ci os sc code₀ ρs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro hinit; exact passFragJ_cases hq hx hw halt (ih0 hinit) fun j hj hdt => ih j hj hdt hinit
  | casesT C Js env ρ B cs q ci os sc code₀ hq hx hw halt _ ih0 =>
    intro hinit; exact passFragJ_casesT hq hx hw halt (ih0 hinit)
  | pap C Js env ρ xs B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyn hyobj hB _
      ih =>
    intro hinit
    exact passFragJ_pap hinit hval hty hsig hclo hRf har hargs hxv hxo hlt hyn hyobj hB fun r => ih r hinit
  | ctor C Js env ρ xs B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj
      hB _ ih =>
    intro hinit
    exact passFragJ_ctor hinit hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyn hyobj hB
      fun r => ih r hinit
  | app C Js env ρ B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hyn hyobj hB _ ih =>
    intro hinit
    exact passFragJ_app hval hty hqh hqx hρh hfh hρx hfx hspec hpre hyn hyobj hB
      fun r w hw => ih r w hw hinit
  | appR C Js env ρ B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hyn hyobj hB _ ih =>
    intro hinit
    exact passFragJ_appR hval hty hqh hqx hρh hfh hρx hfx hspec hpre hyn hyobj hB
      fun r w hw hcd => ih r w hw hcd hinit
  | appN C Js env ρ B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain hyn
      hyobj hB _ ih =>
    intro hinit
    exact passFragJ_appN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hyn hyobj hB
      fun r w hw => ih r w hw hinit
  | appNR C Js env ρ B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain hyn
      hyobj hB _ ih =>
    intro hinit
    exact passFragJ_appNR hval hargs hty hqh hqx hρh hfh hρx hspec hchain hyn hyobj hB
      fun r w hw hcd => ih r w hw hcd hinit
  | call C Js env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    intro hinit
    exact passFragJ_call hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB
      fun r w hw => ih r w hw hinit
  | callR C Js env ρ xs B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen hpar hfl
      hspec hpre hyn hyobj hB _ ih =>
    intro hinit
    exact passFragJ_callR hval hty hargs hxv hxo hsig hps hlen hpar hfl hspec hpre hyn hyobj hB
      fun r w hw hcd => ih r w hw hcd hinit
  | lit C Js env ρ B d k n hval hn hty hyn hyobj hB _ ih =>
    intro hinit; exact passFragJ_lit hval hn hty hyn hyobj hB fun r => ih r hinit
  | erased C Js env ρ B d k hval hty hyn hyobj hB _ ih =>
    intro hinit; exact passFragJ_erased hval hty hyn hyobj hB fun r => ih r hinit
  | ctor0 C Js env ρ B d k ci args hval hty hsz hz htag hyn hyobj hB _ ih =>
    intro hinit; exact passFragJ_ctor0 hval hty hsz hz htag hyn hyobj hB fun r => ih r hinit
  | slit C Js env ρ B d k l n w hval hl hty hyn hyobj _ ih =>
    intro hinit; exact passFragJ_slit hval hl hty hyn hyobj fun r => ih r hinit
  | sproj C Js env ρ B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hyn hyobj _ ih =>
    intro hinit
    exact passFragJ_sproj hval hty hw hq hx hv hn hwid hss hyn hyobj fun r => ih r hinit
  | uproj C Js env ρ B d k n x q ci objs sc v hval hty hq hx hv hn hyn hyobj _ ih =>
    intro hinit
    exact passFragJ_uproj hval hty hq hx hv hn hyn hyobj fun r => ih r hinit
  | scases C Js env ρ B cs q w kv code₀ ρs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro hinit; exact passFragJ_scases hq hx hw halt (ih0 hinit) fun j hj hdt => ih j hj hdt hinit
  | scasesT C Js env ρ B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro hinit; exact passFragJ_scasesT hq hx hw halt (ih0 hinit)
  | jmp C Js env ρ B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
      hfv hfl hnd =>
    intro _
    exact passFragJ_jmp hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' hfv hfl hnd
  | jp C Js env ρ B d k ps Bj Pre hps hpo hnd hCp hlv _ _ ihk ihb =>
    intro hinit
    exact passFragJ_jp hps hpo hnd hCp hlv (fun own body l h1 h2 h3 => ihk own body l h1 h2 h3 hinit)
      (fun names vs hn hpre => ihb names vs hn hpre hinit)
  | casesN C Js env ρ B cs q kv code₀ hq hx hw halt _ ih0 =>
    intro hinit; exact passFragJ_casesN hq hx hw halt (ih0 hinit)
  | primO C Js env ρ B d k f args xs vs ps w hval hty hargs hxt hxv hsig hspec hcd hCf hyn hyobj hB _ ih =>
    intro hinit
    exact passFragJ_primO hval hty hargs hxt hxv hsig hspec hcd hCf hyn hyobj hB fun r => ih r hinit
  | primS C Js env ρ B d k f args xs vs ps wd w hval hty hargs hxt hxv hsig hspec hcd hCf hyn hyobj _ ih =>
    intro hinit
    exact passFragJ_primS hval hty hargs hxt hxv hsig hspec hcd hCf hyn hyobj fun r => ih r hinit

/-- **The body of a declaration after the pass, with join points**: for a declaration whose
    parameters are objects and whose body's free variables are parameters, with `SrcLJ` for the
    body (no enclosing join points), the body of `rcDecl P d true` (`rcDecl_eq`) is in `RCFragJ`
    with the parameters owned: the hypothesis of `compileDecl_cntJ_correct`. -/
theorem rcDecl_fragJ {P : IProg} {d : Decl .impure} {b : Code .impure} {tys : List RTy} {k : Nat}
    (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d) {ρ : IEnv} {B : Nat}
    (h : SrcLJ R Pg call (RC.declCtx P d true) [] (paramEnv d tys k) ρ B b) :
    RCFragJ R Pg call Tx [] (paramEnv d tys k) ρ (declParams d) [] B
      (altTail (RC.declCtx P d true) (declParams d) b) :=
  fragJ_altTail (rcCode_fragJ (Tx := Tx) h rfl) hnd (paramEnv_inEnv htl hobj hnd) (fun z hz => by cases hz)
    (paramEnv_envObj htl hobj hnd hC).toS fun z hz _ => hfv z hz

/-- **The knot's hypothesis for the pass's output with join points**: `rcDecl_fragJ` under the
    callee's specification, the hypothesis `hF` of `callSpecC_knotJ` for `rcDecl P d true`. -/
theorem rcDecl_hFJ {P Pg : IProg} {f : Name} {d : Decl .impure} {b : Code .impure} {tys : List RTy}
    (htl : tys.length = d.params.size) (hobj : ∀ t ∈ tys, t = .obj) (hnd : (declParams d).Nodup)
    (hC : ∀ z ∈ declParams d, (RC.declCtx P d true).isObj z = true)
    (hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hS : ∀ c : CallOracle, CallSpecC R Pg c f d.params.size Bf Pre →
      ∀ (vs : List IVal), vs.length = d.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs →
      ∀ k, SrcLJ R Pg c (RC.declCtx P d true) [] (paramEnv d tys k) (bindParams [] (declParams d) vs)
        (Bf vs) b) :
    ∀ c : CallOracle, CallSpecC R Pg c f d.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal), vs.length = d.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] (paramEnv d tys k) (bindParams [] (declParams d) vs) (declParams d) []
        (Bf vs) (altTail (RC.declCtx P d true) (declParams d) b) :=
  fun c hspec Tx vs hlen hfc hpre k =>
    rcDecl_fragJ (Tx := Tx) htl hobj hnd hC hfv (hS c hspec vs hlen hfc hpre k)

end PureVeir.Proof.RcMain
