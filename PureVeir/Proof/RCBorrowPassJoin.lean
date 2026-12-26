module

public import PureVeir.Proof.RCBorrowPassFrag
public import PureVeir.Proof.RCPassJoin
public import PureVeir.Proof.RCBorrowJY
import all Lean.Compiler.LCNF.Basic

/-!
# The borrowed pass's output with join points is in the J-Y fragment

The owned-only `PureVeir.Proof.RCPassJoin` (`SrcLJ`, `rcCode_fragJ`, `rcDecl_hFJ`) for the pass with
borrowed parameters `RCB.rcCodeB` and the fragment with join points and borrowed variables kept
throughout, `RCFragJY` (`PureVeir.Proof.RCBorrowJY`), with projections of borrowed variables
incremented (`C.projB = false`, so the borrowed variables of the pass are the borrowed parameters
`C.bor`):

* `SrcLJB`: the owned-only `SrcLJ` with the changes of `SrcLB` (`PureVeir.Proof.RCBorrowPassFrag`: calls
  with the callee's parameter flags and `CallSpecCB`, one unit of budget for returning a borrowed
  variable) and three premises on join points that concern the borrowed variables: at a `jmp`, the
  owned free variables of the join point's body are not borrowed and the borrowed variables are
  variables of the join point's defining environment; at a `jp`, no parameter is borrowed;
* `rcCodeB_fragJY` (`RCBorrowPassJoin2.lean`): for source code with `SrcLJB`, the pass's output
  `rcCodeB C Δ c` is in `RCFragJY` with the borrowed variables `C.bor`;
* `rcDeclB_hFJ` (`RCBorrowPassJoin2.lean`): the hypothesis `hF` of `callSpecCBY_knotJ` for the
  body of `rcDeclB P S d true false`.

The lemmas for the rules of `SrcLB` are those of `RCBorrowPassFrag.lean` with `RCFragJY` in place
of `RCFragY` (generated from that file); this file has them and the source judgment, the second
file the rules for join points and scalars and the theorems.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {R : RtCtx} {Pg : IProg} {call : CallOracle} {Tx : List Nat} {Yv : List FVarId}
  {Js : List JpC}

/-! ## Weakening -/

/-- A derivation of `RCFragJY` holds with any larger budget. -/
theorem RCFragJY.mono_budget {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat}
    {c : Code .impure} (h : RCFragJY R Pg call Tx Yv Js env ρ O V B c) :
    ∀ {B'}, B ≤ B' → RCFragJY R Pg call Tx Yv Js env ρ O V B' c := by
  induction h with
  | ret Js env ρ V B x q w hq hx hfc => intro B' _; exact .ret _ env ρ V B' x q w hq hx hfc
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro B' hB
    exact .inc _ env ρ O V B' x N cc pp k h q hq hacc (by omega) hm (ih (by omega))
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro B' hB
    exact .dec _ env ρ O' V V' B' x N cc pp o k h q hq hV' (ih (by omega))
  | oproj Js env ρ O V B d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV hyY _ ih =>
    intro B' hB
    exact .oproj _ env ρ O V B' d k i x q ci objs sc w hval hty hq hx htag hw hfc hacc hyO hyV hyY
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
      hyY hB1 _ ih =>
    intro B' hB
    exact .ctor _ env ρ xs O V B' d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
      hyO hyV hyY (by omega) fun r => ih r (by omega)
  | pap Js env ρ xs O V B d k f fd ps rt args vs hY hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV
      hB1 _ ih =>
    intro B' hB
    exact .pap _ env ρ xs O V B' d k f fd ps rt args vs hY hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV (by omega) fun r => ih r (by omega)
  | app Js env ρ O V V' B Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO
      hyV hB1 hk _ =>
    intro B' hB
    exact .app _ env ρ O V V' B' Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre
      hV' hyO hyV (by omega) hk
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO
      hyV hB1 hk _ =>
    intro B' hB
    exact .appR _ env ρ O V V' B' Bf Pre Bk d k h x vh vx hY hval hty hqh hqx hρh hfh hρx hfx hspec hpre
      hV' hyO hyV (by omega) hk
  | appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .appN _ env ρ O V V' B' Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec
      hchain hV' hyO hyV (by omega) hk
  | appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB1 hk _ =>
    intro B' hB
    exact .appNR _ env ρ O V V' B' Bf Pre A Bk d k h args xs vh vs hY hval hargs hty hqh hqx hρh hfh hρx hspec
      hchain hV' hyO hyV (by omega) hk
  | callB Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen
      hfl hspec hpre hbor hV' hyO hyV hyY hB1 hk _ =>
    intro B' hB
    exact .callB _ env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps
      hlen hfl hspec hpre hbor hV' hyO hyV hyY (by omega) hk
  | callBR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps hlen
      hfl hspec hpre hbor hV' hyO hyV hyY hB1 hk _ =>
    intro B' hB
    exact .callBR _ env ρ xs O V V' B' Bf Pre Bk d k f args vs fd ps fl hval hty hargs hxv hxo hsig hps
      hlen hfl hspec hpre hbor hV' hyO hyV hyY (by omega) hk
  | lit Js env ρ O V B d k n hval hn hty hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .lit _ env ρ O V B' d k n hval hn hty hyO hyV hyY (by omega) fun r => ih r (by omega)
  | erased Js env ρ O V B d k hval hty hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .erased _ env ρ O V B' d k hval hty hyO hyV hyY (by omega) fun r => ih r (by omega)
  | ctor0 Js env ρ O V B d k ci args hval hty hsz hz htag hyO hyV hyY hB1 _ ih =>
    intro B' hB
    exact .ctor0 _ env ρ O V B' d k ci args hval hty hsz hz htag hyO hyV hyY (by omega)
      fun r => ih r (by omega)
  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV hyY _ ih =>
    intro B' hB'
    exact .slit Js env ρ O V B' d k l n w hval hl hty hyO hyV hyY fun r => ih r hB'
  | sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc hyO hyV
      hyY _ ih =>
    intro B' hB'
    exact .sproj Js env ρ O V B' d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc
      hyO hyV hyY fun r => ih r hB'
  | uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV hyY _ ih =>
    intro B' hB'
    exact .uproj Js env ρ O V B' d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV hyY
      fun r => ih r hB'
  | scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt _ hall ih0 _ =>
    intro B' hB'
    exact .scases Js env ρ O V B' cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt (ih0 hB') hall
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro B' hB'
    exact .scasesT Js env ρ O V B' cs q w kv code₀ hq hx hw halt (ih0 hB')
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
      hYd =>
    intro B' hB'
    exact .jmp Js env ρ V B' s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre (by omega)
      henv hown hρ' hYd
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hinh hYp _ hb ihk _ =>
    intro B' hB'
    exact .jp Js env ρ O V B' d k ps own Bj Pre hps hpo hnd hown hinh hYp (fun l => ihk l hB') hb

/-- `RCFragJY` up to a permutation of the owned list. -/
theorem RCFragJY.of_perm {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId} {B : Nat}
    {c : Code .impure} (hp : O.Perm O') (h : RCFragJY R Pg call Tx Yv Js env ρ O' V B c) :
    RCFragJY R Pg call Tx Yv Js env ρ O V B c :=
  .perm _ env ρ O O' V B c hp h

/-! ## The inserted increments and decrements -/

/-- **The increments of the pass**: each variable of `l` is owned, accessible or borrowed, and an
    object; the increments use up `incsSum l` of the budget and add the references
    `incsList l`. -/
theorem fragJY_incs {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.1 ∈ O ∨ p.1 ∈ V ∨ p.1 ∈ Yv) → (∀ p ∈ l, ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragJY R Pg call Tx Yv Js env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragJY_incs l (fun p hp => hacc p (List.mem_cons_of_mem _ hp))
        (fun p hp => hobj p (List.mem_cons_of_mem _ hp)) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc _ env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self)
        (by omega) rfl ?_
      refine fragJY_incs l (fun p hp => ?_) (fun p hp => hobj p (List.mem_cons_of_mem _ hp))
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragJY.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

/-- **The decrements of the pass**: each decremented variable is an object; after the first
    decrement the accessible variables are `W`, which must be owned. -/
theorem fragJY_decs {env : Compiler.Env} {ρ : IEnv} {k : Code .impure} :
    ∀ (xs : List FVarId) {O V W : List FVarId} {B : Nat},
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → (xs = [] → W = V) →
      (xs ≠ [] → ∀ y ∈ W, y ∈ O) → RCFragJY R Pg call Tx Yv Js env ρ O W B k →
      RCFragJY R Pg call Tx Yv Js env ρ (xs ++ O) V B (RC.decs xs k)
  | [], O, V, W, B, _, hW, _, h => by
    rw [hW rfl] at h; simpa [RC.decs] using h
  | x :: xs, O, V, W, B, hobj, _, hWO, h => by
    obtain ⟨q, hq⟩ := hobj x List.mem_cons_self
    simp only [RC.decs, RC.mkDec]
    refine .dec _ env ρ (xs ++ O) V W B x 1 true false none _ rfl q hq
      (fun y hy => List.mem_append_right _ (hWO (List.cons_ne_nil _ _) y hy)) ?_
    exact fragJY_decs xs (fun z hz => hobj z (List.mem_cons_of_mem _ hz)) (fun _ => rfl)
      (fun _ => hWO (List.cons_ne_nil _ _)) (h.mono_budget (by omega))


/-- **The increments before a consuming `let`**, rearranged: the consumed `xs`, then the dead and
    the live owned variables. -/
theorem fragJY_consumeB {env : Compiler.Env} {ρ : IEnv} {Δ V xs bu L : List FVarId} {B : Nat}
    {c : Code .impure} (hΔ : Δ.Nodup) (hdisj : ∀ x ∈ Δ, x ∉ Yv) (hxs : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ Yv)
    (hΔe : ∀ z ∈ Δ, InEnv env z) (hYe : ∀ z ∈ Yv, InEnv env z)
    (h : ∀ B', B - xs.length ≤ B' →
      RCFragJY R Pg call Tx Yv Js env ρ (xs ++ (Δ.filter (fun x => !L.contains x &&
        (!xs.eraseDups.contains x || bu.contains x)) ++ Δ.filter (fun x => L.contains x))) V B' c)
    (hB : xs.length ≤ B) :
    RCFragJY R Pg call Tx Yv Js env ρ Δ V B (RC.incs (preB Δ Yv xs bu L) c) := by
  obtain ⟨hpre, hsum⟩ := pre_factsB (bu := bu) (L := L) hΔ hdisj hxs
  refine fragJY_incs _ (fun p hp => ?_) (fun p hp => ?_) (by omega) ?_
  · rcases hpre p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inr h1)
  · rcases hpre p hp with h1 | h1
    · exact hΔe _ h1
    · exact hYe _ h1
  · exact RCFragJY.of_perm (pre_permB hΔ hdisj hxs) (h _ (by omega))
/-- The increments of the pass, with the variables of the zero increments not necessarily owned,
    accessible or borrowed. -/
theorem fragJY_incs' {env : Compiler.Env} {ρ : IEnv} {V : List FVarId} {k : Code .impure} :
    ∀ (l : List (FVarId × Nat)) {O : List FVarId} {B : Nat},
      (∀ p ∈ l, p.2 ≠ 0 → p.1 ∈ O ∨ p.1 ∈ V ∨ p.1 ∈ Yv) →
      (∀ p ∈ l, p.2 ≠ 0 → ∃ q, env.vars[p.1]? = some (q, .obj)) →
      incsSum l ≤ B → RCFragJY R Pg call Tx Yv Js env ρ (incsList l ++ O) V (B - incsSum l) k →
      RCFragJY R Pg call Tx Yv Js env ρ O V B (RC.incs l k)
  | [], O, B, _, _, _, h => by simpa [incsList, incsSum, RC.incs] using h
  | (x, n) :: l, O, B, hacc, hobj, hB, h => by
    simp only [RC.incs]
    split
    · rename_i hn
      have hn' : n = 0 := by simpa using hn
      subst hn'
      refine fragJY_incs' l (fun p hp h0 => hacc p (List.mem_cons_of_mem _ hp) h0)
        (fun p hp h0 => hobj p (List.mem_cons_of_mem _ hp) h0) (by simpa [incsSum] using hB) ?_
      simpa [incsList, incsSum] using h
    · rename_i hn
      have hn0 : n ≠ 0 := by simpa using hn
      obtain ⟨q, hq⟩ := hobj (x, n) List.mem_cons_self hn0
      have hs : incsSum ((x, n) :: l) = n + incsSum l := by simp [incsSum]
      refine .inc _ env ρ O V B x n true false _ rfl q hq (hacc (x, n) List.mem_cons_self hn0)
        (by omega) rfl ?_
      refine fragJY_incs' l (fun p hp h0 => ?_) (fun p hp h0 => hobj p (List.mem_cons_of_mem _ hp) h0)
        (by omega) ?_
      · rcases hacc p (List.mem_cons_of_mem _ hp) h0 with h1 | h1
        · exact .inl (List.mem_append_right _ h1)
        · exact .inr h1
      · have e : B - n - incsSum l = B - incsSum ((x, n) :: l) := by omega
        rw [e]
        refine RCFragJY.of_perm ?_ h
        simp only [incsList, List.flatMap_cons, List.append_assoc]
        exact List.perm_append_comm_assoc _ _ _

/-! ## The source judgment -/

/-- **The source judgment with join points for the pass with borrowed parameters**: the owned-only `SrcLJ`
    with the pass's context `C : RCB.CtxB`, where a call has the callee's parameter flags of the
    context and the callee specification with flags (`CallSpecCB`), a `return` of a borrowed
    variable has one unit of budget, a `jmp` needs the owned free variables of the join point's
    body (`s.own`) not to be borrowed and the borrowed variables `C.bor` to be variables of the join
    point's defining environment (`s.envD`), and a `jp` needs its parameters not to be borrowed. The
    continuation of a `jp` is derived for every owned list the pass may give the join point; these
    lists are disjoint from `C.bor`. -/
inductive SrcLJB (R : RtCtx) (Pg : IProg) (call : CallOracle) :
    RCB.CtxB → List JpC → Compiler.Env → IEnv → Nat → Code .impure → Prop
  | ret (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (x : FVarId) (q : String)
      (w : IVal) :
      env.vars[x]? = some (q, .obj) → ρ.find? x = some w → IVal.FirstClass w →
      (x ∈ C.bor → 1 ≤ B) →
      SrcLJB R Pg call C Js env ρ B (.return x)
  | oproj (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (i : Nat) (x : FVarId) (q : String) (ci : CtorInfo) (objs : List IVal)
      (sc : List (Nat × Nat)) (w : IVal) :
      d.value = .oproj i x → rtyOf d.type = .ok .obj → env.vars[x]? = some (q, .obj) →
      ρ.find? x = some (.ctor ci objs sc) → ci.cidx < 245 → objs[i]? = some w → IVal.FirstClass w →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, w) :: ρ) (B - 1) k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | cases (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure)
      (ρs : Nat → IEnv) (Bs : Nat → Nat) (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcLJB R Pg call C Js env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        SrcLJB R Pg call C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcLJB R Pg call C Js env ρ B (.cases cs)
  /-- `cases` with a derivation of the taken alternative only. -/
  | casesT (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (ci : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .obj) → ρ.find? cs.discr = some (.ctor ci os sc) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      altForTag cs.alts.toList ci.cidx = some code₀ →
      SrcLJB R Pg call C Js env ρ B code₀ →
      SrcLJB R Pg call C Js env ρ B (.cases cs)
  | ctor (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat)
      (d : LetDecl .impure) (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) (vs : List IVal) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) → xs.length = ci.size → ci.cidx < 245 →
      ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → xs.length + 1 ≤ B →
      (∀ r, SrcLJB R Pg call C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
        (B - xs.length - 1) k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | call (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat)
      (Bf : List IVal → Nat) (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure)
      (f : Name) (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → SrcLJB R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  /-- A call whose continuation is derived for the call's results only. -/
  | callR (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (xs : List FVarId) (B : Nat)
      (Bf : List IVal → Nat) (Pre : List IVal → Prop) (Bk : Nat) (d : LetDecl .impure) (k : Code .impure)
      (f : Name) (args : Array (Arg .impure)) (vs : List IVal) (fd : Decl .impure) (ps : List RTy)
      (fl : List Bool) :
      d.value = .fap f args → rtyOf d.type = .ok .obj → args.toList = xs.map Arg.fvar →
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      (∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) →
      SigT Pg f fd ps .obj → (∀ t ∈ ps, t = .obj) → xs.length = ps.length →
      C.params f = some fl → fl.length = ps.length →
      CallSpecCB R Pg call f fl Bf Pre → Pre vs →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → Bf vs + xs.length + Bk ≤ B →
      (∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → SrcLJB R Pg call C Js
        { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | lit (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) :
      d.value = .lit (.nat n) → n < 2 ^ 63 → rtyOf d.type = .ok .obj →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .num n) :: ρ) (B - 1) k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | erased (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) :
      d.value = .erased → rtyOf d.type = .ok .obj → env.vars[d.fvarId]? = none →
      C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
        ((d.fvarId, .erased) :: ρ) (B - 1) k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | ctor0 (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (ci : CtorInfo) (args : Array (Arg .impure)) :
      d.value = .ctor ci args → rtyOf d.type = .ok .obj → args.size = ci.size →
      (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true → ci.cidx < 2 ^ 63 →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = true → 1 ≤ B →
      (∀ r, SrcLJB R Pg call C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
        (B - 1) k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | slit (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (l : LitValue) (n w : Nat) :
      d.value = .lit l → litUInt l = some (n, w) → rtyOf d.type = .ok (.u w) →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num n) :: ρ) B k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | sproj (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n off : Nat) (x : FVarId) (q : String) (w : Nat) (ci : CtorInfo)
      (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .sproj n off x → rtyOf d.type = .ok (.u w) → (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n + off)).map (·.2) = some v →
      n = ctorWords ci → scalarWidth R ci (n + off) = w / 8 → off + w / 8 ≤ ci.ssize →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u w) }
        ((d.fvarId, .num v) :: ρ) B k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | uproj (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : LetDecl .impure)
      (k : Code .impure) (n : Nat) (x : FVarId) (q : String) (ci : CtorInfo)
      (objs : List IVal) (sc : List (Nat × Nat)) (v : Nat) :
      d.value = .uproj n x → rtyOf d.type = .ok (.u 64) →
      env.vars[x]? = some (q, .obj) → ρ.find? x = some (.ctor ci objs sc) →
      (sc.find? (·.1 == n)).map (·.2) = some v → n < ctorWords ci →
      env.vars[d.fvarId]? = none → C.isObj d.fvarId = false →
      (∀ r, SrcLJB R Pg call C Js { env with vars := env.vars.insert d.fvarId (r, .u 64) }
        ((d.fvarId, .num v) :: ρ) B k) →
      SrcLJB R Pg call C Js env ρ B (.let d k)
  | scases (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (w kv : Nat) (code₀ : Code .impure) (ρs : Nat → IEnv) (Bs : Nat → Nat)
      (Jss : Nat → List JpC) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      SrcLJB R Pg call C Js env ρ B code₀ →
      (∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
        SrcLJB R Pg call C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) →
      SrcLJB R Pg call C Js env ρ B (.cases cs)
  /-- `scases` with a derivation of the taken alternative only. -/
  | scasesT (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (cs : Cases .impure)
      (q : String) (w kv : Nat) (code₀ : Code .impure) :
      env.vars[cs.discr]? = some (q, .u w) → ρ.find? cs.discr = some (.num kv) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      altForTag cs.alts.toList kv = some code₀ →
      SrcLJB R Pg call C Js env ρ B code₀ →
      SrcLJB R Pg call C Js env ρ B (.cases cs)
  | jmp (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (s : JpC) (j : FVarId)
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
      (∀ z ∈ s.own, z ∉ C.bor) → (∀ y ∈ C.bor, ∃ q, s.envD.vars[y]? = some (q, .obj)) →
      SrcLJB R Pg call C Js env ρ B (.jmp j args)
  | jp (C : RCB.CtxB) (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (d : FunDecl .impure)
      (k : Code .impure) (ps : List RTy) (Bj : List IVal → Nat) (Pre : List IVal → Prop) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, C.isObj p = true) → (∃ vs, Pre vs) →
      (∀ p ∈ jpParams d, p ∉ C.bor) →
      (∀ z ∈ RC.live C.toCtx d.value, z ∉ jpParams d → z ∈ RC.live C.toCtx (.jp d k)) →
      (∀ (own : List FVarId) (body : Code .impure) (l : String), own.Nodup →
        (∀ z ∈ own, InEnv env z) → (∀ z ∈ own, z ∉ jpParams d) → (∀ z ∈ own, z ∉ C.bor) →
        SrcLJB R Pg call
          { C with jps := (d.fvarId, d.params.toList.map (fun p => C.isObj p.fvarId), own) :: C.jps }
          ((⟨d.fvarId, l, env, ρ, jpParams d, body, own, Bj, Pre⟩ : JpC) :: Js)
          { env with jps := env.jps.insert d.fvarId (l, ps) }
          ((d.fvarId, .jp ρ (jpParams d) body) :: ρ) B k) →
      (∀ (names : List String) (vs : List IVal), names.length = d.params.size → Pre vs →
        SrcLJB R Pg call C Js { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (Bj vs) d.value) →
      SrcLJB R Pg call C Js env ρ B (.jp d k)

/-- The statement of `rcCodeB_fragJY` for one piece of code: under the pass's invariant on the
    owned list `Δ` (no repetitions, disjoint from the borrowed variables `C.bor`, every live object
    variable owned or borrowed), the pass's output is in `RCFragJY` with the borrowed variables
    `C.bor` and the join points `Js`. -/
def PassFragJB (R : RtCtx) (Pg : IProg) (call : CallOracle) (Tx : List Nat) (C : RCB.CtxB)
    (Js : List JpC) (env : Compiler.Env) (ρ : IEnv) (B : Nat) (c : Code .impure) : Prop :=
  ∀ (Δ V : List FVarId), Δ.Nodup → (∀ z ∈ Δ, z ∉ C.bor) → (∀ z ∈ Δ, InEnv env z) →
    (∀ z ∈ V, InEnv env z) → (∀ z ∈ C.bor, InEnv env z) → EnvObjS C.toCtx env →
    (∀ z ∈ RC.live C.toCtx c, C.isObj z = true → z ∈ Δ ∨ z ∈ C.bor) →
    RCFragJY R Pg call Tx C.bor Js env ρ Δ V B (RCB.rcCodeB C Δ c)

/-! ## Tails -/

/-! ## Tails -/

/-- **The tail of a block**: the decrements `D`, then the pass's output with the owned list `Δk`
    (the owned references `O` are those of `D` and `Δk`). -/
theorem fragJY_tail {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {k : Code .impure}
    (ih : PassFragJB R Pg call Tx C Js env ρ B k) {D Δk O V : List FVarId} (hO : O.Perm (D ++ Δk))
    (hΔk : Δk.Nodup) (hΔkY : ∀ z ∈ Δk, z ∉ C.bor) (hΔe : ∀ z ∈ Δk, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObjS C.toCtx env)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ∈ Δk ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env ρ O V B (RC.decs D (RCB.rcCodeB C Δk k)) := by
  refine RCFragJY.of_perm hO (fragJY_decs D hD (W := if D = [] then V else []) (fun h => by simp [h])
    (fun h => by simp [h]) ?_)
  refine ih Δk _ hΔk hΔkY hΔe ?_ hYe hEO hlive
  intro z hz
  split at hz
  · exact hV z hz
  · cases hz


/-- The tail after a `let` whose result `y` is owned and live. -/
theorem fragJY_tailY_live {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJB R Pg call Tx C Js env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C.toCtx k).contains x))
    (hΔ : Δ.Nodup) (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env' z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObjS C.toCtx env) (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env' ρ' (y :: Orest) V B
      (RC.decs D (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++ [y]) k)) := by
  have hyY : y ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  refine fragJY_tail ih ?_ (nodup_append_single (hΔ.filter _) fun h =>
      (hΔe y (List.mem_filter.1 h).1).ne hyn rfl) ?_ ?_ (fun z hz => (hD z hz).insert hv) hV
    (fun z hz => (hYe z hz).insert hv) (hEO.insert hv hyobj) ?_
  · refine (List.Perm.cons y hO).trans ?_
    refine (List.perm_append_singleton _ _).symm.trans ?_
    rw [List.append_assoc]
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact hΔY z (List.mem_filter.1 h).1
    · rw [List.mem_singleton] at h; subst h; exact hyY
  · intro z hz
    rcases List.mem_append.1 hz with h | h
    · exact (hΔe z (List.mem_filter.1 h).1).insert hv
    · rw [List.mem_singleton] at h; subst h; exact InEnv.self hv
  · intro z hz hzo
    by_cases hzy : z = y
    · subst hzy; exact .inl (List.mem_append_right _ List.mem_cons_self)
    · rcases hlive z hz hzo hzy with h | h
      · exact .inl (List.mem_append_left _ (List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩))
      · exact .inr h

/-- The tail after a `let` whose result `y` is owned and dead: `dec y`, the decrements of the
    dead `D`, then the pass's output with the owned list `Δ` restricted to the live variables. -/
theorem fragJY_tailY_dead {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJB R Pg call Tx C Js env' ρ' B k) {Δ D Orest V : List FVarId}
    (hO : Orest.Perm (D ++ Δ.filter fun x => (RC.live C.toCtx k).contains x))
    (hΔ : Δ.Nodup) (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z)
    (hD : ∀ z ∈ D, InEnv env z) (hV : ∀ z ∈ V, InEnv env' z) (hYe : ∀ z ∈ C.bor, InEnv env z)
    (hEO : EnvObjS C.toCtx env) (hyobj : C.isObj y = true) (hyL : y ∉ RC.live C.toCtx k)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env' ρ' (y :: Orest) V B
      (RC.mkDec y (RC.decs D (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x)) k))) := by
  show RCFragJY R Pg call Tx C.bor Js env' ρ' (y :: Orest) V B
    (RC.decs (y :: D) (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x)) k))
  refine fragJY_tail ih (List.Perm.cons y hO) (hΔ.filter _) (fun z hz => hΔY z (List.mem_filter.1 hz).1)
    (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert hv) ?_ hV
    (fun z hz => (hYe z hz).insert hv) (hEO.insert hv hyobj) ?_
  · intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self hv
    · exact (hD z h).insert hv
  · intro z hz hzo
    have hzy : z ≠ y := fun e => hyL (e ▸ hz)
    rcases hlive z hz hzo hzy with h | h
    · exact .inl (List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩)
    · exact .inr h

theorem fragJY_altTail {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {c : Code .impure}
    (ih : PassFragJB R Pg call Tx C Js env ρ B c) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z)
    (hYe : ∀ z ∈ C.bor, InEnv env z) (hEO : EnvObjS C.toCtx env)
    (hlive : ∀ z ∈ RC.live C.toCtx c, C.isObj z = true → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env ρ Δ V B (altTailB C Δ c) :=
  fragJY_tail ih (perm_filter_not _ Δ) (hΔ.filter _) (fun z hz => hΔY z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1)
    (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV hYe hEO
    (fun z hz hzo => (hlive z hz hzo).imp_left fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩)
/-! ## The cases and dead alternatives -/

/-- The pass keeps a dead alternative dead (`rcCodeB` leaves `unreach` and `dec` unchanged). -/
theorem deadTail_rcCodeB {C : RCB.CtxB} : ∀ (Δ : List FVarId) (c : Code .impure), deadTail c = true →
    deadTail (RCB.rcCodeB C Δ c) = true
  | Δ, .unreach e, _ => by rw [RCB.rcCodeB]; rfl
  | Δ, .dec x n cc pp o k h, hd => by
    rw [RCB.rcCodeB]
    all_goals first | exact hd | (intros; contradiction)
  | _, .let .., hd | _, .fun .., hd | _, .jp .., hd | _, .jmp .., hd | _, .cases .., hd
  | _, .return .., hd | _, .oset .., hd | _, .uset .., hd | _, .sset .., hd | _, .setTag .., hd
  | _, .inc .., hd | _, .del .., hd => by simp [deadTail] at hd

theorem deadTail_altTailB {C : RCB.CtxB} {Δ : List FVarId} {c : Code .impure} (h : deadTail c = true) :
    deadTail (altTailB C Δ c) = true := by
  unfold altTailB
  rw [deadTail_decs]
  exact deadTail_rcCodeB _ c h

theorem passFragJB_cases {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    {ρs : Nat → IEnv} {Bs : Nat → Nat}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFragJB R Pg call Tx C Js env ρ B code₀)
    {Jss : Nat → List JpC}
    (ih : ∀ (j : Nat) (h : j < cs.alts.size), deadTail cs.alts[j].getCode = false →
      PassFragJB R Pg call Tx C (Jss j) env (ρs j) (Bs j) cs.alts[j].getCode) :
    PassFragJB R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  rw [rcCodeB_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C.toCtx c, C.isObj z = true →
      z ∈ Δ ∨ z ∈ C.bor := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJY.cases _ env ρ Δ V B _ q ci os sc (altTailB C Δ code₀) ρs (fun _ => Δ) (fun _ => V) Bs Jss
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_mapB, halt]; rfl
  · rw [hd]
    rcases hlive _ live_cases_discr (InEnv.objS (env := env) ⟨q, hq⟩ hEO) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJY_altTail ih0 hΔ hΔY hΔe hV hYe hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)
  · intro j hj hdt
    have hj' : j < cs.alts.size := by rw [ha] at hj; simpa using hj
    have e : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts[j].getCode =
        altTailB C Δ cs.alts[j].getCode := by
      simp only [ha, Array.getElem_map, RCPass.altWith_getCode]
    rw [e] at hdt ⊢
    have hdt' : deadTail cs.alts[j].getCode = false := by
      cases h : deadTail cs.alts[j].getCode
      · rfl
      · rw [deadTail_altTailB h] at hdt; cases hdt
    exact fragJY_altTail (ih j hj' hdt') hΔ hΔY hΔe hV hYe hEO
      fun z hz hzo => hlive z (live_cases_alt hj' hz) hzo

/-- The borrowed pass on `cases` with a derivation of the taken alternative only. -/
theorem passFragJB_casesT {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {cs : Cases .impure}
    {q : String} {ci : CtorInfo} {os : List IVal} {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (ih0 : PassFragJB R Pg call Tx C Js env ρ B code₀) :
    PassFragJB R Pg call Tx C Js env ρ B (.cases cs) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  rw [rcCodeB_cases]
  have hd : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).discr = cs.discr :=
    RCPass.updateAlts_discr _ _
  have ha : (cs.updateAlts (cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode))).alts =
      cs.alts.map fun a => RC.altWith a (altTailB C Δ a.getCode) := RCPass.updateAlts_alts _ _
  have hmem : ∀ c ∈ cs.alts.toList.map Alt.getCode, ∀ z ∈ RC.live C.toCtx c, C.isObj z = true →
      z ∈ Δ ∨ z ∈ C.bor := by
    intro c hc z hz hzo
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    exact hlive z (live_cases_alt (by simpa using hj) (by simpa using hz)) hzo
  refine RCFragJY.casesT _ env ρ Δ V B _ q ci os sc (altTailB C Δ code₀)
    (by rw [hd]; exact hq) (by rw [hd]; exact hx) ?_ ?_ ?_ ?_
  · intro j k hk
    rw [ha, Array.getElem?_map] at hk
    refine hw j k ?_
    cases h : cs.alts[j]? with
    | none => rw [h] at hk; cases hk
    | some a => rw [h] at hk; simpa [ctorTag?_altWith] using hk
  · rw [ha, Array.toList_map, altForTag_mapB, halt]; rfl
  · rw [hd]
    rcases hlive _ live_cases_discr (InEnv.objS (env := env) ⟨q, hq⟩ hEO) with h | h
    · exact .inl h
    · exact .inr (.inr h)
  · obtain ⟨a, ha', hac⟩ := altForTag_mem halt
    refine fragJY_altTail ih0 hΔ hΔY hΔe hV hYe hEO ?_
    exact hmem code₀ (List.mem_map.2 ⟨a, ha', hac⟩)

/-! ## `return` and `let` -/

/-! ## `return` -/

theorem passFragJB_ret {C : RCB.CtxB} {env : Compiler.Env} {ρ : IEnv} {B : Nat} {x : FVarId}
    {q : String} {w : IVal} (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w)
    (hfc : IVal.FirstClass w) (hBx : x ∈ C.bor → 1 ≤ B) :
    PassFragJB R Pg call Tx C Js env ρ B (.return x) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hobj : C.isObj x = true := (hEO x q .obj hq).1 rfl
  rw [RCB.rcCodeB]
  simp only [hobj, ite_true]
  unfold RCB.settleB
  rw [incs_zero (Δ.map fun z => (z, RC.count [x] z - 1)) _ (by
    intro p hp
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hp
    by_cases hz : z = x
    · subst hz; simp [count_single_self]
    · simp [count_single_ne hz])]
  rcases hlive x live_return hobj with hxΔ | hxY
  · have hc : Δ.contains x = true := List.contains_iff_mem.2 hxΔ
    have hf : ([x].eraseDups.filter fun z => C.bor.contains z && !Δ.contains z) = [] := by
      rw [show [x].eraseDups = [x] by rw [List.eraseDups_cons]; simp]
      simp only [List.filter_cons, hc, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
        List.filter_nil]
    rw [hf, List.map_nil, show ∀ k : Code .impure, RC.incs [] k = k from fun _ => rfl]
    have hperm : Δ.Perm (Δ.filter (fun z => RC.count [x] z == 0) ++ [x]) := by
      refine List.perm_iff_count.2 fun a => ?_
      rw [List.count_append, count_filter_eq]
      by_cases hax : a = x
      · subst hax
        simp [count_single_self, hΔ.count_of_mem hxΔ]
      · have : (x == a) = false := beq_false_of_ne fun e => hax e.symm
        simp [count_single_ne hax, List.count_cons, this]
    exact RCFragJY.of_perm hperm (fragJY_decs _ (fun z hz => hΔe z (List.mem_filter.1 hz).1)
      (W := if Δ.filter (fun z => RC.count [x] z == 0) = [] then V else []) (fun h => by simp [h])
      (fun h => by simp [h]) (.ret _ env ρ _ B x q w hq hx hfc))
  · have hxΔ : x ∉ Δ := fun h => hΔY x h hxY
    have hc : Δ.contains x = false := contains_false hxΔ
    have hcY : C.bor.contains x = true := List.contains_iff_mem.2 hxY
    have hf : ([x].eraseDups.filter fun z => C.bor.contains z && !Δ.contains z) = [x] := by
      rw [show [x].eraseDups = [x] by rw [List.eraseDups_cons]; simp]
      simp only [List.filter_cons, hc, hcY, Bool.not_false, Bool.and_true, ite_true, List.filter_nil]
    rw [hf, List.map_cons, List.map_nil, count_single_self,
      show RC.incs [(x, 1)] (Code.return x) = RC.mkInc x 1 (Code.return x) from rfl]
    have hd : Δ.filter (fun z => RC.count [x] z == 0) = Δ := by
      refine List.filter_eq_self.2 fun z hz => ?_
      have : z ≠ x := fun e => hxΔ (e ▸ hz)
      simp [count_single_ne this]
    rw [hd]
    have h : RCFragJY R Pg call Tx C.bor Js env ρ (Δ ++ []) V B (RC.decs Δ (RC.mkInc x 1 (.return x))) :=
      fragJY_decs Δ (fun z hz => hΔe z hz)
      (W := if Δ = [] then V else []) (fun h => by simp [h]) (fun h => by simp [h])
      (.inc _ env ρ [] _ B x 1 true false _ rfl q hq (.inr (.inr hxY)) (hBx hxY) rfl
        (.ret _ env ρ _ (B - 1) x q w hq hx hfc))
    rwa [List.append_nil] at h

/-! ## `let` -/

theorem passFragJB_oproj {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {i : Nat} {x : FVarId} {q : String} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj) (hq : env.vars[x]? = some (q, .obj))
    (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245) (hw : objs[i]? = some w) (hfc : IVal.FirstClass w)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, w) :: ρ) (B - 1) k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxΔ : x ∈ Δ ∨ x ∈ C.bor := hlive x (live_letVars_mem (by rw [hval]; simp [RC.letVars]))
    (InEnv.objS (env := env) ⟨q, hq⟩ hEO)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.oproj i x) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false,
    Bool.true_and, Bool.false_and, hyobj]
  refine RCFragJY.oproj _ env ρ Δ V B d _ i x q ci objs sc w hval hty hq hx htag hw hfc
    (hxΔ.elim .inl fun h => .inr (.inr h)) hyΔ hyV hyY fun r => ?_
  have hV' : ∀ z ∈ d.fvarId :: V, InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z := by
    intro z hz
    rcases List.mem_cons.1 hz with h | h
    · subst h; exact InEnv.self rfl
    · exact (hV z h).insert rfl
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true]
    refine .inc _ _ _ Δ (d.fvarId :: V) B d.fvarId 1 true false _ rfl r (by simp) (.inr (.inl List.mem_cons_self))
      hB rfl ?_
    exact fragJY_tailY_live rfl (ih r) (perm_filter_not _ Δ) hΔ hΔY hΔe
      (fun z hz => hΔe z (List.mem_filter.1 hz).1) hV' hYe hEO hyn hyobj hlive'
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.false_eq_true, ite_false, List.append_nil]
    refine (fragJY_tail (ih r) (perm_filter_not _ Δ) (hΔ.filter _)
      (fun z hz => hΔY z (List.mem_filter.1 hz).1)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl)
      (fun z hz => (hΔe z (List.mem_filter.1 hz).1).insert rfl) hV' (fun z hz => (hYe z hz).insert rfl)
      (hEO.insert rfl hyobj) ?_).mono_budget (by omega)
    intro z hz hzo
    have hzy : z ≠ d.fvarId := fun e => hyL (e ▸ hz)
    exact (hlive' z hz hzo hzy).imp_left fun h => List.mem_filter.2 ⟨h, List.contains_iff_mem.2 hz⟩

theorem passFragJB_ctor {C : RCB.CtxB} (hinit : C.init = true) (hp : C.projB = false)
    {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj)) (hsz : xs.length = ci.size)
    (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true)
    (hB : xs.length + 1 ≤ B)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
      (B - xs.length - 1) k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hcons : RC.consumed C.toCtx d.value = xs := by
    rw [hval]; exact ownedArgs_fvars (fl := []) (by simp) hargs hxobj
  have hbu : RCB.borUses C d.value = [] := by rw [hval]; rfl
  have hxΔ : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  rw [RCB.rcCodeB]
  show RCFragJY R Pg call Tx C.bor Js env ρ Δ V B (RC.incs (preB Δ C.bor _ _ _) _)
  simp only [hcons, hbu]
  simp only [hval, hp, initAfter_ctor hinit hyobj hpos, Bool.not_false, Bool.and_true, Bool.false_and,
    Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJY_consumeB hΔ hΔY hxΔ hΔe hYe (fun B' hB' => ?_) (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!xs.eraseDups.contains x || ([] : List FVarId).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  refine RCFragJY.ctor _ env ρ xs _ V B' d _ ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss
    hyO hyV hyY (by omega) fun r => ?_
  have hV' : ∀ z ∈ V, InEnv (ctorEnv env d.fvarId r ci) z := fun z hz => (hV z hz).insert rfl
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!xs.eraseDups.contains x || ([] : List FVarId).contains x)), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact (fragJY_tailY_live rfl (ih r) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj
      hlive').mono_budget (by omega)
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact (fragJY_tailY_dead rfl (ih r) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL
      hlive').mono_budget (by omega)

theorem passFragJB_call {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : fl.length = ps.length)
    (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → PassFragJB R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hflx : fl.length = xs.length := by omega
  have hcons : RC.consumed C.toCtx d.value = selT fl xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_selT hflx hargs hxobj
  have hbu : RCB.borUses C d.value = selF fl xs := by
    rw [hval]; simp only [RCB.borUses, hpar]; exact borUses_selF hflx hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  have hsl := length_selT_le fl xs
  rw [RCB.rcCodeB]
  show RCFragJY R Pg call Tx C.bor Js env ρ Δ V B (RC.incs (preB Δ C.bor _ _ _) _)
  simp only [hcons, hbu]
  simp only [hval, hp, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJY_consumeB hΔ hΔY (fun x hx => hxΔ x (mem_of_mem_selT hx)) hΔe hYe (fun B' hB' => ?_)
    (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  have hbor : ∀ x ∈ selF fl xs, x ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) ∨ x ∈ C.bor := by
    intro x hx
    rcases hxΔ x (mem_of_mem_selF hx) with h | h
    · refine .inl ?_
      cases hL : (RC.live C.toCtx k).contains x
      · refine List.mem_append_left _ (List.mem_filter.2 ⟨h, ?_⟩)
        simp only [hL, List.contains_iff_mem.2 hx, Bool.not_false, Bool.or_true, Bool.and_self]
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, hL⟩)
    · exact .inr h
  refine RCFragJY.callB _ env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps fl hval hty hargs hxv hxo hsig hps
    hlen hfl hspec hpre hbor (fun _ h => by cases h) hyO (by simp) hyY (by omega) fun r w hw => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJY_tailY_live rfl (ih r w hw) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj hlive'
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJY_tailY_dead rfl (ih r w hw) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL hlive'

/-- `passFragJB_call` with the continuation derived for the call's results only. -/
theorem passFragJB_callR {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {xs : List FVarId} {B : Nat}
    {Bf : List IVal → Nat} {Pre : List IVal → Prop} {Bk : Nat} {d : LetDecl .impure}
    {k : Code .impure} {f : Name} {args : Array (Arg .impure)} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj) (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hpar : C.params f = some fl) (hfl : fl.length = ps.length)
    (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : Bf vs + xs.length + Bk ≤ B)
    (ih : ∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → PassFragJB R Pg call Tx C Js
      { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) Bk k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hxobj : ∀ x ∈ xs, C.isObj x = true := fun x hx => InEnv.objS (hxo x hx) hEO
  have hflx : fl.length = xs.length := by omega
  have hcons : RC.consumed C.toCtx d.value = selT fl xs := by
    rw [hval]; simp only [RC.consumed, hpar]; exact ownedArgs_selT hflx hargs hxobj
  have hbu : RCB.borUses C d.value = selF fl xs := by
    rw [hval]; simp only [RCB.borUses, hpar]; exact borUses_selF hflx hargs hxobj
  have hxΔ : ∀ x ∈ xs, x ∈ Δ ∨ x ∈ C.bor := fun x hx =>
    hlive x (live_letVars_mem (by rw [hval]; simp only [RC.letVars, argsVars_fvars hargs]; exact hx))
      (hxobj x hx)
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hlive' : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ d.fvarId → z ∈ Δ ∨ z ∈ C.bor :=
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo
  have hsl := length_selT_le fl xs
  rw [RCB.rcCodeB]
  show RCFragJY R Pg call Tx C.bor Js env ρ Δ V B (RC.incs (preB Δ C.bor _ _ _) _)
  simp only [hcons, hbu]
  simp only [hval, hp, initAfter_none (show RC.initHdr (.fap f args) = none from rfl), Bool.not_false,
    Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false, hyobj, Bool.true_and]
  refine fragJY_consumeB hΔ hΔY (fun x hx => hxΔ x (mem_of_mem_selT hx)) hΔe hYe (fun B' hB' => ?_)
    (by omega)
  have hyO : d.fvarId ∉ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) := by
    intro h
    rcases List.mem_append.1 h with h | h <;> exact hyΔ (List.mem_filter.1 h).1
  have hbor : ∀ x ∈ selF fl xs, x ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)) ++
      Δ.filter (fun x => (RC.live C.toCtx k).contains x) ∨ x ∈ C.bor := by
    intro x hx
    rcases hxΔ x (mem_of_mem_selF hx) with h | h
    · refine .inl ?_
      cases hL : (RC.live C.toCtx k).contains x
      · refine List.mem_append_left _ (List.mem_filter.2 ⟨h, ?_⟩)
        simp only [hL, List.contains_iff_mem.2 hx, Bool.not_false, Bool.or_true, Bool.and_self]
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨h, hL⟩)
    · exact .inr h
  refine RCFragJY.callBR _ env ρ xs _ V [] B' Bf Pre Bk d _ f args vs fd ps fl hval hty hargs hxv hxo hsig hps
    hlen hfl hspec hpre hbor (fun _ h => by cases h) hyO (by simp) hyY (by omega) fun r w hw hcd => ?_
  have hV' : ∀ z ∈ ([] : List FVarId), InEnv { env with vars := env.vars.insert d.fvarId (r, .obj) } z :=
    fun z hz => by cases hz
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x &&
      (!(selT fl xs).eraseDups.contains x || (selF fl xs).contains x)), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : d.fvarId ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains d.fvarId = true := List.contains_iff_mem.2 hyL
    simp only [hc, ite_true, Bool.not_true, Bool.false_eq_true, ite_false]
    exact fragJY_tailY_live rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj hlive'
  · have hc : (RC.live C.toCtx k).contains d.fvarId = false := contains_false hyL
    simp only [hc, Bool.not_false, ite_true, Bool.false_eq_true, ite_false, List.append_nil]
    exact fragJY_tailY_dead rfl (ih r w hw hcd) (List.Perm.refl _) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL hlive'

/-- A `let` that binds without consuming (a literal, an erased value, a nullary constructor): the
    pass's output after the binding, with `y` owned at the head. -/
theorem fragJY_bindTail {C : RCB.CtxB} {env env' : Compiler.Env} {ρ' : IEnv} {B : Nat}
    {k : Code .impure} {y : FVarId} {r : String} (hv : env'.vars = env.vars.insert y (r, .obj))
    (ih : PassFragJB R Pg call Tx C Js env' ρ' B k) {Δ V : List FVarId} (hΔ : Δ.Nodup)
    (hΔY : ∀ z ∈ Δ, z ∉ C.bor) (hΔe : ∀ z ∈ Δ, InEnv env z) (hV : ∀ z ∈ V, InEnv env z)
    (hYe : ∀ z ∈ C.bor, InEnv env z) (hEO : EnvObjS C.toCtx env)
    (hyn : env.vars[y]? = none) (hyobj : C.isObj y = true)
    (hlive : ∀ z ∈ RC.live C.toCtx k, C.isObj z = true → z ≠ y → z ∈ Δ ∨ z ∈ C.bor) :
    RCFragJY R Pg call Tx C.bor Js env' ρ' (y :: Δ) V B
      (if (C.isObj y && !(RC.live C.toCtx k).contains y) = true then
        RC.mkDec y (RC.decs (Δ.filter fun x => !(RC.live C.toCtx k).contains x)
          (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++
            if (C.isObj y && (RC.live C.toCtx k).contains y) = true then [y] else []) k))
      else RC.decs (Δ.filter fun x => !(RC.live C.toCtx k).contains x)
          (RCB.rcCodeB C (Δ.filter (fun x => (RC.live C.toCtx k).contains x) ++
            if (C.isObj y && (RC.live C.toCtx k).contains y) = true then [y] else []) k)) := by
  have hV' : ∀ z ∈ V, InEnv env' z := fun z hz => (hV z hz).insert hv
  have hD : ∀ z ∈ Δ.filter (fun x => !(RC.live C.toCtx k).contains x), InEnv env z :=
    fun z hz => hΔe z (List.mem_filter.1 hz).1
  by_cases hyL : y ∈ RC.live C.toCtx k
  · have hc : (RC.live C.toCtx k).contains y = true := List.contains_iff_mem.2 hyL
    simp only [hc, hyobj, ite_true, Bool.not_true, Bool.and_false, Bool.true_and, Bool.false_eq_true,
      ite_false]
    exact fragJY_tailY_live hv ih (perm_filter_not _ Δ) hΔ hΔY hΔe hD hV' hYe hEO hyn hyobj hlive
  · have hc : (RC.live C.toCtx k).contains y = false := contains_false hyL
    simp only [hc, hyobj, Bool.not_false, Bool.and_true, ite_true, Bool.and_false, Bool.false_eq_true,
      ite_false, List.append_nil]
    exact fragJY_tailY_dead hv ih (perm_filter_not _ Δ) hΔ hΔY hΔe hD hV' hYe hEO hyobj hyL hlive

theorem passFragJB_lit {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv} {B : Nat}
    {d : LetDecl .impure} {k : Code .impure} {n : Nat}
    (hval : d.value = .lit (.nat n)) (hn : n < 2 ^ 63) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .num n) :: ρ) (B - 1) k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr (.lit (.nat n)) = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false]
  refine RCFragJY.lit _ env ρ Δ V B d _ n hval hn hty hyΔ hyV hyY hB fun r => ?_
  exact fragJY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragJB_erased {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure}
    (hval : d.value = .erased) (hty : rtyOf d.type = .ok .obj)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js { env with vars := env.vars.insert d.fvarId (r, .obj) }
      ((d.fvarId, .erased) :: ρ) (B - 1) k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  rw [RCB.rcCodeB]
  simp only [hval, hp, RC.consumed, RCB.borUses, List.eraseDups_nil, List.filterMap_nil, RC.incs,
    initAfter_none (show RC.initHdr .erased = none from rfl), List.contains_nil, Bool.not_false,
    Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true, ite_false]
  refine RCFragJY.erased _ env ρ Δ V B d _ hval hty hyΔ hyV hyY hB fun r => ?_
  exact fragJY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

theorem passFragJB_ctor0 {C : RCB.CtxB} (hp : C.projB = false) {env : Compiler.Env} {ρ : IEnv}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (hz : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (htag : ci.cidx < 2 ^ 63)
    (hyn : env.vars[d.fvarId]? = none) (hyobj : C.isObj d.fvarId = true) (hB : 1 ≤ B)
    (ih : ∀ r, PassFragJB R Pg call Tx C Js (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ)
      (B - 1) k) :
    PassFragJB R Pg call Tx C Js env ρ B (.let d k) := by
  intro Δ V hΔ hΔY hΔe hV hYe hEO hlive
  have hyΔ : d.fvarId ∉ Δ := InEnv.not_mem_of_none hΔe hyn
  have hyV : d.fvarId ∉ V := InEnv.not_mem_of_none hV hyn
  have hyY : d.fvarId ∉ C.bor := InEnv.not_mem_of_none hYe hyn
  have hs0 : ci.size = 0 := by simp at hz; exact hz.1.1
  have hargs0 : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
  have hcons : RC.consumed C.toCtx d.value = [] := by
    rw [hval]; simp [RC.consumed, RC.ownedArgs, hargs0]
  have hbu : RCB.borUses C d.value = [] := by rw [hval]; rfl
  have hhdr : RC.initHdr (.ctor ci args) = none := by
    simp only [RC.initHdr, hz, ite_true]
  rw [RCB.rcCodeB]
  simp only [hcons, hbu]
  simp only [hval, hp, List.eraseDups_nil, List.filterMap_nil, RC.incs, initAfter_none hhdr,
    List.contains_nil, Bool.not_false, Bool.or_false, Bool.and_true, Bool.false_and, Bool.false_eq_true,
    ite_false]
  refine RCFragJY.ctor0 _ env ρ Δ V B d _ ci args hval hty hsz hz htag hyΔ hyV hyY hB fun r => ?_
  exact fragJY_bindTail rfl (ih r) hΔ hΔY hΔe hV hYe hEO hyn hyobj
    fun z hz hzo hne => hlive z (live_let_mem hz hne) hzo

end PureVeir.Proof
