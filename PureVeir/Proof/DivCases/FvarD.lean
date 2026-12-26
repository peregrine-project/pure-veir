module

public import PureVeir.Proof.DivCases.PapD
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# `let` of an application of a variable in the divergence simulation

Under the protocol `FnCtx.applyN = false`, `let x := fvar f args` is a chain of calls of
`pg_apply_1`, one per argument. pure-veir's `sim_apchain` as a strong triple against an oracle
below `callT` (`sim_apchainS`), and its counterpart for an application that does not end
(`sim_apchainS_div`): the first application of the chain that does not end is a call of
`pg_apply_1` on which the oracle diverges or fails (`CfgHypD`'s clause `ApplyDiv1`); the
applications before it return (`ApplySpec` of `callT`). The split of the application
(`applyVal_cons_div`) is that of pure-veir's `applyVal_split` for runs that do not end.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem sim_apchainS {callT : CallOracle} {m₀ : MemoryState}
    (hle : ∀ s vs m, Extends m₀ m → call s vs m = .ub none ∨ call s vs m = callT s vs m) {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs}
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, k < kf → ApplySpec R Pg callT k) :
    ∀ (as : List (Arg .impure)) (c : String), (∀ a ∈ as, ObjArg env a) →
    TripleS ctx T call (forIn as c (chainStep env)) (ChainInv R Pg kf ρ env w n₀ regs₀ m₀ as c)
      (LetPost R n₀ regs₀ m₀ .obj w)
  | [], c, _ => by
    simp only [List.forIn_nil]
    refine TripleS.conseq (TripleS.pure c _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨k, v, vs, -, hpost, -, -, -, hvs, happ, -⟩
    simp only [List.mapM_nil] at hvs; cases hvs
    rw [applyVal_nil] at happ; cases happ
    exact hpost
  | a :: as, c, hargs => by
    simp only [List.forIn_cons, chainStep, bind_assoc, pure_bind]
    let J : String → Nat → Regs → MemoryState → Prop := ChainInv R Pg kf ρ env w n₀ regs₀ m₀ as
    let Q2 : String → String → Nat → Regs → MemoryState → Prop := fun x r n regs m =>
      CallFails call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m) ∨
        ∃ s', execOp T call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m) = .ok s' ∧
          J r n s'.1 s'.2
    let Q1 : String → Nat → Regs → MemoryState → Prop := fun x n regs m => Q2 x (nm "v" n) (n + 1) regs m
    refine TripleS.conseq (TripleS.bind (argAs_specS (hargs a (List.mem_cons_self ..)) Q1) fun x =>
      TripleS.bind (TripleS.fresh (p := "v") (Q2 x)) fun r =>
      TripleS.bind (TripleS.emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (fun _ => J r))
        fun _ => sim_apchainS hle hRar hap as r fun a ha => hargs a (List.mem_cons_of_mem _ ha)) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨k, v, vs, hk, ⟨hn₀, hold, hag, hext, hinv, rc, hrc, hrelc⟩, hvs0, hnb, hfc,
      hvs, happ, hch⟩
    simp only [List.mapM_cons] at hvs
    cases hxa : argVal ρ a with
    | stuck => rw [hxa] at hvs; cases hvs
    | timeout => rw [hxa] at hvs; cases hvs
    | ok xv =>
    rw [hxa] at hvs
    cases hrest : as.mapM (argVal ρ) with
    | stuck => rw [hrest] at hvs; cases hvs
    | timeout => rw [hrest] at hvs; cases hvs
    | ok vs' =>
    rw [hrest] at hvs; cases hvs
    obtain ⟨hpap, hnext⟩ := hch
    obtain ⟨g, us, ar, rfl, hP, hlt⟩ := hpap _ _ happ
    obtain ⟨w₁, h1, h2⟩ := applyVal_split hP hlt happ
    have hRg := hRar g ar hP
    obtain ⟨C, rfl⟩ := rv_obj_addr hrelc
    have hvs := hvs0.mono hnb hext hag
    -- the call, from registers holding the closure and the argument
    have hcall : ∀ (x : String) (n' : Nat) (regs' : Regs) (rx : RuntimeValue), n ≤ n' →
        AgreeBelow n regs regs' → regs' x = some rx → Rv R m .obj xv rx → Q1 x n' regs' m := by
      intro x n' regs' rx hn' hag' hx' hrx
      obtain ⟨X, rfl⟩ := rv_obj_addr hrx
      have hc' : regs' c = some (.addr (.val C)) := by rw [hag' c hold]; exact hrc
      have hmap : [(c, MTy.ptr), (x, MTy.ptr)].mapM (fun a => regs' a.1) =
          some [.addr (.val C), .addr (.val X)] := by simp [hc', hx']
      simp only [Q1, Q2]
      rcases hle (sym "pg_apply_1") #[.addr (.val C), .addr (.val X)] m hext with e | e
      · exact .inl ⟨_, hmap, by rw [e]; exact .inl rfl⟩
      rcases hap k hk m g us xv w₁ C X hinv hrelc hrx (by rw [hRg]; exact hlt) (by rw [hRg]; exact hP)
        h1 with ⟨o, hf⟩ | ⟨⟨m', rs⟩, hok, hext', hinv', rv, hrv, hrel⟩
      · exact .inl ⟨_, hmap, by rw [e, hf]; exact .inr ⟨o, rfl⟩⟩
      simp only at hrv; subst hrv
      refine .inr ⟨(regs'.set (nm "v" n') rv, m'), ?_, k, w₁, vs', hk, ⟨by omega,
        oldName_new digitFree_v, ?_, hext.trans hext', hinv', rv, Regs.set_same _ _ _, hrel⟩, hvs0,
        hnb, hfc, hrest, h2, hnext _ _ h1⟩
      · simp only [execOp, hmap]
        rw [e, hok]
        rfl
      · exact (hag.trans (hag'.mono hn₀)).trans (AgreeBelow.set digitFree_v (by omega) _)
    constructor
    · intro y hy s hs
      subst hy
      have hyv : ρ.find? y = some xv := argVal_fvar hxa
      obtain ⟨s', t', rx, hs', hrx, hrelx⟩ := hvs y _ hyv (hfc y _ hyv)
      rw [hs] at hs'; cases hs'
      exact hcall s n regs rx (Nat.le_refl _) (AgreeBelow.refl _ _) hrx hrelx
    · intro hnot
      have hxe : xv = .erased := by
        cases a with
        | fvar y => exact absurd rfl (hnot y)
        | erased => simpa [argVal] using hxa.symm
        | type e h => cases h
      subst hxe
      refine hcall _ (n + 2) _ _ (by omega)
        ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
        (Regs.set_same _ _ _) ?_
      show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
      rw [ptrAt_address (by decide)]; rfl

/-! ## Applications that do not end -/

/-- **An application of a closure to `x :: xs` that does not end**: the application to `x` does
not end, or it returns `w₁` and the application of `w₁` to `xs` does not end. -/
theorem applyVal_cons_div {Pg : IProg} {g : Name} {us : List IVal} {ar : Nat} {x : IVal}
    {xs : List IVal} (hP : Pg.arity? g = some ar) (hlt : us.length < ar)
    (h : ∀ n, applyVal Pg n (.pap g us) (x :: xs) = .timeout) :
    (∀ n, applyVal Pg n (.pap g us) [x] = .timeout) ∨
      ∃ w₁ n₀, applyVal Pg n₀ (.pap g us) [x] = .ok w₁ ∧ ∀ n, applyVal Pg n w₁ xs = .timeout := by
  by_cases hs : us.length + 1 < ar
  · have h1 := applyVal_pap_partial Pg 0 g us [x] ar (by simp) hP (by simpa using hs)
    refine .inr ⟨.pap g (us ++ [x]), 1, h1, fun n => ?_⟩
    cases xs with
    | nil =>
      have := h 1
      rw [h1] at this; cases this
    | cons y ys =>
      cases n with
      | zero => simp [applyVal]
      | succ n =>
        have := h (n + 1)
        simp only [applyVal, hP] at this ⊢
        simpa [List.append_assoc] using this
  · have har : us.length + 1 = ar := by omega
    have htake1 : (us ++ [x]).take ar = us ++ [x] := List.take_of_length_le (by simp; omega)
    have hdrop1 : (us ++ [x]).drop ar = [] := List.drop_eq_nil_of_le (by simp; omega)
    have hge1 : ¬ (us ++ [x]).length < ar := by simp; omega
    have hone : ∀ n, applyVal Pg (n + 1) (.pap g us) [x] =
        (callDecl Pg n g (us ++ [x])).bind fun r => applyVal Pg n r [] := by
      intro n
      simp only [applyVal, hP, hge1, ite_false, htake1, hdrop1]
      rfl
    have hmany : ∀ n y ys, applyVal Pg (n + 1) (.pap g us) (x :: y :: ys) =
        (callDecl Pg n g (us ++ [x])).bind fun r => applyVal Pg n r (y :: ys) := by
      intro n y ys
      have htake : (us ++ x :: y :: ys).take ar = us ++ [x] := by
        rw [← har, List.take_append]; simp [List.take_of_length_le]
      have hdrop : (us ++ x :: y :: ys).drop ar = y :: ys := by
        rw [← har, List.drop_append]; simp
      have hge : ¬ (us ++ x :: y :: ys).length < ar := by simp; omega
      simp only [applyVal, hP, hge, ite_false, htake, hdrop]
      rfl
    by_cases hc : ∃ n₁ r, callDecl Pg n₁ g (us ++ [x]) = .ok r
    · obtain ⟨n₁, r, hr⟩ := hc
      have hr' : ∀ n, n₁ ≤ n → callDecl Pg n g (us ++ [x]) = .ok r :=
        fun n hn => callDecl_mono Pg hr (by intro h'; cases h') hn
      have hok : applyVal Pg (n₁ + 2) (.pap g us) [x] = .ok r := by
        rw [hone, hr' (n₁ + 1) (by omega)]
        exact applyVal_nil Pg n₁ r
      refine .inr ⟨r, n₁ + 2, hok, fun n => ?_⟩
      cases xs with
      | nil => have := h (n₁ + 2); rw [hok] at this; cases this
      | cons y ys =>
        refine applyVal_timeout_mono Pg (m := n + n₁) ?_ (by omega)
        have := h (n + n₁ + 1)
        rw [hmany, hr' (n + n₁) (by omega)] at this
        exact this
    · refine .inl fun n => ?_
      cases n with
      | zero => simp [applyVal]
      | succ n =>
        rw [hone]
        cases hcd : callDecl Pg n g (us ++ [x]) with
        | ok r => exact absurd ⟨n, r, hcd⟩ hc
        | timeout => rfl
        | stuck =>
          exfalso
          cases xs with
          | nil =>
            have := h (n + 1)
            rw [hone, hcd] at this; cases this
          | cons y ys =>
            have := h (n + 1)
            rw [hmany, hcd] at this; cases this

/-- The state of the chain of an application that does not end, at the closure register `c` with
the arguments `as` left. -/
def ChainInvD (R : RtCtx) (Pg : IProg) (ρ : IEnv) (env : Compiler.Env) (n₀ : Nat) (regs₀ : Regs)
    (m₀ : MemoryState) (as : List (Arg .impure)) (c : String) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ v vs, LetPost R n₀ regs₀ m₀ .obj v c n regs m ∧
    VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧ as.mapM (argVal ρ) = .ok vs ∧
    ∀ k, applyVal Pg k v vs = .timeout

/-- **The chain of `pg_apply_1` calls of an application that does not end** reaches a call on
which the oracle diverges or fails. -/
theorem sim_apchainS_div {callT : CallOracle} {R : RtCtx} {Pg : IProg} {ρ : IEnv}
    {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState}
    (hle : ∀ s vs m, Extends m₀ m → call s vs m = .ub none ∨ call s vs m = callT s vs m)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, ApplySpec R Pg callT k) (hdiv : ApplyDiv1X R Pg call m₀) :
    ∀ (as : List (Arg .impure)) (c : String), (∀ a ∈ as, ObjArg env a) →
    TripleS ctx T call (forIn as c (chainStep env)) (ChainInvD R Pg ρ env n₀ regs₀ m₀ as c)
      (fun _ _ _ _ => False)
  | [], c, _ => by
    simp only [List.forIn_nil]
    refine TripleS.conseq (TripleS.pure c _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨v, vs, -, -, -, -, hvs, hd⟩
    simp only [List.mapM_nil] at hvs; cases hvs
    have := hd 1
    rw [applyVal_nil] at this; cases this
  | a :: as, c, hargs => by
    simp only [List.forIn_cons, chainStep, bind_assoc, pure_bind]
    let J : String → Nat → Regs → MemoryState → Prop := ChainInvD R Pg ρ env n₀ regs₀ m₀ as
    let Q2 : String → String → Nat → Regs → MemoryState → Prop := fun x r n regs m =>
      CallFails call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m) ∨
        ∃ s', execOp T call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m) = .ok s' ∧
          J r n s'.1 s'.2
    let Q1 : String → Nat → Regs → MemoryState → Prop := fun x n regs m => Q2 x (nm "v" n) (n + 1) regs m
    refine TripleS.conseq (TripleS.bind (argAs_specS (hargs a (List.mem_cons_self ..)) Q1) fun x =>
      TripleS.bind (TripleS.fresh (p := "v") (Q2 x)) fun r =>
      TripleS.bind (TripleS.emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (fun _ => J r))
        fun _ => sim_apchainS_div hle hRar hap hdiv as r fun a ha => hargs a (List.mem_cons_of_mem _ ha))
      ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨v, vs, ⟨hn₀, hold, hag, hext, hinv, rc, hrc, hrelc⟩, hvs0, hnb, hfc, hvs, hd⟩
    simp only [List.mapM_cons] at hvs
    cases hxa : argVal ρ a with
    | stuck => rw [hxa] at hvs; cases hvs
    | timeout => rw [hxa] at hvs; cases hvs
    | ok xv =>
    rw [hxa] at hvs
    cases hrest : as.mapM (argVal ρ) with
    | stuck => rw [hrest] at hvs; cases hvs
    | timeout => rw [hrest] at hvs; cases hvs
    | ok vs' =>
    rw [hrest] at hvs; cases hvs
    obtain ⟨g, us, rfl⟩ : ∃ g us, v = .pap g us := by
      cases v with
      | pap g us => exact ⟨g, us, rfl⟩
      | _ => have := hd 1; simp [applyVal] at this
    obtain ⟨ar, hP⟩ : ∃ ar, Pg.arity? g = some ar := by
      cases hP : Pg.arity? g with
      | some ar => exact ⟨ar, rfl⟩
      | none => have := hd 1; simp [applyVal, hP] at this
    have hRg := hRar g ar hP
    obtain ⟨C, rfl⟩ := rv_obj_addr hrelc
    have hlt : us.length < ar := by
      have h3 : us.length < R.arity g := hrelc.2.2
      rw [hRg] at h3; exact h3
    have hvs := hvs0.mono hnb hext hag
    have hsplit := applyVal_cons_div hP hlt hd
    have hcall : ∀ (x : String) (n' : Nat) (regs' : Regs) (rx : RuntimeValue), n ≤ n' →
        AgreeBelow n regs regs' → regs' x = some rx → Rv R m .obj xv rx → Q1 x n' regs' m := by
      intro x n' regs' rx hn' hag' hx' hrx
      obtain ⟨X, rfl⟩ := rv_obj_addr hrx
      have hc' : regs' c = some (.addr (.val C)) := by rw [hag' c hold]; exact hrc
      have hmap : [(c, MTy.ptr), (x, MTy.ptr)].mapM (fun a => regs' a.1) =
          some [.addr (.val C), .addr (.val X)] := by simp [hc', hx']
      simp only [Q1, Q2]
      rcases hsplit with hd1 | ⟨w₁, n₁, h1, h2⟩
      · exact .inl ⟨_, hmap, hdiv m g us xv C X hext hinv hrelc hrx hd1⟩
      rcases hle (sym "pg_apply_1") #[.addr (.val C), .addr (.val X)] m hext with e | e
      · exact .inl ⟨_, hmap, by rw [e]; exact .inl rfl⟩
      obtain ⟨k, rfl⟩ : ∃ k, n₁ = k + 1 := by
        cases n₁ with
        | zero => simp [applyVal] at h1
        | succ k => exact ⟨k, rfl⟩
      rcases hap k m g us xv w₁ C X hinv hrelc hrx (by rw [hRg]; exact hlt) (by rw [hRg]; exact hP)
        h1 with ⟨o, hf⟩ | ⟨⟨m', rs⟩, hok, hext', hinv', rv, hrv, hrel⟩
      · exact .inl ⟨_, hmap, by rw [e, hf]; exact .inr ⟨o, rfl⟩⟩
      simp only at hrv; subst hrv
      refine .inr ⟨(regs'.set (nm "v" n') rv, m'), ?_, w₁, vs', ⟨by omega,
        oldName_new digitFree_v, ?_, hext.trans hext', hinv', rv, Regs.set_same _ _ _, hrel⟩, hvs0,
        hnb, hfc, hrest, h2⟩
      · simp only [execOp, hmap]
        rw [e, hok]
        rfl
      · exact (hag.trans (hag'.mono hn₀)).trans (AgreeBelow.set digitFree_v (by omega) _)
    constructor
    · intro y hy s hs
      subst hy
      have hyv : ρ.find? y = some xv := argVal_fvar hxa
      obtain ⟨s', t', rx, hs', hrx, hrelx⟩ := hvs y _ hyv (hfc y _ hyv)
      rw [hs] at hs'; cases hs'
      exact hcall s n regs rx (Nat.le_refl _) (AgreeBelow.refl _ _) hrx hrelx
    · intro hnot
      have hxe : xv = .erased := by
        cases a with
        | fvar y => exact absurd rfl (hnot y)
        | erased => simpa [argVal] using hxa.symm
        | type e h => cases h
      subst hxe
      refine hcall _ (n + 2) _ _ (by omega)
        ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
        (Regs.set_same _ _ _) ?_
      show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
      rw [ptrAt_address (by decide)]; rfl

/-! ## The `let` -/

theorem evalLet_fvar_divP {Pg : IProg} {ρ : IEnv} {f : FVarId} {args : Array (Arg .impure)}
    (h : ∀ n, evalLet Pg n ρ (.fvar f args) = .timeout) :
    ∃ vs v, argVals ρ args = .ok vs ∧ ρ.find? f = some v ∧ ∀ n, applyVal Pg n v vs = .timeout := by
  have e1 := h 1
  simp only [evalLet] at e1
  cases hv : argVals ρ args with
  | stuck => rw [hv] at e1; cases e1
  | timeout => exact absurd hv (argVals_ne_timeoutP ρ args)
  | ok vs =>
    rw [hv] at e1
    simp only [Res.bind_ok] at e1
    cases hf : ρ.find? f with
    | none => rw [hf] at e1; cases e1
    | some v =>
      refine ⟨vs, v, rfl, rfl, fun n => ?_⟩
      have e := h (n + 1)
      simp only [evalLet, hv, Res.bind_ok, hf] at e
      exact e

/-- `let x := fvar f args` (the protocol `pg_apply_1`) whose λpure application returns `w`. -/
theorem sim_fvarS {callT : CallOracle} {m₀ : MemoryState}
    (hle : ∀ s vs m, Extends m₀ m → call s vs m = .ub none ∨ call s vs m = callT s vs m)
    {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = false) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, k < kf → ApplySpec R Pg callT k) :
    TripleS ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ FvarChain Pg ρ f args)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  refine TripleS.of_run_eq (genLet_fvar hN env f args) ?_
  refine TripleS.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  refine TripleS.conseq (TripleS.bind (sim_apchainS hle (ρ := ρ) hRar hap args.toList c hargs) fun r =>
    TripleS.pure r (LetPost R n₀ regs₀ m₀ .obj w)) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, hch⟩
  obtain ⟨kf', vs, v, rfl, hargs, hf, happ⟩ := evalLet_fvar_inv hsrc
  obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
    cases kf' with
    | zero => simp [applyVal] at happ
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
  rw [hct] at hsc; cases hsc
  exact ⟨k, v, vs, by omega, ⟨Nat.le_refl _, hnb f c .obj hct, AgreeBelow.refl _ _, Extends.refl _,
    hinv, rc, hrc, hrelc⟩, hvs, hnb, hfc, hargs, happ, hch v vs hf hargs⟩

/-- `let x := fvar f args` (the protocol `pg_apply_1`) whose λpure application does not end: the
chain reaches a call of `pg_apply_1` on which the oracle diverges or fails. -/
theorem sim_fvarS_div {callT : CallOracle} {m₀ : MemoryState}
    (hle : ∀ s vs m, Extends m₀ m → call s vs m = .ub none ∨ call s vs m = callT s vs m)
    {R : RtCtx} {Pg : IProg} {ρ : IEnv} {env : Compiler.Env}
    {n₀ : Nat} {regs₀ : Regs} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = false) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, ApplySpec R Pg callT k) (hdiv : ApplyDiv1X R Pg call m₀) :
    TripleS ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧ HeapInv m ∧
        (∀ j, evalLet Pg j ρ (.fvar f args) = .timeout) ∧ NamesBelow env n₀ ∧ RhoFC ρ)
      (fun _ _ _ _ => False) := by
  refine TripleS.of_run_eq (genLet_fvar hN env f args) ?_
  refine TripleS.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  refine TripleS.conseq (TripleS.bind (sim_apchainS_div hle (ρ := ρ) (n₀ := n₀) (regs₀ := regs₀)
    (m₀ := m₀) hRar hap hdiv args.toList c hargs) fun r =>
    TripleS.pure r (fun _ _ _ _ => False)) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hdv, hnb, hfc⟩
  obtain ⟨vs, v, hargs, hf, happ⟩ := evalLet_fvar_divP hdv
  obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf (hfc f _ hf)
  rw [hct] at hsc; cases hsc
  exact ⟨v, vs, ⟨Nat.le_refl _, hnb f c .obj hct, AgreeBelow.refl _ _, Extends.refl _,
    hinv, rc, hrc, hrelc⟩, hvs, hnb, hfc, hargs, happ⟩

/-! ## The case lemma -/

variable {rcOn : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy}
  {m₀ : MemoryState} {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := fvar f args` at an object binder that does not end, under the protocol
`pg_apply_1`**: the application returns and the continuation does not end, or the chain of calls
reaches a call on which the oracle diverges or fails. -/
theorem sim_div_case_letFvar1 (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) (hN : ctx.applyN = false)
    {d : LetDecl .impure} {k : Code .impure} {f : FVarId} {args : Array (Arg .impure)}
    (hval : d.value = .fvar f args) (hla : LetArgsOK Γ d.value) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d k) := by
  obtain ⟨callT, hle, hfwd, -, -, had⟩ := H
  have hdiv : ApplyDivMX false R Pg call m₀ := by rw [hN] at had; exact had
  have hap : ∀ k, ApplySpec R Pg callT k := fun k => by
    have := (hfwd (k + 1)).ap k (by omega); rw [hN] at this; exact this
  have hRar := (hfwd 0).arity
  intro env hobj hjo ρ
  have hla' := hla; rw [hval] at hla'
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine sim_div_let_call hobj hjo hΓx (fun kf v n₀ regs₀ m₁ => ?_) (fun n₀ regs₀ m₁ => ?_) ih
    · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
        sim_fvarS (ctx := ctx) (T := T) (call := call) (m₀ := m₂)
          (fun s vs m h => hle s vs m (.inr (hE.trans h))) (R := R) (Pg := Pg) (kf := kf)
          (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (f := f)
          (args := args) hN (hobj.objVar hla'.1) (fun a ha => hobj.objArg (hla'.2 a ha)) hRar
          (fun j _ => hap j)
      have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨hlfc, hfv, hnb, hext, hsem⟩
      rw [hval] at hlfc hfv
      refine ⟨⟨hsem, hsem.1 ▸ hnb, fcEnv_rhoFC ρ, ?_⟩, hsem.2.2.1 ▸ hext⟩
      intro u us hu hus
      rw [fcEnv_agree hlfc.1] at hu
      rw [argVals_fc hlfc.2] at hus
      exact hfv u us hu hus
    · have mk := fun (m₂ : MemoryState) (hE : Extends m₀ m₂) =>
        sim_fvarS_div (ctx := ctx) (T := T) (call := call) (m₀ := m₂)
          (fun s vs m h => hle s vs m (.inr (hE.trans h))) (R := R) (Pg := Pg)
          (ρ := fcEnv ρ) (env := env) (n₀ := n₀) (regs₀ := regs₀) (f := f) (args := args) hN
          (hobj.objVar hla'.1) (fun a ha => hobj.objArg (hla'.2 a ha)) hRar hap (hdiv.mono hE)
      have hlet := TripleS.assume (Extends m₀ m₁) (mk m₁) (mk m₀ (Extends.refl _))
      rw [← hval] at hlet
      refine TripleS.conseq hlet ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hlfc, -, hvs, hnb, hinv, hext, hd⟩
      refine ⟨⟨rfl, rfl, rfl, hvs, hinv, fun j => ?_, hnb, fcEnv_rhoFC ρ⟩, hext⟩
      rw [evalLet_fc hlfc]; exact hd j

end PureVeir.Proof
