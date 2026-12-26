module

public import PureVeir.Proof.SimPap
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Closures with several arguments: the `pg_apply_1` chain

`let x := fvar f #[a₁, …, aₖ]` is emitted as `k` calls of `pg_apply_1`, each on the result of the
previous one. `ChainOK Pg v vs` says that each closure in the chain is a partial application
with fewer arguments than the arity of its function (the precondition of `ApplySpec`).
`applyVal_split` decomposes `applyVal` on `x :: xs` into one application and the rest at the
same fuel. `sim_fvar`: the simulation of the chain under `ApplySpec` below the fuel.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- Every closure of the chain applying `v` to `vs` one argument at a time is a partial
    application with fewer arguments than its arity (the whole-program development: when the application
    returns). -/
def ChainOK (Pg : IProg) : IVal → List IVal → Prop
  | _, [] => True
  | v, x :: xs => (∀ k w, applyVal Pg k v (x :: xs) = .ok w →
        ∃ g us ar, v = .pap g us ∧ Pg.arity? g = some ar ∧ us.length < ar) ∧
      ∀ k w₁, applyVal Pg k v [x] = .ok w₁ → ChainOK Pg w₁ xs

/-- One step of the chain: `applyVal` on `x :: xs` is the application to `x` followed by the
    application to `xs`, at the same fuel. -/
theorem applyVal_split {Pg : IProg} {n : Nat} {g : Name} {us : List IVal} {ar : Nat}
    {x : IVal} {xs : List IVal} {w : IVal} (hP : Pg.arity? g = some ar) (hlt : us.length < ar)
    (h : applyVal Pg (n + 1) (.pap g us) (x :: xs) = .ok w) :
    ∃ w₁, applyVal Pg (n + 1) (.pap g us) [x] = .ok w₁ ∧ applyVal Pg (n + 1) w₁ xs = .ok w := by
  cases xs with
  | nil => exact ⟨w, h, applyVal_nil Pg n w⟩
  | cons y ys =>
    by_cases hs : us.length + 1 < ar
    · refine ⟨.pap g (us ++ [x]), applyVal_pap_partial Pg n g us [x] ar (by simp) hP
        (by simpa using hs), ?_⟩
      rw [← h]
      simp only [applyVal, hP, List.append_assoc, List.singleton_append]
    · have hs' : us.length + 1 = ar := by omega
      have htake : (us ++ x :: y :: ys).take ar = us ++ [x] := by
        rw [← hs', List.take_append]; simp [List.take_of_length_le]
      have hdrop : (us ++ x :: y :: ys).drop ar = y :: ys := by
        rw [← hs', List.drop_append]; simp
      have hge : ¬ (us ++ x :: y :: ys).length < ar := by simp; omega
      simp only [applyVal, hP, hge, ite_false, htake, hdrop] at h
      cases hc : callDecl Pg n g (us ++ [x]) with
      | ok r =>
        rw [hc] at h
        simp only [Res.bind_ok] at h
        cases n with
        | zero => simp [applyVal] at h
        | succ n =>
          refine ⟨r, ?_, applyVal_mono Pg h (fun h => by cases h) (by omega)⟩
          have hge1 : ¬ (us ++ [x]).length < ar := by simp; omega
          have htake1 : (us ++ [x]).take ar = us ++ [x] := List.take_of_length_le (by simp; omega)
          have hdrop1 : (us ++ [x]).drop ar = [] := List.drop_eq_nil_of_le (by simp; omega)
          simp only [applyVal, hP, hge1, ite_false, htake1, hdrop1, hc, Res.bind_ok]
      | stuck => rw [hc] at h; cases h
      | timeout => rw [hc] at h; cases h

/-- The body of the emitter's loop over the arguments of `fvar`. -/
def chainStep (env : Compiler.Env) (a : Arg .impure) (c : String) : GenM (ForInStep String) :=
  argAs env a .obj >>= fun x => PureVeir.Compiler.fresh "v" >>= fun r =>
    emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) >>= fun _ => pure (ForInStep.yield r)

theorem genLet_fvar {ctx : FnCtx} (hN : ctx.applyN = false) (env : Compiler.Env) (f : FVarId)
    (args : Array (Arg .impure)) :
    genLet env (.fvar f args) .obj ctx = (env.var f >>= fun ct => coerce ct.1 ct.2 .obj >>= fun c =>
      forIn args.toList c (chainStep env) >>= fun c => coerce c .obj .obj) ctx := by
  simp only [genLet]
  rw [genFvar_chain hN]
  simp only [genFvarChain, ← Array.forIn_toList]
  rfl

/-- The invariant of the chain at closure register `c` holding `v`, with arguments `as` left. -/
def ChainInv (R : RtCtx) (Pg : IProg) (kf : Nat) (ρ : IEnv) (env : Compiler.Env) (w : IVal)
    (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) (as : List (Arg .impure)) (c : String) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => ∃ k v vs, k < kf ∧ LetPost R n₀ regs₀ m₀ .obj v c n regs m ∧
    VarState R m₀ env ρ regs₀ ∧ NamesBelow env n₀ ∧ RhoFC ρ ∧ as.mapM (argVal ρ) = .ok vs ∧
    applyVal Pg (k + 1) v vs = .ok w ∧ ChainOK Pg v vs

theorem sim_apchain {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState}
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, k < kf → ApplySpec R Pg call k) :
    ∀ (as : List (Arg .impure)) (c : String), (∀ a ∈ as, ObjArg env a) →
    Triple ctx T call (forIn as c (chainStep env)) (ChainInv R Pg kf ρ env w n₀ regs₀ m₀ as c)
      (LetPost R n₀ regs₀ m₀ .obj w)
  | [], c, _ => by
    simp only [List.forIn_nil]
    refine Triple.conseq (Triple.pure c _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨k, v, vs, -, hpost, -, -, -, hvs, happ, -⟩
    simp only [List.mapM_nil] at hvs; cases hvs
    rw [applyVal_nil] at happ; cases happ
    exact hpost
  | a :: as, c, hargs => by
    simp only [List.forIn_cons, chainStep, bind_assoc, pure_bind]
    let J : String → Nat → Regs → MemoryState → Prop := ChainInv R Pg kf ρ env w n₀ regs₀ m₀ as
    let Q2 : String → String → Nat → Regs → MemoryState → Prop := fun x r n regs m =>
      OkOrFail (execOp T call (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m))
        fun s => J r n s.1 s.2
    let Q1 : String → Nat → Regs → MemoryState → Prop := fun x n regs m => Q2 x (nm "v" n) (n + 1) regs m
    refine Triple.conseq (Triple.bind (argAs_spec (hargs a (List.mem_cons_self ..)) Q1) fun x =>
      Triple.bind (Triple.fresh (p := "v") (Q2 x)) fun r =>
      Triple.bind (Triple.emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (fun _ => J r))
        fun _ => sim_apchain hRar hap as r fun a ha => hargs a (List.mem_cons_of_mem _ ha)) ?_ (fun _ _ _ _ h => h)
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
      simp only [Q1, Q2, execOp, List.mapM_cons, List.mapM_nil, hc', hx']
      refine (hap k hk m g us xv w₁ C X hinv hrelc hrx (by rw [hRg]; exact hlt)
        (by rw [hRg]; exact hP) h1).bind fun r ⟨hext', hinv', rv, hrv, hrel⟩ => ?_
      obtain ⟨m', rs⟩ := r
      simp only at hrv; subst hrv
      refine OkOrFail.ok ⟨k, w₁, vs', hk, ⟨by omega, oldName_new digitFree_v, ?_, hext.trans hext',
        hinv', rv, Regs.set_same _ _ _, hrel⟩, hvs0, hnb, hfc, hrest, h2, hnext _ _ h1⟩
      exact (hag.trans (hag'.mono hn₀)).trans (AgreeBelow.set digitFree_v (by omega) _)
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

/-- The closure arguments of `fvar f args`: every closure of the chain is a partial application
    with fewer arguments than its arity. -/
def FvarChain (Pg : IProg) (ρ : IEnv) (f : FVarId) (args : Array (Arg .impure)) : Prop :=
  ∀ v vs, ρ.find? f = some v → argVals ρ args = .ok vs → ChainOK Pg v vs

/-- `let x := fvar f args` (any number of arguments), the chain of `pg_apply_1` calls,
    under `ApplySpec` below the fuel. -/
theorem sim_fvar {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : FVarId} {args : Array (Arg .impure)}
    (hN : ctx.applyN = false) (hobj : ObjVar env f) (hargs : ∀ a ∈ args.toList, ObjArg env a)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hap : ∀ k, k < kf → ApplySpec R Pg call k) :
    Triple ctx T call (genLet env (.fvar f args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ FvarChain Pg ρ f args)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  refine Triple.of_run_eq (genLet_fvar hN env f args) ?_
  refine Triple.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj c t hct; subst ht
  simp only [coerce, pure_bind]
  refine Triple.conseq (Triple.bind (sim_apchain (ρ := ρ) hRar hap args.toList c hargs) fun r =>
    Triple.pure r (LetPost R n₀ regs₀ m₀ .obj w)) ?_ (fun _ _ _ _ h => h)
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

end PureVeir.Proof
