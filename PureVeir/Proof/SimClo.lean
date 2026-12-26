module

public import PureVeir.Proof.CasesObj
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Closures: `fvar`

`ApplySpec R Pg call n`: the oracle at `@"pg_apply_1"`, on a pointer realising a partial
application `pap f us` with `us.length < arity f` and a pointer realising `v`, fails or returns one
pointer realising `applyVal Pg (n + 1) (pap f us) [v]`. It follows from the run-time model
`pg_apply_1_total` when the oracle runs `applyOneFn` at `@"pg_apply_1"` and the companions satisfy
`CloSpecT` at fuel `n` (`applySpec_of_link`).

`sim_fvar1`: `let x := fvar f #[a]` (one argument) under `ApplySpec` below the fuel.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem rv_obj_addr {R : RtCtx} {m : MemoryState} {v : IVal} {rv : RuntimeValue}
    (h : Rv R m .obj v rv) : ∃ P, rv = .addr (.val P) := by
  match rv, h with
  | .addr (.val P), _ => exact ⟨P, rfl⟩


/-- `genFvar` in a context of the `pg_apply_1` protocol is `genFvarChain`. -/
theorem genFvar_chain {ctx : FnCtx} (hN : ctx.applyN = false) (env : Compiler.Env) (f : FVarId)
    (args : Array (Arg .impure)) (bt : RTy) :
    genFvar env f args bt ctx = genFvarChain env f args bt ctx := by
  simp only [genFvar, hN, Bool.false_eq_true, ite_false]

theorem genLet_fvar1 {ctx : FnCtx} (hN : ctx.applyN = false) (env : Compiler.Env) (f : FVarId)
    (a : Arg .impure) :
    genLet env (.fvar f #[a]) .obj ctx = (env.var f >>= fun ct => coerce ct.1 ct.2 .obj >>= fun c =>
      argAs env a .obj >>= fun x => PureVeir.Compiler.fresh "v" >>= fun r =>
      emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) >>= fun _ => coerce r .obj .obj) ctx := by
  simp only [genLet]
  rw [genFvar_chain hN]
  simp only [genFvarChain, ← Array.forIn_toList, List.toList_toArray, List.forIn_cons, List.forIn_nil,
    bind_assoc, pure_bind]

/-- The specification of the oracle at `@"pg_apply_1"` at fuel `n`. -/
def ApplySpec (R : RtCtx) (Pg : IProg) (call : CallOracle) (n : Nat) : Prop :=
  ∀ (m : MemoryState) (f : Lean.Name) (us : List IVal) (v w : IVal) (c x : Pointer), HeapInv m →
    RObj R m (.pap f us) c.address.toNat → RObj R m v x.address.toNat →
    us.length < R.arity f → Pg.arity? f = some (R.arity f) →
    applyVal Pg (n + 1) (.pap f us) [v] = .ok w →
    OkOrFail (call (sym "pg_apply_1") #[.addr (.val c), .addr (.val x)] m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv

/-- `ApplySpec` from the run-time model development: the oracle runs `applyOneFn` at `@"pg_apply_1"`, the companions satisfy
    `CloSpecT` at fuel `n`, arities fit in 16 bits. -/
theorem applySpec_of_link {R : RtCtx} {Pg : IProg} {n : Nat} {ty16 tyPtr : TypeAttr}
    {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (h16 : ty16.val = .integerType ⟨16, sg⟩) (hptr : tyPtr.val = .llvmPointerType pa)
    (hlink : ∀ args m, call (sym "pg_apply_1") args m = applyOneFn call ty16 tyPtr args m)
    (har : ∀ f, R.arity f < 2 ^ 16) (hclo : ∀ f, CloSpecT R Pg call f n) :
    ApplySpec R Pg call n := by
  intro m f us v w c x hinv hc hx hlt hP hsrc
  rw [hlink]
  exact (pg_apply_1_total h16 hptr hinv hc hx hlt (har f) hP (hclo f) hsrc).mono
    fun r ⟨he, hi, q, hq, hr⟩ => ⟨he, hi, .addr (.val q), hq, hr⟩

theorem evalLet_fvar_inv {Pg : IProg} {kf : Nat} {ρ : IEnv} {f : FVarId}
    {args : Array (Arg .impure)} {w : IVal} (h : evalLet Pg kf ρ (.fvar f args) = .ok w) :
    ∃ kf' vs v, kf = kf' + 1 ∧ argVals ρ args = .ok vs ∧ ρ.find? f = some v ∧
      applyVal Pg kf' v vs = .ok w := by
  match kf, h with
  | 0, h => simp [evalLet] at h
  | kf + 1, h =>
    simp only [evalLet] at h
    cases hv : argVals ρ args with
    | stuck => rw [hv] at h; cases h
    | timeout => rw [hv] at h; cases h
    | ok vs =>
      rw [hv] at h
      simp only [Res.bind_ok] at h
      cases hf : ρ.find? f with
      | none => rw [hf] at h; cases h
      | some v => rw [hf] at h; exact ⟨kf, vs, v, rfl, rfl, rfl, h⟩

/-- The closure variable of an `fvar` is bound to a well-formed partial application. -/
def PapWF (R : RtCtx) (Pg : IProg) (ρ : IEnv) (f : FVarId) : Prop :=
  ∀ v, ρ.find? f = some v → ∃ g us, v = .pap g us ∧ us.length < R.arity g ∧
    Pg.arity? g = some (R.arity g)

theorem argVals_single {ρ : IEnv} {a : Arg .impure} {vs : List IVal}
    (h : argVals ρ #[a] = .ok vs) : ∃ v, vs = [v] ∧ argVal ρ a = .ok v := by
  simp only [argVals, List.mapM_cons, List.mapM_nil] at h
  cases ha : argVal ρ a with
  | ok v => rw [ha] at h; cases h; exact ⟨v, rfl, rfl⟩
  | stuck => rw [ha] at h; cases h
  | timeout => rw [ha] at h; cases h

/-- `fvar` with one argument: one call of `pg_apply_1`. -/
theorem sim_fvar1 {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {f : FVarId} {a : Arg .impure}
    (hN : ctx.applyN = false) (hobj : ObjEnv env) (hap : ∀ k, k < kf → ApplySpec R Pg call k) :
    Triple ctx T call (genLet env (.fvar f #[a]) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.fvar f #[a]) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ PapWF R Pg ρ f)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  refine Triple.of_run_eq (genLet_fvar1 hN env f a) ?_
  refine Triple.bind_var fun ct hct => ?_
  obtain ⟨c, t⟩ := ct
  have ht := hobj f c t hct; subst ht
  simp only [coerce, pure_bind]
  -- the weakest precondition of the call
  let Q1 : String → Nat → Regs → MemoryState → Prop := fun x n regs m =>
    OkOrFail (execOp T call (.call (nm "v" n) .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m))
      fun s => LetPost R n₀ regs₀ m₀ .obj w (nm "v" n) (n + 1) s.1 s.2
  refine Triple.conseq (Triple.bind (argAs_spec (hobj.objArg a) Q1) fun x =>
    Triple.bind (Triple.fresh (p := "v") (fun r n regs m => OkOrFail (execOp T call
        (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)]) (regs, m))
        fun s => LetPost R n₀ regs₀ m₀ .obj w r n s.1 s.2)) fun r =>
      Triple.bind (Triple.emit (.call r .ptr "pg_apply_1" [(c, .ptr), (x, .ptr)])
        (fun _ => LetPost R n₀ regs₀ m₀ .obj w r)) fun _ =>
      Triple.pure r (LetPost R n₀ regs₀ m₀ .obj w)) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc, hwf⟩
  obtain ⟨kf', vs, v, rfl, hargs, hf, happ⟩ := evalLet_fvar_inv hsrc
  obtain ⟨xv, rfl, hxv⟩ := argVals_single hargs
  obtain ⟨g, us, rfl, hlt, hP⟩ := hwf _ hf
  obtain ⟨k, rfl⟩ : ∃ k, kf' = k + 1 := by
    cases kf' with
    | zero => simp [applyVal] at happ
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨sc, tc, rc, hsc, hrc, hrelc⟩ := hvs f _ hf trivial
  rw [hct] at hsc; cases hsc
  obtain ⟨C, rfl⟩ := rv_obj_addr hrelc
  -- the call, from registers holding the closure and the argument
  have hcall : ∀ (x : String) (n' : Nat) (regs' : Regs) (rx : RuntimeValue), n ≤ n' →
      AgreeBelow n regs regs' → regs' c = some (.addr (.val C)) → regs' x = some rx →
      Rv R m .obj xv rx → Q1 x n' regs' m := by
    intro x n' regs' rx hn' hag hc' hx' hrx
    obtain ⟨X, rfl⟩ := rv_obj_addr hrx
    simp only [Q1, execOp, List.mapM_cons, List.mapM_nil, hc', hx']
    refine (hap k (by omega) m g us xv w C X hinv hrelc hrx hlt hP happ).bind
      fun r ⟨hext, hinv', rv, hrv, hrel⟩ => ?_
    obtain ⟨m', rs⟩ := r
    simp only at hrv; subst hrv
    refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, hext, hinv', rv, Regs.set_same _ _ _, hrel⟩
    exact hag.trans (AgreeBelow.set digitFree_v hn' _)
  constructor
  · intro y hy s hs
    subst hy
    have hyv : ρ.find? y = some xv := argVal_fvar hxv
    obtain ⟨s', t', rx, hs', hrx, hrelx⟩ := hvs y _ hyv (hfc y _ hyv)
    rw [hs] at hs'; cases hs'
    exact hcall s n regs rx (Nat.le_refl _) (AgreeBelow.refl _ _) hrc hrx hrelx
  · intro hnot
    have hxe : xv = .erased := by
      cases a with
      | fvar y => exact absurd rfl (hnot y)
      | erased => simpa [argVal] using hxv.symm
      | type e h => cases h
    subst hxe
    have hold : OldName n c := hnb f c .obj hct
    refine hcall _ (n + 2) _ _ (by omega)
      ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _))
      ?_ (Regs.set_same _ _ _) ?_
    · rw [Regs.set_other _ _ (hold.ne digitFree_v (by omega)), Regs.set_other _ _ (hold.ne digitFree_c (Nat.le_refl _))]
      exact hrc
    · show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
      rw [ptrAt_address (by decide)]; rfl

end PureVeir.Proof
