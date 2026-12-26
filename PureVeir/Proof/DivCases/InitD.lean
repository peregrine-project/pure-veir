module

public import PureVeir.Proof.DivCases.LetCtor
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Initialisation chains in the divergence simulation

`let x := ctor i ys; sset x …; uset x …; k` (`CodeOKB.init`): pure-veir's `sim_ctor_initN`,
`sim_sset_init`, `sim_uset_init` as strong triples (`TripleS`: the allocation returns or diverges
or fails at the call of `pg_alloc`, the stores return), the chain `sim_chain_cfg` as
`sim_chain_cfgD` (`CTripleD`, from the λpure run of the chain that does not end), and the case
lemma `sim_div_case_init`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- `sim_ctor_init`, for every allocator meeting `AllocSpecN`. -/
theorem sim_ctor_initNS {callT : CallOracle}
    (hle : ∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
      call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m) {R : RtCtx} [NoKinds R] {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hA : AllocSpecN (callT (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) :
    TripleS ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (InitPost R n₀ regs₀ m₀ i w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc : (args.size != i.size) = false := by simp [hsz']
    simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
    refine TripleS.bind (TripleS.conseq (allocObj_specNS hle hA hb
      (fun p => CtorLoop R env ρ i args w n₀ regs₀ m₀ p 0)) ?_ (fun _ _ _ _ h => h)) fun p => ?_
    · rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hnb, hfc⟩ m₁ P ha
      obtain ⟨vs, hargs, hvl, rfl⟩ := evalLet_ctor hsrc
      obtain ⟨hm1, hlt, -, -, h64k⟩ := id ha
      have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
          ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
      rw [hbn] at hlt
      have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
      have hlive : LiveHolds m₁ P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
        refine ⟨⟨P.address, (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat, true, none⟩,
          by rw [hm1]; exact Array.mem_push_self, rfl, Nat.le_refl _, ?_, ?_⟩
        · simp only [hbn]; omega
        · simp only [hbn]; omega
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      obtain ⟨m₂, hm₂⟩ := llvmStore_i64_ok (hlive.sub (Nat.le_refl _) (by omega)) (by omega)
        (BitVec.ofInt 64 (headerWord i.cidx i.size))
      rw [← hP] at hm₂
      have ho2 := (MemoryState.llvmStore_objects hm₂).1
      refine ⟨m₂, hm₂, (vs, P, m₂, m₁), hinv, rfl, hvl, ha, hm₂, by omega,
        oldName_new digitFree_o |>.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs,
        (hlive.congr ho2).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
        by dsimp only; omega,
        [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · refine TripleS.bind (TripleS.forRange (CtorLoop R env ρ i args w n₀ regs₀ m₀ p) args.size _
        fun k hk => ?_) fun _ => ?_
      · refine TripleS.conseq (TripleS.exists (ι := List IVal × Pointer × MemoryState × MemoryState)
          (P := fun X n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 k n regs m)
          (Q := fun X r n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            (r = .yield PUnit.unit ∧
              FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 (k + 1) n regs m))
          fun X => TripleS.conseq (TripleS.frame _ (fieldBody_specS (R := R) (env := env) (ρ := ρ)
              (args := args) (vs := X.1) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.2.2.1)
              (p := p) (P := X.2.1) hobj k hk.upper))
            (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
        · rintro n r m ⟨X, h1, h2, h3, h4, h5, h6⟩
          exact ⟨X, ⟨h1, h2, h3, h4, h5⟩, h6⟩
        · rintro a n r m ⟨X, ⟨h1, h2, h3, h4, h5⟩, rfl, h6⟩
          exact ⟨rfl, X, h1, h2, h3, h4, h5, h6⟩
      · refine TripleS.conseq (TripleS.pure p _) ?_ (fun _ _ _ _ h => h)
        rintro n regs m ⟨⟨vs, P, mh, m₁⟩, hinv, rfl, hvl, ha, hh, hn0, hp, hpP, hag0, -, -, -, -, -,
          -, qs, hqs, hqrel, hsw⟩
        dsimp only at *
        simp only [cInt, bitVec_ofInt_natCast] at hh
        obtain ⟨hext, hinv', hrel⟩ := alloc_ctor_specAt hinv htag hsz hb hvl (by omega)
          (fun k h1 h2 => hqrel k h2 h1) ha hh hsw (ctorHasFields_of_ne hne)
        obtain ⟨-, hlt, hpast, -, -⟩ := id ha
        have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
            ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
        rw [hbn] at hlt hpast
        have hrelO : RObj R m (.ctor i vs []) P.address.toNat := hrel
        have hhold : HeapHolds m P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
          have h2 := hrelO; rw [RObj_ctorN] at h2
          rcases h2 with ⟨h0, h1, h2', -⟩ | ⟨-, hh', -⟩
          · simp [h0, h1, h2'] at hne
          · exact hh'
        have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
        obtain ⟨-, -, -, hw⟩ := storeWords_spec qs hsw (by rw [hqs]; unfold ctorObjOff; omega)
        refine ⟨hn0, hp, hag0, hinv', P, vs, hpP, rfl, NoKinds.plain i, hext, hinv', hrelO, fun a ha' => ?_, qs,
          by omega, fun j h1 h2 => ⟨?_, hqrel j h2 h1⟩⟩
        · obtain ⟨o, ho, hl, -, h1', h2', -⟩ := ha'
          have := hpast o ho hl; omega
        · refine ⟨by simpa using UInt64.toNat_lt _, hhold.sub (by unfold ctorObjOff; omega)
            (by simp; unfold ctorObjOff; omega), fun jj hjj => ?_⟩
          simp only [leBytes_length] at hjj
          rw [leBytes_getElem]
          exact hw j h2 jj hjj
  · have hc : (args.size != i.size) = true := by simp [hsz']
    simp only [hc, ite_true]
    exact TripleS.throwM_bind


/-- One `sset x n off y` of the chain: the store of the value of `y` (register `sy`, made before
    the chain) into the fresh object. -/
theorem sim_sset_initS {R : RtCtx} [NoKinds R] {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {mb : MemoryState} {r : String} {P : Pointer} {i : CtorInfo} {vs : List IVal}
    {sc : List (Nat × Nat)} {x y : FVarId} {n off : Nat} {ty : Expr} {k mv : Nat} {sy : String}
    (hx : env.vars[x]? = some (r, .obj)) (hy : env.vars[y]? = some (sy, .u (8 * k)))
    (hty : rtyOf ty = .ok (.u (8 * k))) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hn : n = ctorWords i) (hwid : scalarWidth R i (n + off) = k) (hss : off + k ≤ i.ssize)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ n + off →
      scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
        scalarOff i (n + off) + k ≤ scalarOff i k') :
    TripleS ctx T call (ssetGen env x n off y ty)
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int (8 * k) (.val (BitVec.ofNat (8 * k) mv))) ∧
          mv < 2 ^ (8 * k)))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((n + off, mv) :: sc)) := by
  have hk8 : 8 * k / 8 = k := by omega
  unfold ssetGen
  refine TripleS.bind_var fun st hst => ?_
  rw [hx] at hst; cases hst
  refine TripleS.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  refine TripleS.bind_det (rty_run hty) ?_
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind, hk8]
  have hstore : TripleS ctx T call (storeAt sy (.i (8 * k)) r (ctorScalarOff n off))
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int (8 * k) (.val (BitVec.ofNat (8 * k) mv))) ∧
          mv < 2 ^ (8 * k)))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((n + off, mv) :: sc)) := by
    refine TripleS.conseq (storeAt_specS (by unfold ctorScalarOff; omega) _) ?_
      (fun _ _ _ _ h => h)
    rintro n' regs m ⟨⟨hn0, hr, hag, hrP, hI⟩, hsy, hsyv, hmv⟩
    have hI' := hI
    obtain ⟨-, -, -, hrel, -, -⟩ := hI'
    have hrel2 := hrel
    rw [RObj_ctorN] at hrel2
    rcases hrel2 with ⟨h0, hu0, hs0, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
    · exfalso; rcases hk with rfl | rfl | rfl | rfl <;> omega
    have hlt := hhold.lt
    have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
    unfold ctorWords at hn
    have hoff : P.address.toNat + ctorScalarOff n off + k ≤ P.address.toNat +
        ctorBytes i.size i.usize i.ssize := by unfold ctorScalarOff; omega
    have hsyn : sy ≠ nm "a" n' := (hsy.mono hn0).ne digitFree_a (Nat.le_refl _)
    refine ⟨P, hrP, .int (8 * k) (.val (BitVec.ofNat (8 * k) mv)), ?_, ?_⟩
    · rw [Regs.set_other _ _ hsyn, hag sy hsy]; exact hsyv
    rw [gepPtr_eq (by omega)]
    have hlk : LiveHolds m (P.address.toNat + ctorScalarOff n off) (8 * k / 8) := by
      rw [hk8]
      exact LiveHolds.of_heapHolds (hhold.sub (by unfold ctorScalarOff; omega) hoff)
    obtain ⟨m', hm'⟩ := llvmStore_int_ok (by rcases hk with rfl | rfl | rfl | rfl <;> simp)
      hlk (by unfold ctorScalarOff; omega) (BitVec.ofNat (8 * k) mv)
    have hsoff : scalarOff i (n + off) = ctorScalarOff n off := by
      simp only [scalarOff, ctorWords, ← hn, show ¬ (n + off < n) by omega, ite_false]
      congr 1; omega
    refine ⟨m', hm', by omega, hr.mono (by omega), hag.trans (AgreeBelow.set digitFree_a
      (by omega) _), by rw [Regs.set_other _ _ (hr.ne digitFree_a (Nat.le_refl _))]; exact hrP,
      init_store hI hk hmv hwid (by omega) (by rw [hsoff]; unfold ctorScalarOff; omega) hdisj
        (by rw [hsoff]; exact hm')⟩
  split
  · exact TripleS.bind (TripleS.conseq (TripleS.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => hstore
  · exact hstore


theorem sim_uset_initS {R : RtCtx} [NoKinds R] {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {mb : MemoryState} {r : String} {P : Pointer} {i : CtorInfo} {vs : List IVal}
    {sc : List (Nat × Nat)} {x y : FVarId} {j mv : Nat} {sy : String}
    (hx : env.vars[x]? = some (r, .obj)) (hy : env.vars[y]? = some (sy, .u 64))
    (hsz : i.size ≤ j) (hj : j < ctorWords i)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ j →
      scalarOff i k' + scalarWidth R i k' ≤ scalarOff i j ∨ scalarOff i j + 8 ≤ scalarOff i k') :
    TripleS ctx T call (usetGen env x j y)
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int 64 (.val (BitVec.ofNat 64 mv))) ∧ mv < 2 ^ 64))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((j, mv) :: sc)) := by
  unfold usetGen
  refine TripleS.bind_var fun st hst => ?_
  rw [hx] at hst; cases hst
  refine TripleS.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind]
  refine TripleS.conseq (storeAt_specS (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
  rintro n' regs m ⟨⟨hn0, hr, hag, hrP, hI⟩, hsy, hsyv, hmv⟩
  have hI' := hI
  obtain ⟨-, -, -, hrel, -, -⟩ := hI'
  have hrel2 := hrel
  rw [RObj_ctorN] at hrel2
  rcases hrel2 with ⟨h0, hu0, hs0, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
  · exfalso; unfold ctorWords at hj; omega
  have hlt := hhold.lt
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  unfold ctorWords at hj
  have hoff : P.address.toNat + ctorScalarOff j 0 + 8 ≤ P.address.toNat +
      ctorBytes i.size i.usize i.ssize := by unfold ctorScalarOff; omega
  have hsyn : sy ≠ nm "a" n' := (hsy.mono hn0).ne digitFree_a (Nat.le_refl _)
  refine ⟨P, hrP, .int 64 (.val (BitVec.ofNat 64 mv)), ?_, ?_⟩
  · rw [Regs.set_other _ _ hsyn, hag sy hsy]; exact hsyv
  rw [gepPtr_eq (by omega)]
  have hlk : LiveHolds m (P.address.toNat + ctorScalarOff j 0) (64 / 8) :=
    LiveHolds.of_heapHolds (hhold.sub (by unfold ctorScalarOff; omega) hoff)
  obtain ⟨m', hm'⟩ := llvmStore_int_ok (by simp) hlk (by unfold ctorScalarOff; omega)
    (BitVec.ofNat 64 mv)
  have hsoff : scalarOff i j = ctorScalarOff j 0 := by
    simp only [scalarOff, ctorWords, show j < i.size + i.usize by omega, ite_true]
  have hwid : scalarWidth R i j = 8 := by
    simp only [scalarWidth, ctorWords, show j < i.size + i.usize by omega, ite_true]
  refine ⟨m', hm', by omega, hr.mono (by omega), hag.trans (AgreeBelow.set digitFree_a
    (by omega) _), by rw [Regs.set_other _ _ (hr.ne digitFree_a (Nat.le_refl _))]; exact hrP,
    init_store (k := 8) hI (by decide) hmv hwid hsz (by rw [hsoff]; unfold ctorScalarOff; omega)
      hdisj (by rw [hsoff]; exact hm')⟩

/-! ## Initialisation chains -/

theorem setScalar_ne_timeout (ρ : IEnv) (x y : FVarId) (key : Nat) : setScalar ρ x y key ≠ .timeout := by
  unfold setScalar; split <;> simp

theorem evalCode_sset_divP {P : IProg} {ρ : IEnv} {x y : FVarId} {n off : Nat} {ty : Expr}
    {k : Code .impure} {h : Purity.impure = .impure}
    (hd : ∀ kf, evalCode P kf ρ (.sset x n off y ty k h) = .timeout) :
    ∃ ρ', setScalar ρ x y (n + off) = .ok ρ' ∧ ∀ kf, evalCode P kf ρ' k = .timeout := by
  have e1 := hd 1
  rw [evalCode] at e1
  cases hs : setScalar ρ x y (n + off) with
  | ok ρ' =>
    refine ⟨ρ', rfl, fun kf => ?_⟩
    have e := hd (kf + 1)
    rw [evalCode, hs] at e
    exact e
  | stuck => rw [hs] at e1; cases e1
  | timeout => exact absurd hs (setScalar_ne_timeout _ _ _ _)

theorem evalCode_uset_divP {P : IProg} {ρ : IEnv} {x y : FVarId} {j : Nat}
    {k : Code .impure} {h : Purity.impure = .impure}
    (hd : ∀ kf, evalCode P kf ρ (.uset x j y k h) = .timeout) :
    ∃ ρ', setScalar ρ x y j = .ok ρ' ∧ ∀ kf, evalCode P kf ρ' k = .timeout := by
  have e1 := hd 1
  rw [evalCode] at e1
  cases hs : setScalar ρ x y j with
  | ok ρ' =>
    refine ⟨ρ', rfl, fun kf => ?_⟩
    have e := hd (kf + 1)
    rw [evalCode, hs] at e
    exact e
  | stuck => rw [hs] at e1; cases e1
  | timeout => exact absurd hs (setScalar_ne_timeout _ _ _ _)

variable {R : RtCtx} [NoKinds R] {Pg : IProg} {m₀ : MemoryState}

theorem JpOKD.env {self : Name} {G : TailSet} {bs : List MBlock}
    {env env' : Compiler.Env} {ρ : IEnv} {n : Nat} {regs : Regs} {m : MemoryState}
    (h : JpOKD R Pg self T call G bs m₀ env ρ n regs m) (hjps : env'.jps = env.jps) :
    JpOKD R Pg self T call G bs m₀ env' ρ n regs m := by
  intro j l ps ρ' xs body hj hρ
  rw [hjps] at hj
  exact h j l ps ρ' xs body hj hρ

/-- The precondition of a chain of stores into the fresh object of `x` whose λpure run does not
end (`ChainPreC` with `CPreD`'s run and join points). -/
def ChainPreD (R : RtCtx) (Pg : IProg) (ctx : FnCtx) (T : MTy → TypeAttr)
    (call : CallOracle) (m₀ : MemoryState) (env : Compiler.Env) (ρc : IEnv) (x : FVarId)
    (r : String) (P : Pointer) (i : CtorInfo) (vs : List IVal) (sc : List (Nat × Nat))
    (c : Code .impure) (nb : Nat) (regsb : Regs) (mb : MemoryState) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ChainSt R nb regsb mb r P i vs sc n regs m ∧
    (∀ y v, y ≠ x → (fcEnv ρc).find? y = some v → IVal.FirstClass v →
      ∃ s t rv, env.vars[y]? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
    NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
    (∀ kf, evalCode Pg kf ρc c = .timeout) ∧ (∀ kf, SrcOK R Pg ctx.self kf ρc c) ∧
    JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρc nb regsb mb ∧
    LoopOKD ctx bs ∧ Extends m₀ mb

/-- A chain of scalar stores into the fresh object of `x`, then the code `k`. -/
theorem sim_chain_cfgD {R : RtCtx} [NoKinds R] {Pg : IProg} {m₀ : MemoryState} {Γ : Ctx}
    {env env1 : Compiler.Env} {x : FVarId} {r : String} {i : CtorInfo} {k : Code .impure}
    (henv1 : env1.vars = env.vars.insert x (r, .obj)) (hjps1 : env1.jps = env.jps)
    (hΓ : EnvTy Γ env1)
    (ihk : ∀ ρ, CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env1 k)
      (CPreD R Pg ctx T call m₀ env1 ρ k)) :
    ∀ {keys : List Nat} {c : Code .impure}, InitChain R Γ x i keys c k →
      ∀ (sc : List (Nat × Nat)), keys = sc.map (·.1) →
      ∀ (P : Pointer) (vs : List IVal) (ρc : IEnv) (nb : Nat) (regsb : Regs) (mb : MemoryState),
        CTripleD ctx T call (LoopTails R Pg ctx m₀) (genCode env1 c)
          (ChainPreD R Pg ctx T call m₀ env ρc x r P i vs sc c nb regsb mb)
  | _, _, .nil keys _, sc, _, P, vs, ρc, nb, regsb, mb => by
    refine CTripleD.conseq (ihk ρc) ?_
    rintro bs n regs m ⟨⟨hnb, hr, hag, hrP, -, hext, hinv, hrel, -⟩, hvx, hnbe, hx, hdiv, hsok, hjp,
      hlp, hext₀⟩
    refine ⟨fun y v hy hv => ?_, ?_, hinv, hext₀.trans hext, hdiv, hsok,
      (hjp.mono hnb hag hext).env hjps1, hlp⟩
    · by_cases hyx : y = x
      · subst hyx
        have := fcEnv_find ρc y _ hx trivial
        rw [this] at hy; cases hy
        exact ⟨r, .obj, .addr (.val P), by rw [henv1]; simp, hrP, hrel⟩
      · obtain ⟨s, t, rv, hs, hr', hrel'⟩ := hvx y v hyx hy hv
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        refine ⟨s, t, rv, by rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs, ?_,
          Rv_mono_ext hext hrel'⟩
        rw [hag s (hnbe y s t hs)]; exact hr'
    · intro y s t hy
      rw [henv1, Std.HashMap.getElem?_insert] at hy
      split at hy
      · cases hy; exact hr
      · exact (hnbe y s t hy).mono hnb
  | _, _, .sset keys n off y ty kk rest _ h hty hkk hΓy hn hwid hss hdisj hrest, sc, hkeys, P,
      vs, ρc, nb, regsb, mb => by
    rw [genCode_sset]
    have hx1 : env1.vars[x]? = some (r, .obj) := by rw [henv1]; simp
    have hΓx : Γ x = some .obj := hΓ x r .obj hx1
    have hyx : y ≠ x := fun he => by subst he; rw [hΓx] at hΓy; cases hΓy
    let φ : List MBlock → Nat → Prop := fun bs mv =>
      (∀ y' v, y' ≠ x → (fcEnv ρc).find? y' = some v → IVal.FirstClass v →
        ∃ s t rv, env.vars[y']? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
      NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
      (∀ kf, evalCode Pg kf ρc (.sset x n off y ty rest h) = .timeout) ∧
      (∀ kf, SrcOK R Pg ctx.self kf ρc (.sset x n off y ty rest h)) ∧
      JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρc nb regsb mb ∧
      LoopOKD ctx bs ∧ Extends m₀ mb ∧ ρc.find? y = some (.num mv)
    have hstep : ∀ bs, TripleS ctx T call (ssetGen env1 x n off y ty)
        (ChainPreD R Pg ctx T call m₀ env ρc x r P i vs sc (.sset x n off y ty rest h) nb regsb
          mb bs)
        (fun _ n' regs m => ∃ mv : Nat,
          ChainSt R nb regsb mb r P i vs ((n + off, mv) :: sc) n' regs m ∧ φ bs mv) := by
      intro bs
      cases hyl : env1.vars[y]? with
      | none =>
        unfold ssetGen
        refine TripleS.bind_var fun st _ => TripleS.bind_var fun st' hst' => ?_
        rw [hyl] at hst'; cases hst'
      | some st =>
        obtain ⟨sy, t⟩ := st
        have ht : t = .u (8 * kk) := by
          have := hΓ y sy t hyl; rw [hΓy] at this; exact (Option.some.inj this).symm
        subst ht
        have hdisj' : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ n + off →
            scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
              scalarOff i (n + off) + kk ≤ scalarOff i k' := by
          intro k' v' hf hne
          refine hdisj k' ?_ hne
          rw [hkeys]
          obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hf
          have := List.mem_of_find?_eq_some he
          have hk' : e.1 = k' := by simpa using List.find?_some he
          exact List.mem_map.mpr ⟨e, this, hk'⟩
        refine TripleS.conseq (TripleS.exists (ι := Nat) fun mv => TripleS.frame (φ bs mv)
          (sim_sset_initS (R := R) (n₀ := nb) (regs₀ := regsb) (mb := mb) (P := P) (vs := vs)
            (sc := sc) (mv := mv) hx1 hyl hty hkk hn hwid hss hdisj')) ?_
          (fun _ _ _ _ h => h)
        rintro n' regs m ⟨hcs, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀⟩
        obtain ⟨ρ', hset, -⟩ := evalCode_sset_divP hdiv
        obtain ⟨ci, objs, sc', mv, hx', hy', -⟩ := setScalar_inv hset
        refine ⟨mv, ⟨hcs, ?_⟩, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀, hy'⟩
        obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvx y _ hyx (fcEnv_find ρc y _ hy' trivial) trivial
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        have hs1 : env1.vars[y]? = some (s, t') := by
          rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs
        rw [hyl] at hs1
        injection hs1 with hs1; injection hs1 with hs2 hs3; subst hs2; subst hs3
        match rv, hrel with
        | .int w' (.val b), hrel =>
          obtain ⟨rfl, hb⟩ := hrel
          have hbv : b = BitVec.ofNat (8 * kk) mv := by rw [← hb]; simp
          subst hbv
          have hlt := (BitVec.ofNat (8 * kk) mv).isLt
          rw [hb] at hlt
          exact ⟨hnbe y _ _ hs, hr, hlt⟩
    refine CTripleD.bind hstep fun _ => ?_
    refine CTripleD.of_forall (ι := Nat × IEnv)
      (Pi := fun j bs n' r' m' => ChainPreD R Pg ctx T call m₀ env j.2 x r P i vs
        ((n + off, j.1) :: sc) rest nb regsb mb bs n' r' m') (fun j => ?_) ?_
    · exact sim_chain_cfgD henv1 hjps1 hΓ ihk hrest ((n + off, j.1) :: sc) (by simp [hkeys]) P vs
        j.2 nb regsb mb
    · rintro bs n' regs m ⟨mv, hcs, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀, hyv⟩
      obtain ⟨ρ', hset, hrest'⟩ := evalCode_sset_divP hdiv
      have hρ' := hset
      obtain ⟨ci, objs, sc', mv', hx', hy', rfl⟩ := setScalar_inv hρ'
      rw [hxv] at hx'; cases hx'
      rw [hyv] at hy'; cases hy'
      refine ⟨(mv, (x, .ctor i vs ((n + off, mv) :: sc)) :: ρc),
        hcs, fun y' v hy' hfy hv => ?_, hnbe, ?_, hrest', fun kf => ?_,
          hjp.cons rfl trivial, hlp, hext₀⟩
      · rw [fcEnv_cons_fc (x := x) (v := IVal.ctor i vs ((n + off, mv) :: sc)) (ρ := ρc) trivial,
          IEnv.find?_cons] at hfy
        have : (x == y') = false := by simpa using Ne.symm hy'
        simp only [this, Bool.false_eq_true, ite_false] at hfy
        exact hvx y' v hy' hfy hv
      · rw [IEnv.find?_cons]; simp
      · have := hsok (kf + 1)
        simp only [SrcOK] at this
        exact this _ hset

  | _, _, .uset keys jj y rest _ h hΓy hsz hjw hdisj hrest, sc, hkeys, P, vs, ρc, nb, regsb, mb => by
    rw [genCode_uset]
    have hx1 : env1.vars[x]? = some (r, .obj) := by rw [henv1]; simp
    have hΓx : Γ x = some .obj := hΓ x r .obj hx1
    have hyx : y ≠ x := fun he => by subst he; rw [hΓx] at hΓy; cases hΓy
    let φ : List MBlock → Nat → Prop := fun bs mv =>
      (∀ y' v, y' ≠ x → (fcEnv ρc).find? y' = some v → IVal.FirstClass v →
        ∃ s t rv, env.vars[y']? = some (s, t) ∧ regsb s = some rv ∧ Rv R mb t v rv) ∧
      NamesBelow env nb ∧ ρc.find? x = some (.ctor i vs sc) ∧
      (∀ kf, evalCode Pg kf ρc (.uset x jj y rest h) = .timeout) ∧
      (∀ kf, SrcOK R Pg ctx.self kf ρc (.uset x jj y rest h)) ∧
      JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρc nb regsb mb ∧
      LoopOKD ctx bs ∧ Extends m₀ mb ∧ ρc.find? y = some (.num mv)
    have hstep : ∀ bs, TripleS ctx T call (usetGen env1 x jj y)
        (ChainPreD R Pg ctx T call m₀ env ρc x r P i vs sc (.uset x jj y rest h) nb regsb
          mb bs)
        (fun _ n' regs m => ∃ mv : Nat,
          ChainSt R nb regsb mb r P i vs ((jj, mv) :: sc) n' regs m ∧ φ bs mv) := by
      intro bs
      cases hyl : env1.vars[y]? with
      | none =>
        unfold usetGen
        refine TripleS.bind_var fun st _ => TripleS.bind_var fun st' hst' => ?_
        rw [hyl] at hst'; cases hst'
      | some st =>
        obtain ⟨sy, t⟩ := st
        have ht : t = .u 64 := by
          have := hΓ y sy t hyl; rw [hΓy] at this; exact (Option.some.inj this).symm
        subst ht
        have hdisj' : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ jj →
            scalarOff i k' + scalarWidth R i k' ≤ scalarOff i jj ∨
              scalarOff i jj + 8 ≤ scalarOff i k' := by
          intro k' v' hf hne
          refine hdisj k' ?_ hne
          rw [hkeys]
          obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hf
          have := List.mem_of_find?_eq_some he
          have hk' : e.1 = k' := by simpa using List.find?_some he
          exact List.mem_map.mpr ⟨e, this, hk'⟩
        refine TripleS.conseq (TripleS.exists (ι := Nat) fun mv => TripleS.frame (φ bs mv)
          (sim_uset_initS (R := R) (n₀ := nb) (regs₀ := regsb) (mb := mb) (P := P) (vs := vs)
            (sc := sc) (mv := mv) hx1 hyl hsz hjw hdisj')) ?_
          (fun _ _ _ _ h => h)
        rintro n' regs m ⟨hcs, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀⟩
        obtain ⟨ρ', hset, -⟩ := evalCode_uset_divP hdiv
        obtain ⟨ci, objs, sc', mv, hx', hy', -⟩ := setScalar_inv hset
        refine ⟨mv, ⟨hcs, ?_⟩, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀, hy'⟩
        obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvx y _ hyx (fcEnv_find ρc y _ hy' trivial) trivial
        have hne : (x == y) = false := by simpa using Ne.symm hyx
        have hs1 : env1.vars[y]? = some (s, t') := by
          rw [henv1, Std.HashMap.getElem?_insert, hne]; exact hs
        rw [hyl] at hs1
        injection hs1 with hs1; injection hs1 with hs2 hs3; subst hs2; subst hs3
        match rv, hrel with
        | .int w' (.val b), hrel =>
          obtain ⟨rfl, hb⟩ := hrel
          have hbv : b = BitVec.ofNat 64 mv := by rw [← hb]; simp
          subst hbv
          have hlt := (BitVec.ofNat 64 mv).isLt
          rw [hb] at hlt
          exact ⟨hnbe y _ _ hs, hr, hlt⟩
    refine CTripleD.bind hstep fun _ => ?_
    refine CTripleD.of_forall (ι := Nat × IEnv)
      (Pi := fun j bs n' r' m' => ChainPreD R Pg ctx T call m₀ env j.2 x r P i vs
        ((jj, j.1) :: sc) rest nb regsb mb bs n' r' m') (fun j => ?_) ?_
    · exact sim_chain_cfgD henv1 hjps1 hΓ ihk hrest ((jj, j.1) :: sc) (by simp [hkeys]) P vs
        j.2 nb regsb mb
    · rintro bs n' regs m ⟨mv, hcs, hvx, hnbe, hxv, hdiv, hsok, hjp, hlp, hext₀, hyv⟩
      obtain ⟨ρ', hset, hrest'⟩ := evalCode_uset_divP hdiv
      have hρ' := hset
      obtain ⟨ci, objs, sc', mv', hx', hy', rfl⟩ := setScalar_inv hρ'
      rw [hxv] at hx'; cases hx'
      rw [hyv] at hy'; cases hy'
      refine ⟨(mv, (x, .ctor i vs ((jj, mv) :: sc)) :: ρc),
        hcs, fun y' v hy' hfy hv => ?_, hnbe, ?_, hrest', fun kf => ?_,
          hjp.cons rfl trivial, hlp, hext₀⟩
      · rw [fcEnv_cons_fc (x := x) (v := IVal.ctor i vs ((jj, mv) :: sc)) (ρ := ρc) trivial,
          IEnv.find?_cons] at hfy
        have : (x == y') = false := by simpa using Ne.symm hy'
        simp only [this, Bool.false_eq_true, ite_false] at hfy
        exact hvx y' v hy' hfy hv
      · rw [IEnv.find?_cons]; simp
      · have := hsok (kf + 1)
        simp only [SrcOK] at this
        exact this _ hset

/-! ## The case lemma -/

variable {rcOn : Bool} {sl : Option (Name × List RTy)} {rt : RTy}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`let x := ctor i ys; sset x …; uset x …; k` that does not end**: the allocation, the
fields, the scalar stores, then the continuation, whose λpure run does not end. -/
theorem sim_div_case_init (H : CfgHypD rcOn ctx T call R Pg sl rt m₀) {d : LetDecl .impure}
    {c k : Code .impure} {i : CtorInfo} {args : Array (Arg .impure)} (hval : d.value = .ctor i args)
    (h1 : i.cidx < 256) (h2 : i.size < 256) (h3 : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (h4 : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false) (hty : rtyOf d.type = .ok .obj)
    (hΓx : Γ d.fvarId = some .obj) (hargs : ∀ a ∈ args.toList, ArgObjΓ Γ a)
    (hch : InitChain R Γ d.fvarId i [] c k) (ih : CfgSimD ctx T call R Pg m₀ Δ Γ k) :
    CfgSimD ctx T call R Pg m₀ Δ Γ (.let d c) := by
  obtain ⟨callT, hle, hA⟩ : ∃ callT : CallOracle,
      (∀ vs m, call (sym "pg_alloc") vs m = .ub none ∨
        call (sym "pg_alloc") vs m = callT (sym "pg_alloc") vs m) ∧
      AllocSpecN (callT (sym "pg_alloc")) := by
    obtain ⟨callT, hle, hfwd, -⟩ := H
    exact ⟨callT, fun vs m => hle _ vs m (.inl rfl), (hfwd 0).alloc⟩
  intro env hobj hjo ρ
  rw [genCode]
  refine CTripleD.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    rw [hval]
    dsimp only
    let env1 : String → Compiler.Env := fun r =>
      Compiler.Env.mk (env.vars.insert d.fvarId (r, RTy.obj)) env.jps (env.ctors.insert d.fvarId i.name)
    refine CTripleD.of_forall (ι := Nat × Regs × MemoryState × Nat × IVal)
      (Pi := fun j bs n r m => n = j.1 ∧ r = j.2.1 ∧ m = j.2.2.1 ∧
        CPreD R Pg ctx T call m₀ env ρ (.let d c) bs n r m ∧
        LetFC ρ d.value ∧ evalLet Pg j.2.2.2.1 ρ d.value = .ok j.2.2.2.2 ∧
        (∀ kf, evalCode Pg kf ((d.fvarId, j.2.2.2.2) :: ρ) c = .timeout) ∧
        (∀ kf, SrcOK R Pg ctx.self kf ((d.fvarId, j.2.2.2.2) :: ρ) c)) (fun j => ?_) ?_
    · obtain ⟨n₀, regs₀, m₁, kf', v⟩ := j
      have hlet := sim_ctor_initNS (ctx := ctx) (T := T) (call := call) hle (R := R) (Pg := Pg)
        (kf := kf') (ρ := fcEnv ρ) (env := env) (w := v) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₁)
        (i := i) (args := args) hA (fun k hk => hobj.objArg (hargs _ (Array.getElem_mem_toList _)))
        h1 h2 h3 h4
      let Φ : List MBlock → Prop := fun bs => VarState R m₁ env (fcEnv ρ) regs₀ ∧ NamesBelow env n₀ ∧
        Extends m₀ m₁ ∧
        JpOKD R Pg ctx.self T call (LoopTails R Pg ctx m₀ bs) bs m₀ env ρ n₀ regs₀ m₁ ∧
        LoopOKD ctx bs ∧ (∀ kf, evalCode Pg kf ((d.fvarId, v) :: ρ) c = .timeout) ∧
        (∀ kf, SrcOK R Pg ctx.self kf ((d.fvarId, v) :: ρ) c)
      refine CTripleD.bind (Q' := fun bs r n regs m => InitPost R n₀ regs₀ m₁ i v r n regs m ∧ Φ bs)
        (fun bs => TripleS.conseq (TripleS.frame (Φ bs) hlet) ?_ (fun _ _ _ _ h => h)) fun r => ?_
      · rintro n regs m ⟨rfl, rfl, rfl, ⟨hvs, hnb, hinv, hext, -, -, hjp, hlp⟩, hlfc, hl, hk', hd⟩
        rw [hval] at hl hlfc
        exact ⟨⟨⟨rfl, rfl, rfl, hvs, hinv, by rw [evalLet_fc hlfc]; exact hl⟩, hnb, fcEnv_rhoFC ρ⟩,
          hvs, hnb, hext, hjp, hlp, hk', hd⟩
      · have hΓ1 : EnvTy Γ (env1 r) := hobj.insert_same hΓx rfl
        refine CTripleD.of_forall (ι := Pointer × List IVal)
          (Pi := fun pv => ChainPreD R Pg ctx T call m₀ env ((d.fvarId, v) :: ρ) d.fvarId r pv.1 i
            pv.2 [] c n₀ regs₀ m₁)
          (fun pv => sim_chain_cfgD (env := env) (env1 := env1 r) rfl rfl hΓ1
            (fun ρ' => ih (env1 r) hΓ1 (by exact hjo) ρ') hch [] rfl pv.1 pv.2
            ((d.fvarId, v) :: ρ) n₀ regs₀ m₁) ?_
        rintro bs n regs m ⟨⟨hle, hold, hag, hinv, P, vs, hrP, rfl, hii⟩, hvs, hnb, hext₀, hjp, hlp,
          hk', hd⟩
        refine ⟨(P, vs), ⟨hle, hold, hag, hrP, hii⟩, fun y u hy hfy hu => ?_, hnb, ?_, hk', hd,
          hjp.cons rfl trivial, hlp, hext₀⟩
        · rw [fcEnv_cons_fc (x := d.fvarId) (v := IVal.ctor i vs []) (ρ := ρ) trivial,
            IEnv.find?_cons] at hfy
          have : (d.fvarId == y) = false := by simpa using Ne.symm hy
          simp only [this, Bool.false_eq_true, ite_false] at hfy
          exact hvs y u hfy hu
        · rw [IEnv.find?_cons]; simp
    · rintro bs n r m hp
      obtain ⟨-, -, -, -, hdiv, hsok, -⟩ := id hp
      rcases evalCode_let_divP hdiv with hv | ⟨v, n₀, h0, hk⟩
      · exfalso
        have e := hv 1
        rw [hval] at e
        simp only [evalLet] at e
        rcases res_bind_timeoutP.1 e with e | ⟨_, -, e⟩
        · exact argVals_ne_timeoutP _ _ e
        · split at e <;> cases e
      · have h1 := hsok 1
        simp only [SrcOK] at h1
        exact ⟨(n, r, m, n₀, v), rfl, rfl, rfl, hp, h1.1, h0, hk, srcOK_let_cont h0 hsok⟩

end PureVeir.Proof
