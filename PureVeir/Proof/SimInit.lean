module

public import PureVeir.Proof.ScalarStore

/-!
# Initialisation of a fresh constructor object by scalar stores

`toImpure` initialises the scalar fields of a constructor object right after its allocation:
`let x := ctor i ys; sset x n off y; …`. While the object of `x` is fresh with respect to the
memory `mb` before the allocation, a store into it extends `mb` (`Extends mb m'`), so the values of
the other variables, related in `mb`, stay related: this discharges the frame premise of
`sim_sset` for these chains. `InitInv` is the state of such a chain; `init_store` its step.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem leBytes_eight_inj {q q' : Nat} (hq : q < 2 ^ 64) (hq' : q' < 2 ^ 64)
    (h : leBytes 8 q = leBytes 8 q') : q = q' := by
  have h1 := congrArg (fun l : List UInt8 => (⟨l.toArray⟩ : ByteArray)) h
  simp only [leBytes_eight_eq] at h1
  have h2 := congrArg ByteArray.toUInt64LE! h1
  simp only [UInt64.toUInt64LE_toByteArrayLE] at h2
  have h3 := congrArg UInt64.toNat h2
  simp only [UInt64.toNat_ofNat'] at h3
  rwa [Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hq'] at h3

/-- The word at an address is unique. -/
theorem PtrAt.unique {m : MemoryState} {a q q' : Nat} (h : PtrAt m a q) (h' : PtrAt m a q') :
    q = q' := by
  obtain ⟨hq, hb⟩ := h
  obtain ⟨hq', hb'⟩ := h'
  refine leBytes_eight_inj (by simpa using hq) (by simpa using hq') ?_
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have e1 := hb.2 i h1
  have e2 := hb'.2 i h2
  rw [e1] at e2
  injection e2

/-- The state of an initialisation chain: the object of the constructor value at `P`, fresh with
    respect to `mb`, realising `ctor i vs sc` in `m`; the field pointers `qs` realise the field
    values in `mb`. -/
def InitInv (R : RtCtx) (mb : MemoryState) (P : Pointer) (i : CtorInfo) (vs : List IVal)
    (sc : List (Nat × Nat)) (m : MemoryState) : Prop :=
  CtorPlain R i ∧ Extends mb m ∧ HeapInv m ∧ RObj R m (.ctor i vs sc) P.address.toNat ∧
    (∀ a, HeapHolds mb a 1 → a < P.address.toNat ∨
      P.address.toNat + ctorBytes i.size i.usize i.ssize ≤ a) ∧
    ∃ qs : List Pointer, qs.length = vs.length ∧ ∀ j (h1 : j < vs.length) (h2 : j < qs.length),
      PtrAt m (P.address.toNat + ctorObjOff 0 + 8 * j) qs[j].address.toNat ∧
        RObj R mb vs[j] qs[j].address.toNat

/-- A scalar store into the fresh object keeps the state of the chain. -/
theorem init_store {R : RtCtx} {mb m m' : MemoryState} {P : Pointer} {i : CtorInfo}
    {vs : List IVal} {sc : List (Nat × Nat)} {key k v : Nat}
    (hI : InitInv R mb P i vs sc m)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) (hv : v < 2 ^ (8 * k))
    (hwid : scalarWidth R i key = k) (hsize : i.size ≤ key)
    (hin : scalarOff i key + k ≤ ctorBytes i.size i.usize i.ssize)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ key →
      scalarOff i k' + scalarWidth R i k' ≤ scalarOff i key ∨
        scalarOff i key + k ≤ scalarOff i k')
    (hs : m.llvmStore (ptrAt (P.address.toNat + scalarOff i key))
      (.int (8 * k) (.val (BitVec.ofNat (8 * k) v))) = .ok m') :
    InitInv R mb P i vs ((key, v) :: sc) m' := by
  obtain ⟨hpl, he, hinv, hrel, hfresh, qs, hqs, hq⟩ := hI
  have hge := scalarOff_ge hsize
  have hrel2 := hrel
  rw [RObj_ctor (hpl _ _)] at hrel2
  rcases hrel2 with ⟨h0, h1, h2, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
  · exfalso
    have : scalarOff i key ≥ 8 := by unfold scalarOff ctorScalarOff; split <;> omega
    unfold ctorBytes at hin; omega
  have hlt := hhold.lt
  have hso : SameOutside m m' (P.address.toNat + scalarOff i key) k := by
    have := sameOutside_llvmStore hs (by
      rcases hk with rfl | rfl | rfl | rfl <;> simp <;> omega) (by omega)
    rcases hk with rfl | rfl | rfl | rfl <;> simpa using this
  have hpa : (ptrAt (P.address.toNat + scalarOff i key)).address.toNat =
      P.address.toNat + scalarOff i key := ptrAt_address (by omega)
  have he' : Extends mb m' := extends_llvmStoreD he hs
    (by rw [hpa]; simp only [storeBytes]; rcases hk with rfl | rfl | rfl | rfl <;> omega)
    (fun a ha => by
      rw [hpa]; have := hfresh a ha; simp only [storeBytes]
      rcases hk with rfl | rfl | rfl | rfl <;> omega)
  refine ⟨hpl, he', hinv.of_llvmStore hs, ?_, hfresh, qs, hqs, fun j h1 h2 => ?_⟩
  · refine store_scalar_obj hrel hk hv hwid hsize hin hdisj hs (fun j hj q hq' hr => ?_) hpl
    obtain ⟨hpj, hrj⟩ := hq j hj (by omega)
    have := PtrAt.unique hq' hpj
    subst this
    exact RObj_mono_ext he' _ _ hrj
  · obtain ⟨hpj, hrj⟩ := hq j h1 h2
    refine ⟨hpj.same hso (.inl ?_), hrj⟩
    have : j < i.size := by
      rw [RObj_ctor (hpl _ _)] at hrel
      rcases hrel with ⟨-, -, -, rfl, -⟩ | ⟨-, -, hl, -, -⟩
      · simp at h1
      · omega
    unfold ctorObjOff; omega


variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- After the allocation of `ctor i ys`: the result name holds the pointer of an initialisation
    chain at its start. -/
def InitPost (R : RtCtx) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) (i : CtorInfo) (w : IVal) :
    String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ HeapInv m ∧
    ∃ (P : Pointer) (vs : List IVal), regs r = some (.addr (.val P)) ∧ w = .ctor i vs [] ∧
      InitInv R m₀ P i vs [] m

/-- `sim_ctor_init`, for every allocator meeting `AllocSpecN`. -/
theorem sim_ctor_initN {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hA : AllocSpecN (call (sym "pg_alloc")))
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false)
    (hpl : CtorPlain R i := by exact NoKinds.plain _) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (InitPost R n₀ regs₀ m₀ i w) := by
  simp only [genLet]
  by_cases hsz' : args.size = i.size
  · have hc : (args.size != i.size) = false := by simp [hsz']
    simp only [hc, Bool.false_eq_true, ite_false, hne, coerce]
    refine Triple.bind (Triple.conseq (allocObj_specN hA hb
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
      rw [hm₂]
      have ho2 := (MemoryState.llvmStore_objects hm₂).1
      refine OkOrFail.ok ⟨(vs, P, m₂, m₁), hinv, rfl, hvl, ha, hm₂, by omega,
        oldName_new digitFree_o |>.mono (by omega), ?_, ?_, hvs, hnb, hfc, hargs,
        (hlive.congr ho2).sub (Nat.le_refl _) (by dsimp only; unfold ctorObjOff; omega),
        by dsimp only; omega,
        [], rfl, fun j h1 => absurd h1 (by simp), rfl⟩
      · have hne' : nm "o" (n + 1) ≠ nm "c" (n + 2) := fun he => by
          have := fresh_ne digitFree_o digitFree_c he; omega
        rw [Regs.set_other _ _ hne', Regs.set_same]
      · exact ((AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
          (AgreeBelow.set digitFree_o (by omega) _)).trans (AgreeBelow.set digitFree_c (by omega) _)
    · refine Triple.bind (Triple.forRange (CtorLoop R env ρ i args w n₀ regs₀ m₀ p) args.size _
        fun k hk => ?_) fun _ => ?_
      · refine Triple.conseq (Triple.exists (ι := List IVal × Pointer × MemoryState × MemoryState)
          (P := fun X n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 k n regs m)
          (Q := fun X r n regs m => (HeapInv m₀ ∧ w = .ctor i X.1 [] ∧ X.1.length = i.size ∧
            AllocAt m₀ (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat X.2.2.2 X.2.1 ∧
            X.2.2.2.llvmStore X.2.1 (cInt 64 (headerWord i.cidx i.size)) = .ok X.2.2.1) ∧
            (r = .yield PUnit.unit ∧
              FieldInv R env ρ args X.1 n₀ regs₀ m₀ X.2.2.1 p X.2.1 (k + 1) n regs m))
          fun X => Triple.conseq (Triple.frame _ (fieldBody_spec (R := R) (env := env) (ρ := ρ)
              (args := args) (vs := X.1) (n₀ := n₀) (regs₀ := regs₀) (m₀ := m₀) (mh := X.2.2.1)
              (p := p) (P := X.2.1) hobj k hk.upper))
            (fun n r m h => ⟨h.2, h.1⟩) (fun _ _ _ _ h => ⟨h.2, h.1⟩)) ?_ ?_
        · rintro n r m ⟨X, h1, h2, h3, h4, h5, h6⟩
          exact ⟨X, ⟨h1, h2, h3, h4, h5⟩, h6⟩
        · rintro a n r m ⟨X, ⟨h1, h2, h3, h4, h5⟩, rfl, h6⟩
          exact ⟨rfl, X, h1, h2, h3, h4, h5, h6⟩
      · refine Triple.conseq (Triple.pure p _) ?_ (fun _ _ _ _ h => h)
        rintro n regs m ⟨⟨vs, P, mh, m₁⟩, hinv, rfl, hvl, ha, hh, hn0, hp, hpP, hag0, -, -, -, -, -,
          -, qs, hqs, hqrel, hsw⟩
        dsimp only at *
        simp only [cInt, bitVec_ofInt_natCast] at hh
        obtain ⟨hext, hinv', hrel⟩ := alloc_ctor_specAt hinv htag hsz hb hvl (by omega)
          (fun k h1 h2 => hqrel k h2 h1) ha hh hsw (ctorHasFields_of_ne hne) hpl
        obtain ⟨-, hlt, hpast, -, -⟩ := id ha
        have hbn : (UInt64.ofNat (ctorBytes i.size i.usize i.ssize)).toNat =
            ctorBytes i.size i.usize i.ssize := UInt64.toNat_ofNat_of_lt' hb
        rw [hbn] at hlt hpast
        have hrelO : RObj R m (.ctor i vs []) P.address.toNat := hrel
        have hhold : HeapHolds m P.address.toNat (ctorBytes i.size i.usize i.ssize) := by
          have h2 := hrelO; rw [RObj_ctor (hpl _ _)] at h2
          rcases h2 with ⟨h0, h1, h2', -⟩ | ⟨-, hh', -⟩
          · simp [h0, h1, h2'] at hne
          · exact hh'
        have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
        obtain ⟨-, -, -, hw⟩ := storeWords_spec qs hsw (by rw [hqs]; unfold ctorObjOff; omega)
        refine ⟨hn0, hp, hag0, hinv', P, vs, hpP, rfl, hpl, hext, hinv', hrelO, fun a ha' => ?_, qs,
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
    exact Triple.throwM_bind


theorem sim_ctor_init {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : CtorInfo}
    {args : Array (Arg .impure)} (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hobj : ∀ k (hk : k < args.size), ObjArg env args[k]) (htag : i.cidx < 256) (hsz : i.size < 256)
    (hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64)
    (hne : (i.size == 0 && i.usize == 0 && i.ssize == 0) = false)
    (hpl : CtorPlain R i := by exact NoKinds.plain _) :
    Triple ctx T call (genLet env (.ctor i args) .obj)
      (fun n regs m => SemPre R Pg kf ρ env (.ctor i args) w n₀ regs₀ m₀ n regs m ∧
        NamesBelow env n₀ ∧ RhoFC ρ)
      (InitPost R n₀ regs₀ m₀ i w) :=
  sim_ctor_initN (allocSpecN_of_eq hcall) hobj htag hsz hb hne hpl

/-- The state during the initialisation chain of the object in register `r`. -/
def ChainSt (R : RtCtx) (n₀ : Nat) (regs₀ : Regs) (mb : MemoryState) (r : String) (P : Pointer)
    (i : CtorInfo) (vs : List IVal) (sc : List (Nat × Nat)) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
    regs r = some (.addr (.val P)) ∧ InitInv R mb P i vs sc m

/-- One `sset x n off y` of the chain: the store of the value of `y` (register `sy`, made before
    the chain) into the fresh object. -/
theorem sim_sset_init {R : RtCtx} {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {mb : MemoryState} {r : String} {P : Pointer} {i : CtorInfo} {vs : List IVal}
    {sc : List (Nat × Nat)} {x y : FVarId} {n off : Nat} {ty : Expr} {k mv : Nat} {sy : String}
    (hx : env.vars[x]? = some (r, .obj)) (hy : env.vars[y]? = some (sy, .u (8 * k)))
    (hty : rtyOf ty = .ok (.u (8 * k))) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hn : n = ctorWords i) (hwid : scalarWidth R i (n + off) = k) (hss : off + k ≤ i.ssize)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ n + off →
      scalarOff i k' + scalarWidth R i k' ≤ scalarOff i (n + off) ∨
        scalarOff i (n + off) + k ≤ scalarOff i k') :
    Triple ctx T call (ssetGen env x n off y ty)
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int (8 * k) (.val (BitVec.ofNat (8 * k) mv))) ∧
          mv < 2 ^ (8 * k)))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((n + off, mv) :: sc)) := by
  have hk8 : 8 * k / 8 = k := by omega
  unfold ssetGen
  refine Triple.bind_var fun st hst => ?_
  rw [hx] at hst; cases hst
  refine Triple.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  refine Triple.bind_det (rty_run hty) ?_
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind, hk8]
  have hstore : Triple ctx T call (storeAt sy (.i (8 * k)) r (ctorScalarOff n off))
      (fun n' regs m => ChainSt R n₀ regs₀ mb r P i vs sc n' regs m ∧
        (OldName n₀ sy ∧ regs₀ sy = some (.int (8 * k) (.val (BitVec.ofNat (8 * k) mv))) ∧
          mv < 2 ^ (8 * k)))
      (fun _ => ChainSt R n₀ regs₀ mb r P i vs ((n + off, mv) :: sc)) := by
    refine Triple.conseq (storeAt_spec (by unfold ctorScalarOff; omega) _) ?_
      (fun _ _ _ _ h => h)
    rintro n' regs m ⟨⟨hn0, hr, hag, hrP, hI⟩, hsy, hsyv, hmv⟩
    have hI' := hI
    obtain ⟨hpl, -, -, hrel, -, -⟩ := hI'
    have hrel2 := hrel
    rw [RObj_ctor (hpl _ _)] at hrel2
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
    rw [hm']
    have hsoff : scalarOff i (n + off) = ctorScalarOff n off := by
      simp only [scalarOff, ctorWords, ← hn, show ¬ (n + off < n) by omega, ite_false]
      congr 1; omega
    refine OkOrFail.ok ⟨by omega, hr.mono (by omega), hag.trans (AgreeBelow.set digitFree_a
      (by omega) _), by rw [Regs.set_other _ _ (hr.ne digitFree_a (Nat.le_refl _))]; exact hrP,
      init_store hI hk hmv hwid (by omega) (by rw [hsoff]; unfold ctorScalarOff; omega) hdisj
        (by rw [hsoff]; exact hm')⟩
  split
  · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => hstore
  · exact hstore

end PureVeir.Proof
