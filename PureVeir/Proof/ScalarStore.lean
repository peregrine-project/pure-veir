module

public import PureVeir.Proof.SimScalar
public import PureVeir.Proof.SimFap
import all Veir.Interpreter.Memory

/-!
# Scalar stores into an object (`uset`, `sset`)

`uset x i y` and `sset x n off y` write into the object of `x` after its allocation; this is not
an extension of the memory (`Extends`), since bytes of an existing heap object change. The
memory after the store agrees with the memory before outside the written bytes
(`SameOutside`). `store_scalar_obj`: the object of `x` then realises the constructor value with
the new scalar field, given that the field lies in the scalar area of the object, does not
overlap the other scalar fields present, and that the values of the object fields are not
affected by the write (a frame premise, since `RObj` is recursive).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- `m'` agrees with `m` outside the `len` bytes at `a`. -/
structure SameOutside (m m' : MemoryState) (a len : Nat) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  bytes : ∀ b, b < 2 ^ 64 → (b < a ∨ a + len ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

theorem sameOutside_llvmStore {m m' : MemoryState} {a w : Nat} {v : BitVec w}
    (hs : m.llvmStore (ptrAt a) (.int w (.val v)) = .ok m') (ha : a + (w + 7) / 8 ≤ 2 ^ 64)
    (ha' : a < 2 ^ 64) : SameOutside m m' a ((w + 7) / 8) := by
  obtain ⟨ho, hg, -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨ho, hg, fun b hb hd => ?_⟩
  have hpa : (ptrAt a).address.toNat = a := ptrAt_address ha'
  exact llvmStore_byte_other hs hb (by rw [hpa]; simpa [storeBytes] using ha)
    (by rw [hpa]; simpa [storeBytes] using hd)

theorem HeapHolds.same {m m' : MemoryState} {a len : Nat} (h : SameOutside m m' a len)
    {b n : Nat} (hh : HeapHolds m b n) : HeapHolds m' b n := by
  unfold HeapHolds; rw [h.objects]; exact hh

theorem BytesAt.same {m m' : MemoryState} {a len : Nat} (h : SameOutside m m' a len)
    {b : Nat} {bs : List UInt8} (hb : BytesAt m b bs) (hd : b + bs.length ≤ a ∨ a + len ≤ b) :
    BytesAt m' b bs := by
  refine ⟨hb.1.same h, fun i hi => ?_⟩
  have hlt := hb.1.lt
  rw [h.bytes (b + i) (by omega) (by omega)]
  exact hb.2 i hi

theorem ScalarAt.same {m m' : MemoryState} {a len : Nat} (h : SameOutside m m' a len)
    {b k v : Nat} (hs : ScalarAt m b k v) (hd : b + k ≤ a ∨ a + len ≤ b) : ScalarAt m' b k v :=
  ⟨hs.1, hs.2.same h (by simpa using hd)⟩


theorem scalarOff_ge {ci : CtorInfo} {key : Nat} (h : ci.size ≤ key) :
    8 + 8 * ci.size ≤ scalarOff ci key := by
  unfold scalarOff ctorScalarOff ctorWords
  split <;> omega

/-- A scalar store into the object of a constructor value: the object realises the value with
    the new scalar field. -/
theorem store_scalar_obj {R : RtCtx} {m m' : MemoryState} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {a key k v : Nat}
    (hrel : RObj R m (.ctor ci objs sc) a)
    (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8) (hv : v < 2 ^ (8 * k))
    (hwid : scalarWidth R ci key = k) (hsize : ci.size ≤ key)
    (hin : scalarOff ci key + k ≤ ctorBytes ci.size ci.usize ci.ssize)
    (hdisj : ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ key →
      scalarOff ci k' + scalarWidth R ci k' ≤ scalarOff ci key ∨
        scalarOff ci key + k ≤ scalarOff ci k')
    (hs : m.llvmStore (ptrAt (a + scalarOff ci key))
      (.int (8 * k) (.val (BitVec.ofNat (8 * k) v))) = .ok m')
    (hfields : ∀ j (h : j < objs.length) q, PtrAt m (a + ctorObjOff 0 + 8 * j) q →
      RObj R m objs[j] q → RObj R m' objs[j] q)
    (hp : CtorPlain R ci := by exact NoKinds.plain _) :
    RObj R m' (.ctor ci objs ((key, v) :: sc)) a := by
  have hge := scalarOff_ge hsize
  rw [RObj_ctor (hp _ _)] at hrel
  rcases hrel with ⟨h0, h1, h2, -, -, -, -⟩ | ⟨hhdr, hhold, hlen, hf, hsc, hfd⟩
  · exfalso
    have : scalarOff ci key ≥ 8 := by unfold scalarOff ctorScalarOff; split <;> omega
    unfold ctorBytes at hin; omega
  have hlt := hhold.lt
  have hso : SameOutside m m' (a + scalarOff ci key) k := by
    have := sameOutside_llvmStore hs (by
      rcases hk with rfl | rfl | rfl | rfl <;> simp <;> omega) (by omega)
    rcases hk with rfl | rfl | rfl | rfl <;> simpa using this
  rw [RObj_ctor (hp _ _)]
  refine .inr ⟨?_, hhold.same hso, hlen, ?_, ?_, hfd⟩
  · obtain ⟨ht, ho, hw, h2⟩ := hhdr
    exact ⟨ht, ho, hw.same hso (.inl (by omega)), h2⟩
  · rw [RFields_iff] at hf ⊢
    intro j hj
    obtain ⟨q, hq, hr⟩ := hf j hj
    refine ⟨q, hq.same hso (.inl ?_), hfields j hj q hq hr⟩
    unfold ctorObjOff; omega
  · intro key' v' hk'
    by_cases hkk : key' = key
    · subst hkk
      simp only [List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq] at hk'
      subst hk'
      rw [hwid]
      refine ⟨hv, (hhold.sub (Nat.le_add_right _ _) (by simp; omega)).same hso, fun j hj => ?_⟩
      simp only [leBytes_length] at hj
      rw [leBytes_getElem]
      exact llvmStore_int_bytes' (by rcases hk with rfl | rfl | rfl | rfl <;> simp) hv
        (by omega) hs (by omega)
    · have hne : (key == key') = false := by simp [Ne.symm hkk]
      simp only [List.find?_cons, hne] at hk'
      have h1 := hsc key' v' hk'
      exact h1.same hso (by have := hdisj key' v' hk' hkk; omega)


variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The operations of `uset x i y` before the rest of the block. -/
def usetGen (env : Compiler.Env) (x : FVarId) (i : Nat) (y : FVarId) : GenM Unit := do
  let (p, _) ← env.var x
  let (v, t) ← env.var y
  storeAt (← coerce v t (.u 64)) (.i 64) p (ctorScalarOff i 0)

theorem genCode_uset (env : Compiler.Env) (x : FVarId) (i : Nat) (y : FVarId) (k : Code .impure)
    (h : Purity.impure = .impure) {bit : Bool} :
    genCode env (.uset x i y k h) bit = (usetGen env x i y >>= fun _ => genCode env k bit) := by
  rw [genCode]; simp only [usetGen, bind_assoc]

/-- The frame premise of a store into the object of `x`: every write confined to that object
    leaves the values of the other variables, and of the object fields of the value of `x`,
    related. -/
def WriteFrame (R : RtCtx) (m₀ : MemoryState) (env : Compiler.Env) (ρ : IEnv) (regs₀ : Regs)
    (x : FVarId) : Prop :=
  ∀ s (P : Pointer), env.vars[x]? = some (s, .obj) → regs₀ s = some (.addr (.val P)) →
    ∀ off len m', SameOutside m₀ m' (P.address.toNat + off) len →
      (∀ y v s' t rv, y ≠ x → ρ.find? y = some v → IVal.FirstClass v →
        env.vars[y]? = some (s', t) → regs₀ s' = some rv → Rv R m₀ t v rv → Rv R m' t v rv) ∧
      (∀ ci objs sc, ρ.find? x = some (.ctor ci objs sc) →
        ∀ j (h : j < objs.length) q, PtrAt m₀ (P.address.toNat + ctorObjOff 0 + 8 * j) q →
          RObj R m₀ objs[j] q → RObj R m' objs[j] q)

/-- `uset x i y` writes a `usize` field: `size ≤ i < size + usize` for the constructor of `x`. -/
def UsetLayout (ρ : IEnv) (x : FVarId) (i : Nat) : Prop :=
  ∀ ci objs sc, ρ.find? x = some (.ctor ci objs sc) → ci.size ≤ i ∧ i < ctorWords ci

theorem setScalar_inv {ρ ρ' : IEnv} {x y : FVarId} {key : Nat} (h : setScalar ρ x y key = .ok ρ') :
    ∃ ci objs sc mv, ρ.find? x = some (.ctor ci objs sc) ∧ ρ.find? y = some (.num mv) ∧
      ρ' = (x, .ctor ci objs ((key, mv) :: sc)) :: ρ := by
  unfold setScalar at h
  split at h
  · rename_i ci objs sc mv hx hy; cases h; exact ⟨ci, objs, sc, mv, hx, hy, rfl⟩
  · cases h

/-- `uset x i y`: the store, with the variable state for the environment that `setScalar`
    gives, under the layout premise and the frame premise. -/
theorem sim_uset {R : RtCtx} [NoKinds R] {ρ : IEnv} {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {m₀ : MemoryState} {x y : FVarId} {i : Nat} {sy : String} {ρ' : IEnv}
    (hy : env.vars[y]? = some (sy, .u 64)) (hρ' : setScalar ρ x y i = .ok ρ') :
    Triple ctx T call (usetGen env x i y)
      (fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ HeapInv m ∧ UsetLayout ρ x i ∧ WriteFrame R m env ρ regs x)
      (fun _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ HeapInv m ∧
        VarState R m env ρ' regs) := by
  obtain ⟨ci, objs, sc, mv, hx, hyv, rfl⟩ := setScalar_inv hρ'
  unfold usetGen
  refine Triple.bind_var fun st hst => ?_
  obtain ⟨p, tx⟩ := st
  refine Triple.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind]
  refine Triple.conseq (storeAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, hnb, hfc, hinv, hlay, hfr⟩
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
  rw [hst] at hs
  injection hs with hs; injection hs with hs1 hs2; subst hs1; subst hs2
  obtain ⟨sy', ty, rvy, hsy, hry, hrely⟩ := hvs y _ hyv (hfc y _ hyv)
  rw [hy] at hsy
  injection hsy with hsy; injection hsy with hsy1 hsy2; subst hsy1; subst hsy2
  obtain ⟨hsz, hcw⟩ := hlay ci objs sc hx
  match tx, rv, hrel, rvy, hrely with
  | .obj, .addr (.val P), hrel, .int w' (.val b), hrely =>
    obtain ⟨rfl, hb⟩ := hrely
    have hbv : b = BitVec.ofNat 64 mv := by rw [← hb]; simp
    subst hbv
    have hrel' : RObj R m (.ctor ci objs sc) P.address.toNat := hrel
    have hrel2 := hrel'
    rw [RObj_ctorN] at hrel2
    rcases hrel2 with ⟨h0, hu0, -, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
    · exfalso; unfold ctorWords at hcw; omega
    have hlt := hhold.lt
    have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize :=
      rfl
    unfold ctorWords at hcw
    have hoff : P.address.toNat + ctorScalarOff i 0 + 8 ≤ P.address.toNat +
        ctorBytes ci.size ci.usize ci.ssize := by unfold ctorScalarOff; omega
    have hsyn : sy ≠ nm "a" n := (hnb y sy (.u 64) hy).ne digitFree_a (Nat.le_refl _)
    refine ⟨P, hr, .int 64 (.val (BitVec.ofNat 64 mv)),
      by rw [Regs.set_other _ _ hsyn]; exact hry, ?_⟩
    rw [gepPtr_eq (by omega)]
    have hl8 : LiveHolds m (P.address.toNat + ctorScalarOff i 0) 8 :=
      LiveHolds.of_heapHolds (hhold.sub (by unfold ctorScalarOff; omega) hoff)
    obtain ⟨m', hm'⟩ := llvmStore_i64_ok hl8 (by unfold ctorScalarOff; omega)
      (BitVec.ofNat 64 mv)
    rw [hm']
    have hso : SameOutside m m' (P.address.toNat + ctorScalarOff i 0) 8 := by
      have := sameOutside_llvmStore hm' (by omega) (by omega); simpa using this
    obtain ⟨hothers, hfields⟩ := hfr p P hst hr _ _ m' hso
    have hpold : OldName n p := hnb x p .obj hst
    refine OkOrFail.ok ⟨by omega, AgreeBelow.set digitFree_a (Nat.le_refl _) _,
      hinv.of_llvmStore hm', fun y' v' hy' hfc' => ?_⟩
    rw [IEnv.find?_cons] at hy'
    split at hy'
    · rename_i hxy
      have hxy : x = y' := by simpa using hxy
      subst hxy
      cases hy'
      refine ⟨p, .obj, .addr (.val P), hst, by rw [Regs.set_other _ _
        (hpold.ne digitFree_a (Nat.le_refl _))]; exact hr, ?_⟩
      show RObj R m' (.ctor ci objs ((i, mv) :: sc)) P.address.toNat
      have hsoff : scalarOff ci i = ctorScalarOff i 0 := by
        simp [scalarOff, ctorWords, hcw]
      refine store_scalar_obj hrel' (k := 8) (by simp) ?_ (by simp [scalarWidth, ctorWords, hcw])
        hsz (by rw [hsoff]; unfold ctorScalarOff; omega) ?_ (by rw [hsoff]; exact hm')
        (hfields ci objs sc hx)
      · have := hb ▸ (BitVec.ofNat 64 mv).isLt; simpa using this
      · intro k' v' _ hk'
        rw [hsoff]
        unfold scalarOff scalarWidth ctorWords ctorScalarOff
        split <;> omega
    · rename_i hxy
      have hxy' : y' ≠ x := fun h => hxy (by rw [h]; simp)
      obtain ⟨s', t', rv', hs', hr', hrel'⟩ := hvs y' v' hy' hfc'
      refine ⟨s', t', rv', hs', ?_, hothers y' v' s' t' rv' hxy' hy' hfc' hs' hr' hrel'⟩
      rw [Regs.set_other _ _ ((hnb y' s' t' hs').ne digitFree_a (Nat.le_refl _))]; exact hr'


/-- A store of a `w`-bit integer into a live object. -/
theorem llvmStore_int_ok {m : MemoryState} {a w : Nat} (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (h : LiveHolds m a (w / 8)) (h0 : a ≠ 0) (v : BitVec w) :
    ∃ m', m.llvmStore (ptrAt a) (.int w (.val v)) = .ok m' := by
  have hlt := h.lt
  rw [MemoryState.llvmStore_int_val (ptrAt_ne_null (by omega) h0) hw]
  apply store_ok_of_check
  rw [bitsBytes_size]
  exact h.checkAccess (by rcases hw with rfl | rfl | rfl | rfl <;> decide)

/-- The operations of `sset x n off y ty` before the rest of the block. -/
def ssetGen (env : Compiler.Env) (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr) :
    GenM Unit := do
  let (p, _) ← env.var x
  let (v, t) ← env.var y
  let .u w ← rty ty | throwU "sset of an object type"
  if let some c := env.ctors[x]? then addWidth c (n + off) (w / 8)
  storeAt (← coerce v t (.u w)) (.i w) p (ctorScalarOff n off)

theorem genCode_sset (env : Compiler.Env) (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr)
    (k : Code .impure) (h : Purity.impure = .impure) {bit : Bool} :
    genCode env (.sset x n off y ty k h) bit =
      (ssetGen env x n off y ty >>= fun _ => genCode env k bit) := by
  rw [genCode]; simp only [ssetGen, bind_assoc]
  congr 1; funext a; congr 1; funext b; congr 1; funext t
  cases t with
  | obj => rfl
  | u w => dsimp only; cases env.ctors[x]? <;> simp only [bind_assoc, pure_bind]

/-- `sset x n off y` writes a scalar field of `w` bits: `n = size + usize`, the width of the
    field is `w / 8`, the field lies in the scalar area, and it does not overlap the scalar
    fields already present, for the constructor of `x`. -/
def SsetLayout (R : RtCtx) (ρ : IEnv) (x : FVarId) (n off w : Nat) : Prop :=
  ∀ ci objs sc, ρ.find? x = some (.ctor ci objs sc) →
    n = ctorWords ci ∧ scalarWidth R ci (n + off) = w / 8 ∧ off + w / 8 ≤ ci.ssize ∧
    ∀ k' v', (sc.find? (·.1 == k')).map (·.2) = some v' → k' ≠ n + off →
      scalarOff ci k' + scalarWidth R ci k' ≤ scalarOff ci (n + off) ∨
        scalarOff ci (n + off) + w / 8 ≤ scalarOff ci k'


theorem rty_run {ty : Expr} {t : RTy} (h : rtyOf ty = .ok t) (fs : FnState) (ms : ModState) :
    rty ty ctx fs ms = .ok ((t, fs), ms) := by
  simp only [rty, h]; rfl

/-- `sset x n off y`: the store, with the variable state for the environment that
    `setScalar` gives, under the layout premise and the frame premise. -/
theorem sim_sset {R : RtCtx} [NoKinds R] {ρ : IEnv} {env : Compiler.Env} {n₀ : Nat} {regs₀ : Regs}
    {m₀ : MemoryState} {x y : FVarId} {n off : Nat} {ty : Expr} {k : Nat} {sy : String}
    {ρ' : IEnv} (hty : rtyOf ty = .ok (.u (8 * k))) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (hy : env.vars[y]? = some (sy, .u (8 * k))) (hρ' : setScalar ρ x y (n + off) = .ok ρ') :
    Triple ctx T call (ssetGen env x n off y ty)
      (fun n' regs m => n' = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ HeapInv m ∧ SsetLayout R ρ x n off (8 * k) ∧
        WriteFrame R m env ρ regs x)
      (fun _ n' regs m => n₀ ≤ n' ∧ AgreeBelow n₀ regs₀ regs ∧ HeapInv m ∧
        VarState R m env ρ' regs) := by
  obtain ⟨ci, objs, sc, mv, hx, hyv, rfl⟩ := setScalar_inv hρ'
  have hk8 : 8 * k / 8 = k := by omega
  unfold ssetGen
  refine Triple.bind_var fun st hst => ?_
  obtain ⟨p, tx⟩ := st
  refine Triple.bind_var fun st' hst' => ?_
  rw [hy] at hst'; cases hst'
  refine Triple.bind_det (rty_run hty) ?_
  simp only [coerce, beq_self_eq_true, ite_true, pure_bind, hk8]
  -- the store, after the bookkeeping of the field width
  have hstore : Triple ctx T call (storeAt sy (.i (8 * k)) p (ctorScalarOff n off))
      (fun n' regs m => n' = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧
        NamesBelow env n₀ ∧ RhoFC ρ ∧ HeapInv m ∧ SsetLayout R ρ x n off (8 * k) ∧
        WriteFrame R m env ρ regs x)
      (fun _ n' regs m => n₀ ≤ n' ∧ AgreeBelow n₀ regs₀ regs ∧ HeapInv m ∧
        VarState R m env ((x, .ctor ci objs ((n + off, mv) :: sc)) :: ρ) regs) := by
    refine Triple.conseq (storeAt_spec (by unfold ctorScalarOff; omega) _) ?_
      (fun _ _ _ _ h => h)
    rintro n' regs m ⟨rfl, rfl, rfl, hvs, hnb, hfc, hinv, hlay, hfr⟩
    obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
    rw [hst] at hs
    injection hs with hs; injection hs with hs1 hs2; subst hs1; subst hs2
    obtain ⟨sy', ty', rvy, hsy, hry, hrely⟩ := hvs y _ hyv (hfc y _ hyv)
    rw [hy] at hsy
    injection hsy with hsy; injection hsy with hsy1 hsy2; subst hsy1; subst hsy2
    obtain ⟨hn, hwid, hss, hdisj⟩ := hlay ci objs sc hx
    rw [hk8] at hwid hss hdisj
    match tx, rv, hrel, rvy, hrely with
    | .obj, .addr (.val P), hrel, .int w' (.val b), hrely =>
      obtain ⟨rfl, hb⟩ := hrely
      have hbv : b = BitVec.ofNat (8 * k) mv := by rw [← hb]; simp
      subst hbv
      have hrel' : RObj R m (.ctor ci objs sc) P.address.toNat := hrel
      have hrel2 := hrel'
      rw [RObj_ctorN] at hrel2
      rcases hrel2 with ⟨h0, hu0, hs0, -, -, -, -⟩ | ⟨-, hhold, -, -, -⟩
      · exfalso; rcases hk with rfl | rfl | rfl | rfl <;> omega
      have hlt := hhold.lt
      have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize :=
        rfl
      unfold ctorWords at hn
      have hoff : P.address.toNat + ctorScalarOff n off + k ≤ P.address.toNat +
          ctorBytes ci.size ci.usize ci.ssize := by unfold ctorScalarOff; omega
      have hsyn : sy ≠ nm "a" n' := (hnb y sy _ hy).ne digitFree_a (Nat.le_refl _)
      refine ⟨P, hr, .int (8 * k) (.val (BitVec.ofNat (8 * k) mv)),
        by rw [Regs.set_other _ _ hsyn]; exact hry, ?_⟩
      rw [gepPtr_eq (by omega)]
      have hlk : LiveHolds m (P.address.toNat + ctorScalarOff n off) (8 * k / 8) := by
        rw [hk8]
        exact LiveHolds.of_heapHolds (hhold.sub (by unfold ctorScalarOff; omega) hoff)
      obtain ⟨m', hm'⟩ := llvmStore_int_ok (by rcases hk with rfl | rfl | rfl | rfl <;> simp)
        hlk (by unfold ctorScalarOff; omega) (BitVec.ofNat (8 * k) mv)
      rw [hm']
      have hso : SameOutside m m' (P.address.toNat + ctorScalarOff n off) k := by
        have := sameOutside_llvmStore hm' (by omega) (by omega)
        rwa [show (8 * k + 7) / 8 = k by omega] at this
      obtain ⟨hothers, hfields⟩ := hfr p P hst hr _ _ m' hso
      have hpold : OldName n' p := hnb x p .obj hst
      refine OkOrFail.ok ⟨by omega, AgreeBelow.set digitFree_a (Nat.le_refl _) _,
        hinv.of_llvmStore hm', fun y' v' hy' hfc' => ?_⟩
      rw [IEnv.find?_cons] at hy'
      split at hy'
      · rename_i hxy
        have hxy : x = y' := by simpa using hxy
        subst hxy
        cases hy'
        refine ⟨p, .obj, .addr (.val P), hst, by rw [Regs.set_other _ _
          (hpold.ne digitFree_a (Nat.le_refl _))]; exact hr, ?_⟩
        show RObj R m' (.ctor ci objs ((n + off, mv) :: sc)) P.address.toNat
        have hsoff : scalarOff ci (n + off) = ctorScalarOff n off := by
          simp only [scalarOff, ctorWords, ← hn, show ¬ (n + off < n) by omega, ite_false]
          congr 1; omega
        refine store_scalar_obj hrel' hk ?_ hwid (by omega)
          (by rw [hsoff]; unfold ctorScalarOff; omega) hdisj (by rw [hsoff]; exact hm')
          (hfields ci objs sc hx)
        · have := hb ▸ (BitVec.ofNat (8 * k) mv).isLt; simpa using this
      · rename_i hxy
        have hxy' : y' ≠ x := fun h => hxy (by rw [h]; simp)
        obtain ⟨s', t', rv', hs', hr', hrel'⟩ := hvs y' v' hy' hfc'
        refine ⟨s', t', rv', hs', ?_, hothers y' v' s' t' rv' hxy' hy' hfc' hs' hr' hrel'⟩
        rw [Regs.set_other _ _ ((hnb y' s' t' hs').ne digitFree_a (Nat.le_refl _))]; exact hr'
  split
  · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => hstore
  · exact hstore

end PureVeir.Proof
