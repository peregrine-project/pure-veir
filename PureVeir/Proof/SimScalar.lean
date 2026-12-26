module

public import PureVeir.Proof.SimCtorFields
public import PureVeir.Proof.ScalarLoad
public import PureVeir.Proof.Load32

/-!
# Simulation of scalar `let` values

Fixed-width literals at scalar binders, and the scalar projections `uproj i x` (an `i64` load at
`8 + 8 i`) and `sproj n off x` (an `iw` load at `8 + 8 n + off`). The projections read the
scalar fields that `RObj` relates (`ScalarsAt`): the emitter's offset is the offset of the key
under the run-time model layout (`scalarOff`) only if the code agrees with the layout of the constructor of
the value of `x`: `i < size + usize` for `uproj`, and `n = size + usize` and the field width
`w / 8` for `sproj`. These are well-typedness facts of the λpure code that the semantics does not
check (`scalarAt` looks the key up); they are premises (`UprojLayout`, `SprojLayout`) of the
lemmas.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- The value and width of a fixed-width literal. -/
def litUInt : LitValue → Option (Nat × Nat)
  | .uint8 v => some (v.toNat, 8)
  | .uint16 v => some (v.toNat, 16)
  | .uint32 v => some (v.toNat, 32)
  | .uint64 v => some (v.toNat, 64)
  | .usize v => some (v.toNat, 64)
  | _ => none

theorem litUInt_spec {l : LitValue} {k w : Nat} (h : litUInt l = some (k, w)) :
    k < 2 ^ w ∧ litVal l = .num k := by
  cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl⟩ := h <;> simp only [litVal, and_true] <;>
    (rename_i v; exact v.toBitVec.isLt)

/-- `let x := (v : UIntN)` at the binder `uN`. -/
theorem sim_lit_uint {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w' : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {l : LitValue} {k w : Nat}
    (hl : litUInt l = some (k, w)) :
    Triple ctx T call (genLet env (.lit l) (.u w))
      (SemPre R Pg kf ρ env (.lit l) w' n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ (.u w) w') := by
  obtain ⟨hk, hv⟩ := litUInt_spec hl
  have hgen : genLet env (.lit l) (.u w) = constI w k := by
    cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
      obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
  rw [hgen]
  refine Triple.conseq (constI_spec _ _ _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_lit hsrc, hv]
  refine ⟨by omega, oldName_new digitFree_c, AgreeBelow.set digitFree_c (Nat.le_refl _) _,
    Extends.refl _, hinv, _, Regs.set_same _ _ _, ?_⟩
  show w = w ∧ (BitVec.ofInt w (k : Int)).toNat = k
  refine ⟨rfl, ?_⟩
  rw [bitVec_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]


theorem evalLet_scalar {P : IProg} {k : Nat} {ρ : IEnv} {x : FVarId} {key : Nat} {w : IVal}
    (h : scalarAt (ρ.find? x) key = .ok w) :
    ∃ ci objs sc v, ρ.find? x = some (.ctor ci objs sc) ∧
      (sc.find? (·.1 == key)).map (·.2) = some v ∧ w = .num v := by
  unfold scalarAt at h
  split at h
  · rename_i ci objs sc hx
    cases hf : sc.find? (·.1 == key) with
    | none => rw [hf] at h; cases h
    | some e => rw [hf] at h; cases h; exact ⟨ci, objs, sc, e.2, hx, by rw [hf]; rfl, rfl⟩
  · cases h

theorem evalLet_uproj {P : IProg} {k : Nat} {ρ : IEnv} {i : Nat} {x : FVarId} {w : IVal}
    (h : evalLet P k ρ (.uproj i x) = .ok w) : scalarAt (ρ.find? x) i = .ok w := by
  match k, h with
  | 0, h => simp [evalLet] at h
  | k + 1, h => simpa [evalLet] using h

theorem evalLet_sproj {P : IProg} {k : Nat} {ρ : IEnv} {n off : Nat} {x : FVarId} {w : IVal}
    (h : evalLet P k ρ (.sproj n off x) = .ok w) : scalarAt (ρ.find? x) (n + off) = .ok w := by
  match k, h with
  | 0, h => simp [evalLet] at h
  | k + 1, h => simpa [evalLet] using h

/-- The scalar field `key` of the object that `rv` points to. -/
theorem scalar_of_rv {R : RtCtx} {m : MemoryState} {t : RTy} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {rv : RuntimeValue} {key v : Nat}
    (hrel : Rv R m t (.ctor ci objs sc) rv) (hv : (sc.find? (·.1 == key)).map (·.2) = some v)
    (hp : CtorPlain R ci := by exact NoKinds.plain _) :
    ∃ P : Pointer, rv = .addr (.val P) ∧
      ScalarAt m (P.address.toNat + scalarOff ci key) (scalarWidth R ci key) v := by
  match t, rv, hrel with
  | .obj, .addr (.val P), hrel =>
    refine ⟨P, rfl, ?_⟩
    have hrel : RObj R m (.ctor ci objs sc) P.address.toNat := hrel
    rw [RObj_ctor (hp _ _)] at hrel
    rcases hrel with ⟨-, -, -, -, rfl, -⟩ | ⟨-, -, -, -, hsc, -⟩
    · simp at hv
    · exact hsc key v hv

/-- `uproj i x` reads a `usize` field: `i < size + usize` for the constructor of `x`. -/
def UprojLayout (ρ : IEnv) (x : FVarId) (i : Nat) : Prop :=
  ∀ ci objs sc, ρ.find? x = some (.ctor ci objs sc) → i < ctorWords ci

/-- `sproj n off x` reads a scalar field of `w` bits: `n = size + usize` and the width of the
    field is `w / 8` for the constructor of `x`. -/
def SprojLayout (R : RtCtx) (ρ : IEnv) (x : FVarId) (n off w : Nat) : Prop :=
  ∀ ci objs sc, ρ.find? x = some (.ctor ci objs sc) →
    n = ctorWords ci ∧ scalarWidth R ci (n + off) = w / 8

theorem ScalarAt.lt {m : MemoryState} {a k v : Nat} (h : ScalarAt m a k v) (hk : 0 < k) :
    a + k < 2 ^ 64 := by
  have := h.2.1.lt; simpa using this

/-- `let y := uproj i x` at the binder `u64`. -/
theorem sim_uproj {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : Nat} {x : FVarId}
    {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hp : VarPlain R ρ x := by exact NoKinds.varPlain _ _) :
    Triple ctx T call (genLet env (.uproj i x) (.u 64))
      (fun n regs m => SemPre R Pg kf ρ env (.uproj i x) w n₀ regs₀ m₀ n regs m ∧ RhoFC ρ ∧
        UprojLayout ρ x i)
      (LetPost R n₀ regs₀ m₀ (.u 64) w) := by
  simp only [genLet, coerce, beq_self_eq_true, ite_true]
  refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
    Triple.bind (loadAt_spec (by unfold ctorScalarOff; omega) _) fun r => Triple.pure r _) ?_
    (fun _ _ _ _ h => h)
  rintro n regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hfc, hlay⟩ st hst
  obtain ⟨ci, objs, sc, v, hx, hv, rfl⟩ := evalLet_scalar (P := Pg) (k := 0) (evalLet_uproj hsrc)
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
  obtain ⟨P', rfl, hsa⟩ := scalar_of_rv hrel hv (hp _ _ _ hx)
  have hil := hlay ci objs sc hx
  simp only [scalarOff, scalarWidth, hil, ite_true] at hsa
  rw [hs] at hst; cases hst
  refine ⟨P', hr, ?_⟩
  have hlt := hsa.lt (by decide)
  rw [gepPtr_eq (by omega), llvmLoad_i64_of_wordAt hsa (by unfold ctorScalarOff; omega) hT]
  refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _,
    Regs.set_same _ _ _, rfl, ?_⟩
  · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
      (AgreeBelow.set digitFree_v (by omega) _)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hsa.1; simpa using this)]


/-- A load of `w ∈ {8, 16, 32, 64}` bits from a scalar field of `w / 8` bytes (32: the control-flow simulation development). -/
theorem llvmLoad_of_scalarAt {m : MemoryState} {a v w : Nat} (hw : ScalarAt m a (w / 8) v)
    (ha : a ≠ 0) {ty : TypeAttr} {sg : IntegerType.Signedness}
    (hty : ty.val = .integerType ⟨w, sg⟩) (hw' : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) :
    m.llvmLoad (ptrAt a) ty = .ok (.int w (.val (BitVec.ofNat w v))) := by
  rcases hw' with rfl | rfl | rfl | rfl
  · exact llvmLoad_i8_of_scalarAt hw ha hty
  · exact llvmLoad_i16_of_halfAt hw ha hty
  · exact llvmLoad_i32_of_scalarAt hw ha hty
  · exact llvmLoad_i64_of_wordAt hw ha hty

/-- `let y := sproj n off x` at the binder `uw`, `w ∈ {8, 16, 32, 64}`. -/
theorem sim_sproj {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w' : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {n off : Nat} {x : FVarId}
    {w : Nat} {sg : IntegerType.Signedness} (hT : (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    (hp : VarPlain R ρ x := by exact NoKinds.varPlain _ _) :
    Triple ctx T call (genLet env (.sproj n off x) (.u w))
      (fun n' regs m => SemPre R Pg kf ρ env (.sproj n off x) w' n₀ regs₀ m₀ n' regs m ∧
        RhoFC ρ ∧ SprojLayout R ρ x n off w)
      (LetPost R n₀ regs₀ m₀ (.u w) w') := by
  simp only [genLet]
  refine Triple.bind_var fun st hst => ?_
  obtain ⟨q, t⟩ := st
  have hload : Triple ctx T call (loadAt (.i w) q (ctorScalarOff n off))
      (fun n' regs m => SemPre R Pg kf ρ env (.sproj n off x) w' n₀ regs₀ m₀ n' regs m ∧
        RhoFC ρ ∧ SprojLayout R ρ x n off w)
      (LetPost R n₀ regs₀ m₀ (.u w) w') := by
    refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
    rintro n' regs m ⟨⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩, hfc, hlay⟩
    obtain ⟨ci, objs, sc, v, hx, hv, rfl⟩ :=
      evalLet_scalar (P := Pg) (k := 0) (evalLet_sproj hsrc)
    obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs x _ hx (hfc x _ hx)
    obtain ⟨P', rfl, hsa⟩ := scalar_of_rv hrel hv (hp _ _ _ hx)
    obtain ⟨hn, hwid⟩ := hlay ci objs sc hx
    have hoff : scalarOff ci (n + off) = ctorScalarOff n off := by
      simp only [scalarOff, ← hn, show ¬ (n + off < n) by omega, ite_false]
      congr 1; omega
    rw [hoff, hwid] at hsa
    rw [hst] at hs; cases hs
    refine ⟨P', hr, ?_⟩
    have hlt := hsa.lt (by rcases hw with rfl | rfl | rfl | rfl <;> decide)
    rw [gepPtr_eq (by omega),
      llvmLoad_of_scalarAt hsa (by unfold ctorScalarOff; omega) hT hw]
    refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _,
      Regs.set_same _ _ _, rfl, ?_⟩
    · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
        (AgreeBelow.set digitFree_v (by omega) _)
    · have hv8 := hsa.1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        rcases hw with rfl | rfl | rfl | rfl <;> simpa using hv8)]
  simp only
  split
  · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
      (fun _ _ _ _ h => h)) fun _ => hload
  · exact hload

end PureVeir.Proof
