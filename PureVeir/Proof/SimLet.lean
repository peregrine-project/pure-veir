module

public import PureVeir.Proof.GenOps
import all Veir.Interpreter.Memory
import all Veir.Data.Pointer.Basic

/-!
# Simulation of `let` values

For a `let` value `e` whose λpure value is `w` (from `evalLet`), the operations that
`genLet env e bt` emits, run from registers `regs₀` and memory `m₀` that are related to the
λpure environment (`VarState`), fail or end with the result name holding a value related to `w`
at `bt`, the earlier registers unchanged, the memory extended and `HeapInv` kept (`LetPost`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

def LetPre (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) : Nat → Regs → MemoryState → Prop :=
  fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀

def LetPost (R : RtCtx) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) (bt : RTy) (w : IVal) :
    String → Nat → Regs → MemoryState → Prop :=
  fun r n regs m => n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ Extends m₀ m ∧
    HeapInv m ∧ ∃ rv, regs r = some rv ∧ Rv R m bt w rv

/-- The precondition of the simulation of `let x := e` with λpure value `w`: the start state, the
    variable state, the heap invariant, and the evaluation of `e` at fuel `kf`. -/
def SemPre (R : RtCtx) (Pg : IProg) (kf : Nat) (ρ : IEnv) (env : Compiler.Env)
    (e : LetValue .impure) (w : IVal) (n₀ : Nat) (regs₀ : Regs) (m₀ : MemoryState) :
    Nat → Regs → MemoryState → Prop :=
  fun n regs m => n = n₀ ∧ regs = regs₀ ∧ m = m₀ ∧ VarState R m env ρ regs ∧ HeapInv m ∧
    evalLet Pg kf ρ e = .ok w

theorem evalLet_lit {P : IProg} {k : Nat} {ρ : IEnv} {l : LitValue} {w : IVal}
    (h : evalLet P k ρ (.lit l) = .ok w) : w = litVal l := by
  match k, h with
  | 0, h => simp [evalLet] at h
  | k + 1, h => simp only [evalLet] at h; cases h; rfl

theorem evalLet_erased {P : IProg} {k : Nat} {ρ : IEnv} {w : IVal}
    (h : evalLet P k ρ .erased = .ok w) : w = .erased := by
  match k, h with
  | 0, h => simp [evalLet] at h
  | k + 1, h => simp only [evalLet] at h; cases h; rfl

theorem boxWord_lt {k : Nat} (hk : k < 2 ^ 63) : boxWord k < 2 ^ 64 := by
  unfold boxWord; omega

theorem rv_box {R : RtCtx} {m : MemoryState} {k : Nat} (hk : k < 2 ^ 63) :
    Rv R m .obj (.num k) (.addr (.val (ptrAt (boxWord k)))) := by
  show RObj R m (.num k) (ptrAt (boxWord k)).address.toNat
  rw [ptrAt_address (boxWord_lt hk), RObj]
  exact .inl ⟨hk, rfl⟩

/-- The postcondition after `boxConst`. -/
theorem letPost_box {R : RtCtx} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {w : IVal}
    {k : Nat} (hinv : HeapInv m₀) (hk : boxWord k < 2 ^ 64)
    (hrel : Rv R m₀ .obj w (.addr (.val (ptrAt (boxWord k))))) :
    LetPost R n₀ regs₀ m₀ .obj w (nm "v" (n₀ + 1)) (n₀ + 2)
      ((regs₀.set (nm "c" n₀) (cInt 64 (boxWord k))).set (nm "v" (n₀ + 1))
        (.addr (.val (ptrAt (boxWord k))))) m₀ := by
  refine ⟨by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _, Regs.set_same _ _ _, hrel⟩
  exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans
    (AgreeBelow.set digitFree_v (by omega) _)

/-- `let x := n` (a `Nat` literal below `2^63`) at an object binder. -/
theorem sim_lit_nat {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {k : Nat} (hk : k < 2 ^ 63) :
    Triple ctx T call (genLet env (.lit (.nat k)) .obj)
      (SemPre R Pg kf ρ env (.lit (.nat k)) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet, litOf]
  rw [if_pos hk]
  refine Triple.conseq (boxConst_spec (boxWord_lt hk) _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_lit hsrc]
  exact letPost_box hinv (boxWord_lt hk) (rv_box hk)

/-- `let x := ◾` at an object binder. -/
theorem sim_erased {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} :
    Triple ctx T call (genLet env .erased .obj) (SemPre R Pg kf ρ env .erased w n₀ regs₀ m₀)
      (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet]
  rw [if_pos (by decide)]
  refine Triple.conseq (boxConst_spec (k := 0) (by decide) _) ?_ (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, -, hinv, hsrc⟩
  rw [evalLet_erased hsrc]
  refine letPost_box hinv (by decide) ?_
  show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
  rw [ptrAt_address (by decide), RObj]


theorem evalLet_oproj {P : IProg} {k : Nat} {ρ : IEnv} {i : Nat} {x : FVarId}
    {w : IVal} (h : evalLet P k ρ (.oproj i x) = .ok w) :
    ∃ ci objs sc, ρ.find? x = some (.ctor ci objs sc) ∧ objs[i]? = some w := by
  match k, h with
  | 0, h => simp [evalLet] at h
  | k + 1, h =>
    simp only [evalLet] at h
    split at h
    · rename_i ci objs sc hx
      refine ⟨ci, objs, sc, hx, ?_⟩
      cases ho : objs[i]? with
      | none => rw [ho] at h; cases h
      | some w' => rw [ho] at h; cases h; rfl
    · cases h

/-- A constructor value of the variable `x` belongs to no further kind of objects. -/
def VarPlain (R : RtCtx) (ρ : IEnv) (x : FVarId) : Prop :=
  ∀ ci os sc, ρ.find? x = some (.ctor ci os sc) → CtorPlain R ci

theorem NoKinds.varPlain {R : RtCtx} [NoKinds R] (ρ : IEnv) (x : FVarId) : VarPlain R ρ x :=
  fun ci _ _ _ => NoKinds.plain ci

/-- The constructor objects that a `let` value of the object fragment makes or reads belong to no
    further kind. -/
def LetPlain (R : RtCtx) (ρ : IEnv) : LetValue .impure → Prop
  | .oproj _ x _ => VarPlain R ρ x
  | .ctor i _ _ => CtorPlain R i
  | _ => True

theorem NoKinds.letPlain {R : RtCtx} [NoKinds R] (ρ : IEnv) (e : LetValue .impure) :
    LetPlain R ρ e := by
  unfold LetPlain; split
  · exact NoKinds.varPlain _ _
  · exact NoKinds.plain _
  · trivial

/-- The pointer in register `s` realises a constructor object with object field `i`. -/
theorem field_of_rv {R : RtCtx} {m : MemoryState} {t : RTy} {ci : CtorInfo} {objs : List IVal}
    {sc : List (Nat × Nat)} {rv : RuntimeValue} {i : Nat} {w : IVal}
    (hrel : Rv R m t (.ctor ci objs sc) rv) (hw : objs[i]? = some w)
    (hp : CtorPlain R ci := by exact NoKinds.plain _) :
    ∃ P : Pointer, rv = .addr (.val P) ∧ ∃ q, PtrAt m (P.address.toNat + ctorObjOff i) q ∧
      RObj R m w q := by
  match t, rv, hrel with
  | .obj, .addr (.val P), hrel =>
    refine ⟨P, rfl, ?_⟩
    have hrel : RObj R m (.ctor ci objs sc) P.address.toNat := hrel
    rw [RObj_ctor (hp _ _)] at hrel
    rcases hrel with ⟨-, -, -, rfl, -⟩ | ⟨-, -, -, hf, -⟩
    · simp at hw
    · obtain ⟨hi, hwi⟩ := List.getElem?_eq_some_iff.mp hw
      obtain ⟨q, hq, hr⟩ := (RFields_iff objs _).mp hf i hi
      refine ⟨q, ?_, by rw [← hwi]; exact hr⟩
      have : P.address.toNat + ctorObjOff 0 + 8 * i = P.address.toNat + ctorObjOff i := by
        unfold ctorObjOff; omega
      rw [← this]; exact hq

theorem PtrAt.lt {m : MemoryState} {a q : Nat} (h : PtrAt m a q) : q < 2 ^ 64 ∧ a + 8 < 2 ^ 64 := by
  obtain ⟨hq, hb⟩ := h
  have := hb.1.lt
  simp at hq this
  exact ⟨hq, by omega⟩

theorem rv_of_ptr {R : RtCtx} {m : MemoryState} {w : IVal} {q : Nat} (hq : q < 2 ^ 64)
    (h : RObj R m w q) : Rv R m .obj w (.addr (.val ⟨UInt64.ofNat q⟩)) := by
  show RObj R m w (UInt64.ofNat q).toNat
  rw [UInt64.toNat_ofNat_of_lt' hq]; exact h

/-- `let y := oproj i x` at an object binder. -/
theorem sim_oproj {R : RtCtx} {Pg : IProg} {kf : Nat} {ρ : IEnv} {env : Compiler.Env}
    {w : IVal} {n₀ : Nat} {regs₀ : Regs} {m₀ : MemoryState} {i : Nat} {x : FVarId}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hp : VarPlain R ρ x := by exact NoKinds.varPlain _ _) :
    Triple ctx T call (genLet env (.oproj i x) .obj)
      (SemPre R Pg kf ρ env (.oproj i x) w n₀ regs₀ m₀) (LetPost R n₀ regs₀ m₀ .obj w) := by
  simp only [genLet, coerce]
  refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
    Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r _) ?_
    (fun _ _ _ _ h => h)
  rintro n regs m ⟨rfl, rfl, rfl, hvs, hinv, hsrc⟩ st hst
  obtain ⟨ci, objs, sc, hx, hw⟩ := evalLet_oproj hsrc
  obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs x _ hx trivial
  obtain ⟨P', rfl, q, hq, hqr⟩ := field_of_rv hrel hw (hp _ _ _ hx)
  rw [hs] at hst; cases hst
  refine ⟨P', hr, ?_⟩
  obtain ⟨hql, hal⟩ := hq.lt
  rw [gepPtr_eq (by omega), llvmLoad_ptr_of_wordAt hq (by unfold ctorObjOff; omega) hT]
  refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, Extends.refl _, hinv, _,
    Regs.set_same _ _ _, rv_of_ptr hql hqr⟩
  exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
    (AgreeBelow.set digitFree_v (by omega) _)

end PureVeir.Proof
