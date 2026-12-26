module

public import PureVeir.Compiler.EmitRC
public import PureVeir.Proof.Load32
public import PureVeir.Proof.ScalarStore
public import PureVeir.Proof.NoUB
import all Veir.Interpreter.Memory

/-!
# The count word of an object: `pg_inc` and `pg_dec`

`incM` and `decStepM` are the effect of the emitted `pg_inc` and of the first step of `pg_dec`
(`PureVeir.Compiler.incFn`, `decFn`) on the memory: both read the `i32` count `m_rc` at the start
of an object; a box (odd word) and a persistent object (`m_rc = 0`) are left alone; `pg_inc`
stores `m_rc + 1`; `pg_dec` stores `m_rc − 1` when `m_rc > 1` and reports `m_rc = 1` (the object
is then freed, `decStepM` returns `true`).

* `HeaderAt.count_zero`: the headers of the proved route (`HeaderAt`, `m_rc = 0`) have count 0;
  hence `incM_RObj`, `decStepM_RObj`: on every value related by `RObj` (other than a runtime
  number object) the emitted `inc` and `dec` change nothing. The persistent route's relation is
  therefore unchanged by the instructions of the RC pass.
* `incM_count`, `decStepM_count`, `decStepM_one`: on a counted object, the count changes by one
  and the memory is unchanged outside the four bytes of the count (`SameOutside`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The effect of `pg_inc(p)` on the memory. -/
def incM (T32 : TypeAttr) (m : MemoryState) (p : Nat) : Interp MemoryState :=
  if p % 2 = 1 then .ok m else
    m.llvmLoad (ptrAt p) T32 >>= fun v =>
      match v with
      | .int 32 (.val rc) =>
        if rc = 0 then .ok m else m.llvmStore (ptrAt p) (.int 32 (.val (rc + 1)))
      | _ => .fail none

/-- The first step of `pg_dec(p)`: the memory and whether the object is to be freed. -/
def decStepM (T32 : TypeAttr) (m : MemoryState) (p : Nat) : Interp (MemoryState × Bool) :=
  if p % 2 = 1 then .ok (m, false) else
    m.llvmLoad (ptrAt p) T32 >>= fun v =>
      match v with
      | .int 32 (.val rc) =>
        if rc = 0 then .ok (m, false)
        else if rc = 1 then .ok (m, true)
        else m.llvmStore (ptrAt p) (.int 32 (.val (rc - 1))) >>= fun m' => .ok (m', false)
      | _ => .fail none

/-! ## Count zero: the persistent route -/

theorem leBytes_succ (k w : Nat) : leBytes (k + 1) w = leBytes k w ++ [UInt8.ofNat (w / 2 ^ (8 * k))] := by
  simp [leBytes, List.range_succ]

/-- The first four bytes of a header word `tag << 56 | other << 48` are zero. -/
theorem headerWord_low (tag other i : Nat) (hi : i < 4) :
    UInt8.ofNat (headerWord tag other / 2 ^ (8 * i)) = 0 := by
  have e : headerWord tag other = 4294967296 * (tag * 16777216 + other * 65536) := by
    unfold headerWord; simp only [Nat.reducePow]; omega
  rw [e]
  generalize tag * 16777216 + other * 65536 = q
  apply UInt8.toNat.inj
  simp only [UInt8.toNat_ofNat]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    simp only [Nat.reducePow, Nat.reduceMul] <;> simp <;> omega

/-- A header of the proved route has count 0. -/
theorem HeaderAt.count_zero {m : MemoryState} {p tag other : Nat} (h : HeaderAt m p tag other) :
    ScalarAt m p 4 0 := by
  obtain ⟨-, -, ⟨-, hb⟩, -⟩ := h
  refine ⟨Nat.two_pow_pos _, hb.1.sub (Nat.le_refl _) (by simp), fun i hi => ?_⟩
  simp only [leBytes_length] at hi
  rw [hb.2 i (by simp; omega)]
  simp only [leBytes_getElem]
  rw [headerWord_low tag other i hi]
  simp

theorem incM_box (T32 : TypeAttr) (m : MemoryState) {p : Nat} (h : p % 2 = 1) :
    incM T32 m p = .ok m := by
  simp [incM, h]

theorem decStepM_box (T32 : TypeAttr) (m : MemoryState) {p : Nat} (h : p % 2 = 1) :
    decStepM T32 m p = .ok (m, false) := by
  simp [decStepM, h]

theorem incM_zero {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {m : MemoryState} {p : Nat} (h : ScalarAt m p 4 0)
    (h0 : p ≠ 0) : incM T32 m p = .ok m := by
  unfold incM
  split
  · rfl
  · rw [llvmLoad_i32_of_scalarAt h h0 hT]
    simp [Interp.bind_ok]

theorem decStepM_zero {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {m : MemoryState} {p : Nat} (h : ScalarAt m p 4 0)
    (h0 : p ≠ 0) : decStepM T32 m p = .ok (m, false) := by
  unfold decStepM
  split
  · rfl
  · rw [llvmLoad_i32_of_scalarAt h h0 hT]
    simp [Interp.bind_ok]

/-- The address of a value related by `RObj` is a box, an object whose count is 0, or a runtime
    number object. -/
theorem RObj.count_zero {R : RtCtx} [NoKinds R] {m : MemoryState} (hinv : HeapInv m) {v : IVal} {a : Nat}
    (h : RObj R m v a) :
    a % 2 = 1 ∨ (a ≠ 0 ∧ ScalarAt m a 4 0) ∨ ∃ n, R.nat.At m a n := by
  cases v with
  | erased => simp only [RObj] at h; subst h; left; decide
  | num n =>
    simp only [RObj, NatObj] at h
    rcases h with ⟨-, rfl⟩ | ⟨-, hn⟩
    · left; simp [boxWord]
    · exact .inr (.inr ⟨n, hn⟩)
  | str s => simp [RObj] at h
  | ctor i os sc =>
    rw [RObj_ctorN] at h
    rcases h with ⟨-, -, -, -, -, -, rfl⟩ | ⟨hh, -⟩
    · left; simp [boxWord]
    · exact .inr (.inl ⟨hinv.base_pos hh.count_zero.2.1 (by decide), hh.count_zero⟩)
  | pap f us =>
    simp only [RObj] at h
    exact .inr (.inl ⟨hinv.base_pos h.1.1.count_zero.2.1 (by decide), h.1.1.count_zero⟩)
  | jp => simp [RObj] at h

/-- On the proved route (every header with `m_rc = 0`), `pg_inc` changes nothing on a value
    related by `RObj` that is not a runtime number object. -/
theorem incM_RObj {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {R : RtCtx} [NoKinds R] {m : MemoryState} (hinv : HeapInv m)
    {v : IVal} {a : Nat} (h : RObj R m v a) (hn : ∀ n, ¬ R.nat.At m a n) : incM T32 m a = .ok m := by
  rcases h.count_zero hinv with h1 | ⟨h0, h2⟩ | ⟨n, h3⟩
  · exact incM_box T32 m h1
  · exact incM_zero hT h2 h0
  · exact absurd h3 (hn n)

/-- On the proved route, `pg_dec` changes nothing and frees nothing on a value related by `RObj`
    that is not a runtime number object. -/
theorem decStepM_RObj {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {R : RtCtx} [NoKinds R] {m : MemoryState} (hinv : HeapInv m)
    {v : IVal} {a : Nat} (h : RObj R m v a) (hn : ∀ n, ¬ R.nat.At m a n) :
    decStepM T32 m a = .ok (m, false) := by
  rcases h.count_zero hinv with h1 | ⟨h0, h2⟩ | ⟨n, h3⟩
  · exact decStepM_box T32 m h1
  · exact decStepM_zero hT h2 h0
  · exact absurd h3 (hn n)

/-! ## Counted objects -/

/-- The store of a new count `c` into the count word of a counted object: the count is `c`, the
    rest of the memory is unchanged. -/
theorem store_count {m : MemoryState} {p k c : Nat} (h : ScalarAt m p 4 k) (h0 : p ≠ 0)
    (hc : c < 2 ^ 32) :
    ∃ m', m.llvmStore (ptrAt p) (.int 32 (.val (BitVec.ofNat 32 c))) = .ok m' ∧
      ScalarAt m' p 4 c ∧ SameOutside m m' p 4 := by
  have hh := h.2.1
  have hlt := hh.lt
  simp only [leBytes_length] at hlt hh
  obtain ⟨m', hs⟩ := llvmStore_int_ok (w := 32) (by decide)
    (LiveHolds.of_heapHolds (by simpa using hh)) h0 (BitVec.ofNat 32 c)
  have hso : SameOutside m m' p 4 := sameOutside_llvmStore hs (by omega) (by omega)
  refine ⟨m', hs, ⟨hc, hh.same hso, fun i hi => ?_⟩, hso⟩
  simp only [leBytes_length] at hi
  have hb := llvmStore_int_bytes (by decide) hs (i := i) (by omega)
  rw [UInt64.ofNat_add_toUInt64, ptrAt_address (by omega)] at hb
  rw [hb, leBytes_getElem]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hc]

/-- `pg_inc` on a counted object (`m_rc = k + 1`): the count becomes `k + 2`, nothing else
    changes. -/
theorem incM_count {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {m : MemoryState} {p k : Nat}
    (h : ScalarAt m p 4 (k + 1)) (hk : k + 2 < 2 ^ 32) (h0 : p ≠ 0) (hp : p % 2 = 0) :
    ∃ m', incM T32 m p = .ok m' ∧ ScalarAt m' p 4 (k + 2) ∧ SameOutside m m' p 4 := by
  obtain ⟨m', hs, hc, hso⟩ := store_count h h0 hk
  refine ⟨m', ?_, hc, hso⟩
  unfold incM
  rw [if_neg (by omega), llvmLoad_i32_of_scalarAt h h0 hT]
  simp only [Interp.bind_ok]
  have hne : BitVec.ofNat 32 (k + 1) ≠ 0 := by
    intro he
    have := congrArg BitVec.toNat he
    simp at this
    omega
  rw [if_neg hne]
  have : BitVec.ofNat 32 (k + 1) + 1 = BitVec.ofNat 32 (k + 2) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega
  rw [this, hs]

/-- `pg_dec` on an object with `m_rc = k + 2`: the count becomes `k + 1`, nothing is freed. -/
theorem decStepM_count {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {m : MemoryState} {p k : Nat}
    (h : ScalarAt m p 4 (k + 2)) (h0 : p ≠ 0) (hp : p % 2 = 0) :
    ∃ m', decStepM T32 m p = .ok (m', false) ∧ ScalarAt m' p 4 (k + 1) ∧ SameOutside m m' p 4 := by
  have hk := h.1
  obtain ⟨m', hs, hc, hso⟩ := store_count h h0 (c := k + 1) (by omega)
  refine ⟨m', ?_, hc, hso⟩
  unfold decStepM
  rw [if_neg (by omega), llvmLoad_i32_of_scalarAt h h0 hT]
  simp only [Interp.bind_ok]
  have hne0 : BitVec.ofNat 32 (k + 2) ≠ 0 := by
    intro he
    have := congrArg BitVec.toNat he
    simp at this
    omega
  have hne1 : BitVec.ofNat 32 (k + 2) ≠ 1 := by
    intro he
    have := congrArg BitVec.toNat he
    simp at this
    omega
  rw [if_neg hne0, if_neg hne1]
  have : BitVec.ofNat 32 (k + 2) - 1 = BitVec.ofNat 32 (k + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega
  rw [this, hs]
  rfl

/-- `pg_dec` on an object with `m_rc = 1`: the object is to be freed, the memory is unchanged
    by this step. -/
theorem decStepM_one {T32 : TypeAttr} {sg : IntegerType.Signedness}
    (hT : T32.val = .integerType ⟨32, sg⟩) {m : MemoryState} {p : Nat}
    (h : ScalarAt m p 4 1) (h0 : p ≠ 0) (hp : p % 2 = 0) : decStepM T32 m p = .ok (m, true) := by
  unfold decStepM
  rw [if_neg (by omega), llvmLoad_i32_of_scalarAt h h0 hT]
  simp only [Interp.bind_ok]
  rfl

end PureVeir.Proof
