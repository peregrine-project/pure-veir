module

public import PureVeir.Proof.Mpn.Conv
public import PureVeir.Proof.InlineDec.Entry
public import PureVeir.Proof.MainApplyN
import all Veir.Interpreter.Memory

/-!
# The runtime specification on the memories of a run

`RtModels N E` asks each entry point for its result on every memory with `HeapInv`. No VeIR function
meets that (`Conv.lean`): a memory may hold a live object of a frame deeper than its depth, and a
return kills it. The memories of a run have none (`NLA`).

* `guardOracle E` runs `E` on the memories with `NLA` and fails on the others.
  `RtModelsNLA N E := RtModels N (guardOracle E)`. Every model allows failure, so this says that `E`
  meets each field on the memories with `NLA`: `rtModelsNLA_iff`, with the fields written out in
  `RtFieldsNLA`.
* `RtNLA E`: the entry points keep `NLA` and the depth.
* **Transport** (`knotCallSE_guard`, `knotCall2SE_guard`, `knotCallNSE_guard`): when `E` has `RtNLA`,
  every level of the knot over `guardOracle E` equals the level over `E` on memories with `NLA`.
* `RuntimeSpecNLA` and the main theorems for it are in `GuardMain.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-! ## The guard -/

/-- `f` on the memories with `NLA`, a failure on the others. -/
def guardExt (f : Ext) : Ext := fun a m => if nlaB m then f a m else .fail none

/-- `E` on the memories with `NLA`, a failure on the others. -/
def guardOracle (E : CallOracle) : CallOracle := fun s => guardExt (E s)

theorem guardExt_eq {f : Ext} {a : Array RuntimeValue} {m : MemoryState} (h : NLA m) :
    guardExt f a m = f a m := by
  rw [guardExt, ite_eq_left (nlaB_iff.mpr h)]

theorem guardExt_not {f : Ext} {a : Array RuntimeValue} {m : MemoryState} (h : ¬ NLA m) :
    guardExt f a m = .fail none := by
  rw [guardExt, ite_eq_right fun h' => h (nlaB_iff.mp h')]

/-- **A specification of the guarded function is the specification on the memories with `NLA`.** -/
theorem okOrFail_guard {f : Ext} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} :
    OkOrFail (guardExt f a m) Q ↔ (NLA m → OkOrFail (f a m) Q) := by
  by_cases h : NLA m
  · rw [guardExt_eq h]; exact ⟨fun h' _ => h', fun h' => h' h⟩
  · rw [guardExt_not h]; exact ⟨fun _ h' => absurd h' h, fun _ => .inl ⟨none, rfl⟩⟩

theorem guardOracle_le (E : CallOracle) : OracleLe (guardOracle E) E := by
  intro s a m r h
  by_cases hn : NLA m
  · rw [guardOracle, guardExt_eq hn] at h; exact h
  · rw [guardOracle, guardExt_not hn] at h; cases h

/-! ## The fields on the memories with `NLA` -/

/-- `NatFn2` on the memories with `NLA`. -/
def NatFn2N (N : NatRep) (f : Ext) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a b)

/-- `NatFnAll` on the memories with `NLA`. -/
def NatFnAllN (N : NatRep) (f : Ext) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a b)

/-- `NatFnAll1` on the memories with `NLA`. -/
def NatFnAll1N (N : NatRep) (f : Ext) (op : Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (a : Nat), HeapInv m → NLA m → NatObj N m p.address.toNat a →
    OkOrFail (f #[.addr (.val p)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat (op a)

/-- `NatFnN` on the memories with `NLA`. -/
def NatFnNN (N : NatRep) (f : Ext) (ar : Nat) (op : List Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (xs : List (Pointer × Nat)), HeapInv m → NLA m → xs.length = ar →
    (∀ x ∈ xs, NatObj N m x.1.address.toNat x.2) →
    OkOrFail (f (linkArgs xs).toArray m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj N r.1 p'.address.toNat (op (xs.map (·.2)))

/-- `NatCmp2` on the memories with `NLA`. -/
def NatCmp2N (N : NatRep) (f : Ext) (rel : Nat → Nat → Bool) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NLA m →
    NatObj N m p.address.toNat a → NatObj N m q.address.toNat b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0)))]

/-- `NatOfWord` on the memories with `NLA`. -/
def NatOfWordN (N : NatRep) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x : BitVec 64), HeapInv m → NLA m → 2 ^ 63 ≤ x.toNat →
    OkOrFail (f #[.int 64 (.val x)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ NatObj N r.1 p'.address.toNat x.toNat

/-- `NatOvfMul` on the memories with `NLA`. -/
def NatOvfMulN (N : NatRep) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj N r.1 p'.address.toNat (x.toNat * y.toNat)

/-- `UOfBigNat` on the memories with `NLA`. -/
def UOfBigNatN (N : NatRep) (w : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (n : Nat), HeapInv m → NLA m → 2 ^ 63 ≤ n →
    N.At m p.address.toNat n →
    OkOrFail (f #[.addr (.val p)] m) fun r => r.1 = m ∧ r.2 = #[.int w (.val (BitVec.ofNat w n))]

theorem natFn2_guard {N : NatRep} {f : Ext} {op : Nat → Nat → Nat} :
    NatFn2 N (guardExt f) op ↔ NatFn2N N f op :=
  ⟨fun h m p q a b hi hn ha hb hab => okOrFail_guard.mp (h m p q a b hi ha hb hab) hn,
    fun h m p q a b hi ha hb hab => okOrFail_guard.mpr fun hn => h m p q a b hi hn ha hb hab⟩

theorem natFnAll_guard {N : NatRep} {f : Ext} {op : Nat → Nat → Nat} :
    NatFnAll N (guardExt f) op ↔ NatFnAllN N f op :=
  ⟨fun h m p q a b hi hn ha hb => okOrFail_guard.mp (h m p q a b hi ha hb) hn,
    fun h m p q a b hi ha hb => okOrFail_guard.mpr fun hn => h m p q a b hi hn ha hb⟩

theorem natFnAll1_guard {N : NatRep} {f : Ext} {op : Nat → Nat} :
    NatFnAll1 N (guardExt f) op ↔ NatFnAll1N N f op :=
  ⟨fun h m p a hi hn ha => okOrFail_guard.mp (h m p a hi ha) hn,
    fun h m p a hi ha => okOrFail_guard.mpr fun hn => h m p a hi hn ha⟩

theorem natFnN_guard {N : NatRep} {f : Ext} {ar : Nat} {op : List Nat → Nat} :
    NatFnN N (guardExt f) ar op ↔ NatFnNN N f ar op :=
  ⟨fun h m xs hi hn hl hx => okOrFail_guard.mp (h m xs hi hl hx) hn,
    fun h m xs hi hl hx => okOrFail_guard.mpr fun hn => h m xs hi hn hl hx⟩

theorem natFnNN_two {N : NatRep} {f : Ext} {op : List Nat → Nat} :
    NatFnNN N f 2 op ↔ NatFnAllN N f fun a b => op [a, b] :=
  natFnN_guard.symm.trans (natFnN_two.trans natFnAll_guard)

theorem natFnNN_one {N : NatRep} {f : Ext} {op : List Nat → Nat} :
    NatFnNN N f 1 op ↔ NatFnAll1N N f fun a => op [a] :=
  natFnN_guard.symm.trans (natFnN_one.trans natFnAll1_guard)

/-- A function that always fails is allowed. -/
theorem natFnNN_fail {N : NatRep} {f : Ext} {ar : Nat} {op : List Nat → Nat}
    (h : ∀ a m, ∃ e, f a m = .fail e) : NatFnNN N f ar op := fun _ _ _ _ _ _ => .inl (h _ _)

theorem natCmp2_guard{N : NatRep} {f : Ext} {rel : Nat → Nat → Bool} :
    NatCmp2 N (guardExt f) rel ↔ NatCmp2N N f rel :=
  ⟨fun h m p q a b hi hn ha hb hab => okOrFail_guard.mp (h m p q a b hi ha hb hab) hn,
    fun h m p q a b hi ha hb hab => okOrFail_guard.mpr fun hn => h m p q a b hi hn ha hb hab⟩

theorem natOfWord_guard {N : NatRep} {f : Ext} : NatOfWord N (guardExt f) ↔ NatOfWordN N f :=
  ⟨fun h m x hi hn hx => okOrFail_guard.mp (h m x hi hx) hn,
    fun h m x hi hx => okOrFail_guard.mpr fun hn => h m x hi hn hx⟩

theorem natOvfMul_guard {N : NatRep} {f : Ext} : NatOvfMul N (guardExt f) ↔ NatOvfMulN N f :=
  ⟨fun h m x y hi hn => okOrFail_guard.mp (h m x y hi) hn,
    fun h m x y hi => okOrFail_guard.mpr fun hn => h m x y hi hn⟩

theorem uOfBigNat_guard {N : NatRep} {w : Nat} {f : Ext} :
    UOfBigNat N w (guardExt f) ↔ UOfBigNatN N w f :=
  ⟨fun h m p n hi hn h1 h2 => okOrFail_guard.mp (h m p n hi h1 h2) hn,
    fun h m p n hi h1 h2 => okOrFail_guard.mpr fun hn => h m p n hi hn h1 h2⟩

/-- **The models of the runtime entry points on the memories of a run**: `RtModels` of the guarded
    oracle. -/
def RtModelsNLA (N : NatRep) (E : CallOracle) : Prop := RtModels N (guardOracle E)

/-- The fields of `RtModels`, each with the premise `NLA m`. -/
structure RtFieldsNLA (N : NatRep) (E : CallOracle) : Prop where
  add : NatFn2N N (E (sym "lean_nat_big_add")) (· + ·)
  sub : NatFn2N N (E (sym "lean_nat_big_sub")) (· - ·)
  mul : NatFn2N N (E (sym "lean_nat_big_mul")) (· * ·)
  div : NatFn2N N (E (sym "lean_nat_big_div")) (· / ·)
  mod : NatFn2N N (E (sym "lean_nat_big_mod")) (· % ·)
  land : NatFn2N N (E (sym "lean_nat_big_land")) (· &&& ·)
  lor : NatFn2N N (E (sym "lean_nat_big_lor")) (· ||| ·)
  xor : NatFn2N N (E (sym "lean_nat_big_xor")) (· ^^^ ·)
  shiftr : NatFn2N N (E (sym "lean_nat_big_shiftr")) (· >>> ·)
  eq : NatCmp2N N (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : NatCmp2N N (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : NatCmp2N N (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  overflowMul : NatOvfMulN N (E (sym "lean_nat_overflow_mul"))
  usizeToNat : NatOfWordN N (E (sym "lean_big_usize_to_nat"))
  uint64ToNat : NatOfWordN N (E (sym "lean_big_uint64_to_nat"))
  uint8OfNat : UOfBigNatN N 8 (E (sym "lean_uint8_of_big_nat"))
  uint16OfNat : UOfBigNatN N 16 (E (sym "lean_uint16_of_big_nat"))
  uint32OfNat : UOfBigNatN N 32 (E (sym "lean_uint32_of_big_nat"))
  uint64OfNat : UOfBigNatN N 64 (E (sym "lean_uint64_of_big_nat"))
  usizeOfNat : UOfBigNatN N 64 (E (sym "lean_usize_of_big_nat"))
  calls : ∀ e ∈ natCalls, NatFnNN N (E (sym e.sym)) e.ar e.f

theorem RtFieldsNLA.pow {N : NatRep} {E : CallOracle} (h : RtFieldsNLA N E) :
    NatFnAllN N (E (sym "lean_nat_pow")) (· ^ ·) := natFnNN_two.mp (h.calls natCalls[0] (List.getElem_mem _))

theorem RtFieldsNLA.shiftl {N : NatRep} {E : CallOracle} (h : RtFieldsNLA N E) :
    NatFnAllN N (E (sym "lean_nat_shiftl")) (· <<< ·) :=
  natFnNN_two.mp (h.calls natCalls[1] (List.getElem_mem _))

theorem RtFieldsNLA.gcd {N : NatRep} {E : CallOracle} (h : RtFieldsNLA N E) :
    NatFnAllN N (E (sym "lean_nat_gcd")) Nat.gcd := natFnNN_two.mp (h.calls natCalls[2] (List.getElem_mem _))

theorem RtFieldsNLA.log2 {N : NatRep} {E : CallOracle} (h : RtFieldsNLA N E) :
    NatFnAll1N N (E (sym "lean_nat_log2")) Nat.log2 := natFnNN_one.mp (h.calls natCalls[3] (List.getElem_mem _))

/-- **`RtModelsNLA` says that `E` meets each field on the memories with `NLA`.** -/
theorem rtModelsNLA_iff {N : NatRep} {E : CallOracle} : RtModelsNLA N E ↔ RtFieldsNLA N E := by
  constructor
  · intro h
    exact ⟨natFn2_guard.mp h.add, natFn2_guard.mp h.sub, natFn2_guard.mp h.mul,
      natFn2_guard.mp h.div, natFn2_guard.mp h.mod, natFn2_guard.mp h.land, natFn2_guard.mp h.lor,
      natFn2_guard.mp h.xor, natFn2_guard.mp h.shiftr, natCmp2_guard.mp h.eq,
      natCmp2_guard.mp h.lt, natCmp2_guard.mp h.le, natOvfMul_guard.mp h.overflowMul,
      natOfWord_guard.mp h.usizeToNat, natOfWord_guard.mp h.uint64ToNat,
      uOfBigNat_guard.mp h.uint8OfNat, uOfBigNat_guard.mp h.uint16OfNat,
      uOfBigNat_guard.mp h.uint32OfNat, uOfBigNat_guard.mp h.uint64OfNat,
      uOfBigNat_guard.mp h.usizeOfNat, fun e he => natFnN_guard.mp (h.calls e he)⟩
  · intro h
    exact ⟨natFn2_guard.mpr h.add, natFn2_guard.mpr h.sub, natFn2_guard.mpr h.mul,
      natFn2_guard.mpr h.div, natFn2_guard.mpr h.mod, natFn2_guard.mpr h.land,
      natFn2_guard.mpr h.lor, natFn2_guard.mpr h.xor, natFn2_guard.mpr h.shiftr,
      natCmp2_guard.mpr h.eq, natCmp2_guard.mpr h.lt, natCmp2_guard.mpr h.le,
      natOvfMul_guard.mpr h.overflowMul, natOfWord_guard.mpr h.usizeToNat,
      natOfWord_guard.mpr h.uint64ToNat, uOfBigNat_guard.mpr h.uint8OfNat,
      uOfBigNat_guard.mpr h.uint16OfNat, uOfBigNat_guard.mpr h.uint32OfNat,
      uOfBigNat_guard.mpr h.uint64OfNat, uOfBigNat_guard.mpr h.usizeOfNat,
      fun e he => natFnN_guard.mpr (h.calls e he)⟩

/-- The new form is weaker than `RtModels`. -/
theorem _root_.PureVeir.Proof.RtModels.nla {N : NatRep} {E : CallOracle} (h : RtModels N E) : RtModelsNLA N E :=
  h.of_okOrFail fun _ _ _ _ _ h' => okOrFail_guard.mpr fun _ => h'

/-! ## Oracles on the runtime entry points -/

/-- The runtime entry points of `E` keep `NLA` and the depth (`OracleNLA` for the symbols of
    `rtNames`). -/
def RtNLA (E : CallOracle) : Prop :=
  ∀ n ∈ rtNames, ∀ a m r, E (sym n) a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth

theorem _root_.PureVeir.Proof.OracleNLA.rt {E : CallOracle} (h : OracleNLA E) : RtNLA E :=
  fun _ _ a m r => h _ a m r

/-- Every result of `E` at a runtime entry point is a result of `E'`. -/
def RtLe (E E' : CallOracle) : Prop :=
  ∀ n ∈ rtNames, ∀ a m r, E (sym n) a m = .ok r → E' (sym n) a m = .ok r

theorem RtLe.refl (E : CallOracle) : RtLe E E := fun _ _ _ _ _ h => h

theorem rtTy_some {s : ByteArray} {t : MTy} (h : rtTy s = some t) : ∃ n ∈ rtNames, s = sym n := by
  rcases Classical.em (∃ n ∈ rtNames, s = sym n) with h' | h'
  · exact h'
  · rw [rtTy_none fun n hn e => h' ⟨n, hn, e⟩] at h; cases h

variable {T : MTy → TypeAttr}

theorem rtCall_guard {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    (h : NLA m) : rtCall T (guardOracle E) s a m = rtCall T E s a m := by
  unfold rtCall
  split
  · rw [guardOracle, guardExt_eq h]
  · rfl

theorem rtCall_nla {E : CallOracle} (hE : RtNLA E) {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : rtCall T E s a m = .ok r)
    (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold rtCall at h
  split at h
  · rename_i t ht
    obtain ⟨n, hn, rfl⟩ := rtTy_some ht
    split at h
    · rename_i m' rs hI
      split at h
      · cases h; exact hE n hn a m _ hI hm
      · cases h
    · rename_i hI; exact absurd h (hI _ _)
  · cases h

theorem rtCall_le {E E' : CallOracle} (hE : RtLe E E') {s : ByteArray} {a : Array RuntimeValue}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : rtCall T E s a m = .ok r) :
    rtCall T E' s a m = .ok r := by
  unfold rtCall at h ⊢
  split at h
  · rename_i t ht
    obtain ⟨n, hn, rfl⟩ := rtTy_some ht
    split at h
    · rename_i m' rs hI
      rw [hE n hn a m _ hI]; exact h
    · rename_i hI; exact absurd h (hI _ _)
  · cases h

/-! ## Oracles that agree on the memories with `NLA` -/

/-- `c` and `c'` agree on the memories with `NLA`. -/
def EqNLA (c c' : CallOracle) : Prop := ∀ s a m, NLA m → c s a m = c' s a m

theorem bind_congr_ok {α β : Type} {x : Interp α} {f g : α → Interp β}
    (h : ∀ a, x = .ok a → f a = g a) : (x >>= f) = (x >>= g) := by
  cases x with
  | ok a => exact h a rfl
  | fail _ => rfl
  | ub _ => rfl

theorem execOp_eqNLA {c c' : CallOracle} (h : EqNLA c c') (o : MOp) (regs : Regs) {m : MemoryState}
    (hm : NLA m) : execOp T c o (regs, m) = execOp T c' o (regs, m) := by
  cases o with
  | call r t f args =>
    simp only [execOp]
    split
    · rw [h _ _ _ hm]
    · rfl
  | callInd r t fp args =>
    simp only [execOp]
    split
    · split
      · rw [h _ _ _ hm]
      · rfl
    all_goals rfl
  | const _ ty _ => cases ty <;> rfl
  | binop _ _ ty _ _ => cases ty <;> rfl
  | icmp _ _ ty _ _ => cases ty <;> rfl
  | _ => rfl

theorem execOps_eqNLA {c c' : CallOracle} (h : EqNLA c c') (hc : OracleNLA c) :
    ∀ (os : List MOp) (regs : Regs) {m : MemoryState}, NLA m →
      execOps T c os (regs, m) = execOps T c' os (regs, m)
  | [], _, _, _ => rfl
  | o :: os, regs, m, hm => by
    rw [execOps_cons, execOps_cons, ← execOp_eqNLA h o regs hm]
    refine bind_congr_ok fun s hs => ?_
    obtain ⟨r1, m1⟩ := s
    exact execOps_eqNLA h hc os r1 (execOp_nla hc o hs hm).1

theorem runFrom_eqNLA {c c' : CallOracle} (h : EqNLA c c') (hc : OracleNLA c) (bs : List MBlock) :
    ∀ (fuel : Nat) (ops : List MOp) (term : MTerm) (regs : Regs) {m : MemoryState}, NLA m →
      runFrom T c bs fuel ops term regs m = runFrom T c' bs fuel ops term regs m
  | 0, _, _, _, _, _ => rfl
  | fuel + 1, ops, term, regs, m, hm => by
    rw [runFrom_succ, runFrom_succ, ← execOps_eqNLA h hc ops regs hm]
    refine bind_congr_ok fun s hs => bind_congr_ok fun e _ => ?_
    obtain ⟨r1, m1⟩ := s
    have hn := (execOps_nla hc ops hs hm).1
    cases e with
    | inl rv => rfl
    | inr la =>
      obtain ⟨l, as⟩ := la
      dsimp only
      split
      · split
        · exact runFrom_eqNLA h hc bs fuel _ _ _ hn
        · rfl
      · rfl

theorem runFuncCFG_eqNLA {c c' : CallOracle} (h : EqNLA c c') (hc : OracleNLA c) (fuel : Nat)
    (fn : MFunc) (args : Array RuntimeValue) {m : MemoryState} (hm : NLA m) :
    runFuncCFG T c fuel fn args m = runFuncCFG T c' fuel fn args m := by
  unfold runFuncCFG
  split
  · split
    · rw [runFrom_eqNLA h hc _ fuel _ _ _ hm.depth_succ]
    · rfl
  · rfl

/-! ## The models of the application functions -/

theorem memcpy_nla {m m' : MemoryState} {d s : Pointer} {n : Nat} (hm : NLA m)
    (h : m.memcpy d s n = .ok m') : NLA m' ∧ m'.depth = m.depth :=
  have ⟨ho, hd⟩ := memcpy_objects h
  ⟨hm.of_objects ho hd, hd⟩

theorem mcopy_nla {m m' : MemoryState} {d s : Pointer} {n : Nat} (hm : NLA m)
    (h : mcopy m d s n = .ok m') : NLA m' ∧ m'.depth = m.depth := by
  unfold mcopy at h
  split at h
  · cases h; exact ⟨hm, rfl⟩
  · exact memcpy_nla hm h

theorem llvmStore_nla {m m' : MemoryState} {p : Pointer} {v : RuntimeValue} (hm : NLA m)
    (h : m.llvmStore p v = .ok m') : NLA m' ∧ m'.depth = m.depth :=
  have ⟨ho, _, _, hd⟩ := MemoryState.llvmStore_objects h
  ⟨hm.of_objects ho hd, hd⟩

theorem allocNone_nla {m m' : MemoryState} {n : UInt64} {p : Pointer} (hm : NLA m)
    (h : m.alloc n none = .ok (m', p)) : NLA m' ∧ m'.depth = m.depth := by
  obtain ⟨rfl, -⟩ := allocAt_of_alloc h
  refine ⟨fun o ho k hk hlt => ?_, rfl⟩
  simp only [Array.mem_push] at ho
  rcases ho with ho | rfl
  · exact hm o ho k hk hlt
  · simp at hk

theorem storeWords_nla : ∀ (qs : List Pointer) {m m' : MemoryState} {a : Nat}, NLA m →
    storeWords m a qs = .ok m' → NLA m' ∧ m'.depth = m.depth
  | [], _, _, _, hm, h => by cases h; exact ⟨hm, rfl⟩
  | q :: qs, m, m', a, hm, h => by
    simp only [storeWords] at h
    obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨n1, d1⟩ := llvmStore_nla hm h1
    obtain ⟨n2, d2⟩ := storeWords_nla qs n1 h2
    exact ⟨n2, d2.trans d1⟩

end PureVeir.Proof.Mpn
