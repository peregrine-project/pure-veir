module

public import PureVeir.Compiler.NatTag
public import PureVeir.Proof.SimCfgCases.ModelFuel
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The `Nat` builtins on the tagged words meet the specification

`subFnT`, `addFnT`, `cmpFnT`, `predFnT` (`PureVeir/Compiler/NatTag.lean`) meet `PrimFnSpec`, the
specification of the functions they replace (`subT_spec`, `addT_spec`, `cmpT_spec`; `predT_spec` for
`Nat.pred`, which has no specification in the tree). On boxes they return the result of the present
functions (`run_cmpT`, `subT_same`, `addT_same`, `run_addT_ovf`). `KnotLinked2P.natTag`: the link
conditions of the main theorems hold after `natTag`; `pure_veir_correct2SR_natTag`: the main theorem
for the module with the flag, on the route without reference counts.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The words -/

section words
variable {p q : Pointer} {a b : Nat}

theorem word_eq (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    (p.address.toBitVec == q.address.toBitVec) = decide (a = b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [UInt64.toNat_toBitVec]; omega

theorem word_ult (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    p.address.toBitVec.ult q.address.toBitVec = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [BitVec.ult, UInt64.toNat_toBitVec, decide_eq_true_iff]; omega

theorem word_ule (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    p.address.toBitVec.ule q.address.toBitVec = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [BitVec.ule, UInt64.toNat_toBitVec, decide_eq_true_iff]; omega

theorem word_eq_one (ha : p.address.toNat = 2 * a + 1) :
    (p.address.toBitVec == 1#64) = decide (a = 0) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [UInt64.toNat_toBitVec, show (1#64).toNat = 1 from rfl]; omega

theorem word_eq_three (ha : p.address.toNat = 2 * a + 1) :
    (p.address.toBitVec == 3#64) = decide (a = 1) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp only [UInt64.toNat_toBitVec, show (3#64).toNat = 3 from rfl]; omega

theorem word_pred (ha : p.address.toNat = 2 * a + 1) (h : a ≠ 0) :
    (p.address.toBitVec - 2#64).toNat = 2 * (a - 1) + 1 := by
  have := p.address.toNat_lt
  simp only [BitVec.toNat_sub, UInt64.toNat_toBitVec, show (2#64).toNat = 2 from rfl]; omega

theorem word_sub (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (h : ¬ a < b) : (p.address.toBitVec - q.address.toBitVec + 1#64).toNat = 2 * (a - b) + 1 := by
  have := p.address.toNat_lt
  have := q.address.toNat_lt
  simp only [BitVec.toNat_add, BitVec.toNat_sub, UInt64.toNat_toBitVec,
    show (1#64).toNat = 1 from rfl]
  omega

theorem word_add (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (h : a + b < 2 ^ 63) :
    (p.address.toBitVec - 1#64 + q.address.toBitVec).toNat = 2 * (a + b) + 1 := by
  simp only [BitVec.toNat_add, BitVec.toNat_sub, UInt64.toNat_toBitVec,
    show (1#64).toNat = 1 from rfl]
  omega

/-- The carry of `(A - 1) + B` is the test `2^63 ≤ a + b`. -/
theorem word_add_ult (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) :
    (p.address.toBitVec - 1#64 + q.address.toBitVec).ult q.address.toBitVec =
      decide (2 ^ 63 ≤ a + b) := by
  have := p.address.toNat_lt
  have := q.address.toNat_lt
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_sub, UInt64.toNat_toBitVec,
    show (1#64).toNat = 1 from rfl, decide_eq_true_iff]
  omega

theorem word_and_one (ha : p.address.toNat = 2 * a + 1) : p.address.toBitVec &&& 1#64 = 1#64 := by
  have := toBitVec_and_one ha ha
  simpa using this

end words

/-! ## Comparisons -/

section
variable (T : MTy → TypeAttr) (call : CallOracle) (m : MemoryState) {p q : Pointer} {a b : Nat}

/-- The predicates of the comparisons do not see the tag. -/
theorem eval_word {pr : LLVM.IntPred} (hpr : pr = .eq ∨ pr = .ult ∨ pr = .ule)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    LLVM.IntPred.eval pr p.address.toBitVec q.address.toBitVec =
      LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) := by
  rcases hpr with rfl | rfl | rfl
  · rw [eval_eq_ofNat ha' hb']; simp only [LLVM.IntPred.eval]; rw [word_eq ha hb]; rfl
  · rw [eval_ult_ofNat ha' hb']; simp only [LLVM.IntPred.eval]; exact word_ult ha hb
  · rw [eval_ule_ofNat ha' hb']; simp only [LLVM.IntPred.eval]; exact word_ule ha hb

/-- **The comparison on the words runs as the present one**, at every fuel from 2 on. -/
theorem run_cmpT (k : Nat) (name : String)
    {pred : Nat} {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (hpr' : pr = .eq ∨ pr = .ult ∨ pr = .ule) (g : String)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hk : 2 ≤ k) :
    runFuncCFG T call k (cmpFnT name pred g) #[.addr (.val p), .addr (.val q)] m =
      runFuncCFG T call k (cmpFn name pred g) #[.addr (.val p), .addr (.val q)] m := by
  rw [run_cmp T call k hk name pred pr hpr g m ha hb, ← eval_word hpr' ha hb ha' hb']
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  simp [runFuncCFG, cmpFnT, tagEntry2, tagBig2, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
    bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.Int.zext, toBitVec_and_one ha hb, hpr, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

/-! ## The runs of `Nat.sub`, `Nat.add` and `Nat.pred` on boxes -/

/-- The memory after a run without calls. -/
abbrev popped (m : MemoryState) : MemoryState :=
  ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth

/-- The outcome of a run that returns the box of `n`. -/
def RetBox (m : MemoryState) (n : Nat) (x : Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∃ p' : Pointer, x = .ok (popped m, #[.addr (.val p')]) ∧ p'.address.toNat = 2 * n + 1

theorem retBox_of {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)} (m₁ : MemoryState)
    (v : BitVec 64) (hv : v.toNat = 2 * n + 1)
    (hx : x = .ok (popped m, #[.addr (m₁.ptrFromInt (.val v))])) : RetBox m n x := by
  obtain ⟨p', h, h'⟩ := ptrFromInt_val m₁ v
  exact ⟨p', by rw [hx, h], h'.trans hv⟩

section subRuns
variable (k : Nat) (name : String) (ha : p.address.toNat = 2 * a + 1)
  (hb : q.address.toNat = 2 * b + 1)
include ha hb

theorem run_subT_one_zero (hb1 : b = 1) (ha0 : a = 0) :
    RetBox m (a - b)
      (runFuncCFG T call (k + 5) (subFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  have h1 := toBitVec_and_one ha hb
  have h3 := (word_eq_three hb).trans (decide_eq_true hb1)
  have h0 := (word_eq_one ha).trans (decide_eq_true ha0)
  refine retBox_of m { m with depth := m.depth + 1 } 1#64 (by simp; omega) ?_
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, Id.run, h1, h3, h0,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

theorem run_subT_one_succ (hb1 : b = 1) (ha0 : a ≠ 0) :
    RetBox m (a - b)
      (runFuncCFG T call (k + 5) (subFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  have h1 := toBitVec_and_one ha hb
  have h3 := (word_eq_three hb).trans (decide_eq_true hb1)
  have h0 := (word_eq_one ha).trans (decide_eq_false ha0)
  refine retBox_of m { m with depth := m.depth + 1 } _ (by rw [hb1]; exact word_pred ha ha0) ?_
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, Id.run, h1, h3, h0,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]

theorem run_subT_lt (hb1 : b ≠ 1) (hlt : a < b) :
    RetBox m (a - b)
      (runFuncCFG T call (k + 5) (subFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  have h1 := toBitVec_and_one ha hb
  have h3 := (word_eq_three hb).trans (decide_eq_false hb1)
  have hl := (word_ult ha hb).trans (decide_eq_true hlt)
  refine retBox_of m { m with depth := m.depth + 1 } 1#64 (by simp; omega) ?_
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, Id.run, h1, h3, hl,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

theorem run_subT_ge (hb1 : b ≠ 1) (hlt : ¬ a < b) :
    RetBox m (a - b)
      (runFuncCFG T call (k + 5) (subFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  have h1 := toBitVec_and_one ha hb
  have h3 := (word_eq_three hb).trans (decide_eq_false hb1)
  have hl := (word_ult ha hb).trans (decide_eq_false hlt)
  refine retBox_of m { m with depth := m.depth + 1 } _ (word_sub ha hb hlt) ?_
  simp [runFuncCFG, subFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, Id.run, h1, h3, hl,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

/-- `Nat.sub` on two boxes, for all words with the low bit set. -/
theorem run_subT : RetBox m (a - b)
    (runFuncCFG T call (k + 5) (subFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  by_cases hb1 : b = 1
  · by_cases ha0 : a = 0
    · exact run_subT_one_zero T call m k name ha hb hb1 ha0
    · exact run_subT_one_succ T call m k name ha hb hb1 ha0
  · by_cases hlt : a < b
    · exact run_subT_lt T call m k name ha hb hb1 hlt
    · exact run_subT_ge T call m k name ha hb hb1 hlt

end subRuns

theorem run_addT (k : Nat) (name : String)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1) (hab : a + b < 2 ^ 63) :
    RetBox m (a + b)
      (runFuncCFG T call (k + 4) (addFnT name) #[.addr (.val p), .addr (.val q)] m) := by
  have h1 := toBitVec_and_one ha hb
  have hc := word_add_ult ha hb
  rw [decide_eq_false (by omega)] at hc
  refine retBox_of m { m with depth := m.depth + 1 } _ (word_add ha hb hab) ?_
  simp [runFuncCFG, addFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, Id.run, h1, hc,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]

/-- The overflow path is that of the present function (`run_add_ovf`): the same call. -/
theorem run_addT_ovf (k : Nat) (name : String)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hab : 2 ^ 63 ≤ a + b) :
    runFuncCFG T call (k + 3) (addFnT name) #[.addr (.val p), .addr (.val q)] m =
      runFuncCFG T call (k + 3) (addFn name) #[.addr (.val p), .addr (.val q)] m := by
  rw [run_add_ovf T call k name m ha hb ha' hb' hab]
  have h1 := toBitVec_and_one ha hb
  have hc := word_add_ult ha hb
  rw [decide_eq_true (by omega)] at hc
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  simp [runFuncCFG, addFnT, tagEntry2, tagBig2, tagBox, bindArgs, runFrom, execOps, execOp,
    Regs.int, blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and,
    LLVM.Int.icmp, LLVM.Int.sub, LLVM.Int.add, LLVM.Int.lshr, Id.run, h1, hc, hsum,
    toBitVec_lshr_one' ha, toBitVec_lshr_one' hb,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl,
    show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval]
  rcases call (sym "lean_big_usize_to_nat") #[.int 64 (.val (BitVec.ofNat 64 (a + b)))]
    { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

theorem run_predT (k : Nat) (name : String) (ha : p.address.toNat = 2 * a + 1) :
    RetBox m (a - 1) (runFuncCFG T call (k + 4) (predFnT name) #[.addr (.val p)] m) := by
  have h1 := word_and_one ha
  have h0 := word_eq_one ha
  by_cases ha0 : a = 0
  · refine retBox_of m { m with depth := m.depth + 1 } 1#64 (by simp; omega) ?_
    simp [runFuncCFG, predFnT, tagBox, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
      bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run,
      h1, h0, ha0, show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  · refine retBox_of m { m with depth := m.depth + 1 } _ (word_pred ha ha0) ?_
    simp [runFuncCFG, predFnT, tagBox, bindArgs, runFrom, execOps, execOp, Regs.int, blockOf,
      bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.Int.sub, Id.run, h1, h0, ha0, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval]

/-! ### Every fuel, and the present functions -/

/-- With less fuel the run fails (`runFuncCFG_fuel_fle`), or returns the same box. -/
theorem RetBox.anyFuel {fn : MFunc} {args : Array RuntimeValue} {n j : Nat}
    (h : ∀ k, RetBox m n (runFuncCFG T call (k + j) fn args m)) (k : Nat) :
    (∃ e, runFuncCFG T call k fn args m = .fail e) ∨ RetBox m n (runFuncCFG T call k fn args m) := by
  rcases runFuncCFG_fuel_fle T call k j fn args m with h' | h'
  · exact .inl ⟨none, h'⟩
  · exact .inr (h' ▸ h k)

theorem retBox_unique {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)}
    {r : MemoryState × Array RuntimeValue} (h : RetBox m n x) (h1 : r.1 = popped m)
    (h2 : ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * n + 1) : x = .ok r := by
  obtain ⟨p', rfl, hp⟩ := h
  obtain ⟨r1, r2⟩ := r
  obtain ⟨p'', h2, hp'⟩ := h2
  simp only at h1 h2; subst h1 h2
  obtain ⟨x⟩ := p'
  obtain ⟨y⟩ := p''
  have : x = y := UInt64.toNat_inj.mp (hp.trans hp'.symm)
  rw [this]

/-- **`Nat.sub`, the same result as the present function**: memory and pointer. -/
theorem subT_same (k k' : Nat) (name name' : String)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    OkOrFail (runFuncCFG T call (k + 4) (subFn name) #[.addr (.val p), .addr (.val q)] m) fun r =>
      runFuncCFG T call (k' + 5) (subFnT name') #[.addr (.val p), .addr (.val q)] m = .ok r := by
  obtain ⟨e, he, hok⟩ := run_sub T call k name m ha hb ha' hb'
  rw [he]
  exact hok.imp id fun ⟨r, hr, hm, hp⟩ =>
    ⟨r, hr, retBox_unique m (run_subT T call m k' name' ha hb) hm hp⟩

/-- **`Nat.add`, the same result as the present function** below the overflow (at the overflow:
    `run_addT_ovf`). -/
theorem addT_same (k k' : Nat) (name name' : String)
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hab : a + b < 2 ^ 63) :
    OkOrFail (runFuncCFG T call (k + 4) (addFn name) #[.addr (.val p), .addr (.val q)] m) fun r =>
      runFuncCFG T call (k' + 4) (addFnT name') #[.addr (.val p), .addr (.val q)] m = .ok r := by
  obtain ⟨e, he, hok⟩ := run_add T call k name m ha hb ha' hb' hab
  rw [he]
  exact hok.imp id fun ⟨r, hr, hm, hp⟩ =>
    ⟨r, hr, retBox_unique m (run_addT T call m k' name' ha hb hab) hm hp⟩

end

/-! ## The specifications -/

/-- The box of `n` meets the postcondition of `PrimFnSpec`. -/
theorem retBox_post {R : RtCtx} {m : MemoryState} {n : Nat}
    {x : Interp (MemoryState × Array RuntimeValue)} (hinv : HeapInv m)
    (h : (∃ e, x = .fail e) ∨ RetBox m n x) :
    OkOrFail x fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num n) rv := by
  rcases h with h | ⟨p', hx, hp⟩
  · exact .inl h
  · refine .inr ⟨_, hx, prim_post hinv fun m' => ?_⟩
    have := p'.address.toNat_lt
    simp only [Rv, RObj, NatObj, boxWord]
    exact .inl ⟨by omega, hp⟩

theorem subT_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.sub [.obj, .obj] .obj (subFnT (mangle (nameStr ``Nat.sub))) := by
  intro _ call _ hmod k m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  rw [ofMono_nat hw]
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, -, -⟩ | ⟨hbig, hev⟩
  · exact retBox_post hinv (RetBox.anyFuel T call m (fun k => run_subT T call m k _ hp hq) k)
  · exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ hmod.sub

theorem addT_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``Nat.add [.obj, .obj] .obj (addFnT (mangle (nameStr ``Nat.add))) := by
  intro h0 call h1 hmod k m vs args w hinv hrl hres
  have hold := add_spec R T h0 call h1 hmod
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  · by_cases hab : a + b < 2 ^ 63
    · rw [ofMono_nat hw]
      exact retBox_post hinv (RetBox.anyFuel T call m (fun k => run_addT T call m k _ hp hq hab) k)
    · have h3 := hold (k + 3) m _ _ w hinv hrl hres
      rcases runFuncCFG_fuel_fle T call k 3 (addFnT (mangle (nameStr ``Nat.add)))
        #[.addr (.val p), .addr (.val q)] m with h' | h'
      · exact .inl ⟨none, h'⟩
      · show OkOrFail (runFuncCFG T call k _ #[.addr (.val p), .addr (.val q)] m) _
        rw [h', run_addT_ovf T call m k _ hp hq ha hb (by omega)]
        exact h3
  · rw [ofMono_nat hw]
    exact big2_natFn R T call _ _ _ rfl k m hinv hp0 hq0 hbig hev _ hmod.add

/-- A comparison on the words meets the specification that the present one meets. -/
theorem cmpT_spec {R : RtCtx} {T : MTy → TypeAttr} {g : Name} {name gs : String} {pred : Nat}
    {pr : LLVM.IntPred} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (hpr' : pr = .eq ∨ pr = .ult ∨ pr = .ule)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    {f : Nat → Nat → Val} (hf : natPrims false g = some (nat2 f))
    (h : PrimFnSpec R T g [.obj, .obj] (.u 8) (cmpFn name pred gs)) :
    PrimFnSpec R T g [.obj, .obj] (.u 8) (cmpFnT name pred gs) := by
  intro h0 call h1 hmod k m vs args w hinv hrl hres
  have hold := h h0 call h1 hmod (k + 2) m vs args w hinv hrl hres
  obtain ⟨a, b, rfl, -⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases runFuncCFG_fuel_fle T call k 2 (cmpFnT name pred gs)
    #[.addr (.val p), .addr (.val q)] m with h' | h'
  · exact .inl ⟨none, h'⟩
  · show OkOrFail (runFuncCFG T call k _ #[.addr (.val p), .addr (.val q)] m) _
    rw [h']
    rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨-, hev⟩
    · rw [run_cmpT T call m (k + 2) name hpr hpr' gs hp hq ha hb (by omega)]; exact hold
    · rw [run_big2 T call (cmpFnT name pred gs) (.i 8) gs _ rfl k m p q hev,
        ← run_big2 T call (cmpFn name pred gs) (.i 8) gs _ rfl k m p q hev]
      exact hold

/-- The slow path of `Nat.pred`: the call of `lean_nat_big_sub` at the number and the box of 1. -/
theorem run_predT_big (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) (p : Pointer) (hev : p.address.toNat % 2 = 0) :
    runFuncCFG T call (k + 2) (predFnT name) #[.addr (.val p)] m =
      (call (sym "lean_nat_big_sub") #[.addr (.val p),
          .addr (({ m with depth := m.depth + 1 } : MemoryState).ptrFromInt (.val 3#64))]
        { m with depth := m.depth + 1 }) >>=
        fun r => match r.2.toList with
          | [rv] => .ok (r.1.popFrame m.depth, #[rv])
          | _ => .fail none := by
  have h : p.address.toBitVec &&& 1#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simpa [Nat.and_one_is_mod] using hev
  simp only [runFuncCFG, predFnT]
  simp [bindArgs, runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set, castSem,
    binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, Id.run, h,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, LLVM.IntPred.eval]
  rcases call (sym "lean_nat_big_sub") #[.addr (.val p),
      .addr (({ m with depth := m.depth + 1 } : MemoryState).ptrFromInt (.val 3#64))]
    { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-- **`Nat.pred`** returns `a - 1` for every number `a`. `Nat.pred` is not in `specPrims`, so this is
    not a `PrimFnSpec` that a link condition asks for. -/
theorem predT_spec (R : RtCtx) (T : MTy → TypeAttr) (call : CallOracle) (hmod : RtModels R.nat call)
    (name : String) (k : Nat) (m : MemoryState) (hinv : HeapInv m) {a : Nat} {rv : RuntimeValue}
    (ha : Rv R m .obj (.num a) rv) :
    OkOrFail (runFuncCFG T call k (predFnT name) #[rv] m) fun r =>
      Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv', r.2 = #[rv'] ∧ Rv R r.1 .obj (.num (a - 1)) rv' := by
  obtain ⟨p, rfl, hp⟩ := rv_obj_num ha
  have hbox := natObj_box_iff hp
  by_cases hs : a < 2 ^ 63
  · have hp' : p.address.toNat = 2 * a + 1 := by
      rcases hp with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · omega
    exact retBox_post hinv (RetBox.anyFuel T call m (fun k => run_predT T call m k name hp') k)
  · rcases runFuncCFG_fuel_fle T call k 2 (predFnT name) #[.addr (.val p)] m with h' | h'
    · exact .inl ⟨none, h'⟩
    · obtain ⟨q, hq, hq'⟩ := ptrFromInt_val { m with depth := m.depth + 1 } 3#64
      rw [h', run_predT_big T call k name m p (by omega), hq]
      refine callRet_spec _ rv_num_mono (natRes_post (hmod.sub _ p q a 1 (heapInv_depth hinv _)
        (hp.mono (extends_depth m _)) ?_ (.inl (by omega))))
      exact .inl ⟨by omega, hq'⟩

/-- The specifications of the functions on the words, for the builtins of `specPrims`. -/
theorem natTagLit_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} {ps : List RTy} {rt : RTy}
    {fn : MFunc} (hg : g ∈ specPrims) (hb : builtinSig g = some (ps, rt))
    (h : natTagLit g = some fn) : fn.ret = rt.mty ∧ PrimFnSpec R T g ps rt fn := by
  unfold natTagLit at h
  split at h
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inl rfl) impurePrims_decEq rfl (decEq_spec R T)⟩
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inl rfl) impurePrims_beq rfl (beq_spec R T)⟩
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inr (.inl rfl)) impurePrims_decLt rfl (decLt_spec R T)⟩
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inr (.inl rfl)) impurePrims_blt rfl (blt_spec R T)⟩
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inr (.inr rfl)) impurePrims_decLe rfl (decLe_spec R T)⟩
  · cases h; cases hb
    exact ⟨rfl, cmpT_spec rfl (.inr (.inr rfl)) impurePrims_ble rfl (ble_spec R T)⟩
  · cases h; cases hb; exact ⟨rfl, addT_spec R T⟩
  · cases h; cases hb; exact ⟨rfl, subT_spec R T⟩
  · exact absurd hg (by simp [specPrims])
  · cases h

/-! ## The link conditions -/

theorem natTagFn_name (fn : MFunc) : (natTagFn fn).name = fn.name := by
  unfold natTagFn
  cases h : natTagFns.find? (·.name == fn.name) with
  | none => rfl
  | some fn' => simpa using List.find?_some h

theorem natTagFn_none {fn : MFunc} (h : ∀ fn' ∈ natTagFns, fn'.name ≠ fn.name) :
    natTagFn fn = fn := by
  unfold natTagFn
  rw [List.find?_eq_none.mpr (by simpa using h)]; rfl

theorem natTagLit_name {g : Name} {fn : MFunc} (h : natTagLit g = some fn) :
    fn.name = mangle (nameStr g) := by
  unfold natTagLit at h
  split at h <;> cases h <;> rfl

theorem natTagPrims_spec : ∀ g ∈ natTagPrims, g ∈ specPrims ∨ g = ``Nat.pred := by
  simp [natTagPrims, specPrims]

theorem natTagLit_mem {g : Name} {fn : MFunc} (h : natTagLit g = some fn) : g ∈ natTagPrims := by
  unfold natTagLit at h
  split at h <;> first | cases h; done | simp [natTagPrims]

theorem mem_natTagFns {fn : MFunc} (h : fn ∈ natTagFns) :
    ∃ g ∈ natTagPrims, natTagLit g = some fn ∧ fn.name = mangle (nameStr g) := by
  obtain ⟨g, hg, h⟩ := List.mem_filterMap.mp h
  exact ⟨g, hg, h, natTagLit_name h⟩

/-- At the symbol of a builtin `g` that shares its symbol with no other function of `natTagFns`,
    `natTagFns` has the function of `g`. -/
theorem natTagFns_find {g : Name}
    (hinj : ∀ g' ∈ natTagPrims, mangle (nameStr g') = mangle (nameStr g) → g' = g) :
    natTagLit g = natTagFns.find? (·.name == mangle (nameStr g)) := by
  cases h : natTagFns.find? (·.name == mangle (nameStr g)) with
  | some fn =>
    obtain ⟨g', hg', hl, hn⟩ := mem_natTagFns (List.mem_of_find?_eq_some h)
    have h' := List.find?_some h
    simp only [beq_iff_eq] at h'
    rw [← hinj g' hg' (hn.symm.trans h'), hl]
  | none =>
    cases hl : natTagLit g with
    | none => rfl
    | some fn =>
      rw [List.find?_eq_none] at h
      exact absurd (by simp [natTagLit_name hl])
        (h fn (List.mem_filterMap.mpr ⟨g, natTagLit_mem hl, hl⟩))

/-- The function found after `natTag` is `natTagFn` of the function found before. -/
theorem find_natTag {fns : List MFunc} {s : ByteArray} {fn : MFunc}
    (h : (fns.map natTagFn).find? (fun fn => sym fn.name == s) = some fn) :
    ∃ fn₀, fns.find? (fun fn => sym fn.name == s) = some fn₀ ∧ fn = natTagFn fn₀ ∧
      sym fn₀.name = s := by
  rw [List.find?_map] at h
  have hp : ((fun fn : MFunc => sym fn.name == s) ∘ natTagFn) = fun fn => sym fn.name == s := by
    funext fn; simp only [Function.comp, natTagFn_name]
  rw [hp] at h
  obtain ⟨fn₀, h1, h2⟩ := Option.map_eq_some_iff.mp h
  exact ⟨fn₀, h1, h2.symm, by simpa using List.find?_some h1⟩

/-- **`natTag` preserves the link conditions** of the main theorems, when no declaration, no
    companion and no other builtin has the name of one of its functions. -/
theorem KnotLinked2P.natTag {R : RtCtx} {Pg : IProg} {fns : List MFunc} (hL : KnotLinked2P R Pg fns)
    (hinj : ∀ g ∈ specPrims, ∀ g' ∈ natTagPrims, mangle (nameStr g') = mangle (nameStr g) → g' = g)
    (hd : ∀ g d, Pg.decl? g = some d → ∀ fn ∈ natTagFns, fn.name ≠ mangle (nameStr g))
    (hc : ∀ f, ((∃ d, Pg.decl? f = some d) ∨ (Pg.prim? f).isSome) →
      ∀ fn ∈ natTagFns, sym fn.name ≠ R.cloSym f) :
    KnotLinked2P R Pg (fns.map natTagFn) where
  find := fun g d fn h hf => by
    obtain ⟨fn₀, h0, rfl, hs⟩ := find_natTag hf
    rw [natTagFn_none fun fn' h' he => hd g d h fn' h' (he.trans (sym_inj hs))]
    exact hL.find g d fn₀ h h0
  clo := fun f fn h hf => by
    obtain ⟨fn₀, h0, rfl, hs⟩ := find_natTag hf
    rw [natTagFn_none fun fn' h' he => hc f h fn' h' (by rw [he, hs])]
    exact hL.clo f fn₀ h h0
  notAlloc := hL.notAlloc
  cloNot := hL.cloNot
  notUnsupported := fun fn h => by
    obtain ⟨fn₀, h0, rfl⟩ := List.mem_map.mp h
    rw [natTagFn_name]; exact hL.notUnsupported fn₀ h0
  notRt := fun fn h => by
    obtain ⟨fn₀, h0, rfl⟩ := List.mem_map.mp h
    rw [natTagFn_name]; exact hL.notRt fn₀ h0
  prim := fun g ps rt hp => by
    obtain ⟨h1, h2, h3, h4⟩ := hL.prim g ps rt hp
    refine ⟨h1, h2, h3, fun fn hf => ?_⟩
    obtain ⟨fn₀, h0, rfl, hs⟩ := find_natTag hf
    have hn := natTagFns_find (hinj g hp.2.1)
    rw [← sym_inj hs] at hn
    unfold natTagFn
    rw [← hn]
    cases hl : natTagLit g with
    | none => exact h4 fn₀ h0
    | some fn' =>
      exact ⟨(natTagLit_spec R (fun _ => default) hp.2.1 hp.2.2 hl).1,
        fun T => (natTagLit_spec R T hp.2.1 hp.2.2 hl).2⟩

/-- The names that `natTag` needs beyond `namesP2`: no builtin of `specPrims`, no declaration and no
    companion of either has the symbol of `Nat.pred`. For the other eight builtins of `natTag` this
    is part of `namesP2`; `Nat.pred` is not in `specPrims`, so `namesP2` does not speak of it. -/
def namesNatTag (ds : List (Decl .impure)) : Bool :=
  (specPrims ++ ds.map (·.name)).all fun g =>
    decide (mangle (nameStr ``Nat.pred) ≠ mangle (nameStr g)) &&
      decide (mangle (nameStr ``Nat.pred) ≠ mangle (nameStr g) ++ "._clo")

theorem knotLinked2P_natTag {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {N : NatRep} (hrt : PlatformSpec ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hnames : namesP2 ds = true) (hnt : namesNatTag ds = true) (hcs : closB ds cs = true) :
    KnotLinked2P (rtOfP ds widths N) (IProg.ofDeclsP ds)
      ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn) := by
  have hL := knotLinked2P_ds (N := N) (ns := ns) hrt hfrag hnames hcs
  simp only [namesNatTag, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.mem_append, List.mem_map] at hnt
  simp only [namesP2, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hnames
  obtain ⟨⟨⟨⟨-, hnd⟩, hsp⟩, -⟩, -⟩ := hnames
  refine hL.natTag (fun g hg g' hg' hn => ?_) (fun g d h fn hfn => ?_)
    (fun f h fn hfn => sym_ne ?_)
  · rcases natTagPrims_spec g' hg' with hs | rfl
    · exact nodup_map_inj hnd hs hg hn
    · exact absurd hn (hnt g (.inl hg)).1
  · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl h
    obtain ⟨g', hg', -, hn⟩ := mem_natTagFns hfn
    rw [hn]
    rcases natTagPrims_spec g' hg' with hs | rfl
    · exact fun he => ((hsp g' hs).2 d hmem).1.1.1 he.symm
    · exact (hnt d.name (.inr ⟨d, hmem, rfl⟩)).1
  · obtain ⟨g', hg', -, hn⟩ := mem_natTagFns hfn
    rw [hn]
    rcases h with ⟨d, h⟩ | h
    · obtain ⟨hmem, rfl⟩ := IProg.ofDeclsP_decl h
      rcases natTagPrims_spec g' hg' with hs | rfl
      · exact fun he => ((hsp g' hs).2 d hmem).1.1.2 he.symm
      · exact (hnt d.name (.inr ⟨d, hmem, rfl⟩)).2
    · have hg : f ∈ specPrims := by
        simp only [IProg.ofDeclsP, primsP] at h
        split at h
        · rename_i hf; simpa using hf
        · cases h
      rcases natTagPrims_spec g' hg' with hs | rfl
      · exact (hsp f hg).1.2 g' hs
      · exact (hnt f (.inl hg)).2

/-- **The main theorem with the flag**: `pure_veir_correct2SR` for the functions of the program after
    `natTag`. The hypotheses are those of `pure_veir_correct2SR` (the shape check `hsh` is that of the
    new functions), and `namesNatTag`. -/
theorem pure_veir_correct2SR_natTag {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}
    {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs ps : List Name}
    {widths : List ((Name × Nat) × Nat)} {m₀ : MemoryState}
    (N : NatRep) (hrt : RuntimeSpec N (interpretSym M) ps)
    (hfrag : InFragment (rtOfP ds widths) (IProg.ofDeclsP ds) ds = true)
    (hsrc : srcProgB ds = true)
    (hnames : namesP2 ds = true) (hnt : namesNatTag ds = true)
    (hcs : closB ds cs = true) (har : arB ds = true)
    (hptr : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa)
    (hint : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hsh : shapesB M T (tyOf2P ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn))
      ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn) = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (hheap : HeapInv m₀)
    {main : Name} {d : Decl .impure} {rt : RTy} (hsig : SigT (IProg.ofDeclsP ds) main d [] rt)
    {n : Nat} {v : IVal} (h : evalDecl (IProg.ofDeclsP ds) n main = .ok v) :
    (∀ k, OkOrFail (knotCall2SE T (interpretSym M)
        ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn) k
        (sym (mangle (nameStr main))) #[] m₀)
      fun r => Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) ∧
    (∀ k r, knotCall2SE T (interpretSym M)
        ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn) k
        (sym (mangle (nameStr main))) #[] m₀ = .ok r →
      interpretSym M (sym (mangle (nameStr main))) #[] m₀ = .ok r ∧
      Extends m₀ r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv (rtOfP ds widths N) r.1 rt v rv) := by
  have e := knotCall2CE_eq_SE (T := T) (widths := widths) (N := N) hsrc (interpretSym M)
    ((fns2P (IProg.ofDeclsP ds) ds ns cs ps).map natTagFn)
  have := pure_veir_correct2CE (M := M) (m₀ := m₀) (R := rtOfP ds widths N) hptr hint (rtOfP_rar ds widths)
    (fun _ _ _ => rfl) (rtOfP_arAll har) (knotLinked2P_natTag hrt.toPlatform hfrag hnames hnt hcs)
    (rtNamesOK2_ds hnames).1 (rtNamesOK2_ds hnames).2 hrt.models (shapesB_sound hsh)
    (RtHandlers.applyLinkCP_lit hptr.choose_spec halloc hshA) halloc hheap hsig h
  simp only [e] at this
  exact this

end PureVeir.Proof
