module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.PrimArith
public import PureVeir.Proof.PrimCall
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The arithmetic builtins on boxes return

`run_add`, `run_sub`, `run_shr` (and `run_mul` in `PrimMul.lean`) of `Proof/PrimArith.lean` with `OkOrFail` for runs that return. The proofs are
the text of that file.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

set_option maxRecDepth 20000 in
theorem run_add (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (hab : a + b < 2 ^ 63) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 4) (addFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a + b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hsum : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hule : (9223372036854775808#64).ule (BitVec.ofNat 64 (a + b)) = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; simp; omega
  have hbox := box_toNat (x := BitVec.ofNat 64 (a + b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a + b < 2 ^ 64 by omega)] at hbox
  simp [PureVeir.Proof.runFuncCFG, addFn, natEntry, natBig, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto, Regs.set,
    castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr, LLVM.Int.add,
    LLVM.Int.shl, LLVM.Int.or,
    toBitVec_and_one ha hb, toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, Id.run,
    show LLVM.IntPred.fromNat 0 = some .eq from rfl, show LLVM.IntPred.fromNat 9 = some .uge from rfl,
    LLVM.IntPred.eval, hsum, hule, OkOrFail, MemoryState.ptrFromInt, MemoryState.decode]
  have e1 : UInt64.toNat (OfNat.ofNat (a + b)) = (a + b) % 18446744073709551616 := UInt64.toNat_ofNat
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  rw [e1, e2]; simpa using hbox

set_option maxRecDepth 20000 in
theorem run_sub (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 4) (subFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a - b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hult : (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := ofNat_ult ha' hb'
  have hdiff : BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) ∨ a < b := by
    by_cases h : a < b
    · exact .inr h
    · left; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)]
      omega
  have hbox := box_toNat (x := BitVec.ofNat 64 (a - b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a - b < 2 ^ 64 by omega)] at hbox
  by_cases hlt : a < b
  · have h0 : a - b = 0 := by omega
    rw [h0] at hbox ⊢
    simp [subFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt, OkOrFail, MemoryState.ptrFromInt, MemoryState.decode]
    rfl
  · have hd := hdiff.resolve_right hlt
    simp [subFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.sub, LLVM.Int.mul, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hult, hlt, hd, OkOrFail, MemoryState.ptrFromInt,
      MemoryState.decode]
    have e1 : UInt64.toNat (OfNat.ofNat (a - b)) = (a - b) % 18446744073709551616 := UInt64.toNat_ofNat
    have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
    rw [e1, e2]; simpa using hbox

set_option maxRecDepth 20000 in
theorem run_shr (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 4) (shrFn name) #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * (a >>> b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hult : (BitVec.ofNat 64 b).ult (64#64) = decide (b < 64) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)]
  have hres : a >>> b < 2 ^ 63 := by
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha'
  have hbox := box_toNat (x := BitVec.ofNat 64 (a >>> b)) (by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; exact hres)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a >>> b < 2 ^ 64 by omega)] at hbox
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  by_cases hlt : b < 64
  · have hu : (BitVec.ofNat 64 b).ult (64#64) = true := by rw [hult]; simpa using hlt
    have hsh : BitVec.ofNat 64 a >>> BitVec.ofNat 64 b = BitVec.ofNat 64 (a >>> b) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight]
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show a >>> b < 2 ^ 64 by omega)]
    have hle : ¬ (BitVec.ofNat 64 b ≥ 64#64) := by
      intro h; simp only [GE.ge, BitVec.le_def, BitVec.toNat_ofNat] at h
      rw [Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega)] at h; simp at h; omega
    simp [shrFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int,
      blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu, hsh, hle, OkOrFail,
      MemoryState.ptrFromInt, MemoryState.decode]
    rw [Nat.mod_eq_of_lt (show a < 18446744073709551616 by omega),
      Nat.mod_eq_of_lt (show b < 18446744073709551616 by omega), e2]
    simpa [Nat.mod_eq_of_lt (show a >>> b < 18446744073709551616 by omega)] using hbox
  · have hu : (BitVec.ofNat 64 b).ult (64#64) = false := by rw [hult]; simpa using hlt
    have h0 : a >>> b = 0 := by
      rw [Nat.shiftRight_eq_div_pow]
      apply Nat.div_eq_of_lt
      exact Nat.lt_of_lt_of_le ha' (Nat.pow_le_pow_right (by omega) (by omega))
    rw [h0]
    simp [shrFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int,
      blockOf, bindInto, Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      show LLVM.IntPred.fromNat 6 = some .ult from rfl, LLVM.IntPred.eval, hu, OkOrFail,
      MemoryState.ptrFromInt, MemoryState.decode]
    rfl

end PureVeir.Proof.RcRet
