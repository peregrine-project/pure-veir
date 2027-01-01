module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.PrimArith
public import PureVeir.Proof.PrimCall
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Quotient and remainder of boxes return: the divisor 0

`run_div` of `Proof/PrimArith.lean` with `OkOrFail` for runs that return. The proofs are
the text of that file.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

set_option maxRecDepth 200000 in
/-- `run_div` for the divisor 0. -/
theorem run_div_zero (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (isDiv : Bool) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hz : b = 0) :
    ∃ e, PureVeir.Proof.runFuncCFG T call (k + 4)
        (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9") (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod"))
        #[.addr (.val p), .addr (.val q)] m = e ∧
      OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
          p'.address.toNat = 2 * (if isDiv then a / b else a % b) + 1 := by
  refine ⟨_, rfl, ?_⟩
  have hres : (if isDiv then a / b else a % b) < 2 ^ 63 := by
    cases isDiv
    · simp only [Bool.false_eq_true, ite_false]
      exact Nat.lt_of_le_of_lt (Nat.mod_le a b) ha'
    · simp only [ite_true]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self a b) ha'
  have hbox := box_toNat (x := BitVec.ofNat 64 (if isDiv then a / b else a % b)) (by simp; omega)
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show (if isDiv then a / b else a % b) < 2 ^ 64 by omega)] at hbox
  have e2 : UInt64.toNat (OfNat.ofNat 1) = 1 := rfl
  by_cases h0 : b = 0
  · subst h0
    have hq0 : BitVec.ofNat 64 0 = 0#64 := rfl
    cases isDiv
    · simp only [Bool.false_eq_true, ite_false, Nat.mod_zero] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, OkOrFail, MemoryState.ptrFromInt,
        MemoryState.decode]
      have e1 : UInt64.toNat (OfNat.ofNat a) = a % 18446744073709551616 := UInt64.toNat_ofNat
      rw [e1, e2]; simpa using hbox
    · simp only [ite_true, Nat.div_zero] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, OkOrFail, MemoryState.ptrFromInt,
        MemoryState.decode]
      rfl
  · exact absurd hz h0

end PureVeir.Proof.RcRet
