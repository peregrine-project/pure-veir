module

public import PureVeir.Proof.RcRet.Base
public import PureVeir.Proof.PrimArith
public import PureVeir.Proof.PrimCall
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Quotient and remainder of boxes return: other divisors

`run_div` of `Proof/PrimArith.lean` with `OkOrFail` for runs that return. The proofs are
the text of that file.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

set_option maxRecDepth 200000 in
/-- `run_div` for a divisor other than 0: the remainder. -/
theorem run_mod_pos (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (isDiv : Bool) (m : MemoryState) {p q : Pointer} {a b : Nat}
    (ha : p.address.toNat = 2 * a + 1) (hb : q.address.toNat = 2 * b + 1)
    (ha' : a < 2 ^ 63) (hb' : b < 2 ^ 63) (h0 : b ≠ 0) (hd : isDiv = false) :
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
  · have hne := ofNat_ne_zero hb' h0
    have hub : (LLVM.Int.val (BitVec.ofNat 64 b)).isUnsignedDivisionUB = false := by
      simp [LLVM.Int.isUnsignedDivisionUB, hne]
    have heq : (BitVec.ofNat 64 b == 0#64) = false := by simpa using hne
    cases isDiv
    · have hm : BitVec.ofNat 64 a % BitVec.ofNat 64 b = BitVec.ofNat 64 (a % b) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega),
          Nat.mod_eq_of_lt (show a % b < 2 ^ 64 by
            exact Nat.lt_of_le_of_lt (Nat.mod_le a b) (by omega))]
      simp only [Bool.false_eq_true, ite_false] at hbox ⊢
      simp (maxSteps := 2000000) [divFn, natEntry, natBig, PureVeir.Proof.runFuncCFG, bindArgs, PureVeir.Proof.runFrom, execOps, execOp, Regs.int, blockOf, bindInto,
      Regs.set, castSem, binopSem, LLVM.Ptr.toInt, LLVM.Int.and, LLVM.Int.icmp, LLVM.Int.lshr,
      LLVM.Int.udiv, LLVM.Int.urem, LLVM.Int.or, LLVM.Int.shl, Id.run, toBitVec_and_one ha hb,
      toBitVec_lshr_one' ha, toBitVec_lshr_one' hb, show LLVM.IntPred.fromNat 0 = some .eq from rfl,
      LLVM.IntPred.eval, hub, hne, heq, hm, OkOrFail,
        MemoryState.ptrFromInt, MemoryState.decode]
      have e1 : UInt64.toNat (OfNat.ofNat (a % b)) = (a % b) % 18446744073709551616 :=
        UInt64.toNat_ofNat
      rw [e1, e2]; simpa using hbox
    · cases hd

end PureVeir.Proof.RcRet
