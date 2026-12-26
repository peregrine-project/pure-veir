module

public import PureVeir.Proof.InlineDec.Split
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The out-of-line `pg_dec` on the cases of its fast path

The owned-only `decFnLit_box` and `decFnLit_zero`/`decFnLit_count` run `decFnLit` on a box and on a
counted object of a known count. The comparison with the inline path needs every outcome of the
load of the count, on any memory: an undefined-behaviour load (`decLit_ub`), a poison count
(`decLit_poison`), count `0` (`decLit_zero'`), and a count other than `0` and `1`, whose store may
itself be undefined behaviour (`decLit_decr`). A count of `1` goes to the call on both sides.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem lowbit_and0 (x : BitVec 64) (h : x.toNat % 2 = 0) : (x &&& 1#64 == 1#64) = false := by
  rw [lowbit_and]; simp [h]

theorem ptr_even {a : Pointer} (h : a.address.toNat % 2 = 0) : a.address.toBitVec.toNat % 2 = 0 := by
  simpa using h

/-- `pg_dec` on an even address whose count load is undefined behaviour. -/
theorem decLit_ub (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    {o : Option OperationPtr} (hL : m.llvmLoad a (T (.i 32)) = .ub o) :
    runFuncCFG T call (f + 3) decFnLit #[.addr (.val a)] m = .ub o := by
  have h' := ptr_even h
  have hL' : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) = .ub o := by
    rw [llvmLoad_depth]; exact hL
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and0 _ h', Id.run, hL']

/-- `pg_dec` on an even address whose count is poison. -/
theorem decLit_poison (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 .poison)) :
    runFuncCFG T call (f + 3) decFnLit #[.addr (.val a)] m = .ub none := by
  have h' := ptr_even h
  have hL' : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) =
      .ok (.int 32 .poison) := by
    rw [llvmLoad_depth]; exact hL
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and0 _ h', Id.run, hL']

/-- `pg_dec` on an even address with count `0`: nothing changes. -/
theorem decLit_zero' (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val 0#32))) :
    runFuncCFG T call (f + 4) decFnLit #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' := ptr_even h
  have hL' : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) =
      .ok (.int 32 (.val 0#32)) := by
    rw [llvmLoad_depth]; exact hL
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and0 _ h', Id.run, hL']

set_option maxHeartbeats 4000000 in
/-- `pg_dec` on an even address with a count `bv` other than `0` and `1`: the store of `bv - 1`;
    on success the memory of the store, with the frame of the call pushed and popped. -/
theorem decLit_decr (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    {bv : BitVec 32} (h0 : bv ≠ 0#32) (h1 : bv ≠ 1#32)
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val bv))) :
    runFuncCFG T call (f + 6) decFnLit #[.addr (.val a)] m =
      ((m.llvmStore a (.int 32 (.val (bv - 1#32)))).map fun m' =>
        (({ m' with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val a)])) := by
  have h' := ptr_even h
  have hL' : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) =
      .ok (.int 32 (.val bv)) := by
    rw [llvmLoad_depth]; exact hL
  have hS := llvmStore_depth m (m.depth + 1) a (.int 32 (.val (bv - 1#32)))
  have hb0 : (bv == 0#32) = false := by simpa using h0
  have hb1 : (bv == 1#32) = false := by simpa using h1
  cases hs : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
  | ok m' =>
    rw [hs] at hS
    simp (maxSteps := 2000000) [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, hL', hb0, hb1, LLVM.Int.sub, hS,
      Interp.map]
  | ub o =>
    rw [hs] at hS
    simp (maxSteps := 2000000) [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, hL', hb0, hb1, LLVM.Int.sub, hS,
      Interp.map]
  | fail o =>
    rw [hs] at hS
    simp (maxSteps := 2000000) [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, hL', hb0, hb1, LLVM.Int.sub, hS,
      Interp.map]

/-- `pg_dec` on a poison pointer: undefined behaviour at the box test. -/
theorem decLit_ptr_poison (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) decFnLit #[.addr .poison] m = .ub none := by
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    Id.run, LLVM.Ptr.toInt_poison]

end PureVeir.Proof
