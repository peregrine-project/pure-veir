module

public import PureVeir.Proof.RCKnotJ
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted `pg_apply_1` with reference counting

`applyRCLit` is the function `applyFnRC P` emits (for every program `P`; `PureVeirTest.RCLitCheck`
checks it by evaluation), the `pg_apply_1` of the counted route. Its blocks: `entry` reads the
arity `ar` and the number of captured arguments `nf` of the closure `c` and its count, and
branches on `nf + 1 < ar`; `partial` allocates the larger closure (count `1`), copies the old one
and stores the new argument; `pu` frees a unique `c` (its captured references moved into the new
closure), `ps`/`pl`/`plb`/`pdone` increment the captured arguments of a shared `c` and decrement
`c`; `full` allocates the argument array on the stack, copies the captured arguments, stores the
new argument and loads the code pointer; `fu`/`fs`/`fl`/`flb`/`fdone` as `pu`/`ps`/…; `call` calls
the code pointer (`callInd`) on the array.

* `apEntry_full`: the entry block on a saturating application (`ar ≤ nf + 1`) reads the closure's
  arity, number of captured arguments and count and branches to `full`; `apEntry_partial`: on a
  partial application (`nf + 1 < ar`) to `partial`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The block `entry` of `pg_apply_1`. -/
def apEntry : MBlock :=
  { label := "entry",
    args := [("x0", MTy.ptr), ("x1", MTy.ptr)],
    ops := #[MOp.gep "a2" "x0" 16,
             MOp.load "v3" (MTy.i 16) "a2",
             MOp.gep "a4" "x0" 18,
             MOp.load "v5" (MTy.i 16) "a4",
             MOp.cast
               "v6"
               "zext"
               (MTy.i 16)
               (MTy.i 64)
               "v3",
             MOp.cast
               "v7"
               "zext"
               (MTy.i 16)
               (MTy.i 64)
               "v5",
             MOp.const "c8" (MTy.i 64) 1,
             MOp.const "c9" (MTy.i 64) 8,
             MOp.binop "v10" "add" (MTy.i 64) "v7" "c8",
             MOp.icmp "v11" 6 (MTy.i 64) "v10" "v6",
             MOp.binop "v12" "mul" (MTy.i 64) "v7" "c9",
             MOp.load "v13" (MTy.i 32) "x0",
             MOp.const "c14" (MTy.i 32) 1,
             MOp.icmp "v15" 0 (MTy.i 32) "v13" "c14",
             MOp.gep "a16" "x0" 24],
    term := MTerm.condBr "v11" "partial" [] "full" [] }

/-- The block `partial` of `pg_apply_1`. -/
def apPartial : MBlock :=
  { label := "partial",
    args := [],
    ops := #[MOp.const "c17" (MTy.i 64) 24,
             MOp.binop "v18" "add" (MTy.i 64) "v12" "c17",
             MOp.binop "v19" "add" (MTy.i 64) "v18" "c9",
             MOp.call
               "o20"
               (MTy.ptr)
               "pg_alloc"
               [("v19", MTy.i 64)],
             MOp.memcpy "o20" "x0" "v18",
             MOp.const "c21" (MTy.i 64) 17654110539292344321,
             MOp.const "c22" (MTy.i 64) 32,
             MOp.binop "v23" "shl" (MTy.i 64) "v19" "c22",
             MOp.binop "v24" "or" (MTy.i 64) "c21" "v23",
             MOp.store "v24" (MTy.i 64) "o20",
             MOp.cast
               "v25"
               "trunc"
               (MTy.i 64)
               (MTy.i 16)
               "v10",
             MOp.gep "a26" "o20" 18,
             MOp.store "v25" (MTy.i 16) "a26",
             MOp.gepDyn "a27" "o20" "v18",
             MOp.store "x1" (MTy.ptr) "a27"],
    term := MTerm.condBr "v15" "pu" [] "ps" [] }

/-- The block `pu` of `pg_apply_1`. -/
def apPu : MBlock :=
  { label := "pu",
    args := [],
    ops := #[MOp.call
               "v28"
               (MTy.ptr)
               "pg_free"
               [("x0", MTy.ptr)]],
    term := MTerm.ret ("o20", MTy.ptr) }

/-- The block `ps` of `pg_apply_1`. -/
def apPs : MBlock :=
  { label := "ps",
    args := [],
    ops := #[MOp.const "c29" (MTy.i 64) 0],
    term := MTerm.br "pl" [("c29", MTy.i 64)] }

/-- The block `pl` of `pg_apply_1`. -/
def apPl : MBlock :=
  { label := "pl",
    args := [("k30", MTy.i 64)],
    ops := #[MOp.icmp "v31" 6 (MTy.i 64) "k30" "v7"],
    term := MTerm.condBr "v31" "plb" [] "pdone" [] }

/-- The block `plb` of `pg_apply_1`. -/
def apPlb : MBlock :=
  { label := "plb",
    args := [],
    ops := #[MOp.const "c32" (MTy.i 64) 8,
             MOp.binop "v33" "mul" (MTy.i 64) "k30" "c32",
             MOp.gepDyn "a34" "a16" "v33",
             MOp.load "v35" (MTy.ptr) "a34",
             MOp.call
               "v36"
               (MTy.ptr)
               "pg_inc"
               [("v35", MTy.ptr)],
             MOp.const "c37" (MTy.i 64) 1,
             MOp.binop "v38" "add" (MTy.i 64) "k30" "c37"],
    term := MTerm.br "pl" [("v38", MTy.i 64)] }

/-- The block `pdone` of `pg_apply_1`. -/
def apPdone : MBlock :=
  { label := "pdone",
    args := [],
    ops := #[MOp.call
               "v39"
               (MTy.ptr)
               "pg_dec"
               [("x0", MTy.ptr)]],
    term := MTerm.ret ("o20", MTy.ptr) }

/-- The block `full` of `pg_apply_1`. -/
def apFull : MBlock :=
  { label := "full",
    args := [],
    ops := #[MOp.binop "v40" "mul" (MTy.i 64) "v6" "c9",
             MOp.alloca "a41" "v40", MOp.memcpy "a41" "a16" "v12",
             MOp.gepDyn "a42" "a41" "v12",
             MOp.store "x1" (MTy.ptr) "a42",
             MOp.gep "a43" "x0" 8,
             MOp.load "v44" (MTy.ptr) "a43"],
    term := MTerm.condBr "v15" "fu" [] "fs" [] }

/-- The block `fu` of `pg_apply_1`. -/
def apFu : MBlock :=
  { label := "fu",
    args := [],
    ops := #[MOp.call
               "v45"
               (MTy.ptr)
               "pg_free"
               [("x0", MTy.ptr)]],
    term := MTerm.br "call" [] }

/-- The block `fs` of `pg_apply_1`. -/
def apFs : MBlock :=
  { label := "fs",
    args := [],
    ops := #[MOp.const "c46" (MTy.i 64) 0],
    term := MTerm.br "fl" [("c46", MTy.i 64)] }

/-- The block `fl` of `pg_apply_1`. -/
def apFl : MBlock :=
  { label := "fl",
    args := [("k47", MTy.i 64)],
    ops := #[MOp.icmp "v48" 6 (MTy.i 64) "k47" "v7"],
    term := MTerm.condBr "v48" "flb" [] "fdone" [] }

/-- The block `flb` of `pg_apply_1`. -/
def apFlb : MBlock :=
  { label := "flb",
    args := [],
    ops := #[MOp.const "c49" (MTy.i 64) 8,
             MOp.binop "v50" "mul" (MTy.i 64) "k47" "c49",
             MOp.gepDyn "a51" "a16" "v50",
             MOp.load "v52" (MTy.ptr) "a51",
             MOp.call
               "v53"
               (MTy.ptr)
               "pg_inc"
               [("v52", MTy.ptr)],
             MOp.const "c54" (MTy.i 64) 1,
             MOp.binop "v55" "add" (MTy.i 64) "k47" "c54"],
    term := MTerm.br "fl" [("v55", MTy.i 64)] }

/-- The block `fdone` of `pg_apply_1`. -/
def apFdone : MBlock :=
  { label := "fdone",
    args := [],
    ops := #[MOp.call
               "v56"
               (MTy.ptr)
               "pg_dec"
               [("x0", MTy.ptr)]],
    term := MTerm.br "call" [] }

/-- The block `call` of `pg_apply_1`. -/
def apCall : MBlock :=
  { label := "call",
    args := [],
    ops := #[MOp.callInd
               "v57"
               (MTy.ptr)
               "v44"
               [("a41", MTy.ptr)]],
    term := MTerm.ret ("v57", MTy.ptr) }

/-- The function emitted by `applyFnRC` (`pg_apply_1` with reference counting). -/
def applyRCLit : MFunc :=
  { name := "pg_apply_1", params := [MTy.ptr, MTy.ptr], ret := MTy.ptr,
    blocks := [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu, apFs, apFl, apFlb, apFdone, apCall] }

variable {T : MTy → TypeAttr} {call : CallOracle}

set_option maxHeartbeats 4000000 in
/-- **The entry block of `pg_apply_1` on a saturating application**: on a closure `c` with arity
    `ar`, `nf` captured arguments with `ar ≤ nf + 1` and count `rc`, the entry block reads them and
    branches to `full`; the registers of the arity, of the number of captured arguments, of their
    bytes, of the first captured argument's address and of the uniqueness test are set. -/
theorem apEntry_full {sg16 sg : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (c : Nat) (hc : c + 24 < 2 ^ 64) (hc0 : c ≠ 0) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {ar nf rc : Nat} (har : HalfAt m (c + 16) ar) (hnf : HalfAt m (c + 18) nf)
    (hrc : ScalarAt m c 4 rc) (h1 : nf + 1 < 65536) (hfull : ar ≤ nf + 1) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "x1" = regs "x1" ∧
      regs' "v6" = some (.int 64 (.val (BitVec.ofNat 64 ar))) ∧
      regs' "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))) ∧
      regs' "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))) ∧
      regs' "a16" = some (.addr (.val (ptrAt (c + 24)))) ∧
      (∃ b : BitVec 1, regs' "v15" = some (.int 1 (.val b)) ∧ (b = 1#1 ↔ rc = 1)) ∧
      runFrom T call applyRCLit.blocks (f + 1) apEntry.ops.toList apEntry.term regs m =
        runFrom T call applyRCLit.blocks f apFull.ops.toList apFull.term regs' m := by
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c :=
    UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
  have l32 := llvmLoad_i32_of_scalarAt hrc hc0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l16 := llvmLoad_i16_of_halfAt har (by omega) hT16
  have l18 := llvmLoad_i16_of_halfAt hnf (by omega) hT16
  have hnf' : nf < 65536 := by omega
  have har' : ar < 65536 := by have := har.1; simpa using this
  have hrc' : rc < 2 ^ 32 := by have := hrc.1; simpa using this
  have hd : decide (nf + 1 < ar) = false := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 9
  · simp (maxSteps := 2000000) [apEntry, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, l32, gepSem_lit, l16, l18,
      LLVM.Int.zext, hr, hP, ofNat16_zext hnf', ofNat16_zext har', LLVM.Int.add, LLVM.Int.mul,
      ofNat64_add1' hnf', ofNat64_mul8' hnf', ofNat64_ult' h1 har', hd]
    rfl
  all_goals simp [regs_set_apply]
  · constructor
    · intro h
      have hb : (BitVec.ofNat 32 rc == 1#32) = true := by
        cases hb : (BitVec.ofNat 32 rc == 1#32)
        · rw [hb] at h; exact absurd h (by decide)
        · rfl
      have he := congrArg BitVec.toNat (beq_iff_eq.mp hb)
      simp only [BitVec.toNat_ofNat] at he
      have : rc % 2 ^ 32 = rc := Nat.mod_eq_of_lt hrc'
      omega
    · rintro rfl; decide


set_option maxHeartbeats 4000000 in
/-- **The entry block of `pg_apply_1` on a partial application** (`nf + 1 < ar`): as
    `apEntry_full`, the branch to `partial`. -/
theorem apEntry_partial {sg16 sg : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (c : Nat) (hc : c + 24 < 2 ^ 64) (hc0 : c ≠ 0) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {ar nf rc : Nat} (har : HalfAt m (c + 16) ar) (hnf : HalfAt m (c + 18) nf)
    (hrc : ScalarAt m c 4 rc) (h1 : nf + 1 < 65536) (hpart : nf + 1 < ar) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "x1" = regs "x1" ∧
      regs' "v6" = some (.int 64 (.val (BitVec.ofNat 64 ar))) ∧
      regs' "v7" = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))) ∧
      regs' "v10" = some (.int 64 (.val (BitVec.ofNat 64 (nf + 1)))) ∧
      regs' "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * nf)))) ∧
      regs' "a16" = some (.addr (.val (ptrAt (c + 24)))) ∧
      (∃ b : BitVec 1, regs' "v15" = some (.int 1 (.val b)) ∧ (b = 1#1 ↔ rc = 1)) ∧
      runFrom T call applyRCLit.blocks (f + 1) apEntry.ops.toList apEntry.term regs m =
        runFrom T call applyRCLit.blocks f apPartial.ops.toList apPartial.term regs' m := by
  have hP : (⟨UInt64.ofNat c⟩ : Pointer).address.toNat = c :=
    UInt64.toNat_ofNat_of_lt (show c < 2 ^ 64 by omega)
  have l32 := llvmLoad_i32_of_scalarAt hrc hc0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l16 := llvmLoad_i16_of_halfAt har (by omega) hT16
  have l18 := llvmLoad_i16_of_halfAt hnf (by omega) hT16
  have hnf' : nf < 65536 := by omega
  have har' : ar < 65536 := by have := har.1; simpa using this
  have hrc' : rc < 2 ^ 32 := by have := hrc.1; simpa using this
  have hd : decide (nf + 1 < ar) = true := by simp; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 10
  · simp (maxSteps := 2000000) [apEntry, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, Id.run, l32, gepSem_lit, l16, l18,
      LLVM.Int.zext, hr, hP, ofNat16_zext hnf', ofNat16_zext har', LLVM.Int.add, LLVM.Int.mul,
      ofNat64_add1' hnf', ofNat64_mul8' hnf', ofNat64_ult' h1 har', hd]
    rfl
  all_goals simp [regs_set_apply]
  · constructor
    · intro h
      have hb : (BitVec.ofNat 32 rc == 1#32) = true := by
        cases hb : (BitVec.ofNat 32 rc == 1#32)
        · rw [hb] at h; exact absurd h (by decide)
        · rfl
      have he := congrArg BitVec.toNat (beq_iff_eq.mp hb)
      simp only [BitVec.toNat_ofNat] at he
      have : rc % 2 ^ 32 = rc := Nat.mod_eq_of_lt hrc'
      omega
    · rintro rfl; decide

theorem applyRCLit_entry (f : Nat) (v0 v1 : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call f applyRCLit #[v0, v1] m =
      (runFrom T call applyRCLit.blocks f apEntry.ops.toList apEntry.term
        (Regs.set (Regs.set (fun _ => none) "x1" v1) "x0" v0) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := by
  simp [runFuncCFG, applyRCLit, bindArgs, apEntry, Regs.set]

set_option maxHeartbeats 4000000 in
/-- **The block `full` without captured arguments** (`ar = 1`, `nf = 0`): the argument array of one
    word is allocated on the stack (frame of the call), the argument stored in it, the code
    pointer loaded; a unique closure (`v15 = 1`) continues at `fu`. -/
theorem apFull_run0u {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (c : Nat) (hc : c + 24 < 2 ^ 64) (m m1 m2 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 1))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * 0)))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    (h15 : regs "v15" = some (.int 1 (.val 1#1)))
    {Ap : Pointer} (hal : m.alloc 8 (some m.depth) = .ok (m1, Ap))
    (hst : m1.llvmStore ⟨UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt 0⟩ xv = .ok m2)
    {fp : Nat} (hfp : PtrAt m2 (c + 8) fp) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = some (.addr (.val Ap)) ∧
      regs' "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)) ∧
      runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m =
        runFrom T call applyRCLit.blocks f apFu.ops.toList apFu.term regs' m2 := by
  have l8 := llvmLoad_ptr_of_wordAt hfp (by omega) hTp
  have hcm : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · simp (maxSteps := 2000000) [apFull, apFu, apFs, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, blockOf, bindInto, Id.run, gepSem_lit, hr0, hr1, h6, h9, h12, h16, h15,
      LLVM.Int.mul, hal, hst, hcm, l8]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `full` without captured arguments, for a shared closure (`v15 ≠ 1`): to `fs`. -/
theorem apFull_run0s {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (c : Nat) (hc : c + 24 < 2 ^ 64) (m m1 m2 : MemoryState) (f : Nat) (regs : Regs)
    (hr0 : regs "x0" = some (.addr (.val ⟨UInt64.ofNat c⟩)))
    {xv : RuntimeValue} (hr1 : regs "x1" = some xv)
    (h6 : regs "v6" = some (.int 64 (.val (BitVec.ofNat 64 1))))
    (h9 : regs "c9" = some (.int 64 (.val (BitVec.ofNat 64 8))))
    (h12 : regs "v12" = some (.int 64 (.val (BitVec.ofNat 64 (8 * 0)))))
    (h16 : regs "a16" = some (.addr (.val (ptrAt (c + 24)))))
    {b : BitVec 1} (h15 : regs "v15" = some (.int 1 (.val b))) (hb : b ≠ 1#1)
    {Ap : Pointer} (hal : m.alloc 8 (some m.depth) = .ok (m1, Ap))
    (hst : m1.llvmStore ⟨UInt64.ofInt ↑Ap.address.toNat + UInt64.ofInt 0⟩ xv = .ok m2)
    {fp : Nat} (hfp : PtrAt m2 (c + 8) fp) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = some (.addr (.val Ap)) ∧
      regs' "v44" = some (.addr (.val ⟨UInt64.ofNat fp⟩)) ∧
      regs' "v7" = regs "v7" ∧
      runFrom T call applyRCLit.blocks (f + 1) apFull.ops.toList apFull.term regs m =
        runFrom T call applyRCLit.blocks f apFs.ops.toList apFs.term regs' m2 := by
  have l8 := llvmLoad_ptr_of_wordAt hfp (by omega) hTp
  have hcm : c % 18446744073709551616 = c := Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · simp (maxSteps := 2000000) [apFull, apFu, apFs, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, blockOf, bindInto, Id.run, gepSem_lit, hr0, hr1, h6, h9, h12, h16, h15, hb,
      LLVM.Int.mul, hal, hst, hcm, l8]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The blocks `fs` and `fl` without captured arguments: the loop exits at once, to `fdone`. -/
theorem apFs_run0 (f : Nat) (regs : Regs) (m : MemoryState)
    (h7 : regs "v7" = some (.int 64 (.val (BitVec.ofNat 64 0)))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "a41" = regs "a41" ∧ regs' "v44" = regs "v44" ∧
      runFrom T call applyRCLit.blocks (f + 2) apFs.ops.toList apFs.term regs m =
        runFrom T call applyRCLit.blocks f apFdone.ops.toList apFdone.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · simp (maxSteps := 2000000) [apEntry, apPartial, apPu, apPs, apPl, apPlb, apPdone, apFull, apFu, apFs, apFl, apFlb, apFdone, apCall, applyRCLit, runFrom, execOps, execOp, regs_set_apply,
      Regs.int, blockOf, bindInto, Id.run, LLVM.Int.icmp, LLVM.IntPred.eval, LLVM.IntPred.fromNat,
      h7, ofNat64_ult' (by decide : 0 < 65536) (by decide : 0 < 65536)]
    rfl
  all_goals simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `fu`: `pg_free` on the closure, then `call`. -/
theorem apFu_run (f : Nat) (regs : Regs) (m m' : MemoryState) {v r : RuntimeValue}
    (h0 : regs "x0" = some v) (hfr : call (sym "pg_free") #[v] m = .ok (m', #[r])) :
    runFrom T call applyRCLit.blocks (f + 1) apFu.ops.toList apFu.term regs m =
      runFrom T call applyRCLit.blocks f apCall.ops.toList apCall.term (regs.set "v45" r) m' := by
  simp (maxSteps := 2000000) [apFu, apCall, applyRCLit, runFrom, execOps, execOp, blockOf, bindInto, h0,
    hfr]
  rfl

set_option maxHeartbeats 4000000 in
/-- The block `fdone`: `pg_dec` on the closure, then `call`. -/
theorem apFdone_run (f : Nat) (regs : Regs) (m m' : MemoryState) {v r : RuntimeValue}
    (h0 : regs "x0" = some v) (hd : call (sym "pg_dec") #[v] m = .ok (m', #[r])) :
    runFrom T call applyRCLit.blocks (f + 1) apFdone.ops.toList apFdone.term regs m =
      runFrom T call applyRCLit.blocks f apCall.ops.toList apCall.term (regs.set "v56" r) m' := by
  simp (maxSteps := 2000000) [apFdone, apCall, applyRCLit, runFrom, execOps, execOp, blockOf, bindInto, h0,
    hd]
  rfl

set_option maxHeartbeats 4000000 in
/-- The block `call`: the indirect call of the code pointer on the argument array, then return. -/
theorem apCall_run (f : Nat) (regs : Regs) (m m' : MemoryState) {q A : Pointer} {s : ByteArray}
    {rv : RuntimeValue} (h44 : regs "v44" = some (.addr (.val q)))
    (h41 : regs "a41" = some (.addr (.val A))) (hg : m.globalAt? q = some s)
    (hc : call s #[.addr (.val A)] m = .ok (m', #[rv])) :
    runFrom T call applyRCLit.blocks (f + 1) apCall.ops.toList apCall.term regs m = .ok (rv, m') := by
  simp [apCall, runFrom, execOps, execOp, h44, h41, hg, hc, regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- The block `call` whose indirect call fails. -/
theorem apCall_fail (f : Nat) (regs : Regs) (m : MemoryState) {q A : Pointer} {s : ByteArray}
    {op : Option OperationPtr} (h44 : regs "v44" = some (.addr (.val q)))
    (h41 : regs "a41" = some (.addr (.val A))) (hg : m.globalAt? q = some s)
    (hc : call s #[.addr (.val A)] m = .fail op) :
    runFrom T call applyRCLit.blocks (f + 1) apCall.ops.toList apCall.term regs m = .fail op := by
  simp [apCall, runFrom, execOps, execOp, h44, h41, hg, hc]

/-! ## The counted heap beyond a fresh region -/

/-- A memory `m'` whose objects extend those of `m` by objects past `A`, every object of `m`
    ending below `A`, and whose bytes below `A` are those of `m` (a stack allocation of a call
    and stores into it). -/
structure FreshAbove (m m' : MemoryState) (A : Nat) : Prop where
  past : ∀ o ∈ m.objects, o.base.toNat + o.size < A
  objs : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → m'.objects[j]? = some o
  new : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    A ≤ o.base.toNat
  bytes : ∀ b : Nat, b < A → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

theorem FreshAbove.byteVal {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {b k v : Nat}
    (hv : BytesVal m b k v) (hb : b + k ≤ A) : BytesVal m' b k v :=
  hv.congr fun j hj => hF.bytes _ (by omega)

theorem FreshAbove.objAt {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {i a s : Nat}
    (ho : ObjAt m i a s) : ObjAt m' i a s := by
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := ho
  exact ⟨o, hF.objs i o hoi, hl, hf, hb, hs, hlt⟩

theorem FreshAbove.objUniq {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {i a s : Nat}
    (ho : ObjAt m i a s) (hu : ObjUniq m i a) : ObjUniq m' i a := by
  intro j o hj hb hf hl hs
  obtain ⟨o₀, hoi, -, -, hb₀, hs₀, -⟩ := ho
  have hpast := hF.past o₀ (Array.mem_of_getElem? hoi)
  by_cases hjs : j < m.objects.size
  · have hj' : m.objects[j]? = some m.objects[j] := Array.getElem?_eq_getElem hjs
    have := hF.objs j _ hj'
    rw [hj] at this; cases this
    exact hu j _ hj' hb hf hl hs
  · have := hF.new j o hj (by omega); omega

theorem FreshAbove.excl {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {i a s : Nat}
    (hes : a + s < A)
    (hx : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) :
    ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
  intro j o hj hji hs
  by_cases hjs : j < m.objects.size
  · have hj' : m.objects[j]? = some m.objects[j] := Array.getElem?_eq_getElem hjs
    have := hF.objs j _ hj'
    rw [hj] at this; cases this
    exact hx j _ hj' hji hs
  · have := hF.new j o hj (by omega); exact .inr (by omega)

theorem CAny.fresh {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {e : CEnt} {n : Nat}
    (hc : CAny m e n) : CAny m' e n := by
  have hes : e.a + e.s < A := by
    obtain ⟨o, hoi, -, -, hb, hs, -⟩ := hc.obj
    have := hF.past o (Array.mem_of_getElem? hoi); omega
  rcases hc with c | c
  · have hsz := c.size
    obtain ⟨t, ht, htv⟩ := c.tag
    exact Or.inl ⟨c.even, c.ne0, c.lt, c.len, c.size, hF.objAt c.obj, hF.objUniq c.obj c.uniq,
      hF.byteVal c.count (by omega), ⟨t, ht, hF.byteVal htv (by omega)⟩, hF.byteVal c.other (by omega),
      fun k hk => hF.byteVal (c.fields k hk) (by omega), hF.excl hes c.excl⟩
  · have hsz := c.size
    exact Or.inr ⟨c.even, c.ne0, c.lt, c.len, c.size, hF.objAt c.obj, hF.objUniq c.obj c.uniq,
      hF.byteVal c.count (by omega), hF.byteVal c.tag (by omega),
      hF.byteVal c.nfix (by unfold cloNumFixedOff; omega),
      fun k hk => hF.byteVal (c.fields k hk) (by unfold cloObjOff; omega), hF.excl hes c.excl⟩

/-- **The counted heap beyond a fresh region**. -/
theorem CHeap.fresh {U G : List CEnt} {m m' : MemoryState} {T : List Nat} (h : CHeap U m G T)
    {A : Nat} (hF : FreshAbove m m' A) : CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => (h.obj e he).fresh hF, fun p hp => ?_, fun e he => ?_⟩
  · rcases h.valid p hp with h1 | h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
    · obtain ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩ := h1
      have hbs : b + s < A := by
        obtain ⟨o, hoi, -, -, hob, hos, -⟩ := ho
        have := hF.past o (Array.mem_of_getElem? hoi); omega
      exact .inr (.inr ⟨h2, h0, hF.byteVal hb (by omega), j, b, s, hF.objAt ho, h3, h4, hU⟩)
  · obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
    exact ⟨o, hF.objs _ _ ho, hb, hs⟩

end PureVeir.Proof
