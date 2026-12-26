module

public import PureVeir.Proof.RCCount
public import PureVeir.Compiler.EmitRCN
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted `pg_dec` that frees number objects

`decFnNLit` is the function that `decFnN` (`Compiler/EmitRCN.lean`) emits, checked by evaluation in
`PureVeirTest/RcFree/Model.lean`. It is `decFnLit` with the two blocks `big` and `bigf`: an object of
tag 250 whose count is 1 goes to `pg_free_big`. The steps of a run are the lemmas of `RCView` and
`RCCount` for the new literal (the registers after the new blocks have other numbers); `decTop_big` is
the new path.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

def decFnNLit : MFunc :=
  { name := "pg_dec",
    params := [MTy.ptr],
    ret := MTy.ptr,
    blocks := [{ label := "entry",
                 args := [("x0", MTy.ptr)],
                 ops := #[],
                 term := MTerm.br "top" [("x0", MTy.ptr)] },
               { label := "top",
                 args := [("o1", MTy.ptr)],
                 ops := #[MOp.cast
                            "v2"
                            "ptrtoint"
                            (MTy.ptr)
                            (MTy.i 64)
                            "o1",
                          MOp.const "c3" (MTy.i 64) 1,
                          MOp.binop "v4" "and" (MTy.i 64) "v2" "c3",
                          MOp.icmp "v5" 0 (MTy.i 64) "v4" "c3"],
                 term := MTerm.condBr "v5" "done" [] "obj" [] },
               { label := "obj",
                 args := [],
                 ops := #[MOp.load "v6" (MTy.i 32) "o1",
                          MOp.const "c7" (MTy.i 32) 0,
                          MOp.icmp "v8" 0 (MTy.i 32) "v6" "c7"],
                 term := MTerm.condBr "v8" "done" [] "chk" [] },
               { label := "chk",
                 args := [],
                 ops := #[MOp.const "c9" (MTy.i 32) 1,
                          MOp.icmp "v10" 0 (MTy.i 32) "v6" "c9"],
                 term := MTerm.condBr "v10" "free" [] "decr" [] },
               { label := "decr",
                 args := [],
                 ops := #[MOp.binop "v11" "sub" (MTy.i 32) "v6" "c9",
                          MOp.store "v11" (MTy.i 32) "o1"],
                 term := MTerm.br "done" [] },
               { label := "free",
                 args := [],
                 ops := #[MOp.gep "a12" "o1" 7,
                          MOp.load "v13" (MTy.i 8) "a12",
                          MOp.cast
                            "v14"
                            "zext"
                            (MTy.i 8)
                            (MTy.i 64)
                            "v13",
                          MOp.const "c15" (MTy.i 64) 245,
                          MOp.icmp "v16" 6 (MTy.i 64) "v14" "c15"],
                 term := MTerm.condBr "v16" "ctor" [] "nctor" [] },
               { label := "ctor",
                 args := [],
                 ops := #[MOp.gep "a17" "o1" 6,
                          MOp.load "v18" (MTy.i 8) "a17",
                          MOp.cast
                            "v19"
                            "zext"
                            (MTy.i 8)
                            (MTy.i 64)
                            "v18",
                          MOp.const "c20" (MTy.i 64) 0,
                          MOp.icmp "v21" 0 (MTy.i 64) "v19" "c20"],
                 term := MTerm.condBr "v21" "free0" [] "fields" [] },
               { label := "free0",
                 args := [],
                 ops := #[MOp.call
                            "v22"
                            (MTy.ptr)
                            "pg_free"
                            [("o1", MTy.ptr)]],
                 term := MTerm.br "done" [] },
               { label := "fields",
                 args := [],
                 ops := #[MOp.const "c23" (MTy.i 64) 1,
                          MOp.binop "v24" "sub" (MTy.i 64) "v19" "c23",
                          MOp.gep "a25" "o1" 8,
                          MOp.const "c26" (MTy.i 64) 0],
                 term := MTerm.br "cl" [("c26", MTy.i 64)] },
               { label := "cl",
                 args := [("k27", MTy.i 64)],
                 ops := #[MOp.icmp "v28" 6 (MTy.i 64) "k27" "v24"],
                 term := MTerm.condBr "v28" "clb" [] "clast" [] },
               { label := "clb",
                 args := [],
                 ops := #[MOp.const "c29" (MTy.i 64) 8,
                          MOp.binop "v30" "mul" (MTy.i 64) "k27" "c29",
                          MOp.gepDyn "a31" "a25" "v30",
                          MOp.load "v32" (MTy.ptr) "a31",
                          MOp.call
                            "v33"
                            (MTy.ptr)
                            "pg_dec"
                            [("v32", MTy.ptr)],
                          MOp.const "c34" (MTy.i 64) 1,
                          MOp.binop "v35" "add" (MTy.i 64) "k27" "c34"],
                 term := MTerm.br "cl" [("v35", MTy.i 64)] },
               { label := "clast",
                 args := [],
                 ops := #[MOp.const "c36" (MTy.i 64) 8,
                          MOp.binop "v37" "mul" (MTy.i 64) "v24" "c36",
                          MOp.gepDyn "a38" "a25" "v37",
                          MOp.load "v39" (MTy.ptr) "a38",
                          MOp.call
                            "v40"
                            (MTy.ptr)
                            "pg_free"
                            [("o1", MTy.ptr)]],
                 term := MTerm.br "top" [("v39", MTy.ptr)] },
               { label := "nctor",
                 args := [],
                 ops := #[MOp.icmp "v41" 0 (MTy.i 64) "v14" "c15"],
                 term := MTerm.condBr "v41" "clo" [] "big" [] },
               { label := "big",
                 args := [],
                 ops := #[MOp.const "c42" (MTy.i 64) 250,
                          MOp.icmp "v43" 0 (MTy.i 64) "v14" "c42"],
                 term := MTerm.condBr "v43" "bigf" [] "done" [] },
               { label := "bigf",
                 args := [],
                 ops := #[MOp.call "v44" (MTy.ptr) "pg_free_big" [("o1", MTy.ptr)]],
                 term := MTerm.br "done" [] },
               { label := "clo",
                 args := [],
                 ops := #[MOp.gep "a45" "o1" 18,
                          MOp.load "v46" (MTy.i 16) "a45",
                          MOp.cast
                            "v47"
                            "zext"
                            (MTy.i 16)
                            (MTy.i 64)
                            "v46",
                          MOp.gep "a48" "o1" 24,
                          MOp.const "c49" (MTy.i 64) 0],
                 term := MTerm.br "kl" [("c49", MTy.i 64)] },
               { label := "kl",
                 args := [("k50", MTy.i 64)],
                 ops := #[MOp.icmp "v51" 6 (MTy.i 64) "k50" "v47"],
                 term := MTerm.condBr "v51" "klb" [] "kdone" [] },
               { label := "klb",
                 args := [],
                 ops := #[MOp.const "c52" (MTy.i 64) 8,
                          MOp.binop "v53" "mul" (MTy.i 64) "k50" "c52",
                          MOp.gepDyn "a54" "a48" "v53",
                          MOp.load "v55" (MTy.ptr) "a54",
                          MOp.call
                            "v56"
                            (MTy.ptr)
                            "pg_dec"
                            [("v55", MTy.ptr)],
                          MOp.const "c57" (MTy.i 64) 1,
                          MOp.binop "v58" "add" (MTy.i 64) "k50" "c57"],
                 term := MTerm.br "kl" [("v58", MTy.i 64)] },
               { label := "kdone",
                 args := [],
                 ops := #[MOp.call
                            "v59"
                            (MTy.ptr)
                            "pg_free"
                            [("o1", MTy.ptr)]],
                 term := MTerm.br "done" [] },
               { label := "done",
                 args := [],
                 ops := #[],
                 term := MTerm.ret ("x0", MTy.ptr) }] }

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The `top` block of `pg_dec` (the loop head: `o1` is the object being decremented). -/
abbrev decTop : MBlock := decFnNLit.blocks[1]!

/-- The loop block `cl` of `pg_dec` (over the first object fields of a freed constructor). -/
abbrev decCl : MBlock := decFnNLit.blocks[9]!

/-- The loop block `kl` of `pg_dec` (over the captured arguments of a freed closure). -/
abbrev decKl : MBlock := decFnNLit.blocks[16]!

set_option maxHeartbeats 4000000 in
/-- **The new path**: on a number object `a` (tag 250) of count 1, `pg_free_big(a)`, then return `x0`; a
    failure of `pg_free_big` is one of the run. -/
theorem decTop_big_run {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 8 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v)
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1) (ht : ScalarAt m (a + 7) 1 250) :
    (∀ (mf : MemoryState) (rf : RuntimeValue),
      call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]) →
      runFrom T call decFnNLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf)) ∧
    ∀ op : Option OperationPtr,
      call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .fail op →
      runFrom T call decFnNLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .fail op := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  simp (maxSteps := 2000000) [decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7,
      LLVM.Int.zext, tag_ge (t := 250) (by decide) (by decide), tag_eq_iff (t := 250) (by decide),
      hr, hP, h, hx]
  exact ⟨fun mf rf hf => by simp [hf, runFrom, execOps, execOp, regs_set_apply, blockOf, bindInto, hx],
    fun op hf => by simp [hf, runFrom, execOps, execOp, regs_set_apply, blockOf, bindInto]⟩

theorem decTop_big {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 8 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v)
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1) (ht : ScalarAt m (a + 7) 1 250)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf])) :
    runFrom T call decFnNLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf) :=
  (decTop_big_run hT8 hT a ha m f regs hr hx h h0 hs ht).1 mf rf hfree

/-- The new path when `pg_free_big` fails. -/
theorem decTop_big_fail {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 8 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v)
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1) (ht : ScalarAt m (a + 7) 1 250)
    {op : Option OperationPtr}
    (hfree : call (sym "pg_free_big") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .fail op) :
    runFrom T call decFnNLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .fail op :=
  (decTop_big_run hT8 hT a ha m f regs hr hx h h0 hs ht).2 op hfree

set_option maxHeartbeats 4000000 in
/-- The free path of `pg_dec` from the loop head for a constructor without object fields: on a
    unique object `a` (count 1, tag below 245, no object field), `pg_free(a)`, then return `x0`. -/
theorem decTop_free0 {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) {x0v : RuntimeValue} (hx : regs "x0" = some x0v)
    (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt m (a.address.toNat + 6) 1 0)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf])) :
    runFrom T call decFnNLit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have hlt := ht.2.1.lt
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  simp (maxSteps := 2000000) [decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, l32, gepSem_lit, l7, l6, LLVM.Int.zext, hfree,
      tag_ult htl, hr, hx]

/-- The exit of the loop of `pg_dec`: on a box, `pg_dec` returns its argument `x0`. -/
theorem decTop_box (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 1) {x0v : RuntimeValue}
    (hx : regs "x0" = some x0v) :
    runFrom T call decFnNLit.blocks (f + 2) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have h' : a.address.toBitVec.toNat % 2 = 1 := by simpa using h
  simp [decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, hr, hx]

/-- The exit of the loop of `pg_dec`: on a persistent object (count 0), `pg_dec` returns `x0`. -/
theorem decTop_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 0) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    runFrom T call decFnNLit.blocks (f + 3) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  simp [decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply, castSem,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
      LLVM.IntPred.eval, lowbit_and, h', h, Id.run, hr, hx, l32]

set_option maxHeartbeats 4000000 in
theorem decKl_exit (L : Nat) (hL : L < 65536) (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf : RuntimeValue} {x0v : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]))
    (hk : regs "k50" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv47 : regs "v47" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ho1 : regs "o1" = some (.addr (.val a))) (hx : regs "x0" = some x0v) :
    runFrom T call decFnNLit.blocks (f + 3) decKl.ops.toList decKl.term regs m = .ok (x0v, mf) := by
  simp (maxSteps := 2000000) [decKl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv47, ofNat64_ult' hL hL, ho1, hfree, hx]


set_option maxHeartbeats 4000000 in
/-- The decrement path of `pg_dec` from the loop head: on an object `a` with count `k + 2`, the
    count becomes `k + 1` and `x0` is returned; nothing else changes. -/
theorem decTop_decr {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val a))) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 2))
    {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    ∃ m', runFrom T call decFnNLit.blocks (f + 5) decTop.ops.toList decTop.term regs m = .ok (x0v, m') ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧ SameOutside m m' a.address.toNat 4 := by
  have hk : k + 2 < 2 ^ 32 := by have := hs.1; simpa using this
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := m) hs h0 (c := k + 1) (by omega)
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  simp (maxSteps := 2000000) [decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply, castSem,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and, LLVM.Int.icmp,
    LLVM.IntPred.eval, lowbit_and, h, Id.run, l32, ofNat32_succ_ne_zero (k := k + 1) (by omega),
    ofNat32_succ_succ_ne_one hk, LLVM.Int.sub, ofNat32_sub_one, hst, hr, hx]

set_option maxHeartbeats 4000000 in
/-- An iteration of the loop `cl` whose call of `pg_dec` fails: the run fails. -/
theorem decCl_step_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (k L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hkL : k < L) (hL : L < 256)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * k) w)
    {op : Option OperationPtr}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op)
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8))))) :
    runFrom T call decFnNLit.blocks (f + 2) decCl.ops.toList decCl.term regs m = .fail op := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (k : Int) } : Pointer) = ptrAt (a + 8 + 8 * k) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  simp (maxSteps := 2000000) [decCl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
    LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ofNat64_ult (by omega : k < 256) hL, hkL,
    LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8 (by omega : k < 256), ofNat64_toInt (by omega : 8 * k < 2 ^ 63),
    hg, l8, hcall]

/-! ## The free path with the bound of the object's fields -/

set_option maxHeartbeats 4000000 in
/-- `decCl_step` with the bound of the object's fields. One iteration of the loop `cl`: `pg_dec` on field `k` through the oracle, then the loop on
    `k + 1`. -/
theorem decCl_step' {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (k L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hkL : k < L) (hL : L < 256)
    (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * k) w)
    {r : RuntimeValue}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]))
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8))))) :
    ∃ regs', (∀ s, s ≠ "k27" → s ≠ "v28" → s ≠ "c29" → s ≠ "v30" → s ≠ "a31" → s ≠ "v32" →
        s ≠ "v33" → s ≠ "c34" → s ≠ "v35" → regs' s = regs s) ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decFnNLit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
        runFrom T call decFnNLit.blocks f decCl.ops.toList decCl.term regs' m' := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (k : Int) } : Pointer) = ptrAt (a + 8 + 8 * k) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decCl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ofNat64_ult (by omega : k < 256) hL, hkL,
      LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8 (by omega : k < 256), ofNat64_toInt (by omega : 8 * k < 2 ^ 63),
      ofNat64_add1 (by omega : k < 256), hg, l8, hcall]
    rfl
  · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [regs_set_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · simp [regs_set_apply, ofNat64_add1 (by omega : k < 256)]

set_option maxHeartbeats 4000000 in
/-- `decCl_exit` with the bound of the object's fields. The exit of the loop `cl` (`k = L`): the last field `w` is read, `pg_free(a)`, then the loop
    head on `w`. -/
theorem decCl_exit' {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (a : Nat) (L : Nat) (ha : a + 8 + 8 * (L + 1) < 2 ^ 64) (hL : L < 256)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (a + 8 + 8 * L) w)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val ⟨UInt64.ofNat a⟩)] m = .ok (mf, #[rf]))
    (hk : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv24 : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha25 : regs "a25" = some (.addr (.val (ptrAt (a + 8)))))
    (ho1 : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat w⟩)) ∧
      runFrom T call decFnNLit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
        runFrom T call decFnNLit.blocks f decTop.ops.toList decTop.term regs' mf := by
  have hp8 : (ptrAt (a + 8)).address.toNat = a + 8 := ptrAt_address (by omega)
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have hg : ({ address := UInt64.ofInt ((ptrAt (a + 8)).address.toNat : Int) + UInt64.ofInt 8 *
      UInt64.ofInt (L : Int) } : Pointer) = ptrAt (a + 8 + 8 * L) := by
    rw [hp8, show (8:Int) = ((8:Nat):Int) from rfl, uint64_ofInt_nat, uint64_ofInt_nat, uint64_ofInt_nat]
    simp only [ptrAt]
    congr 1
    apply UInt64.toNat_inj.mp
    simp [UInt64.toNat_add, UInt64.toNat_mul, UInt64.toNat_ofNat] <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decCl, decTop, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv24, ha25, ho1, ofNat64_ult hL hL,
      LLVM.Int.mul, ofNat64_mul8 hL, ofNat64_toInt (by omega : 8 * L < 2 ^ 63), hg, l8, hfree]
    rfl
  · simp [regs_set_apply]
  · simp [regs_set_apply]

set_option maxHeartbeats 4000000 in
/-- `decTop_toCl` with a bound on the first field. From the loop head on a unique constructor object `a` (count 1, tag below 245, `n ≥ 1` object
    fields) to the loop `cl` at `k = 0`. -/
theorem decTop_toCl' {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 16 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1)
    {t : Nat} (ht : ScalarAt m (a + 7) 1 t) (htl : t < 245)
    {n : Nat} (hn : ScalarAt m (a + 6) 1 n) (hn1 : 1 ≤ n) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v24" = some (.int 64 (.val (BitVec.ofNat 64 (n - 1)))) ∧
      regs' "a25" = some (.addr (.val (ptrAt (a + 8)))) ∧
      runFrom T call decFnNLit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNLit.blocks f decCl.ops.toList decCl.term regs' m := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have hn256 : n < 256 := by have := hn.1; simpa using this
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  have hn0 : (BitVec.ofNat 64 n == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg BitVec.toNat he; simp at this; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp (maxSteps := 2000000) [decTop, decCl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7, l6,
      LLVM.Int.zext, tag_ult htl, hr, hP, ofNat8_zext hn256, hn0, LLVM.Int.sub, ofNat64_sub1 hn1 hn256, h]
    rfl
  all_goals simp [regs_set_apply]

/-- The entry of `pg_dec`: one frame deeper, the loop head on the argument. -/
theorem decFnNLit_entry (f : Nat) (v : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call (f + 1) decFnNLit #[v] m =
      (runFrom T call decFnNLit.blocks f decTop.ops.toList decTop.term
        (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := by
  simp [runFuncCFG, decFnNLit, runFrom, bindArgs, blockOf, bindInto, execOps, decTop, Regs.set]

set_option maxHeartbeats 4000000 in
/-- One iteration of the closure loop `kl` of `pg_dec` whose call on the argument fails. -/
theorem decKl_step_fail {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb0 : b ≠ 0) (k L : Nat) (hkL : k < L) (hL : L < 65536) (hb : b + 8 * L < 2 ^ 64)
    (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (b + 8 * k) w)
    {op : Option OperationPtr}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op)
    (hk : regs "k50" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv47 : regs "v47" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha48 : regs "a48" = some (.addr (.val (ptrAt b)))) :
    runFrom T call decFnNLit.blocks (f + 2) decKl.ops.toList decKl.term regs m = .fail op := by
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  simp (maxSteps := 2000000) [decKl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
    binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
    LLVM.IntPred.eval, Id.run, hk, hv47, ha48, ofNat64_ult' (by omega : k < 65536) hL, hkL,
    LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8' (by omega : k < 65536),
    ofNat64_toInt (by omega : 8 * k < 2 ^ 63), ofNat64_add1' (by omega : k < 65536),
    gepDyn_lit b k (by omega), l8, hcall]

set_option maxHeartbeats 4000000 in
/-- One iteration of the closure loop `kl` of `pg_dec` (`decKl_step` with the bound of the
    closure's captured arguments in place of `65536`). -/
theorem decKl_step_le {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b : Nat) (hb0 : b ≠ 0) (k L : Nat) (hkL : k < L) (hL : L < 65536) (hb : b + 8 * L < 2 ^ 64)
    (m m' : MemoryState) (f : Nat) (regs : Regs) {w : Nat} (hw : PtrAt m (b + 8 * k) w)
    {r : RuntimeValue}
    (hcall : call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[r]))
    (hk : regs "k50" = some (.int 64 (.val (BitVec.ofNat 64 k))))
    (hv47 : regs "v47" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha48 : regs "a48" = some (.addr (.val (ptrAt b)))) :
    ∃ regs', (∀ s, s ≠ "k50" → s ≠ "v51" → s ≠ "c52" → s ≠ "v53" → s ≠ "a54" → s ≠ "v55" →
        s ≠ "v56" → s ≠ "c57" → s ≠ "v58" → regs' s = regs s) ∧
      regs' "k50" = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
      runFrom T call decFnNLit.blocks (f + 2) decKl.ops.toList decKl.term regs m =
        runFrom T call decFnNLit.blocks f decKl.ops.toList decKl.term regs' m' := by
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp (maxSteps := 2000000) [decKl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, hk, hv47, ha48, ofNat64_ult' (by omega : k < 65536) hL, hkL,
      LLVM.Int.mul, LLVM.Int.add, ofNat64_mul8' (by omega : k < 65536),
      ofNat64_toInt (by omega : 8 * k < 2 ^ 63), ofNat64_add1' (by omega : k < 65536),
      gepDyn_lit b k (by omega), l8, hcall]
    rfl
  · intro s h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp [regs_set_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9]
  · simp [regs_set_apply, ofNat64_add1' (by omega : k < 65536)]


set_option maxHeartbeats 4000000 in
/-- From the loop head on a unique closure `a` (count 1, tag 245, `nf` captured arguments) to the
    loop `kl` at `k = 0` (`decTop_toKl` with the room of the header only). -/
theorem decTop_toKl_le {sg8 sg16 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Nat) (ha : a + 24 < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    (hr : regs "o1" = some (.addr (.val ⟨UInt64.ofNat a⟩)))
    (h : a % 2 = 0) (h0 : a ≠ 0) (hs : ScalarAt m a 4 1)
    (ht : ScalarAt m (a + 7) 1 245) {nf : Nat} (hn : HalfAt m (a + 18) nf) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k50" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v47" = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' "a48" = some (.addr (.val (ptrAt (a + 24)))) ∧
      runFrom T call decFnNLit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNLit.blocks f decKl.ops.toList decKl.term regs' m := by
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have h' : (UInt64.ofNat a).toBitVec.toNat % 2 = 0 := by
    have : (UInt64.ofNat a).toBitVec.toNat = a := by simpa using hP
    rw [this]; exact h
  have hnf : nf < 65536 := by have := hn.1; simpa using this
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [← hP, ptrAt_toNat] at l32
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  have l18 := llvmLoad_i16_of_halfAt hn (by omega) hT16
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · simp (maxSteps := 2000000) [decTop, decKl, decFnNLit, runFrom, execOps, execOp, regs_set_apply,
      castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, blockOf, bindInto, LLVM.Int.and,
      LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, h', Id.run, l32, gepSem_lit, l7, l18,
      LLVM.Int.zext, tag_ge (t := 245) (Nat.le_refl 245) (by decide), tag_eq_iff (t := 245) (by decide), hr, hP, h,
      ofNat16_zext hnf]
    rfl
  all_goals simp [regs_set_apply]

end PureVeir.Proof.RcMain.Free
