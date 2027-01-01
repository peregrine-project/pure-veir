module

public import PureVeir.Proof.RCOwn
public import PureVeir.Proof.ApplyNAgree
public import PureVeir.Proof.SimCfg
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic

/-!
# The emitted `pg_inc` and `pg_dec` on the persistent route

`incFnLit` and `decFnLit` are the functions that `incFn` and `decFn` emit (checked by evaluation
in `PureVeirTest/RCLitCheck.lean`). On a box, and on an object whose count word is 0 (every
object of the proved route, `RCOwn.RObj.count_zero`), both run to their `done` block and return
their argument; the heap is the caller's, extended (`runFuncCFG` pushes and pops a frame).

`incFnLit_nop`, `decFnLit_nop`: the two cases; `incFnLit_rv`, `decFnLit_rv`: on every address
related to a λpure value without runtime number objects (`R.nat = NatRep.none`), the run
extends the heap, which is the premise `RCNop` of `sim_cfgB` for an oracle that runs these
functions.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The emitted `pg_inc` (`incFn`). -/
def incFnLit : MFunc :=
{ name := "pg_inc", params := [MTy.ptr], ret := MTy.ptr,
  blocks := [
    { label := "entry", args := [("x0", MTy.ptr)],
      ops := #[MOp.cast "v1" "ptrtoint" MTy.ptr (MTy.i 64) "x0", MOp.const "c2" (MTy.i 64) 1,
               MOp.binop "v3" "and" (MTy.i 64) "v1" "c2", MOp.icmp "v4" 0 (MTy.i 64) "v3" "c2"],
      term := MTerm.condBr "v4" "done" [] "obj" [] },
    { label := "obj", args := [],
      ops := #[MOp.load "v5" (MTy.i 32) "x0", MOp.const "c6" (MTy.i 32) 1,
               MOp.binop "v7" "add" (MTy.i 32) "v5" "c6", MOp.const "c8" (MTy.i 32) 2,
               MOp.icmp "v9" 6 (MTy.i 32) "v7" "c8"],
      term := MTerm.condBr "v9" "rare" [] "incr" [] },
    { label := "incr", args := [],
      ops := #[MOp.store "v7" (MTy.i 32) "x0"],
      term := MTerm.br "done" [] },
    { label := "rare", args := [],
      ops := #[MOp.const "c10" (MTy.i 32) 0, MOp.icmp "v11" 0 (MTy.i 32) "v5" "c10"],
      term := MTerm.condBr "v11" "done" [] "ovf" [] },
    { label := "ovf", args := [],
      ops := #[MOp.const "c12" (MTy.i 64) 18446744073709551615,
               MOp.call "v13" MTy.ptr "pg_alloc" [("c12", MTy.i 64)]],
      term := MTerm.br "done" [] },
    { label := "done", args := [], ops := #[], term := MTerm.ret ("x0", MTy.ptr) }] }

/-- The emitted `pg_dec` (`decFn`). -/
def decFnLit : MFunc :=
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
                 term := MTerm.condBr "v41" "clo" [] "done" [] },
               { label := "clo",
                 args := [],
                 ops := #[MOp.gep "a42" "o1" 18,
                          MOp.load "v43" (MTy.i 16) "a42",
                          MOp.cast
                            "v44"
                            "zext"
                            (MTy.i 16)
                            (MTy.i 64)
                            "v43",
                          MOp.gep "a45" "o1" 24,
                          MOp.const "c46" (MTy.i 64) 0],
                 term := MTerm.br "kl" [("c46", MTy.i 64)] },
               { label := "kl",
                 args := [("k47", MTy.i 64)],
                 ops := #[MOp.icmp "v48" 6 (MTy.i 64) "k47" "v44"],
                 term := MTerm.condBr "v48" "klb" [] "kdone" [] },
               { label := "klb",
                 args := [],
                 ops := #[MOp.const "c49" (MTy.i 64) 8,
                          MOp.binop "v50" "mul" (MTy.i 64) "k47" "c49",
                          MOp.gepDyn "a51" "a45" "v50",
                          MOp.load "v52" (MTy.ptr) "a51",
                          MOp.call
                            "v53"
                            (MTy.ptr)
                            "pg_dec"
                            [("v52", MTy.ptr)],
                          MOp.const "c54" (MTy.i 64) 1,
                          MOp.binop "v55" "add" (MTy.i 64) "k47" "c54"],
                 term := MTerm.br "kl" [("v55", MTy.i 64)] },
               { label := "kdone",
                 args := [],
                 ops := #[MOp.call
                            "v56"
                            (MTy.ptr)
                            "pg_free"
                            [("o1", MTy.ptr)]],
                 term := MTerm.br "done" [] },
               { label := "done",
                 args := [],
                 ops := #[],
                 term := MTerm.ret ("x0", MTy.ptr) }] }

theorem lowbit_and (x : BitVec 64) : (x &&& 1#64 == 1#64) = decide (x.toNat % 2 = 1) := by
  have h : (x &&& 1#64).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and]; simp [Nat.and_one_is_mod]
  by_cases hx : x.toNat % 2 = 1
  · simp only [hx, decide_true]
    rw [beq_iff_eq]; apply BitVec.eq_of_toNat_eq; rw [h, hx]; rfl
  · simp only [hx, decide_false]
    rw [beq_eq_false_iff_ne]; intro he; apply hx; rw [← h, he]; rfl



variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The memory after a call that changes nothing: the frame pushed by `runFuncCFG`, popped. -/
abbrev callMem (m : MemoryState) : MemoryState :=
  ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth

theorem callMem_extends {m : MemoryState} (h : HeapInv m) : Extends m (callMem m) ∧ HeapInv (callMem m) :=
  ⟨(extends_depth m _).trans (extends_popFrame _ _), heapInv_popFrame (heapInv_depth h _) _⟩

theorem load_depth_i32 {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {a : Pointer} {m : MemoryState} (h0 : a.address.toNat ≠ 0) (hs : ScalarAt m a.address.toNat 4 0) :
    ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) =
      .ok (.int 32 (.val (BitVec.ofNat 32 0))) := by
  have := llvmLoad_i32_of_scalarAt (m := { m with depth := m.depth + 1 }) hs h0 hT
  rwa [ptrAt_toNat] at this

/-- `pg_inc` on a box. -/
theorem incFnLit_box (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 1) :
    runFuncCFG T call (f + 2) incFnLit #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 1 := by simpa using h
  simp [runFuncCFG, incFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run]

/-- `pg_inc` on an object with count 0. -/
theorem incFnLit_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 0) :
    runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, incFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    LLVM.Int.add, lowbit_and, h', h, Id.run, load_depth_i32 hT h0 hs]

/-- `pg_dec` on a box. -/
theorem decFnLit_box (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 1) :
    runFuncCFG T call (f + 3) decFnLit #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 1 := by simpa using h
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run]

/-- `pg_dec` on an object with count 0. -/
theorem decFnLit_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 0) :
    runFuncCFG T call (f + 4) decFnLit #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32 hT h0 hs]

/-- `pg_inc` on an address related to a λpure value (no runtime number objects): the run extends
    the heap. -/
theorem incFnLit_rv {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {m : MemoryState} {v : IVal} {rv : RuntimeValue}
    (hinv : HeapInv m) (hr : Rv R m .obj v rv) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 4) incFnLit #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1 := by
  match rv, hr with
  | .addr (.val a), hr =>
    change RObj R m v a.address.toNat at hr
    by_cases hp : a.address.toNat % 2 = 1
    · rw [incFnLit_box a m (f + 2) hp]; exact OkOrFail.ok (callMem_extends hinv)
    rcases hr.count_zero hinv with h1 | ⟨h0, h2⟩ | ⟨n, h3⟩
    · exact absurd h1 hp
    · rw [incFnLit_zero hT a m f (by omega) h0 h2]; exact OkOrFail.ok (callMem_extends hinv)
    · rw [hnat] at h3; exact h3.elim

/-- `pg_dec` on an address related to a λpure value (no runtime number objects): the run extends
    the heap and frees nothing. -/
theorem decFnLit_rv {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {m : MemoryState} {v : IVal} {rv : RuntimeValue}
    (hinv : HeapInv m) (hr : Rv R m .obj v rv) (f : Nat) :
    OkOrFail (runFuncCFG T call (f + 4) decFnLit #[rv] m) fun r => Extends m r.1 ∧ HeapInv r.1 := by
  match rv, hr with
  | .addr (.val a), hr =>
    change RObj R m v a.address.toNat at hr
    by_cases hp : a.address.toNat % 2 = 1
    · rw [decFnLit_box a m (f + 1) hp]; exact OkOrFail.ok (callMem_extends hinv)
    rcases hr.count_zero hinv with h1 | ⟨h0, h2⟩ | ⟨n, h3⟩
    · exact absurd h1 hp
    · rw [decFnLit_zero hT a m f (by omega) h0 h2]; exact OkOrFail.ok (callMem_extends hinv)
    · rw [hnat] at h3; exact h3.elim

/-- **`RCNop` from the emitted functions**: an oracle that runs `incFnLit` at `pg_inc` and
    `decFnLit` at `pg_dec` (at a fuel of at least 4, as the knot's oracles run the emitted
    functions) satisfies `RCNop` on the persistent route without runtime number objects. -/
theorem rcNop_of_lits {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) (f : Nat)
    (hinc : ∀ a m, call (sym "pg_inc") a m = runFuncCFG T call (f + 4) incFnLit a m)
    (hdec : ∀ a m, call (sym "pg_dec") a m = runFuncCFG T call (f + 4) decFnLit a m) :
    RCNop R call :=
  ⟨fun m v rv hinv hr => by rw [hinc]; exact incFnLit_rv hT hnat hinv hr f,
   fun m v rv hinv hr => by rw [hdec]; exact decFnLit_rv hT hnat hinv hr f⟩

/-! ## Counted objects: the route with reference counting -/

theorem load_depth_i32' {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {a : Pointer} {m : MemoryState} {w : Nat} (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 w) :
    ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad a (T (.i 32)) =
      .ok (.int 32 (.val (BitVec.ofNat 32 w))) := by
  have := llvmLoad_i32_of_scalarAt (m := { m with depth := m.depth + 1 }) hs h0 hT
  rwa [ptrAt_toNat] at this

theorem ofNat32_succ_ne_zero {k : Nat} (hk : k + 1 < 2 ^ 32) : (BitVec.ofNat 32 (k + 1) == 0#32) = false := by
  rw [beq_eq_false_iff_ne]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat, BitVec.toNat_zero] at this
  omega

theorem ofNat32_succ_succ_ne_one {k : Nat} (hk : k + 2 < 2 ^ 32) :
    (BitVec.ofNat 32 (k + 2) == 1#32) = false := by
  rw [beq_eq_false_iff_ne]; intro he
  have := congrArg BitVec.toNat he
  simp only [BitVec.toNat_ofNat] at this
  rw [Nat.mod_eq_of_lt hk] at this
  simp at this

theorem ofNat32_add_one {k : Nat} : BitVec.ofNat 32 (k + 1) + 1#32 = BitVec.ofNat 32 (k + 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat] <;> omega

theorem ofNat32_sub_one {k : Nat} :
    BitVec.ofNat 32 (k + 2) - 1#32 = BitVec.ofNat 32 (k + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_sub, BitVec.toNat_ofNat] <;> omega

/-- **The one test of `pg_inc`**: `c + 1 <u 2` holds for the counts `0` and `2^32 - 1` only. -/
theorem succ_ult_two (c : BitVec 32) : (c + 1#32).ult 2#32 = decide (c = 0#32 ∨ c = 4294967295#32) := by
  have h : ((c + 1#32).ult 2#32 = true) ↔ (c = 0#32 ∨ c = 4294967295#32) := by
    have hc := c.isLt
    rw [BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_add]
    simp only [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    omega
  by_cases hq : c = 0#32 ∨ c = 4294967295#32
  · rw [decide_eq_true hq]; exact h.mpr hq
  · rw [decide_eq_false hq]; exact Bool.eq_false_iff.mpr fun h' => hq (h.mp h')

/-- The test on a count that can go up. -/
theorem ofNat32_ult_two {k : Nat} (hk : k + 2 < 2 ^ 32) : (BitVec.ofNat 32 (k + 2)).ult 2#32 = false := by
  rw [Bool.eq_false_iff, Ne, BitVec.ult_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  simp

/-- `pg_inc` on a counted object (`m_rc = k + 1`): the count becomes `k + 2`; the heap is unchanged
    outside the four bytes of the count. -/
theorem incFnLit_count {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1))
    (hk : k + 2 < 2 ^ 32) :
    ∃ m', runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m =
        .ok (m'.popFrame m.depth, #[.addr (.val a)]) ∧
      ScalarAt m' a.address.toNat 4 (k + 2) ∧
      SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 := by
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := ({ m with depth := m.depth + 1 } : MemoryState))
    hs h0 hk
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, incFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, LLVM.Int.add, ofNat32_add_one, ofNat32_ult_two hk, hst]

/-- **The oracle refuses the request with which `pg_inc` stops a run**: `pg_alloc(2^64 - 1)` fails in every memory. -/
def MaxFails (call : CallOracle) : Prop :=
  ∀ m, call (sym "pg_alloc") #[.int 64 (.val 18446744073709551615#64)] m = .fail none

theorem maxFails_of_pgAlloc (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) : MaxFails call := fun m => by
  rw [hal]; exact pgAlloc_max_fail m rfl

/-- `pg_inc` on an object with the largest count, `2^32 - 1`: the run fails. The new count wraps to `0`, and the function
    asks `pg_alloc` for `2^64 - 1` bytes. -/
theorem incFnLit_wrap {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1))
    (hk : k + 2 = 2 ^ 32) :
    runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m = .fail none := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  have hw : BitVec.ofNat 32 (k + 2) = 0#32 := by rw [hk]; rfl
  have hl := load_depth_i32' hT h0 hs
  have hn := ofNat32_succ_ne_zero (k := k) (by omega)
  have ha := ofNat32_add_one (k := k)
  rw [hw] at ha
  have hc := hmx ({ m with depth := m.depth + 1 } : MemoryState)
  -- the numeral `2 ^ 32` in the context would slow `simp` down
  clear hk hs hw hT hmx
  generalize BitVec.ofNat 32 (k + 1) = c at *
  simp [runFuncCFG, incFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, hl, hn, LLVM.Int.add, ha, hc]

/-- `pg_inc` on a counted object (`m_rc = k + 1`), without a bound on the count: the run fails, or the new count `k + 2` is
    below `2^32` and the heap is unchanged outside the four bytes of the count. -/
theorem incFnLit_count_chk {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hmx : MaxFails call)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1)) :
    OkOrFail (runFuncCFG T call (f + 4) incFnLit #[.addr (.val a)] m) fun r =>
      k + 2 < 2 ^ 32 ∧ ∃ m', r = (m'.popFrame m.depth, #[.addr (.val a)]) ∧
        ScalarAt m' a.address.toNat 4 (k + 2) ∧
        SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 := by
  by_cases hk : k + 2 < 2 ^ 32
  · obtain ⟨m', h1, h2, h3⟩ := incFnLit_count (T := T) (call := call) hT a m f h h0 hs hk
    exact .inr ⟨_, h1, hk, m', rfl, h2, h3⟩
  · have := hs.1
    exact .inl ⟨none, incFnLit_wrap hT hmx a m f h h0 hs (by omega)⟩

set_option maxHeartbeats 4000000 in
/-- `pg_dec` on an object with `m_rc = k + 2`: the count becomes `k + 1`, nothing is freed; the
    heap is unchanged outside the four bytes of the count. -/
theorem decFnLit_count {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 2)) :
    ∃ m', runFuncCFG T call (f + 6) decFnLit #[.addr (.val a)] m =
        .ok (m'.popFrame m.depth, #[.addr (.val a)]) ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧
      SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 := by
  have hk : k + 2 < 2 ^ 32 := by have := hs.1; simpa using this
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := ({ m with depth := m.depth + 1 } : MemoryState))
    hs h0 (c := k + 1) (by omega)
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp (maxSteps := 2000000) [runFuncCFG, decFnLit, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, ofNat32_succ_ne_zero (k := k + 1) (by omega),
    ofNat32_succ_succ_ne_one hk, LLVM.Int.sub, ofNat32_sub_one, hst]

end PureVeir.Proof
