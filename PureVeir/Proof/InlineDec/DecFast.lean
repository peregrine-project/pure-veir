module

public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Proof.RouteRR.AllocFn
public import PureVeir.Proof.RcFree.DecLit
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Init.Data.Repr

/-!
# The outcomes of `pg_dec` on the fast path

The inline path of `pg_dec` decides the cases of a box and of a count other than 1, and calls `pg_dec` at the count 1.
`DecFast`: the outcomes on those cases. `decFast_head`: every `pg_dec` that starts with the blocks of the fast path
(`DecHead`) has them. The run goes block by block; the other blocks of the function play no part.

* `decFast_N`: the `pg_dec` that frees numbers, with its calls of itself (`decFnNLit`). The knots run this function.
* `decFnI`: the `pg_dec` of the module: `decFnNLit` with the inline path at the calls of itself, so that a child is
  tested and its count is lowered in the loop, and `pg_dec` is called only for a child with the count 1.
  `decFast_I`: it has the same outcomes.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.RcMain.Free (decFnNLit)

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- The outcomes of `pg_dec` where the inline path does not call it. -/
structure DecFast (T : MTy → TypeAttr) (G : AllocFn) : Prop where
  ptr : ∀ m, G #[.addr .poison] m = .ub none
  box : ∀ (a : Pointer) m, a.address.toNat % 2 = 1 → G #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)])
  ub : ∀ (a : Pointer) (m : MemoryState) (o : Option OperationPtr), a.address.toNat % 2 = 0 →
    m.llvmLoad a (T (.i 32)) = .ub o → G #[.addr (.val a)] m = .ub o
  poison : ∀ (a : Pointer) (m : MemoryState), a.address.toNat % 2 = 0 →
    m.llvmLoad a (T (.i 32)) = .ok (.int 32 .poison) → G #[.addr (.val a)] m = .ub none
  zero : ∀ (a : Pointer) (m : MemoryState), a.address.toNat % 2 = 0 →
    m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val 0#32)) → G #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)])
  decr : ∀ (a : Pointer) (m : MemoryState) (bv : BitVec 32), a.address.toNat % 2 = 0 → bv ≠ 0#32 → bv ≠ 1#32 →
    m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val bv)) → G #[.addr (.val a)] m =
      ((m.llvmStore a (.int 32 (.val (bv - 1#32)))).map fun m' =>
        (({ m' with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val a)]))

/-! ## The blocks of the fast path -/

/-- The entry. -/
def dEntry : MBlock :=
  { label := "entry", args := [("x0", MTy.ptr)], ops := #[], term := MTerm.br "top" [("x0", MTy.ptr)] }

/-- The test for a box. -/
def dTop : MBlock :=
  { label := "top", args := [("o1", MTy.ptr)],
    ops := #[MOp.cast "v2" "ptrtoint" MTy.ptr (MTy.i 64) "o1", MOp.const "c3" (MTy.i 64) 1,
      MOp.binop "v4" "and" (MTy.i 64) "v2" "c3", MOp.icmp "v5" 0 (MTy.i 64) "v4" "c3"],
    term := MTerm.condBr "v5" "done" [] "obj" [] }

/-- The test for the count 0. -/
def dObj : MBlock :=
  { label := "obj", args := [],
    ops := #[MOp.load "v6" (MTy.i 32) "o1", MOp.const "c7" (MTy.i 32) 0, MOp.icmp "v8" 0 (MTy.i 32) "v6" "c7"],
    term := MTerm.condBr "v8" "done" [] "chk" [] }

/-- The test for the count 1. -/
def dChk : MBlock :=
  { label := "chk", args := [],
    ops := #[MOp.const "c9" (MTy.i 32) 1, MOp.icmp "v10" 0 (MTy.i 32) "v6" "c9"],
    term := MTerm.condBr "v10" "free" [] "decr" [] }

/-- The decrement. -/
def dDecr : MBlock :=
  { label := "decr", args := [],
    ops := #[MOp.binop "v11" "sub" (MTy.i 32) "v6" "c9", MOp.store "v11" (MTy.i 32) "o1"],
    term := MTerm.br "done" [] }

/-- The end. -/
def dDone : MBlock := { label := "done", args := [], ops := #[], term := MTerm.ret ("x0", MTy.ptr) }

/-- **The blocks of the fast path** are blocks of the function `g`, which starts at the entry. -/
structure DecHead (g : MFunc) : Prop where
  first : g.blocks.head? = some dEntry
  top : blockOf g.blocks "top" = some dTop
  obj : blockOf g.blocks "obj" = some dObj
  chk : blockOf g.blocks "chk" = some dChk
  decr : blockOf g.blocks "decr" = some dDecr
  done : blockOf g.blocks "done" = some dDone

theorem decHead_N : DecHead decFnNLit := by constructor <;> decide +kernel

/-! ## The steps -/

/-- Between two blocks: the argument `v` and the object `a`. -/
structure DRegs (regs : Regs) (a : Pointer) : Prop where
  o1 : regs "o1" = some (.addr (.val a))
  x0 : regs "x0" = some (.addr (.val a))

section
variable {g : MFunc}

/-- A run from the entry. -/
theorem DecHead.entry (hg : DecHead g) (f : Nat) (v : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call (f + 1) g #[v] m =
      (runFrom T call g.blocks f dTop.ops.toList dTop.term
        (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := by
  obtain ⟨b, bs, hb⟩ : ∃ b bs, g.blocks = b :: bs := by
    cases h : g.blocks with
    | nil => have := hg.first; rw [h] at this; cases this
    | cons b bs => exact ⟨b, bs, rfl⟩
  have h1 := hg.first
  rw [hb] at h1
  simp only [List.head?_cons, Option.some.injEq] at h1
  subst h1
  have ht := hg.top
  unfold runFuncCFG
  rw [hb] at ht ⊢
  have hba : bindArgs dEntry.args [v] = some (Regs.set (fun _ => none) "x0" v) := by simp [dEntry, bindArgs]
  simp only [hba]
  rw [runFrom_succ]
  have hmv : ([("x0", MTy.ptr)] : List MArg).mapM (fun a => (Regs.set (fun _ => none) "x0" v) a.1) = some [v] := by
    simp [Regs.set]
  have hbi : bindInto (Regs.set (fun _ => none) "x0" v) dTop.args [v] =
      some (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) := by simp [dTop, bindInto]
  have e1 : execOps T call dEntry.ops.toList (Regs.set (fun _ => none) "x0" v, { m with depth := m.depth + 1 }) =
      .ok (Regs.set (fun _ => none) "x0" v, { m with depth := m.depth + 1 }) := rfl
  rw [e1, Interp.bind_ok]
  dsimp only
  rw [show termExit (Regs.set (fun _ => none) "x0" v) dEntry.term = .ok (.inr ("top", [("x0", MTy.ptr)])) from rfl,
    Interp.bind_ok]
  simp only [ht, hmv, hbi]
  rfl

theorem step_done {regs : Regs} {a : Pointer} (h : DRegs regs a) (m : MemoryState) (f : Nat) :
    runFrom T call g.blocks (f + 1) dDone.ops.toList dDone.term regs m = .ok (.addr (.val a), m) := by
  rw [runFrom_succ]; simp [dDone, execOps, termExit, h.x0]

theorem step_top (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) (he : a.address.toNat % 2 = 0)
    (m : MemoryState) (f : Nat) : ∃ regs', DRegs regs' a ∧
      runFrom T call g.blocks (f + 1) dTop.ops.toList dTop.term regs m =
        runFrom T call g.blocks f dObj.ops.toList dObj.term regs' m := by
  have h' := ptr_even he
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · rw [runFrom_succ]
    simp [dTop, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat,
      LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and0 _ h', Id.run, h.o1, termExit, hg.obj]
    rfl
  · exact ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩

/-- A box: the function returns it. -/
theorem step_top_box (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) (ho : a.address.toNat % 2 = 1)
    (m : MemoryState) (f : Nat) :
    runFrom T call g.blocks (f + 2) dTop.ops.toList dTop.term regs m = .ok (.addr (.val a), m) := by
  obtain ⟨regs', h1, h2⟩ : ∃ regs', DRegs regs' a ∧
      runFrom T call g.blocks (f + 2) dTop.ops.toList dTop.term regs m =
        runFrom T call g.blocks (f + 1) dDone.ops.toList dDone.term regs' m := by
    refine ⟨?_, ?_, ?_⟩
    rotate_left 2
    · rw [runFrom_succ]
      simp [dTop, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat,
        LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval, lowbit_and, ho, Id.run, h.o1, termExit, hg.done]
      rfl
    · exact ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩
  rw [h2, step_done h1]

theorem step_obj_ub {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState} {o : Option OperationPtr}
    (hL : m.llvmLoad a (T (.i 32)) = .ub o) (f : Nat) :
    runFrom T call g.blocks (f + 1) dObj.ops.toList dObj.term regs m = .ub o := by
  rw [runFrom_succ]; simp [dObj, execOps, execOp, h.o1, hL]

theorem step_obj_poison {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState}
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 .poison)) (f : Nat) :
    runFrom T call g.blocks (f + 1) dObj.ops.toList dObj.term regs m = .ub none := by
  rw [runFrom_succ]
  simp [dObj, execOps, execOp, regs_set_apply, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.icmp, Id.run, h.o1, hL, termExit]

theorem step_obj_zero (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState}
    (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val 0#32))) (f : Nat) :
    runFrom T call g.blocks (f + 2) dObj.ops.toList dObj.term regs m = .ok (.addr (.val a), m) := by
  obtain ⟨regs', h1, h2⟩ : ∃ regs', DRegs regs' a ∧
      runFrom T call g.blocks (f + 2) dObj.ops.toList dObj.term regs m =
        runFrom T call g.blocks (f + 1) dDone.ops.toList dDone.term regs' m := by
    refine ⟨?_, ?_, ?_⟩
    rotate_left 2
    · rw [runFrom_succ]
      simp [dObj, execOps, execOp, regs_set_apply, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.icmp,
        LLVM.IntPred.eval, Id.run, h.o1, hL, termExit, hg.done]
      rfl
    · exact ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩
  rw [h2, step_done h1]

theorem step_obj_val (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState}
    {bv : BitVec 32} (h0 : bv ≠ 0#32) (hL : m.llvmLoad a (T (.i 32)) = .ok (.int 32 (.val bv))) (f : Nat) :
    ∃ regs', DRegs regs' a ∧ regs' "v6" = some (.int 32 (.val bv)) ∧
      runFrom T call g.blocks (f + 1) dObj.ops.toList dObj.term regs m =
        runFrom T call g.blocks f dChk.ops.toList dChk.term regs' m := by
  have hb0 : (bv == 0#32) = false := by simpa using h0
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · rw [runFrom_succ]
    simp [dObj, execOps, execOp, regs_set_apply, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, h.o1, hL, hb0, termExit, hg.chk]
    rfl
  · exact ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩
  · simp [regs_set_apply]

theorem step_chk (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState} {bv : BitVec 32}
    (h1 : bv ≠ 1#32) (h6 : regs "v6" = some (.int 32 (.val bv))) (f : Nat) :
    ∃ regs', DRegs regs' a ∧ regs' "v6" = some (.int 32 (.val bv)) ∧ regs' "c9" = some (.int 32 (.val 1#32)) ∧
      runFrom T call g.blocks (f + 1) dChk.ops.toList dChk.term regs m =
        runFrom T call g.blocks f dDecr.ops.toList dDecr.term regs' m := by
  have hb1 : (bv == 1#32) = false := by simpa using h1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · rw [runFrom_succ]
    simp [dChk, execOps, execOp, regs_set_apply, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.icmp,
      LLVM.IntPred.eval, Id.run, h6, hb1, termExit, hg.decr]
    rfl
  · exact ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩
  · simp [regs_set_apply, h6]
  · simp [regs_set_apply]

theorem step_decr (hg : DecHead g) {regs : Regs} {a : Pointer} (h : DRegs regs a) {m : MemoryState} {bv : BitVec 32}
    (h6 : regs "v6" = some (.int 32 (.val bv))) (h9 : regs "c9" = some (.int 32 (.val 1#32))) (f : Nat) :
    runFrom T call g.blocks (f + 2) dDecr.ops.toList dDecr.term regs m =
      (m.llvmStore a (.int 32 (.val (bv - 1#32)))).map fun m' => (.addr (.val a), m') := by
  have hd : DRegs (regs.set "v11" (.int 32 (.val (bv - 1#32)))) a :=
    ⟨by simp [regs_set_apply, h.o1], by simp [regs_set_apply, h.x0]⟩
  rw [runFrom_succ]
  cases hs : m.llvmStore a (.int 32 (.val (bv - 1#32))) with
  | ok m' =>
    simp only [Interp.map]
    rw [← step_done (T := T) (call := call) (g := g) hd m' f]
    simp [dDecr, execOps, execOp, regs_set_apply, Regs.int, binopSem, LLVM.Int.sub, Id.run, h.o1, h6, h9, hs,
      termExit, hg.done]
    rfl
  | ub o =>
    simp [dDecr, execOps, execOp, regs_set_apply, Regs.int, binopSem, LLVM.Int.sub, Id.run, h.o1, h6, h9, hs, Interp.map]
  | fail o =>
    simp [dDecr, execOps, execOp, regs_set_apply, Regs.int, binopSem, LLVM.Int.sub, Id.run, h.o1, h6, h9, hs, Interp.map]

theorem dregs_entry (a : Pointer) :
    DRegs (Regs.set (Regs.set (fun _ => none) "x0" (.addr (.val a))) "o1" (.addr (.val a))) a :=
  ⟨by simp, by simp [regs_set_apply]⟩

/-- **A function that starts with the blocks of the fast path has its outcomes.** -/
theorem decFast_head (hg : DecHead g) (fd : Nat) : DecFast T (runFuncCFG T call (fd + 6) g) := by
  refine ⟨fun m => ?_, fun a m h => ?_, fun a m o h hL => ?_, fun a m h hL => ?_, fun a m h hL => ?_,
    fun a m bv h h0 h1 hL => ?_⟩
  · rw [show fd + 6 = (fd + 5) + 1 by omega, hg.entry, show fd + 5 = (fd + 4) + 1 by omega, runFrom_succ]
    simp [dTop, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, LLVM.Int.and,
      LLVM.Int.icmp, Id.run, termExit, LLVM.Ptr.toInt_poison]
  · rw [show fd + 6 = (fd + 5) + 1 by omega, hg.entry, show fd + 5 = (fd + 3) + 2 by omega,
      step_top_box hg (dregs_entry a) h]
    rfl
  all_goals
    rw [show fd + 6 = (fd + 5) + 1 by omega, hg.entry]
    obtain ⟨r1, d1, e1⟩ := step_top (T := T) (call := call) hg (dregs_entry a) h { m with depth := m.depth + 1 } (fd + 4)
    rw [show fd + 5 = (fd + 4) + 1 by omega, e1]
    rw [← llvmLoad_depth m (m.depth + 1)] at hL
  · rw [show fd + 4 = (fd + 3) + 1 by omega, step_obj_ub d1 hL]; rfl
  · rw [show fd + 4 = (fd + 3) + 1 by omega, step_obj_poison d1 hL]; rfl
  · rw [show fd + 4 = (fd + 2) + 2 by omega, step_obj_zero hg d1 hL]; rfl
  · obtain ⟨r2, d2, h6, e2⟩ := step_obj_val (T := T) (call := call) hg d1 h0 hL (fd + 3)
    obtain ⟨r3, d3, h6', h9, e3⟩ := step_chk (T := T) (call := call) (m := { m with depth := m.depth + 1 }) hg d2 h1 h6
      (fd + 2)
    rw [show fd + 4 = (fd + 3) + 1 by omega, e2, show fd + 3 = (fd + 2) + 1 by omega, e3, step_decr hg d3 h6' h9,
      llvmStore_depth]
    cases m.llvmStore a (.int 32 (.val (bv - 1#32))) <;> rfl
end

/-- **The `pg_dec` that frees numbers has the outcomes of the fast path.** -/
theorem decFast_N (fd : Nat) : DecFast T (runFuncCFG T call (fd + 6) decFnNLit) := decFast_head decHead_N fd

/-! ## The `pg_dec` of the module -/

/-- **The `pg_dec` of the module**: the inline path stands at its calls of itself, in the loops over the fields. -/
def decFnI : MFunc := inlineDec decFnNLit

theorem inlineDec_decN : inlineDec decFnNLit = decFnI := rfl

theorem decFnI_ne : decFnI.blocks.isEmpty = false := by decide +kernel

/-- `decFnNLit` under another name: `inlOK` asks for a function that is not `pg_dec`. The name plays no part in a run. -/
def decX : MFunc := { decFnNLit with name := "pg_dec_x" }

theorem decX_ok : inlOK decX = true := by decide +kernel

theorem decFnI_blocks : decFnI.blocks = (inlineDec decX).blocks := rfl

theorem decHead_I : DecHead decFnI := by constructor <;> decide +kernel

/-- **The `pg_dec` of the module has the outcomes of the fast path.** -/
theorem decFast_I (fd : Nat) : DecFast T (runFuncCFG T call (fd + 6) decFnI) := decFast_head decHead_I fd

end PureVeir.Proof
