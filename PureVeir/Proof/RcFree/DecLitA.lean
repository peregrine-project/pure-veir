module

public import PureVeir.Proof.RCCount
public import PureVeir.Compiler.ArrMain
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The emitted `pg_dec` that frees number objects and arrays

`decFnNALit` is the function that `decFnNA` (`Compiler/ArrMain.lean`) emits: `decFnNA_eq` in
`Proof/ArrMain/Lit.lean`. It is `decFnNLit` (`DecLit.lean`) with the blocks `arr`, `arrf`, `al`, `alb` and
`adone`: an object of tag 246 whose count is 1 has its elements released in a loop, and then goes to `pg_free`. The
steps of a run on the other objects are those of `DecLit.lean`; `decTop_toAl` and the lemmas `decAl_…` are the path of
an array.

Each block is a definition of its own with a lemma that finds it by its label (`bk_…`). So a run unfolds the blocks that
it enters and not the function.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.NA

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The blocks -/

def bEntry : MBlock := { label := "entry", args := [("x0", .ptr)], ops := #[], term := .br "top" [("x0", .ptr)] }
def bTop : MBlock :=
  { label := "top", args := [("o1", .ptr)],
    ops := #[.cast "v2" "ptrtoint" .ptr (.i 64) "o1", .const "c3" (.i 64) 1, .binop "v4" "and" (.i 64) "v2" "c3",
      .icmp "v5" 0 (.i 64) "v4" "c3"], term := .condBr "v5" "done" [] "obj" [] }
def bObj : MBlock :=
  { label := "obj", args := [],
    ops := #[.load "v6" (.i 32) "o1", .const "c7" (.i 32) 0, .icmp "v8" 0 (.i 32) "v6" "c7"],
    term := .condBr "v8" "done" [] "chk" [] }
def bChk : MBlock :=
  { label := "chk", args := [], ops := #[.const "c9" (.i 32) 1, .icmp "v10" 0 (.i 32) "v6" "c9"],
    term := .condBr "v10" "free" [] "decr" [] }
def bDecr : MBlock :=
  { label := "decr", args := [], ops := #[.binop "v11" "sub" (.i 32) "v6" "c9", .store "v11" (.i 32) "o1"],
    term := .br "done" [] }
def bFree : MBlock :=
  { label := "free", args := [],
    ops := #[.gep "a12" "o1" 7, .load "v13" (.i 8) "a12", .cast "v14" "zext" (.i 8) (.i 64) "v13",
      .const "c15" (.i 64) 245, .icmp "v16" 6 (.i 64) "v14" "c15"], term := .condBr "v16" "ctor" [] "nctor" [] }
def bCtor : MBlock :=
  { label := "ctor", args := [],
    ops := #[.gep "a17" "o1" 6, .load "v18" (.i 8) "a17", .cast "v19" "zext" (.i 8) (.i 64) "v18",
      .const "c20" (.i 64) 0, .icmp "v21" 0 (.i 64) "v19" "c20"], term := .condBr "v21" "free0" [] "fields" [] }
def bFree0 : MBlock :=
  { label := "free0", args := [], ops := #[.call "v22" .ptr "pg_free" [("o1", .ptr)]], term := .br "done" [] }
def bFields : MBlock :=
  { label := "fields", args := [],
    ops := #[.const "c23" (.i 64) 1, .binop "v24" "sub" (.i 64) "v19" "c23", .gep "a25" "o1" 8,
      .const "c26" (.i 64) 0], term := .br "cl" [("c26", .i 64)] }
def bCl : MBlock :=
  { label := "cl", args := [("k27", .i 64)], ops := #[.icmp "v28" 6 (.i 64) "k27" "v24"],
    term := .condBr "v28" "clb" [] "clast" [] }
def bClb : MBlock :=
  { label := "clb", args := [],
    ops := #[.const "c29" (.i 64) 8, .binop "v30" "mul" (.i 64) "k27" "c29", .gepDyn "a31" "a25" "v30",
      .load "v32" .ptr "a31", .call "v33" .ptr "pg_dec" [("v32", .ptr)], .const "c34" (.i 64) 1,
      .binop "v35" "add" (.i 64) "k27" "c34"], term := .br "cl" [("v35", .i 64)] }
def bClast : MBlock :=
  { label := "clast", args := [],
    ops := #[.const "c36" (.i 64) 8, .binop "v37" "mul" (.i 64) "v24" "c36", .gepDyn "a38" "a25" "v37",
      .load "v39" .ptr "a38", .call "v40" .ptr "pg_free" [("o1", .ptr)]], term := .br "top" [("v39", .ptr)] }
def bNctor : MBlock :=
  { label := "nctor", args := [], ops := #[.icmp "v41" 0 (.i 64) "v14" "c15"],
    term := .condBr "v41" "clo" [] "big" [] }
def bBig : MBlock :=
  { label := "big", args := [], ops := #[.const "c42" (.i 64) 250, .icmp "v43" 0 (.i 64) "v14" "c42"],
    term := .condBr "v43" "bigf" [] "arr" [] }
def bBigf : MBlock :=
  { label := "bigf", args := [], ops := #[.call "v44" .ptr "pg_free_big" [("o1", .ptr)]], term := .br "done" [] }
def bClo : MBlock :=
  { label := "clo", args := [],
    ops := #[.gep "a45" "o1" 18, .load "v46" (.i 16) "a45", .cast "v47" "zext" (.i 16) (.i 64) "v46",
      .gep "a48" "o1" 24, .const "c49" (.i 64) 0], term := .br "kl" [("c49", .i 64)] }
def bKl : MBlock :=
  { label := "kl", args := [("k50", .i 64)], ops := #[.icmp "v51" 6 (.i 64) "k50" "v47"],
    term := .condBr "v51" "klb" [] "kdone" [] }
def bKlb : MBlock :=
  { label := "klb", args := [],
    ops := #[.const "c52" (.i 64) 8, .binop "v53" "mul" (.i 64) "k50" "c52", .gepDyn "a54" "a48" "v53",
      .load "v55" .ptr "a54", .call "v56" .ptr "pg_dec" [("v55", .ptr)], .const "c57" (.i 64) 1,
      .binop "v58" "add" (.i 64) "k50" "c57"], term := .br "kl" [("v58", .i 64)] }
def bKdone : MBlock :=
  { label := "kdone", args := [], ops := #[.call "v59" .ptr "pg_free" [("o1", .ptr)]], term := .br "done" [] }
def bArr : MBlock :=
  { label := "arr", args := [], ops := #[.const "c60" (.i 64) 246, .icmp "v61" 0 (.i 64) "v14" "c60"],
    term := .condBr "v61" "arrf" [] "byt" [] }
def bArrf : MBlock :=
  { label := "arrf", args := [],
    ops := #[.gep "a62" "o1" 8, .load "v63" .ptr "a62", .cast "v64" "ptrtoint" .ptr (.i 64) "v63",
      .gep "a65" "o1" 24, .const "c66" (.i 64) 0], term := .br "al" [("c66", .i 64)] }
def bAl : MBlock :=
  { label := "al", args := [("k67", .i 64)], ops := #[.icmp "v68" 6 (.i 64) "k67" "v64"],
    term := .condBr "v68" "alb" [] "adone" [] }
def bAlb : MBlock :=
  { label := "alb", args := [],
    ops := #[.const "c69" (.i 64) 8, .binop "v70" "mul" (.i 64) "k67" "c69", .gepDyn "a71" "a65" "v70",
      .load "v72" .ptr "a71", .call "v73" .ptr "pg_dec" [("v72", .ptr)], .const "c74" (.i 64) 1,
      .binop "v75" "add" (.i 64) "k67" "c74"], term := .br "al" [("v75", .i 64)] }
def bAdone : MBlock :=
  { label := "adone", args := [], ops := #[.call "v76" .ptr "pg_free" [("o1", .ptr)]], term := .br "done" [] }
def bByt : MBlock :=
  { label := "byt", args := [], ops := #[.const "c77" (.i 64) 248, .icmp "v78" 0 (.i 64) "v14" "c77"],
    term := .condBr "v78" "adone" [] "done" [] }
def bDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("x0", .ptr) }

/-- **The `pg_dec` of programs with arrays.** -/
def decFnNALit : MFunc :=
  { name := "pg_dec", params := [.ptr], ret := .ptr,
    blocks := [bEntry, bTop, bObj, bChk, bDecr, bFree, bCtor, bFree0, bFields, bCl, bClb, bClast, bNctor, bBig, bBigf,
      bClo, bKl, bKlb, bKdone, bArr, bArrf, bAl, bAlb, bAdone, bByt, bDone] }

theorem bk_top : blockOf decFnNALit.blocks "top" = some bTop := rfl
theorem bk_obj : blockOf decFnNALit.blocks "obj" = some bObj := rfl
theorem bk_chk : blockOf decFnNALit.blocks "chk" = some bChk := rfl
theorem bk_decr : blockOf decFnNALit.blocks "decr" = some bDecr := rfl
theorem bk_free : blockOf decFnNALit.blocks "free" = some bFree := rfl
theorem bk_ctor : blockOf decFnNALit.blocks "ctor" = some bCtor := rfl
theorem bk_free0 : blockOf decFnNALit.blocks "free0" = some bFree0 := rfl
theorem bk_fields : blockOf decFnNALit.blocks "fields" = some bFields := rfl
theorem bk_cl : blockOf decFnNALit.blocks "cl" = some bCl := rfl
theorem bk_clb : blockOf decFnNALit.blocks "clb" = some bClb := rfl
theorem bk_clast : blockOf decFnNALit.blocks "clast" = some bClast := rfl
theorem bk_nctor : blockOf decFnNALit.blocks "nctor" = some bNctor := rfl
theorem bk_big : blockOf decFnNALit.blocks "big" = some bBig := rfl
theorem bk_bigf : blockOf decFnNALit.blocks "bigf" = some bBigf := rfl
theorem bk_clo : blockOf decFnNALit.blocks "clo" = some bClo := rfl
theorem bk_kl : blockOf decFnNALit.blocks "kl" = some bKl := rfl
theorem bk_klb : blockOf decFnNALit.blocks "klb" = some bKlb := rfl
theorem bk_kdone : blockOf decFnNALit.blocks "kdone" = some bKdone := rfl
theorem bk_arr : blockOf decFnNALit.blocks "arr" = some bArr := rfl
theorem bk_arrf : blockOf decFnNALit.blocks "arrf" = some bArrf := rfl
theorem bk_al : blockOf decFnNALit.blocks "al" = some bAl := rfl
theorem bk_alb : blockOf decFnNALit.blocks "alb" = some bAlb := rfl
theorem bk_adone : blockOf decFnNALit.blocks "adone" = some bAdone := rfl
theorem bk_byt : blockOf decFnNALit.blocks "byt" = some bByt := rfl
theorem bk_done : blockOf decFnNALit.blocks "done" = some bDone := rfl

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- A run through blocks of `decFnNALit`, with the facts of the state. -/
local macro "runs" "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  simp [runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int, LLVM.IntPred.fromNat, bindInto,
    LLVM.Int.icmp, LLVM.IntPred.eval, LLVM.Int.and, LLVM.Int.zext, LLVM.Int.sub, LLVM.Int.add, LLVM.Int.mul, Id.run,
    gepSem_lit, $ts,*])

/-! ## The numbers of a run -/

theorem ult_word {k L : Nat} (hk : k < 2 ^ 64) (hL : L < 2 ^ 64) :
    (BitVec.ofNat 64 k).ult (BitVec.ofNat 64 L) = decide (k < L) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hL]

/-- The address of the word `k` from `b`, as the code computes it. The offset can be negative as a word. -/
theorem slot_addr (b k : Nat) (hb : b < 2 ^ 64) :
    (⟨UInt64.ofInt (((ptrAt b).address.toNat : Int) + (BitVec.ofNat 64 k * 8#64).toInt)⟩ : Pointer) =
      ptrAt (b + 8 * k) := by
  rw [ptrAt_address hb]
  unfold ptrAt
  congr 1
  apply UInt64.toNat_inj.mp
  unfold UInt64.ofInt
  have h1 : (BitVec.ofNat 64 k * 8#64).toNat = (8 * k) % 2 ^ 64 := by
    simp [BitVec.toNat_mul]; omega
  rw [BitVec.toInt_eq_toNat_cond, h1, UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  split <;> omega

/-- The load of the word `k` from `b`. -/
theorem exec_slot {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {b k w : Nat} (hb0 : b ≠ 0)
    (hb : b < 2 ^ 64) {m : MemoryState} {regs : Regs} (hw : PtrAt m (b + 8 * k) w) {i a c o p r : String}
    (hi : regs i = some (.int 64 (.val (BitVec.ofNat 64 k)))) (ha : regs a = some (.addr (.val (ptrAt b))))
    (h1 : i ≠ c) (h2 : a ≠ c) (h3 : a ≠ o) (os : List MOp) :
    execOps T call (.const c (.i 64) 8 :: .binop o "mul" (.i 64) i c :: .gepDyn p a o :: .load r .ptr p :: os)
        (regs, m) =
      execOps T call os ((((regs.set c (.int 64 (.val 8#64))).set o (.int 64 (.val (BitVec.ofNat 64 k * 8#64)))).set p
        (.addr (.val (ptrAt (b + 8 * k))))).set r (.addr (.val ⟨UInt64.ofNat w⟩)), m) := by
  have l8 := llvmLoad_ptr_of_wordAt hw (by omega) hTp
  have e1 : execOp T call (.const c (.i 64) 8) (regs, m) = .ok (regs.set c (.int 64 (.val 8#64)), m) := rfl
  have e2 : execOp T call (.binop o "mul" (.i 64) i c) (regs.set c (.int 64 (.val 8#64)), m) =
      .ok ((regs.set c (.int 64 (.val 8#64))).set o (.int 64 (.val (BitVec.ofNat 64 k * 8#64))), m) := by
    simp [execOp, Regs.int, regs_set_apply, h1, hi, binopSem, LLVM.Int.mul, Id.run]
  have e3 : execOp T call (.gepDyn p a o)
      ((regs.set c (.int 64 (.val 8#64))).set o (.int 64 (.val (BitVec.ofNat 64 k * 8#64))), m) =
      .ok (((regs.set c (.int 64 (.val 8#64))).set o (.int 64 (.val (BitVec.ofNat 64 k * 8#64)))).set p
        (.addr (.val (ptrAt (b + 8 * k)))), m) := by
    rw [← slot_addr b k hb]
    simp only [execOp, regs_set_apply, h2, h3, ha, ite_true, ite_false]
  rw [execOps_cons, e1, Interp.bind_ok, execOps_cons, e2, Interp.bind_ok, execOps_cons, e3, Interp.bind_ok, execOps_cons]
  simp only [execOp, regs_set_apply, ite_true, l8, Interp.bind_ok]
  rfl

/-! ## The loop head -/

/-- The loop head of `pg_dec`: `o1` is the object being decremented. -/
abbrev decTop : MBlock := bTop

/-- The loop over the first object fields of a freed constructor. -/
abbrev decCl : MBlock := bCl

/-- The loop over the captured arguments of a freed closure. -/
abbrev decKl : MBlock := bKl

/-- The loop over the elements of a freed array. -/
abbrev decAl : MBlock := bAl

/-- The entry of `pg_dec`: one frame deeper, the loop head on the argument. -/
theorem dec_entry (f : Nat) (v : RuntimeValue) (m : MemoryState) :
    runFuncCFG T call (f + 1) decFnNALit #[v] m =
      (runFrom T call decFnNALit.blocks f decTop.ops.toList decTop.term
        (Regs.set (Regs.set (fun _ => none) "x0" v) "o1" v) { m with depth := m.depth + 1 }) >>=
        fun p => .ok (p.2.popFrame m.depth, #[p.1]) := by
  show (runFrom T call decFnNALit.blocks (f + 1) bEntry.ops.toList bEntry.term
    (Regs.set (fun _ => none) "x0" v) { m with depth := m.depth + 1 } >>= _) = _
  simp [runFrom, bEntry, execOps, bk_top, bindInto, bTop, Regs.set]

section top
variable (a : Pointer) (m : MemoryState) (f : Nat) (regs : Regs) (hr : regs "o1" = some (.addr (.val a)))
include hr

/-- On a box, `pg_dec` returns its argument `x0`. -/
theorem decTop_box (h : a.address.toNat % 2 = 1) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    runFrom T call decFnNALit.blocks (f + 2) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  runs [bTop, bk_done, bDone, lowbit_and, h, hr, hx]

/-- From the loop head on an object to the block `obj`. -/
theorem top_obj (h : a.address.toNat % 2 = 0) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val a)) ∧
      runFrom T call decFnNALit.blocks (f + 1) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f bObj.ops.toList bObj.term regs' m := by
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · runs [bTop, bk_obj, bObj, lowbit_and, h, hr]
    rfl
  all_goals simp [regs_set_apply, hr]

variable (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
include h h0

/-- On an object with count 0, `pg_dec` returns `x0`. -/
theorem decTop_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hs : ScalarAt m a.address.toNat 4 0) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    runFrom T call decFnNALit.blocks (f + 3) decTop.ops.toList decTop.term regs m = .ok (x0v, m) := by
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  obtain ⟨regs', hx', ho', hrun⟩ := top_obj (T := T) (call := call) a m (f + 2) regs hr h
  rw [hrun]; rw [hx] at hx'
  runs [bObj, bk_done, bDone, l32, ho', hx']

/-- The decrement: on an object `a` with count `k + 2`, the count becomes `k + 1` and `x0` is returned. -/
theorem decTop_decr {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 2)) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    ∃ m', runFrom T call decFnNALit.blocks (f + 5) decTop.ops.toList decTop.term regs m = .ok (x0v, m') ∧
      ScalarAt m' a.address.toNat 4 (k + 1) ∧ SameOutside m m' a.address.toNat 4 := by
  have hk : k + 2 < 2 ^ 32 := by have := hs.1; simpa using this
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := m) hs h0 (c := k + 1) (by omega)
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  obtain ⟨regs', hx', ho', hrun⟩ := top_obj (T := T) (call := call) a m (f + 4) regs hr h
  rw [hrun]; rw [hx] at hx'
  runs [bObj, bk_chk, bChk, bk_decr, bDecr, bk_done, bDone, l32, ofNat32_succ_ne_zero (k := k + 1) (by omega),
    ofNat32_succ_succ_ne_one hk, ofNat32_sub_one, hst, ho', hx']

/-- From the loop head on an object of count 1 to the block `free`. -/
theorem top_free {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hs : ScalarAt m a.address.toNat 4 1) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val a)) ∧
      runFrom T call decFnNALit.blocks (f + 3) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f bFree.ops.toList bFree.term regs' m := by
  have l32 := llvmLoad_i32_of_scalarAt hs h0 hT
  rw [ptrAt_toNat] at l32
  obtain ⟨regs', hx', ho', hrun⟩ := top_obj (T := T) (call := call) a m (f + 2) regs hr h
  rw [hrun, ← hx']
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · runs [bObj, bk_chk, bChk, bk_free, bFree, l32, ho']
    rfl
  all_goals simp [regs_set_apply, ho']

/-- From the loop head on a constructor object of count 1 to the block `ctor`. -/
theorem top_ctor {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val a)) ∧
      runFrom T call decFnNALit.blocks (f + 4) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f bCtor.ops.toList bCtor.term regs' m := by
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  obtain ⟨regs', hx', ho', hrun⟩ := top_free (call := call) a m (f + 1) regs hr h h0 hT hs
  rw [hrun, ← hx']
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · runs [bFree, bk_ctor, bCtor, l7, tag_ult htl, ho']
    rfl
  all_goals simp [regs_set_apply, ho']

/-- From the loop head on another object of count 1 to the block `nctor`; its tag is in `v14`. -/
theorem top_nctor {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : 245 ≤ t) (ht8 : t < 256) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val a)) ∧
      regs' "v14" = some (.int 64 (.val (BitVec.setWidth 64 (BitVec.ofNat 8 t)))) ∧
      regs' "c15" = some (.int 64 (.val 245#64)) ∧
      runFrom T call decFnNALit.blocks (f + 4) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f bNctor.ops.toList bNctor.term regs' m := by
  have l7 := llvmLoad_i8_of_scalarAt ht (by omega) hT8
  obtain ⟨regs', hx', ho', hrun⟩ := top_free (call := call) a m (f + 1) regs hr h h0 hT hs
  rw [hrun, ← hx']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 5
  · runs [bFree, bk_nctor, bNctor, l7, tag_ge htl ht8, ho']
    rfl
  all_goals simp [regs_set_apply, ho']

/-- A constructor without object fields: `pg_free(a)`, then return `x0`. -/
theorem decTop_free0 {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    (hn : ScalarAt m (a.address.toNat + 6) 1 0) {x0v : RuntimeValue} (hx : regs "x0" = some x0v)
    {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf])) :
    runFrom T call decFnNALit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf) := by
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  obtain ⟨regs', hx', ho', hrun⟩ := top_ctor (call := call) a m (f + 4) regs hr h h0 hT8 hT hs ht htl
  rw [hrun]; rw [hx] at hx'
  runs [bCtor, bk_free0, bFree0, bk_done, bDone, l6, hfree, ho', hx']

/-- A constructor with `n ≥ 1` object fields: the loop `cl` at `k = 0`. -/
theorem decTop_toCl {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    {t : Nat} (ht : ScalarAt m (a.address.toNat + 7) 1 t) (htl : t < 245)
    {n : Nat} (hn : ScalarAt m (a.address.toNat + 6) 1 n) (hn1 : 1 ≤ n) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k27" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v24" = some (.int 64 (.val (BitVec.ofNat 64 (n - 1)))) ∧
      regs' "a25" = some (.addr (.val (ptrAt (a.address.toNat + 8)))) ∧
      runFrom T call decFnNALit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f decCl.ops.toList decCl.term regs' m := by
  have hn256 : n < 256 := by have := hn.1; simpa using this
  have l6 := llvmLoad_i8_of_scalarAt hn (by omega) hT8
  have hn0 : (BitVec.ofNat 64 n == 0#64) = false := by
    rw [beq_eq_false_iff_ne]; intro he
    have := congrArg BitVec.toNat he; simp at this; omega
  obtain ⟨regs', hx', ho', hrun⟩ := top_ctor (call := call) a m (f + 2) regs hr h h0 hT8 hT hs ht htl
  rw [hrun, ← hx', hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · runs [bCtor, bk_fields, bFields, bk_cl, bCl, l6, ofNat8_zext hn256, hn0, ofNat64_sub1 hn1 hn256, ho']
    rfl
  all_goals simp [regs_set_apply, ho']

/-- A closure with `nf` captured arguments: the loop `kl` at `k = 0`. -/
theorem decTop_toKl {sg8 sg16 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (hs : ScalarAt m a.address.toNat 4 1) (ht : ScalarAt m (a.address.toNat + 7) 1 245)
    {nf : Nat} (hn : HalfAt m (a.address.toNat + 18) nf) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k50" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v47" = some (.int 64 (.val (BitVec.ofNat 64 nf))) ∧
      regs' "a48" = some (.addr (.val (ptrAt (a.address.toNat + 24)))) ∧
      runFrom T call decFnNALit.blocks (f + 6) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f decKl.ops.toList decKl.term regs' m := by
  have hnf : nf < 65536 := by have := hn.1; simpa using this
  have l18 := llvmLoad_i16_of_halfAt hn (by omega) hT16
  obtain ⟨regs', hx', ho', h14, h15, hrun⟩ := top_nctor (call := call) a m (f + 2) regs hr h h0 hT8 hT hs ht
    (Nat.le_refl _) (by decide)
  rw [hrun, ← hx', hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · runs [bNctor, bk_clo, bClo, bk_kl, bKl, l18, ofNat16_zext hnf, ho', h14, h15]
    rfl
  all_goals simp [regs_set_apply, ho']

/-- A number object: `pg_free_big(a)`, then return `x0`; a failure of `pg_free_big` is one of the run. -/
theorem decTop_big_run {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    (ht : ScalarAt m (a.address.toNat + 7) 1 250) {x0v : RuntimeValue} (hx : regs "x0" = some x0v) :
    (∀ (mf : MemoryState) (rf : RuntimeValue), call (sym "pg_free_big") #[.addr (.val a)] m = .ok (mf, #[rf]) →
      runFrom T call decFnNALit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .ok (x0v, mf)) ∧
    ∀ op : Option OperationPtr, call (sym "pg_free_big") #[.addr (.val a)] m = .fail op →
      runFrom T call decFnNALit.blocks (f + 8) decTop.ops.toList decTop.term regs m = .fail op := by
  obtain ⟨regs', hx', ho', h14, h15, hrun⟩ := top_nctor (call := call) a m (f + 4) regs hr h h0 hT8 hT hs ht
    (by decide) (by decide)
  rw [hrun]; rw [hx] at hx'
  exact ⟨fun mf rf hf => by runs [bNctor, bk_big, bBig, bk_bigf, bBigf, bk_done, bDone, hf, ho', h14, h15, hx'],
    fun op hf => by runs [bNctor, bk_big, bBig, bk_bigf, bBigf, bk_done, bDone, hf, ho', h14, h15, hx']⟩

/-- **An array with `n` elements**: the loop `al` at `k = 0`. -/
theorem decTop_toAl {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (hs : ScalarAt m a.address.toNat 4 1) (ht : ScalarAt m (a.address.toNat + 7) 1 246)
    {n : Nat} (hn : WordAt m (a.address.toNat + 8) n) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = regs "o1" ∧
      regs' "k67" = some (.int 64 (.val (BitVec.ofNat 64 0))) ∧
      regs' "v64" = some (.int 64 (.val (BitVec.ofNat 64 n))) ∧
      regs' "a65" = some (.addr (.val (ptrAt (a.address.toNat + 24)))) ∧
      runFrom T call decFnNALit.blocks (f + 8) decTop.ops.toList decTop.term regs m =
        runFrom T call decFnNALit.blocks f decAl.ops.toList decAl.term regs' m := by
  have l8 := llvmLoad_ptr_of_wordAt hn (by omega) hTp
  obtain ⟨regs', hx', ho', h14, h15, hrun⟩ := top_nctor (call := call) a m (f + 4) regs hr h h0 hT8 hT hs ht
    (by decide) (by decide)
  rw [hrun, ← hx', hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 6
  · runs [bNctor, bk_big, bBig, bk_arr, bArr, bk_arrf, bArrf, bk_al, bAl, l8, ho', h14, h15]
    rfl
  all_goals simp [regs_set_apply, ho']
  rfl

/-- **A byte array**: `pg_free(a)`, then return `x0`. -/
theorem decTop_byt {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (hs : ScalarAt m a.address.toNat 4 1)
    (ht : ScalarAt m (a.address.toNat + 7) 1 248) {x0v : RuntimeValue} (hx : regs "x0" = some x0v)
    {mf : MemoryState} {rf : RuntimeValue} (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf])) :
    runFrom T call decFnNALit.blocks (f + 10) decTop.ops.toList decTop.term regs m = .ok (x0v, mf) := by
  obtain ⟨regs', hx', ho', h14, h15, hrun⟩ := top_nctor (call := call) a m (f + 6) regs hr h h0 hT8 hT hs ht
    (by decide) (by decide)
  rw [hrun]; rw [hx] at hx'
  runs [bNctor, bk_big, bBig, bk_arr, bArr, bk_byt, bByt, bk_adone, bAdone, bk_done, bDone, hfree, ho', h14, h15, hx']
end top

/-! ## The loops -/

/-- The body of a loop over words: `pg_dec` on the word `k` from `b`, and the next counter. -/
theorem body_run {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {b k w : Nat} (hb0 : b ≠ 0)
    (hb : b < 2 ^ 64) {m : MemoryState} {regs : Regs} (hw : PtrAt m (b + 8 * k) w) {i a c o p r v c1 i1 : String}
    (hi : regs i = some (.int 64 (.val (BitVec.ofNat 64 k)))) (ha : regs a = some (.addr (.val (ptrAt b))))
    (hd : i ∉ [c, o, p, r, v, c1] ∧ a ≠ c ∧ a ≠ o) :
    (∀ op : Option OperationPtr, call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op →
      execOps T call [.const c (.i 64) 8, .binop o "mul" (.i 64) i c, .gepDyn p a o, .load r .ptr p,
        .call v .ptr "pg_dec" [(r, .ptr)], .const c1 (.i 64) 1, .binop i1 "add" (.i 64) i c1] (regs, m) = .fail op) ∧
    ∀ (m' : MemoryState) (x : RuntimeValue),
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[x]) →
      ∃ regs', (∀ s, s ∉ [c, o, p, r, v, c1, i1] → regs' s = regs s) ∧
        regs' i1 = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
        execOps T call [.const c (.i 64) 8, .binop o "mul" (.i 64) i c, .gepDyn p a o, .load r .ptr p,
          .call v .ptr "pg_dec" [(r, .ptr)], .const c1 (.i 64) 1, .binop i1 "add" (.i 64) i c1] (regs, m) =
            .ok (regs', m') := by
  obtain ⟨h1, h2, h3⟩ := hd
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h1
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := h1
  rw [exec_slot hTp hb0 hb hw hi ha n1 h2 h3]
  refine ⟨fun op hop => by runs [hop], fun m' x hok => ⟨?_, ?_, ?_, ?_⟩⟩
  rotate_left 3
  · runs [hok, n1, n2, n3, n4, n5, n6, hi]
    rfl
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs
    simp [regs_set_apply, hs]
  · simp [BitVec.ofNat_add]

/-- **One iteration of a loop over words**, for the head `H` and the body `B` in the blocks `bs`. -/
theorem loop_run {bs : List MBlock} {H B : MBlock} {i n a t c o p r v c1 i1 lh lb lx : String}
    (hH : H =
      { label := lh, args := [(i, .i 64)], ops := #[.icmp t 6 (.i 64) i n], term := .condBr t lb [] lx [] })
    (hB : B =
      { label := lb, args := [],
        ops := #[.const c (.i 64) 8, .binop o "mul" (.i 64) i c, .gepDyn p a o, .load r .ptr p,
          .call v .ptr "pg_dec" [(r, .ptr)], .const c1 (.i 64) 1, .binop i1 "add" (.i 64) i c1],
        term := .br lh [(i1, .i 64)] })
    (h1 : blockOf bs lh = some H) (h2 : blockOf bs lb = some B)
    (hd : i ∉ [c, o, p, r, v, c1] ∧ a ≠ c ∧ a ≠ o) (ht : i ≠ t ∧ a ≠ t)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) {b k L : Nat} (hb0 : b ≠ 0) (hkL : k < L)
    (hb : b + 8 * L < 2 ^ 64) {m : MemoryState} {regs : Regs} {w : Nat} (hw : PtrAt m (b + 8 * k) w)
    (hi : regs i = some (.int 64 (.val (BitVec.ofNat 64 k)))) (hn : regs n = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ha : regs a = some (.addr (.val (ptrAt b)))) (f : Nat) :
    (∀ op : Option OperationPtr, call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .fail op →
      runFrom T call bs (f + 2) H.ops.toList H.term regs m = .fail op) ∧
    ∀ (m' : MemoryState) (x : RuntimeValue),
      call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat w⟩)] m = .ok (m', #[x]) →
      ∃ regs', (∀ s, s ∉ [i, t, c, o, p, r, v, c1, i1] → regs' s = regs s) ∧
        regs' i = some (.int 64 (.val (BitVec.ofNat 64 (k + 1)))) ∧
        runFrom T call bs (f + 2) H.ops.toList H.term regs m = runFrom T call bs f H.ops.toList H.term regs' m' := by
  have hc := ult_word (k := k) (L := L) (by omega) (by omega)
  have henter : ∃ regs₁, (∀ s, s ≠ t → regs₁ s = regs s) ∧ runFrom T call bs (f + 2) H.ops.toList H.term regs m =
      runFrom T call bs (f + 1) B.ops.toList B.term regs₁ m := by
    refine ⟨?_, ?_, ?_⟩
    rotate_left 2
    · rw [hH, runFrom]
      simp [execOps, execOp, Regs.int, hi, hn, LLVM.IntPred.fromNat, LLVM.Int.icmp, LLVM.IntPred.eval,
        Id.run, hc, hkL, h2, hB, bindInto]
      rfl
    · intro s hs; simp [regs_set_apply, hs]
  obtain ⟨regs₁, hs₁, hrun⟩ := henter
  obtain ⟨b1, b2⟩ := body_run (call := call) hTp hb0 (by omega) hw (i1 := i1) ((hs₁ i ht.1).trans hi)
    ((hs₁ a ht.2).trans ha) hd
  have hBo : B.ops.toList = [.const c (.i 64) 8, .binop o "mul" (.i 64) i c, .gepDyn p a o, .load r .ptr p,
        .call v .ptr "pg_dec" [(r, .ptr)], .const c1 (.i 64) 1, .binop i1 "add" (.i 64) i c1] := by rw [hB]
  have hBt : B.term = .br lh [(i1, .i 64)] := by rw [hB]
  have hHa : H.args = [(i, .i 64)] := by rw [hH]
  rw [hrun, hBo, hBt]
  refine ⟨fun op hop => by rw [runFrom, b1 op hop]; rfl, fun m' x hok => ?_⟩
  obtain ⟨regs₂, hs₂, hk₂, hex⟩ := b2 m' x hok
  refine ⟨regs₂.set i (.int 64 (.val (BitVec.ofNat 64 (k + 1)))), fun s hs => ?_, by simp, ?_⟩
  · simp only [List.mem_cons, not_or] at hs
    rw [regs_set_apply, ite_eq_right hs.1, hs₂ s (by simp only [List.mem_cons, not_or]; exact hs.2.2), hs₁ s hs.2.1]
  · rw [runFrom, hex]
    simp [h1, hk₂, hHa, bindInto]

/-- The exit of the loop `cl`: the last field `w` is read, `pg_free(a)`, then the loop head on `w`. -/
theorem decCl_exit {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    (b L : Nat) (hb0 : b ≠ 0) (hb : b + 8 * (L + 1) < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs) {w : Nat}
    (hw : PtrAt m (b + 8 * L) w) {a : Pointer} {mf : MemoryState} {rf : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]))
    (hi : regs "k27" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hn : regs "v24" = some (.int 64 (.val (BitVec.ofNat 64 L)))) (ha : regs "a25" = some (.addr (.val (ptrAt b))))
    (ho1 : regs "o1" = some (.addr (.val a))) :
    ∃ regs', regs' "x0" = regs "x0" ∧ regs' "o1" = some (.addr (.val ⟨UInt64.ofNat w⟩)) ∧
      runFrom T call decFnNALit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
        runFrom T call decFnNALit.blocks f decTop.ops.toList decTop.term regs' mf := by
  have hc := ult_word (k := L) (L := L) (by omega) (by omega)
  have h1 : runFrom T call decFnNALit.blocks (f + 2) decCl.ops.toList decCl.term regs m =
      runFrom T call decFnNALit.blocks (f + 1) bClast.ops.toList bClast.term (regs.set "v28" (.int 1 (.val 0#1))) m := by
    runs [bCl, bk_clast, hi, hn, hc, show bClast.args = [] from rfl]
  rw [h1, show bClast.ops.toList = [.const "c36" (.i 64) 8, .binop "v37" "mul" (.i 64) "v24" "c36",
    .gepDyn "a38" "a25" "v37", .load "v39" .ptr "a38", .call "v40" .ptr "pg_free" [("o1", .ptr)]] from rfl,
    show bClast.term = .br "top" [("v39", .ptr)] from rfl, runFrom,
    exec_slot hTp hb0 (by omega) hw (by simpa [regs_set_apply] using hn) (by simpa [regs_set_apply] using ha)
      (by decide) (by decide) (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left 3
  · simp [execOps, execOp, regs_set_apply, ho1, hfree, bk_top, bTop, bindInto]
    rfl
  all_goals simp [regs_set_apply]

/-- The exit of the loop `kl`: `pg_free(a)`, then return `x0`. -/
theorem decKl_exit (L : Nat) (hL : L < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf x0v : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]))
    (hk : regs "k50" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv : regs "v47" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ho1 : regs "o1" = some (.addr (.val a))) (hx : regs "x0" = some x0v) :
    runFrom T call decFnNALit.blocks (f + 3) decKl.ops.toList decKl.term regs m = .ok (x0v, mf) := by
  runs [bKl, bk_kdone, bKdone, bk_done, bDone, hk, hv, ult_word hL hL, ho1, hfree, hx]

/-- The exit of the loop `al`: `pg_free(a)`, then return `x0`. -/
theorem decAl_exit (L : Nat) (hL : L < 2 ^ 64) (m : MemoryState) (f : Nat) (regs : Regs)
    {a : Pointer} {mf : MemoryState} {rf x0v : RuntimeValue}
    (hfree : call (sym "pg_free") #[.addr (.val a)] m = .ok (mf, #[rf]))
    (hk : regs "k67" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (hv : regs "v64" = some (.int 64 (.val (BitVec.ofNat 64 L))))
    (ho1 : regs "o1" = some (.addr (.val a))) (hx : regs "x0" = some x0v) :
    runFrom T call decFnNALit.blocks (f + 3) decAl.ops.toList decAl.term regs m = .ok (x0v, mf) := by
  runs [bAl, bk_adone, bAdone, bk_done, bDone, hk, hv, ult_word hL hL, ho1, hfree, hx]

end PureVeir.Proof.RcMain.Free.NA
