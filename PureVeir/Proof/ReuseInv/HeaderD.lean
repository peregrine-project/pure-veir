module

public import PureVeir.Proof.ReuseInv.HeaderM
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.Emit
public import PureVeir.Proof.ReuseInv.ReuseD
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Proof.RcBorrow.RenRun
import all Init.Data.Repr

/-!
# The reuse of an object with the check of the header

`reuseLitDH t n`: the reuse `reuseLitD t n` that takes the memory of the object only if its count is `1` and its header
states `n` fields. `reuseLitDH_run`: on an object its run is that of `reuseLitD`, whose count is compared with `1` if the
sizes agree, and with `0` if they do not. `reuseLitDH_box`: on a box it allocates, as `reuseLit`. `reuseFnD_eq`: the emitter
`reuseFnD` (route option `rrd`) returns `reuseLitDH t n` for every shape; `reuseFnD_callSpecV`: its call specification.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Ren

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **The emitted reuse that releases the old fields, with the check of the header.** -/
def reuseLitDH (t n : Nat) : MFunc :=
  { reuseLitD t n with
    blocks := (reuseLitD t n).blocks.map fun b =>
      if b.label = "chk" then
        { b with ops := (hdrOps n).toArray, term := MTerm.condBr "k9" "inplace" [] "decf" [] } else b }

/-- The registers of the check. -/
def chkK : List String := ["k1", "k2", "k3", "k5", "k6", "k7", "k8", "k9"]

theorem out_chk {t : String} (h : t.toList.head? ≠ some 'k') : t ∉ chkK := by
  have h' : ∀ s, s.toList.head? = some 'k' → t ≠ s := fun s hs e => h (e ▸ hs)
  simp only [chkK, List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact h' _ (by decide)

theorem out_x (i : Nat) : s!"x{i}" ∉ chkK := out_chk (by show some 'x' ≠ _; decide)
theorem out_a (i : Nat) : s!"a{i}" ∉ chkK := out_chk (by show some 'a' ≠ _; decide)
theorem out_v (i : Nat) : s!"v{i}" ∉ chkK := out_chk (by show some 'v' ≠ _; decide)
theorem out_c (i : Nat) : s!"c{i}" ∉ chkK := out_chk (by show some 'c' ≠ _; decide)
theorem out_o (i : Nat) : s!"o{i}" ∉ chkK := out_chk (by show some 'o' ≠ _; decide)
theorem out_k4 : s!"k{4}" ∉ chkK := by
  rw [show s!"k{4}" = "k4" by simp only [toString]; rfl]; decide

theorem out_rmOps (f : String) (b : Bool) (M : Nat) : ∀ (ks : List Nat) (c : Nat),
    (rmOps f b M ks c).all (gdOp id (outK chkK)) = true
  | [], _ => rfl
  | k :: ks, c => by
    simp only [rmOps]
    split
    · simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, gdOp, opReads, opWrites,
        Option.all_some, List.map_cons, List.map_nil, gd_outK]
      have hx : "x0" ∉ chkK := by decide
      exact ⟨⟨⟨hx, out_a c⟩, ⟨out_a c, out_v _⟩, out_v _, out_v _⟩, out_rmOps f b M ks _⟩
    · exact out_rmOps f b M ks c

theorem out_fill {o : String} (ho : o ∉ chkK) (c j n : Nat) (hw : Int) :
    (reuseFill o c j n hw).all (gdOp id (outK chkK)) = true := by
  simp only [reuseFill, reuseStoreOps, List.all_cons, List.all_flatMap, List.all_nil, Bool.and_true, Bool.and_eq_true, gdOp,
    opReads, opWrites, Option.all_some, Option.all_none, gd_outK, List.all_eq_true, true_and]
  exact ⟨out_c c, ⟨out_c c, ho⟩, fun k _ => ⟨⟨ho, out_a _⟩, out_x _, out_a _⟩⟩

/-- The blocks after the check are those of `reuseLitD`, and they use no register of the check. -/
theorem reuseDH_blocks (t n : Nat) (q : Int) : ∀ l, l = "inplace" ∨ l = "decf" ∨ l = "fresh" →
    blockOf (reuseLitDH t n).blocks l = blockOf (reuseLitD t n q).blocks l ∧
      ∀ b, blockOf (reuseLitD t n q).blocks l = some b → gdB id (outK chkK) b = true ∧
        ∀ t ∈ termTargets b.term, t = "inplace" ∨ t = "decf" ∨ t = "fresh" := by
  rintro l (rfl | rfl | rfl)
  · simp only [reuseLitDH, reuseLitD, blockOf, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true, List.find?,
      String.reduceBEq, Option.some.injEq, true_and]
    rintro b rfl
    refine ⟨?_, fun t ht => by cases ht⟩
    simp only [gdB, List.all_nil, List.all_append, List.all_cons, Bool.and_eq_true, Bool.true_and, Bool.and_true, termReads,
      gd_outK]
    exact ⟨⟨out_rmOps _ _ _ _ _, out_fill (out_x 0) _ _ _ _⟩, out_x 0⟩
  · simp only [reuseLitDH, reuseLitD, blockOf, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true, List.find?,
      String.reduceBEq, Option.some.injEq, true_and]
    rintro b rfl
    refine ⟨?_, fun t ht => .inr (.inr (by simpa [termTargets] using ht))⟩
    simp only [gdB, List.all_nil, List.all_cons, Bool.and_eq_true, Bool.true_and, Bool.and_true, gdOp, opReads, opWrites,
      Option.all_some, List.map_cons, List.map_nil, termReads, gd_outK]
    exact ⟨out_x 0, out_k4⟩
  · simp only [reuseLitDH, reuseLitD, blockOf, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true, List.find?,
      String.reduceBEq, Option.some.injEq, true_and]
    rintro b rfl
    refine ⟨?_, fun t ht => by cases ht⟩
    simp only [gdB, List.all_nil, List.all_cons, Bool.and_eq_true, Bool.true_and, Bool.and_true, gdOp, opReads, opWrites,
      Option.all_some, List.map_cons, List.map_nil, termReads, gd_outK]
    exact ⟨⟨out_c _, ⟨out_c _, out_o _⟩, out_fill (out_o _) _ _ _ _⟩, out_o _⟩

/-- **The run on an object** with the count `c` and `s` fields. -/
theorem reuseLitDH_run {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (t : Nat) {n : Nat} (hn : n < 256) {a c s : Nat}
    (ha : a + 8 < 2 ^ 64) (h0 : a ≠ 0) (heven : a % 2 = 0) (m : MemoryState) (hc : ScalarAt m a 4 c)
    (hs : ScalarAt m (a + 6) 1 s) (hc0 : c ≠ 0) (ys : List Pointer) (hyn : ys.length = n) (f : Nat) :
    SameRun (runFuncCFG T call (f + 3) (reuseLitDH t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m)
      (runFuncCFG T call (f + 3) (reuseLitD t n (if s = n then 1 else 0))
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)).toArray) m) := by
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hyn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  obtain ⟨regsE, hE, hv4, hkeepE⟩ := reuse_entry (T := T) (call := call) n regs heven (by omega) hx0
    { m with depth := m.depth + 1 }
  have hxE : regsE s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat a⟩)) := by
    rw [hkeepE _ (fun i => Ne.symm (v_ne_x _ _)) (fun i => Ne.symm (c_ne_x _ _))]; exact hx0
  obtain ⟨regsK, hK, h9, hkK⟩ := hdr_chk (call := call) hT8 hT regsE ha h0 (by rw [← x0_str]; exact hxE) m hc hs hn
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 by omega)
  have hL := load_depth_i32' hT (a := ⟨UInt64.ofNat a⟩) (m := m) (w := c)
    (by rw [hP]; exact h0) (by rw [hP]; exact hc)
  have hc32 : c < 2 ^ 32 := by have := hc.1; simpa using this
  let q : Nat := if s = n then 1 else 0
  have hq : ((if s = n then 1 else 0 : Int)) = (q : Nat) := by simp only [q]; split <;> rfl
  have hq2 : q < 2 ^ 32 := by simp only [q]; split <;> decide
  have hcq : c = q ↔ c = 1 ∧ s = n := by
    simp only [q]; split
    · rename_i h; simp [h]
    · rename_i h; simp [h, hc0]
  rw [hq]
  let regsG : Regs := ((regsE.set "k1" (.int 32 (.val (BitVec.ofNat 32 c)))).set "k2"
    (.int 32 (.val (BitVec.ofNat 32 q)))).set "k3" (.int 1 (.val (if c = 1 ∧ s = n then 1#1 else 0#1)))
  have hG : execOps T call (reuseChkOps (q : Nat)) (regsE, ({ m with depth := m.depth + 1 } : MemoryState)) =
        .ok (regsG, { m with depth := m.depth + 1 }) := by
    have hpr : LLVM.IntPred.fromNat 0 = some LLVM.IntPred.eq := rfl
    have h2 : BitVec.ofInt 32 (q : Nat) = BitVec.ofNat 32 q := BitVec.ofInt_natCast _ _
    simp only [reuseChkOps, k1_str, k2_str, k3_str, execOps_cons, execOps_nil, execOp, hxE, hL, Interp.bind_ok,
      Interp.pure_eq, Regs.int, regs_set_apply, String.reduceEq, ↓reduceIte, ↓reduceDIte, hpr, h2, icmp_eq_val,
      bvOfNat_iff hc32 hq2, hcq, regsG]
  have hag : ∀ t, t ∉ chkK → regsK t = regsG t := fun t ht => by
    rw [hkK t ht]
    simp only [chkK, List.mem_cons, List.not_mem_nil, or_false, not_or] at ht
    simp only [regsG, regs_set_apply, ht, ite_false]
  have h01 : ((0#1 : BitVec 1) = 1) = False := by decide
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  have eH : runFuncCFG T call (f + 3) (reuseLitDH t n) vs.toArray m =
      (jmp T call (reuseLitDH t n).blocks (f + 1) (if c = 1 ∧ s = n then "inplace" else "decf") [] regsK
        { m with depth := m.depth + 1 } >>= fun r => .ok (r.2.popFrame m.depth, #[r.1])) := by
    have hbk : blockOf (reuseLitDH t n).blocks "chk" =
        some ⟨"chk", [], (hdrOps n).toArray, MTerm.condBr "k9" "inplace" [] "decf" []⟩ := by
      simp only [reuseLitDH, reuseLitD, blockOf, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true, List.find?,
        String.reduceBEq]
    simp only [runFuncCFG]
    simp only [reuseLitDH, reuseLitD, List.map_cons, String.reduceEq, ite_false]
    rw [hb]
    show (runFrom T call (reuseLitDH t n).blocks (f + 2 + 1) _ _ regs { m with depth := m.depth + 1 } >>= _) = _
    rw [runFrom_jmp]
    show ((execOps T call [_, _, _, _] _ >>= _) >>= _) = _
    rw [hE]
    simp only [Interp.bind_ok, termExit, hv4, h01, ite_false]
    congr 1
    show jmp T call _ (f + 1 + 1) "chk" [] regsE _ = _
    unfold jmp
    rw [hbk]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    rw [runFrom_jmp, hK]
    simp only [Interp.bind_ok, termExit, h9]
    by_cases h : c = 1 ∧ s = n
    · simp only [h, and_self, ite_true, h11]; rfl
    · simp only [h, ite_false, h01]; rfl
  have eG : runFuncCFG T call (f + 3) (reuseLitD t n (q : Nat)) vs.toArray m =
      (jmp T call (reuseLitD t n (q : Nat)).blocks (f + 1) (if c = 1 ∧ s = n then "inplace" else "decf") [] regsG
        { m with depth := m.depth + 1 } >>= fun r => .ok (r.2.popFrame m.depth, #[r.1])) := by
    have hbk : blockOf (reuseLitD t n (q : Nat)).blocks "chk" =
        some ⟨"chk", [], (reuseChkOps (q : Nat)).toArray, MTerm.condBr "k3" "inplace" [] "decf" []⟩ := by
      simp only [reuseLitD, blockOf, List.find?, String.reduceBEq, k3_str]
    simp only [runFuncCFG]
    simp only [reuseLitD]
    rw [hb]
    show (runFrom T call (reuseLitD t n (q : Nat)).blocks (f + 2 + 1) _ _ regs { m with depth := m.depth + 1 } >>= _) = _
    rw [runFrom_jmp]
    show ((execOps T call [_, _, _, _] _ >>= _) >>= _) = _
    rw [hE]
    simp only [Interp.bind_ok, termExit, hv4, h01, ite_false]
    congr 1
    show jmp T call _ (f + 1 + 1) "chk" [] regsE _ = _
    unfold jmp
    rw [hbk]
    simp only [List.mapM_nil, Option.pure_def, bindInto]
    rw [runFrom_jmp, hG]
    simp only [Interp.bind_ok, termExit, regsG, regs_set_apply, ↓reduceIte]
    by_cases h : c = 1 ∧ s = n
    · simp only [h, and_self, ite_true, h11]; rfl
    · simp only [h, ite_false, h01]; rfl
  show SameRun (runFuncCFG T call (f + 3) (reuseLitDH t n) vs.toArray m) (runFuncCFG T call (f + 3) _ vs.toArray m)
  rw [eH, eG]
  exact (jmp_out (reuseDH_blocks t n _) (f + 1) (by split <;> simp) hag _).bind _

/-- **The run on a box** is that of the reuse of a token that is a box: a new object. -/
theorem reuseLitDH_box (t n : Nat) {w : Nat} (ys : List Pointer) (hn : ys.length = n) (hodd : w % 2 = 1)
    (hw : w < 2 ^ 64) (m : MemoryState) (f : Nat) :
    runFuncCFG T call (f + 2) (reuseLitDH t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m =
      runFuncCFG T call (f + 2) (reuseLit t n)
        ((RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)).toArray) m := by
  let vs : List RuntimeValue := RuntimeValue.addr (.val ⟨UInt64.ofNat w⟩) :: ys.map fun q => .addr (.val q)
  have hlen : vs.length = n + 1 := by simp [vs, hn]
  obtain ⟨regs, hb, hget, -⟩ := bindArgs_xs vs 0
  rw [hlen] at hb
  have hx0 : regs s!"x{0}" = some (.addr (.val ⟨UInt64.ofNat w⟩)) := by
    have := hget 0 (by omega); simpa [vs] using this
  obtain ⟨regsE, hE, hv4, -⟩ := reuse_entry_odd (T := T) (call := call) n regs hodd hw hx0
    { m with depth := m.depth + 1 }
  have h11 : ((1#1 : BitVec 1) = 1) = True := by decide
  have hbk : blockOf (reuseLitDH t n).blocks "fresh" =
      some ⟨"fresh", [], (freshOps t n).toArray, .ret (s!"o{2 * n + 7}", MTy.ptr)⟩ := by
    simp only [reuseLitDH, reuseLitD, freshOps, blockOf, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true,
      List.find?, String.reduceBEq]
  have hbk' : blockOf (reuseLit t n).blocks "fresh" =
      some ⟨"fresh", [], (freshOps t n).toArray, .ret (s!"o{2 * n + 7}", MTy.ptr)⟩ := by
    simp only [reuseLit, freshOps, blockOf, List.find?, String.reduceBEq]
  show runFuncCFG T call (f + 2) (reuseLitDH t n) vs.toArray m = runFuncCFG T call (f + 2) (reuseLit t n) vs.toArray m
  conv => lhs; simp only [runFuncCFG]
  simp only [reuseLitDH, reuseLitD, List.map_cons, String.reduceEq, ite_false]
  rw [hb]
  show (runFrom T call (reuseLitDH t n).blocks (f + 1 + 1) _ _ regs { m with depth := m.depth + 1 } >>= _) = _
  rw [runFrom_jmp]
  show ((execOps T call [_, _, _, _] _ >>= _) >>= _) = _
  rw [hE]
  simp only [Interp.bind_ok, termExit, hv4, h11, ite_true]
  have hR : runFuncCFG T call (f + 2) (reuseLit t n) vs.toArray m =
      (jmp T call (reuseLit t n).blocks (f + 1) "fresh" [] regsE { m with depth := m.depth + 1 } >>= fun r =>
        .ok (r.2.popFrame m.depth, #[r.1])) := by
    simp only [runFuncCFG]
    simp only [reuseLit]
    rw [hb]
    show (runFrom T call (reuseLit t n).blocks (f + 1 + 1) _ _ regs { m with depth := m.depth + 1 } >>= _) = _
    rw [runFrom_jmp]
    show ((execOps T call [_, _, _, _] _ >>= _) >>= _) = _
    rw [hE]
    simp only [Interp.bind_ok, termExit, hv4, h11, ite_true]
    rfl
  rw [hR]
  unfold jmp
  rw [hbk, hbk']
  simp only [List.mapM_nil, Option.pure_def, bindInto]
  rw [runFrom_jmp, runFrom_jmp]
  cases execOps T call (freshOps t n).toArray.toList (regsE, { m with depth := m.depth + 1 }) with
  | ub o => rfl
  | fail o => rfl
  | ok s =>
    simp only [Interp.bind_ok, termExit]
    cases s.1 s!"o{2 * n + 7}" <;> rfl

/-! ## The emitted function -/

/-- **The emitted reuse that releases the old fields is `reuseLitDH`**, for every tag and number of fields. -/
theorem reuseFnD_eq (P : PureVeir.Impure.IProg) (t n : Nat) : reuseFnD P t n = .ok (reuseLitDH t n) := by
  unfold reuseFnD runFn
  simp -implicitDefEqProofs only [ReaderT.run_bind, StateT.run_bind, g_fresh_run, g_emit_run, g_constI_run,
    g_terminate_run, g_startBlock_run, except_ok_bind, g_mapM_fresh_run, loop_fill_run,
    List.length_range, g_modifyOps_run]
  simp -implicitDefEqProofs only [Nat.reduceAdd, x0_str, ReaderT.run_pure, StateT.run_pure, zipIdx_xs0, fill_fold0]
  simp -implicitDefEqProofs only [pure, Except.pure, except_ok_bind]
  have e7 : 1 + n + 1 + 1 + 1 + 1 + 1 + n = 2 * n + 6 := by omega
  have e6 : 1 + n + 1 + 1 + 1 + 1 + 1 = n + 6 := by omega
  have e5 : 1 + n + 1 + 1 + 1 + 1 = n + 5 := by omega
  have e4 : 1 + n + 1 + 1 + 1 = n + 4 := by omega
  have e3 : 1 + n + 1 + 1 = n + 3 := by omega
  have e2 : 1 + n + 1 = n + 2 := by omega
  have e1 : 1 + n = n + 1 := by omega
  have f3 : 2 * n + 6 + 1 + 1 + 1 = 2 * n + 9 := by omega
  have f2 : 2 * n + 6 + 1 + 1 = 2 * n + 8 := by omega
  have f1 : 2 * n + 6 + 1 = 2 * n + 7 := by omega
  simp only [e7]
  simp only [e6]
  simp only [e5]
  simp only [e4]
  simp only [e3]
  simp only [e2]
  simp only [e1]
  simp only [f3]
  simp only [f2]
  simp only [f1]
  simp only [decFieldsOps_eq, push_mid]
  simp only [reuseLitDH, reuseLitD, List.map_cons, List.map_nil, String.reduceEq, ite_false, ite_true, reuseFill, reuseHW,
    x0_str, k4_str, Except.ok.injEq, MFunc.mk.injEq, true_and, push_append4, List.map_map, Array.empty_append,
    ← List.range_eq_range']
  refine ⟨by simp only [Function.comp_def]; rw [List.map_const', List.length_range], ?_⟩
  -- the blocks are compared one at a time, each in its own declaration for the kernel
  refine List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_, List.cons_eq_cons.2 ⟨?_,
    List.cons_eq_cons.2 ⟨?_, rfl⟩⟩⟩⟩⟩
  all_goals as_aux_lemma => rfl

/-- **The function that `reuseFnD` emits is a callee of `CallSpecCV`.** -/
theorem reuseFnD_callSpecV {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {Pg P : IProg} {ci : Lean.Compiler.LCNF.CtorInfo} {n fr : Nat} {fn : MFunc}
    (hfn : reuseFnD P ci.cidx n = .ok fn)
    (hre : ∀ args m, call (sym (mangle (nameStr (RCB.reuseName ci.cidx n)))) args m =
      runFuncCFG T call (fr + 4) fn args m)
    (hdecl : ∀ (v0 : IVal) (vs : List IVal), vs.length = n →
      ∃ kn, callDecl Pg kn (RCB.reuseName ci.cidx n) (v0 :: vs) = .ok (.ctor ci vs []))
    (hn : 0 < n) (hn256 : n < 256) (hci : ci.cidx < 245) (hcn : ci.size = n) (hus : ci.usize = 0)
    (hss : ci.ssize = 0) :
    CallSpecCV R Pg call (RCB.reuseName ci.cidx n) (n + 1) (fun _ => 0)
      (fun vs => ∃ (ci0 : Lean.Compiler.LCNF.CtorInfo) (os vs' : List IVal), vs = .ctor ci0 os [] :: vs' ∧
        ci0.size = n ∧ ci0.cidx < 245 ∧ RCVals vs') := by
  rw [reuseFnD_eq] at hfn
  cases hfn
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv _ hvl hlen hrel has hch hcl hbud hpre => ?_⟩
  rw [hre]
  have h := reuseLitD_runSpecV hT8 hT hT16 hTp fi hdec hfree hcall fr hdecl hn hn256 hci hcn hus hss
    U G as Tx vs k m m₀ D hv hinv hvl hlen hrel has hch hcl hbud hpre
  obtain ⟨ci0, os, vs', rfl, hcn0, hci0, -⟩ := hpre
  cases as with
  | nil => simp at hlen
  | cons a as' =>
  have hrel0 : RObj R m₀ (.ctor ci0 os []) a := hrel 0 (by simp) (by simp)
  obtain ⟨g, hgG, rfl, hc, hwl, -⟩ := ctor_shape hv hch hcl (by omega) hci0 List.mem_cons_self hrel0
  have hrun := reuseLitDH_run (call := call) hT8 hT ci.cidx hn256 (by have := hc.lt; omega) hc.ne0 hc.even m
    (hc.obj.scalarAt (Nat.le_refl _) (by have := hc.size; omega) hc.count) hc.sizeAt
    (by rw [List.cons_append, refs_cons_self]; omega) (as'.map fun b => ⟨UInt64.ofNat b⟩) (by simpa using hlen) (fr + 1)
  rw [if_pos (hwl.trans hcn0), List.map_map] at hrun
  exact hrun.okOrFail h

end PureVeir.Proof
