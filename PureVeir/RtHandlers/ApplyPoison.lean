module

public import PureVeir.Proof.SimCfgCases.CompleteCheck
public import PureVeir.Proof.ApplyAgree
public import PureVeir.Proof.ShapesA
public import PureVeir.Proof.NoUB
public import PureVeir.Proof.Memcpy
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic

/-!
# The converse link of `pg_apply_1` at a poison argument

The allocator-split development's completeness hypotheses `CompleteHyp M T fns` contain the converse link of
`pg_apply_1` (`CompleteHyp.apply`): a result of VeIR's run of the module's `pg_apply_1` (with an
oracle below VeIR's whose results the model reaches) is a result of the Lean-runtime model
`applyOneFn` at some fuel. The guard at `pg_apply_1` (`KnotG`) asks only that the globals be well
formed. The Lean-runtime model fails unless both arguments are pointers that are not poison
(`applyOneFn_poison`), while VeIR's run of the emitted `pg_apply_1` (`applyFnLit`) stores its
second argument into the new closure and returns, also when that argument is a poison pointer
(VeIR's `llvmStore` of `.addr .poison` writes poison bytes).

* `applyOneFn_poison`: the model fails on a poison second argument, at every oracle;
* `not_completeHyp_of_poisonRun`: for a module whose `pg_apply_1` has the shapes of `applyFnLit`
  (`funcShapedA`, part of E2E-NAT's module check) and in which `pg_apply_1` is not among the
  model's functions, `CompleteHyp M T fns` is false as soon as the model of `applyFnLit` (the
  control-flow graph of the emitted function, with VeIR's masked oracle) returns on a closure and a
  poison pointer from a memory with well-formed globals: VeIR's run returns there
  (`funcLinkMask_of_shapedA`), and `CompleteHyp.apply` at VeIR's own oracle (which reaches its
  results by `reachOk_knot_of_hyp`) would make the model return;
* `runFuncCFG_poison`, `closureMem_exists`, `poisonRun_exists`: such a memory exists: VeIR's empty
  memory with one heap object of 24 bytes at `65536`, of arity 2 without fixed arguments, and no
  globals; the model of `applyFnLit` allocates the new closure, copies the 24 bytes, stores the
  number of fixed arguments and the poison pointer, and returns;
* `not_completeHyp`: hence `CompleteHyp0 M T fns` is false for every module with these shapes whose
  `pg_apply_1` is not among the model's functions (the hypothesis `pg_alloc = pgAlloc` comes from
  `CompleteHyp` itself).

Since the handler development the knot and `CompleteHyp.apply` use the repaired model `applyOneFnP`,
which takes the second argument as VeIR's `pg_apply_1` does; the structure refuted here is
`CompleteHyp0`, `CompleteHyp` with the allocator-split development's field `ApplyRev0` (the Lean-runtime `applyOneFn`).
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean.Order

variable {vctx : WfIRContext OpCode}

/-- **The Lean-runtime model of `pg_apply_1` fails on a poison second argument.** -/
theorem applyOneFn_poison (call : CallOracle) (ty16 tyPtr : TypeAttr) (c : Pointer)
    (m : MemoryState) :
    applyOneFn call ty16 tyPtr #[.addr (.val c), .addr .poison] m = .fail none := by
  simp [applyOneFn]

set_option maxRecDepth 200000 in
/-- **The model of the emitted `pg_apply_1` on a poison second argument**, in the branch of a
partial application (`nf + 1 < ar`): the run stores the poison pointer into the new closure and
returns it (the memory facts as in `applyOneFn_runs_lit`, with the store of `.addr .poison`). -/
theorem runFuncCFG_poison {M : ModuleEnv vctx} {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m)
    (c : Pointer) (m : MemoryState) {ar nf : BitVec 16} {m1 m2 m3 m4 : MemoryState} {d : Pointer}
    (hl1 : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad
      (ptrAt (c.address.toNat + cloArityOff)) (T (.i 16)) = .ok (.int 16 (.val ar)))
    (hl2 : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad
      (ptrAt (c.address.toNat + cloNumFixedOff)) (T (.i 16)) = .ok (.int 16 (.val nf)))
    (hcase : nf.toNat + 1 < ar.toNat)
    (ha : ({ m with depth := m.depth + 1 } : MemoryState).alloc
      (UInt64.ofNat (cloObjOff nf.toNat + 8)) none = .ok (m1, d))
    (hm : m1.memcpy d c (cloObjOff nf.toNat) = .ok m2)
    (hs3 : m2.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + 1)))) = .ok m3)
    (hs4 : m3.llvmStore (ptrAt (d.address.toNat + cloObjOff nf.toNat)) (.addr .poison) = .ok m4) :
    runFuncCFG T (maskOracle M T tyPtrAll) 2 applyFnLit #[.addr (.val c), .addr .poison] m =
      .ok (m4.popFrame m.depth, #[.addr (.val d)]) := by
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map]
  simp only [cloArityOff, cloNumFixedOff] at hl1 hl2
  simp [runFrom, execOps, execOp, regs_set_apply, gepSem_lit, Interp.bind_ok, hl1, hl2, castSem,
    binopSem, Regs.int, LLVM.Int.zext, LLVM.Int.add, LLVM.Int.mul, LLVM.Int.icmp,
    LLVM.IntPred.fromNat, blockOf, bindInto, Id.run, LLVM.IntPred.eval, ult_cond]
  simp only [hcase, ite_true]
  have hpa := mask_alloc hT halloc (BitVec.setWidth 64 nf * 8#64 + 24#64 + 8#64) _ m1 d
    (by rw [size_partial]; exact ha)
  have hnf := nf.isLt
  have hne' : ¬ (cloObjOff nf.toNat = 0) := by simp [cloObjOff]
  simp only [cloNumFixedOff] at hs3
  simp only [hpa, Interp.bind_ok, regs_set_apply, String.reduceEq, ↓reduceIte, len_partial, hne',
    hm, LLVM.Int.trunc, Id.run, trunc_partial, gepSem_lit, hs3, toInt_partial, hs4, Bool.false_and,
    Bool.false_eq_true, ↓reduceDIte, Nat.reduceLT, and_self, ofInt_add_addr]

/-- A store of a pointer value, also a poison one, into a live object. -/
theorem llvmStore_addr_ok {m : MemoryState} {a : Nat} (h : LiveHolds m a 8) (h0 : a ≠ 0)
    (q : LLVM.Ptr) : ∃ m', m.llvmStore (ptrAt a) (.addr q) = .ok m' := by
  unfold MemoryState.llvmStore
  simp only [ptrAt_ne_null (by have := h.lt; omega) h0, ite_false, MemoryState.storeByte64]
  apply store_ok_of_check
  rw [uint64_toByteArrayLE_size]
  exact h.checkAccess (by decide)

/-- The memory with one closure object: VeIR's empty memory and a heap object of 24 bytes at
`65536` whose arity (at offset 16) is `2` and whose number of fixed arguments (at offset 18) is
`0`, without globals. -/
theorem closureMem_exists {T : MTy → TypeAttr} {sg : IntegerType.Signedness}
    (h16 : (T (.i 16)).val = .integerType ⟨16, sg⟩) :
    ∃ mC : MemoryState, mC.globals = {} ∧ mC.heapLimit = 2 ^ 64 ∧
      mC.objects = #[{ base := 0, size := 0 }, { base := 65536, size := 24, frame := none }] ∧
      mC.llvmLoad (ptrAt (65536 + cloArityOff)) (T (.i 16)) = .ok (.int 16 (.val 2#16)) ∧
      mC.llvmLoad (ptrAt (65536 + cloNumFixedOff)) (T (.i 16)) = .ok (.int 16 (.val 0#16)) := by
  have hA : MemoryState.empty.alloc (UInt64.ofNat 24) none =
      .ok ({ MemoryState.empty with
        objects := #[{ base := 0, size := 0 }, { base := 65536, size := 24, frame := none }] },
        ⟨65536⟩) := by rfl
  generalize hmA : ({ MemoryState.empty with
    objects := #[{ base := 0, size := 0 }, { base := 65536, size := 24, frame := none }] } :
      MemoryState) = mA at hA
  have hoA : mA.objects = #[{ base := 0, size := 0 }, { base := 65536, size := 24, frame := none }] := by
    rw [← hmA]
  have hLA : ∀ a n, 65536 ≤ a → a + n ≤ 65536 + 24 → LiveHolds mA a n := by
    intro a n h1 h2
    refine ⟨{ base := 65536, size := 24, frame := none }, by rw [hoA]; simp, rfl, ?_, ?_, ?_⟩
    all_goals simp only [UInt64.reduceToNat]; omega
  obtain ⟨mB, hB⟩ := llvmStore_i16_ok (hLA (65536 + 16) 2 (by omega) (by omega)) (by omega) 2#16
  have hoB := MemoryState.llvmStore_objects hB
  obtain ⟨mC, hC⟩ := llvmStore_i16_ok ((hLA (65536 + 18) 2 (by omega) (by omega)).congr hoB.1)
    (by omega) 0#16
  have hoC := MemoryState.llvmStore_objects hC
  refine ⟨mC, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hoC.2.1, hoB.2.1, ← hmA]; rfl
  · rw [hoC.2.2.1, hoB.2.2.1, ← hmA]; rfl
  · rw [hoC.1, hoB.1, hoA]
  · simp only [cloArityOff]
    rw [MemoryState.llvmLoad_llvmStore_disjoint_int hC h16 (by simp) (by decide)]
    exact MemoryState.llvmLoad_llvmStore_same_i16 hB h16
  · simp only [cloNumFixedOff]
    exact MemoryState.llvmLoad_llvmStore_same_i16 hC h16

/-- **The model of the emitted `pg_apply_1` returns on a closure and a poison pointer**, from a
memory with well-formed globals (the memory of `closureMem_exists`). -/
theorem poisonRun_exists {M : ModuleEnv vctx} {T : MTy → TypeAttr} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa) {sg : IntegerType.Signedness}
    (h16 : (T (.i 16)).val = .integerType ⟨16, sg⟩)
    (halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m) :
    ∃ (m : MemoryState) (c : Pointer) (r : MemoryState × Array RuntimeValue), GlobalsOK m ∧
      runFuncCFG T (maskOracle M T tyPtrAll) 2 applyFnLit #[.addr (.val c), .addr .poison] m =
        .ok r := by
  obtain ⟨mC, hg, hlim, hoC, hl1, hl2⟩ := closureMem_exists h16
  have hG : GlobalsOK mC := by
    refine ⟨fun s i h => ?_, fun s i o s' i' o' h => ?_⟩ <;> simp [hg] at h
  have hnb : ({ mC with depth := mC.depth + 1 } : MemoryState).nextBase = 65568 := by
    simp only [MemoryState.nextBase, hoC]; decide
  obtain ⟨⟨m1, d⟩, h1⟩ : ∃ x, ({ mC with depth := mC.depth + 1 } : MemoryState).alloc
      (UInt64.ofNat (cloObjOff (0#16).toNat + 8)) none = .ok x := by
    unfold MemoryState.alloc
    rw [hnb]
    simp [hlim, cloObjOff]
  obtain ⟨hm1, hd32, hbelow, -, hd0⟩ := alloc_ok h1
  have hcd : 65536 + 24 < d.address.toNat :=
    hbelow { base := 65536, size := 24, frame := none } (by simp [hoC])
  have hd32' : d.address.toNat + 32 < 2 ^ 64 := by simpa [cloObjOff] using hd32
  have hoM1 : m1.objects = #[{ base := 0, size := 0 }, { base := 65536, size := 24, frame := none },
      { base := d.address, size := 32, frame := none }] := by
    rw [hm1]; simp [hoC, cloObjOff]
  have hL1 : ∀ a n, ((65536 ≤ a ∧ a + n ≤ 65536 + 24) ∨
      (d.address.toNat ≤ a ∧ a + n ≤ d.address.toNat + 32)) → LiveHolds m1 a n := by
    rintro a n (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨{ base := 65536, size := 24, frame := none }, by rw [hoM1]; simp, rfl, ?_, ?_, ?_⟩
      all_goals simp only [UInt64.reduceToNat]; omega
    · exact ⟨{ base := d.address, size := 32, frame := none }, by rw [hoM1]; simp, rfl, h1, h2,
        hd32'⟩
  have hov : ¬ (d.address.toNat ≠ (⟨65536⟩ : Pointer).address.toNat ∧
      d.address.toNat < (⟨65536⟩ : Pointer).address.toNat + cloObjOff (0#16).toNat ∧
      (⟨65536⟩ : Pointer).address.toNat < d.address.toNat + cloObjOff (0#16).toNat) := by
    simp only [cloObjOff, UInt64.reduceToNat, BitVec.toNat_ofNat]; omega
  obtain ⟨m2, hm⟩ : ∃ m2, m1.memcpy d ⟨65536⟩ (cloObjOff (0#16).toNat) = .ok m2 := by
    rw [memcpy_eq _ _ _ _ hov]
    apply copyLoop_ok
    intro i hi
    simp only [cloObjOff, BitVec.toNat_ofNat, List.mem_range'] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    simp only [UInt64.reduceToNat]
    exact ⟨hL1 _ 1 (.inr ⟨by omega, by omega⟩), hL1 _ 1 (.inl ⟨by omega, by omega⟩), by omega,
      by omega⟩
  have hoM2 := (memcpy_objects hm).1
  obtain ⟨m3, hs3⟩ := llvmStore_i16_ok ((hL1 (d.address.toNat + cloNumFixedOff) 2
    (.inr ⟨by omega, by simp [cloNumFixedOff]⟩)).congr hoM2) (by omega)
    (BitVec.ofNat 16 ((0#16).toNat + 1))
  have hoM3 := (MemoryState.llvmStore_objects hs3).1
  obtain ⟨m4, hs4⟩ := llvmStore_addr_ok (((hL1 (d.address.toNat + cloObjOff (0#16).toNat) 8
    (.inr ⟨by omega, by simp [cloObjOff]⟩)).congr hoM2).congr hoM3) (by omega) .poison
  exact ⟨mC, ⟨65536⟩, _, hG, runFuncCFG_poison hT halloc ⟨65536⟩ mC hl1 hl2 (by decide) h1 hm hs3 hs4⟩

/-- **The converse link of `pg_apply_1` with the Lean-runtime model** `applyOneFn`: the allocator-split development's
field `CompleteHyp.apply` before the handler development (since then `CompleteHyp.apply` has the
repaired model `applyOneFnP`). -/
def ApplyRev0 (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc) : Prop :=
  ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
    ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
    ∀ a m r, KnotG T fns (sym "pg_apply_1") a m → symStep M g (sym "pg_apply_1") a m = .ok r →
      ∃ k, applyOneFn (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
        RsConform T .ptr r.2

/-- The allocator-split development's module-level hypotheses with the Lean-runtime model at `pg_apply_1`: the
hypotheses of `CompleteHyp` and `ApplyRev0` (`ApplyRev0` implies `CompleteHyp.apply`,
`applyOneFnP_of_ok`). -/
def CompleteHyp0 (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc) : Prop :=
  CompleteHyp M T fns ∧ ApplyRev0 M T fns

/-- `ApplyRev0` gives the field `apply` of `CompleteHyp`. -/
theorem ApplyRev0.toP {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    (h : ApplyRev0 M T fns) (g : CallOracle) (hle : ∀ s a m, g s a m ⊑ interpretSym M s a m)
    (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g) (a : Array RuntimeValue)
    (m : MemoryState) (r : MemoryState × Array RuntimeValue)
    (hG : KnotG T fns (sym "pg_apply_1") a m) (hs : symStep M g (sym "pg_apply_1") a m = .ok r) :
    ∃ k, applyOneFnP (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
      RsConform T .ptr r.2 := by
  obtain ⟨k, hk, hc⟩ := h g hle hR a m r hG hs
  exact ⟨k, applyOneFnP_of_ok hk, hc⟩

/-- **The converse link of `pg_apply_1` fails at a poison argument**: if the model of the emitted
`pg_apply_1`'s control-flow graph returns on a closure `c` and a poison pointer from a memory with
well-formed globals, the module-level completeness hypotheses with the Lean-runtime model are false. -/
theorem not_completeHyp_of_poisonRun {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true)
    (hnf : fns.find? (fun fn => sym fn.name == sym "pg_apply_1") = none)
    {m : MemoryState} {c : Pointer} {f : Nat} {r : MemoryState × Array RuntimeValue}
    (hG : GlobalsOK m)
    (hrun : runFuncCFG T (maskOracle M T tyPtrAll) f applyFnLit
      #[.addr (.val c), .addr .poison] m = .ok r) :
    ¬ CompleteHyp0 M T fns := by
  intro ⟨H, H0⟩
  have hR := reachOk_knot_of_hyp H
  have hfit : ArgsFitM T applyFnLit #[.addr (.val c), .addr .poison] := by
    refine ⟨rfl, fun j h1 h2 => ?_⟩
    match j, h1 with
    | 0, _ => exact conforms_addr ⟨pa, hT⟩ _
    | 1, _ => exact conforms_addr ⟨pa, hT⟩ _
  have hI : interpretSym M (sym "pg_apply_1") #[.addr (.val c), .addr .poison] m = .ok r :=
    funcLinkMask_of_shapedA hsh _ _ f r hfit hrun
  have hS : symStep M (interpretSym M) (sym "pg_apply_1") #[.addr (.val c), .addr .poison] m =
      .ok r := by
    rw [← interpretSym_eq_symStep]; exact hI
  obtain ⟨k, hk, -⟩ := H0 (interpretSym M) (fun _ _ _ => PartialOrder.rel_refl) hR _ _ _
    ⟨hG, fun fn h => by rw [hnf] at h; cases h⟩ hS
  rw [applyOneFn_poison] at hk
  cases hk

/-- **The allocator-split development's completeness hypotheses with the Lean-runtime model are false** for every module whose `pg_apply_1`
has the shapes of the emitted `applyFnLit` (`funcShapedA`, part of E2E-NAT's module check) and is
not among the model's functions, at a type map whose `i16` and pointer types are LLVM's: VeIR's
run of `pg_apply_1` on a closure of arity 2 and a poison pointer returns (`poisonRun_exists`,
`funcLinkMask_of_shapedA`), the Lean-runtime model fails there (`applyOneFn_poison`). -/
theorem not_completeHyp {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    {sg : IntegerType.Signedness} (h16 : (T (.i 16)).val = .integerType ⟨16, sg⟩)
    {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (hsh : funcShapedA M T tyPtrAll applyFnLit L P = true)
    (hnf : fns.find? (fun fn => sym fn.name == sym "pg_apply_1") = none) :
    ¬ CompleteHyp0 M T fns := by
  intro ⟨H, H0⟩
  have halloc : ∀ a m, interpretSym M (sym "pg_alloc") a m = pgAlloc a m :=
    fun a m => interpretSym_eq_external M H.alloc_fn H.alloc_ext a m
  obtain ⟨m, c, r, hG, hrun⟩ := poisonRun_exists hT h16 halloc
  exact not_completeHyp_of_poisonRun hT hsh hnf hG hrun ⟨H, H0⟩

end PureVeir.RtHandlers
