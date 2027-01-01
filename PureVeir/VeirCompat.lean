module

public import Veir.Interpreter.Memory.Allocation
public import Veir.Interpreter.Memory.LoadStore
public import Veir.Interpreter.Calls
import all Veir.Interpreter.Memory
import all Veir.ForLean
import all Veir.GlobalOpInfo
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Data.Pointer.Basic
import all Init.Data.ByteArray.Extra

/-!
# Additions to VeIR that pure-veir uses

* `pgAlloc`: the allocator `pg_alloc` as an external function; `pgAlloc_max_fail`: a request of `2^64 - 1` bytes fails;
* `MemoryState.llvmStore_writes`: a store is one write, if the value is not a vector;
  `not_llvmStore_writes_vec` shows that the hypothesis is needed;
* `OperationPtr.callee?`: what a call operation calls, read off VeIR's `callOpInterface?`, and the
  runs of direct and indirect calls;
* lemmas on bytes.
-/

public section

namespace Veir
open Veir.Data

/-! ## `pg_alloc` -/

/-- The external `pg_alloc(i64) -> ptr`: a heap allocation (frame `none`) of the requested number of
bytes. -/
@[expose]
def pgAlloc (args : Array RuntimeValue) (mem : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.int 64 (.val n)] => do
    let (mem, p) ← mem.alloc (UInt64.ofBitVec n) none
    return (mem, #[.addr (.val p)])
  | [.int 64 .poison] => .ub none
  | _ => .fail none

/-- An object allocated by `pg_alloc` is a live heap object. -/
theorem pgAlloc_spec {args : Array RuntimeValue} {mem mem' : MemoryState}
    {rs : Array RuntimeValue} (hok : pgAlloc args mem = .ok (mem', rs)) :
    ∃ p : Pointer, rs = #[.addr (.val p)] ∧
      ∃ o, mem'.objects[mem.objects.size]? = some o ∧ o.live = true ∧ o.frame = none ∧
        o.base = p.address := by
  unfold pgAlloc at hok
  split at hok
  · rw [Interp.bind_eq_ok_iff] at hok
    obtain ⟨⟨m, p⟩, halloc, hok⟩ := hok
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    obtain ⟨-, -, hobjs, -⟩ := MemoryState.alloc_spec halloc
    refine ⟨p, rfl, ?_⟩
    rw [hobjs, Array.getElem?_push_size]
    exact ⟨_, rfl, rfl, rfl, rfl⟩
  · cases hok
  · cases hok

/-- A request of `2^64 - 1` bytes fails in every memory: no object is below address `65536`. -/
theorem pgAlloc_max_fail (m : MemoryState) {n : BitVec 64} (hn : n.toNat = 2 ^ 64 - 1) :
    pgAlloc #[.int 64 (.val n)] m = .fail none := by
  have h := MemoryState.arena_le_nextBase m
  have h0 : MemoryState.arenaSize.toNat = 65536 := rfl
  have h1 : (UInt64.ofBitVec n).toNat = 2 ^ 64 - 1 := hn
  have h2 : m.alloc (UInt64.ofBitVec n) none = .fail none := by
    unfold MemoryState.alloc
    simp only [h1]
    split
    · rfl
    · omega
  simp [pgAlloc, h2]

/-! ## Stores -/

/-- A store of a value other than a vector is one write of `storeBytes v` bytes. -/
theorem MemoryState.llvmStore_writes {mem mem' : MemoryState} {p : Pointer} {v : RuntimeValue}
    (hs : mem.llvmStore p v = .ok mem') (hv : ∀ w lanes, v ≠ .vec w lanes) :
    ∃ val poison : ByteArray, val.size = storeBytes v ∧
      mem.checkAccess p val.size.toUInt64 = .ok () ∧
      mem' = { mem with bytes := writeBytes mem.bytes p.address val poison } := by
  unfold llvmStore at hs
  split at hs
  · cases hs
  split at hs
  · rename_i n x
    cases x <;> simp only [storeInt, empoison, storeBits_eq] at hs <;>
      obtain ⟨hc, rfl⟩ := store_ok_inv hs <;>
      exact ⟨_, _, by simp [storeBytes, bitsBytes_size], hc, rfl⟩
  · obtain ⟨hc, rfl⟩ := store_ok_inv hs
    exact ⟨_, _, by simp [storeBytes], hc, rfl⟩
  · obtain ⟨hc, rfl⟩ := store_ok_inv hs
    exact ⟨_, _, by simp [storeBytes], hc, rfl⟩
  · obtain ⟨hc, rfl⟩ := store_ok_inv hs
    exact ⟨_, _, by simp [storeBytes], hc, rfl⟩
  · exact absurd rfl (hv _ _)
  · cases hs

/-- A load of an `i16` after a store of an `i16`: `llvmLoad_llvmStore_same_int` at width 16. -/
theorem MemoryState.llvmLoad_llvmStore_same_i16 {mem mem' : MemoryState} {p : Pointer}
    {v : BitVec 16} (hst : mem.llvmStore p (.int 16 (.val v)) = .ok mem') {ty : TypeAttr}
    {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨16, sg⟩) :
    mem'.llvmLoad p ty = .ok (.int 16 (.val v)) :=
  llvmLoad_llvmStore_same_int (by simp) hst hty

/-! ## Bytes -/

private theorem ByteArray.data_extend (ba : ByteArray) (n : Nat) (v : UInt8) :
    (ba.extend n v).data = ba.data ++ Array.replicate n v := by
  induction n with
  | zero => simp [ByteArray.extend]
  | succ n ih =>
    have : ba.extend (n + 1) v = (ba.extend n v).push v := by
      simp only [ByteArray.extend, Nat.fold_succ]
    rw [this, ByteArray.data_push, ih, Array.replicate_succ, Array.append_push]

theorem ByteArray.getElem_replicate {n : Nat} {v : UInt8} {i : Nat}
    (hi : i < (ByteArray.replicate n v).size) : (ByteArray.replicate n v)[i] = v := by
  have hd : (ByteArray.replicate n v).data = Array.replicate n v := by
    simp [ByteArray.replicate, ByteArray.data_extend, ByteArray.emptyWithCapacity]; rfl
  rw [ByteArray.getElem_eq_getElem_data]
  simp only [hd, Array.getElem_replicate]

theorem ByteArray.toBitVecLE_two (b0 b1 : UInt8) : (ByteArray.mk #[b0, b1]).toBitVecLE 16 =
    ((b1.toBitVec.setWidth 16) <<< 8) ||| b0.toBitVec.setWidth 16 := by
  simp [ByteArray.toBitVecLE_eq_foldr]

theorem ByteArray.toBitVecLE_four (b0 b1 b2 b3 : UInt8) :
    (ByteArray.mk #[b0, b1, b2, b3]).toBitVecLE 32 =
    ((((b3.toBitVec.setWidth 32 <<< 8) ||| b2.toBitVec.setWidth 32) <<< 8 |||
      b1.toBitVec.setWidth 32) <<< 8) ||| b0.toBitVec.setWidth 32 := by
  simp [ByteArray.toBitVecLE_eq_foldr]

theorem BitVec.bytes_roundtrip16 (v : BitVec 16) :
    (v.extractLsb' 8 8).setWidth 16 <<< 8 ||| (v.extractLsb' 0 8).setWidth 16 = v := by
  ext i hi
  simp
  grind

theorem BitVec.bytes_roundtrip32 (v : BitVec 32) :
    ((((v.extractLsb' 24 8).setWidth 32 <<< 8 ||| (v.extractLsb' 16 8).setWidth 32) <<< 8 |||
      (v.extractLsb' 8 8).setWidth 32) <<< 8) ||| (v.extractLsb' 0 8).setWidth 32 = v := by
  ext i hi
  simp
  grind

/-! ## Calls -/

/-- What a call operation calls. -/
inductive Callee where
  /-- The symbol `s`. -/
  | direct (s : ByteArray)
  /-- The symbol that the first operand points to. -/
  | indirect
  /-- Any other call: an operation other than `llvm.call`, a call with operand bundles, or a callee
  whose name cannot be decoded. No emitted module has one. -/
  | other
deriving DecidableEq

/-- The callee of a call operation, or `none` if `op` is not a call. -/
@[expose]
def OperationPtr.callee? (op : OperationPtr) (ctx : IRContext OpCode) : Option Callee :=
  match HasOpInfo.callOpInterface? (op.getOpType! ctx), op.getOpType! ctx with
  | none, _ => none
  | some _, .llvm .call =>
    let properties : LLVMCallProperties := op.getProperties! ctx (OpCode.llvm .call)
    match properties.extra.entries.find? (fun (k, _) => k == "operandSegmentSizes".toUTF8),
      properties.callee with
    | some _, _ => some .other
    | none, none => some .indirect
    | none, some ref => some ((ref.getName?.map .direct).getD .other)
  | some _, _ => some .other

section calls

variable {ctx : WfIRContext OpCode}

/-- An `llvm` operation other than `llvm.call` is not a call. -/
theorem callee?_of_llvm {op : OperationPtr} {c : Llvm} (hc : c ≠ .call)
    (h : op.getOpType! ctx.raw = .llvm c) : op.callee? ctx.raw = none := by
  have : HasOpInfo.callOpInterface? (op.getOpType! ctx.raw) = none := by
    rw [h]
    show Llvm.callOpInterface? c = none
    unfold Llvm.callOpInterface?
    split
    · exact absurd rfl hc
    · rfl
  simp [OperationPtr.callee?, this]

/-- An operation that is not a call, run with an oracle, is `interpretOp`. -/
theorem interpretOpWith_noCall {c : CallOracle} {op : OperationPtr} (h : op.InBounds ctx.raw)
    (hcallee : op.callee? ctx.raw = none) (state : InterpreterState ctx) :
    interpretOpWith (some c) op state h = interpretOp op state h := by
  have : HasOpInfo.callOpInterface? (op.getOpType! ctx.raw) = none := by
    unfold OperationPtr.callee? at hcallee
    grind
  simp only [interpretOpWith, this]

/-- What `callee?` says about the properties of a direct call. -/
theorem callee?_eq_direct {op : OperationPtr} {s : ByteArray}
    (h : op.callee? ctx.raw = some (.direct s)) :
    op.getOpType! ctx.raw = .llvm .call ∧
    (op.getProperties! ctx.raw (OpCode.llvm .call) : LLVMCallProperties).extra.entries.find?
      (fun (k, _) => k == "operandSegmentSizes".toUTF8) = none ∧
    ∃ ref, (op.getProperties! ctx.raw (OpCode.llvm .call) : LLVMCallProperties).callee = some ref ∧
      ref.getName? = some s := by
  unfold OperationPtr.callee? at h
  split at h
  · cases h
  · rename_i hty
    dsimp only at h
    split at h
    · cases h
    · cases h
    · rename_i ref hseg hcallee
      refine ⟨hty, hseg, ref, hcallee, ?_⟩
      cases hn : ref.getName? <;> simp_all
  · cases h

/-- What `callee?` says about the properties of an indirect call. -/
theorem callee?_eq_indirect {op : OperationPtr} (h : op.callee? ctx.raw = some .indirect) :
    op.getOpType! ctx.raw = .llvm .call ∧
    (op.getProperties! ctx.raw (OpCode.llvm .call) : LLVMCallProperties).extra.entries.find?
      (fun (k, _) => k == "operandSegmentSizes".toUTF8) = none ∧
    (op.getProperties! ctx.raw (OpCode.llvm .call) : LLVMCallProperties).callee = none := by
  unfold OperationPtr.callee? at h
  split at h
  · cases h
  · rename_i hty
    dsimp only at h
    split at h
    · cases h
    · rename_i hseg hcallee
      exact ⟨hty, hseg, hcallee⟩
    · rename_i ref _ _
      cases hn : ref.getName? <;> simp_all
  · cases h

/-- An `llvm.call` with an oracle is interpreted as a call. -/
theorem interpretOpWith_llvm_call (c : CallOracle) {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw)
    (htype : op.getOpType! ctx.raw = .llvm .call) :
    interpretOpWith (some c) op state h =
      interpretCallWith c Llvm.callInterface (op.getProperties! ctx.raw (OpCode.llvm .call))
        op state h :=
  interpretOpWith_call (opType := .llvm .call) c state h htype
    (callOpInterface := Llvm.callInterface) rfl

/-- A call whose operands have no values fails. -/
theorem interpretOp_call_noOperands (c : CallOracle) {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) {callee : Callee}
    (hcallee : op.callee? ctx.raw = some callee)
    (hops : state.variables.getOperandValues op = none) :
    interpretOpWith (some c) op state h = .fail (some op) := by
  cases hi : HasOpInfo.callOpInterface? (op.getOpType! ctx.raw) with
  | none => simp [OperationPtr.callee?, hi] at hcallee
  | some i => simp only [interpretOpWith, hi, interpretCallWith, hops]

/-- An indirect call that returns has called a pointer to the start of the object of a symbol. -/
theorem interpretOp_call_indirect_inv (c : CallOracle) {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) {vs : Array RuntimeValue} {r}
    (hindirect : op.callee? ctx.raw = some .indirect)
    (hops : state.variables.getOperandValues op = some vs)
    (hr : interpretOpWith (some c) op state h = .ok r) :
    ∃ p s, vs[0]? = some (.addr (.val p)) ∧ state.memory.globalAt? p = some s := by
  obtain ⟨htype, hsegments, hcallee⟩ := callee?_eq_indirect hindirect
  rw [interpretOpWith_call (opType := .llvm .call) c state h htype
    (callOpInterface := Llvm.callInterface) rfl] at hr
  unfold interpretCallWith at hr
  simp only [hops] at hr
  obtain ⟨sa, hsa, -⟩ : ∃ sa, (resolveCallee Llvm.callInterface
      (op.getProperties! ctx.raw (OpCode.llvm .call)) vs state.memory) = .ok sa ∧ True := by
    cases hc : resolveCallee Llvm.callInterface
        (op.getProperties! ctx.raw (OpCode.llvm .call)) vs state.memory with
    | ok sa => exact ⟨sa, rfl, trivial⟩
    | ub o => rw [hc] at hr; cases o <;> cases hr
    | fail o => rw [hc] at hr; cases o <;> cases hr
  have hget : Llvm.callInterface.getCallableForCallee?
      (op.getProperties! ctx.raw (OpCode.llvm .call)) vs = vs[0]?.map .value := by
    simp [Llvm.callInterface, hcallee]
  unfold resolveCallee at hsa
  rw [hget] at hsa
  cases hv : vs[0]? with
  | none => rw [hv] at hsa; cases hsa
  | some v =>
    rw [hv] at hsa
    simp only [Option.map_some] at hsa
    split at hsa
    · rename_i hh; cases hh
    · rename_i p hh
      cases hh
      cases hg : state.memory.globalAt? p with
      | none => rw [hg] at hsa; cases hsa
      | some s => exact ⟨p, s, rfl, hg⟩
    · cases hsa
    · cases hsa

/-- A direct call runs the oracle at the symbol it names. -/
theorem interpretOp_call_direct (c : CallOracle) {op : OperationPtr} (state : InterpreterState ctx)
    (h : op.InBounds ctx.raw) {s : ByteArray} {vs : Array RuntimeValue}
    (hdirect : op.callee? ctx.raw = some (.direct s))
    (hops : state.variables.getOperandValues op = some vs) :
    interpretOpWith (some c) op state h = (do
      let (mem', rs) ← c s vs state.memory
      let newVars ← Interp.withBlame op (state.variables.setResultValues? op rs : Interp _)
      return (⟨newVars, mem'⟩, none)) := by
  obtain ⟨htype, hsegments, ref, hcallee, hname⟩ := callee?_eq_direct hdirect
  rw [interpretOpWith_call (opType := .llvm .call) c state h htype
    (callOpInterface := Llvm.callInterface) rfl]
  exact interpretCallWith_of_resolveCallee c state h hops
    (resolveCallee_llvm_direct hcallee hname hsegments)

/-- An indirect call through a pointer to the start of the object of the symbol `s` runs the oracle
at `s` on the remaining operands. -/
theorem interpretOp_call_indirect (c : CallOracle) {op : OperationPtr}
    (state : InterpreterState ctx) (h : op.InBounds ctx.raw) {s : ByteArray}
    {vs : Array RuntimeValue} {p : Data.Pointer}
    (hindirect : op.callee? ctx.raw = some .indirect)
    (hops : state.variables.getOperandValues op = some vs)
    (hp : vs[0]? = some (.addr (.val p))) (hs : state.memory.globalAt? p = some s) :
    interpretOpWith (some c) op state h = (do
      let (mem', rs) ← c s (vs.extract 1) state.memory
      let newVars ← Interp.withBlame op (state.variables.setResultValues? op rs : Interp _)
      return (⟨newVars, mem'⟩, none)) := by
  obtain ⟨htype, hsegments, hcallee⟩ := callee?_eq_indirect hindirect
  rw [interpretOpWith_call (opType := .llvm .call) c state h htype
    (callOpInterface := Llvm.callInterface) rfl]
  exact interpretCallWith_of_resolveCallee c state h hops
    (resolveCallee_llvm_indirect hcallee hp hs hsegments)

end calls

/-! ## Why `llvmStore_writes` excludes vectors -/

/-- Two objects of one byte that touch. `MemoryState.alloc` never makes such a memory. -/
def touching : MemoryState :=
  { bytes := {}, objects := #[{ base := 1, size := 1 }, { base := 2, size := 1 }] }

/-- Each lane of a vector is one access, so the lanes may lie in different objects, while one access
of all their bytes is undefined behavior. -/
theorem not_llvmStore_writes_vec :
    ¬ ∀ (mem mem' : MemoryState) (p : Pointer) (v : RuntimeValue), mem.llvmStore p v = .ok mem' →
      ∃ val poison : ByteArray, val.size = storeBytes v ∧
        mem.checkAccess p val.size.toUInt64 = .ok () ∧
        mem' = { mem with bytes := MemoryState.writeBytes mem.bytes p.address val poison } := by
  intro h
  have access (m : MemoryState) (hm : m.objects = touching.objects) :
      m.checkAccess ⟨1⟩ 1 = .ok () ∧ m.checkAccess ⟨2⟩ 1 = .ok () :=
    ⟨MemoryState.checkAccess_ok_of_holds (o := { base := 1, size := 1 }) (by simp [hm, touching])
        rfl (by decide),
      MemoryState.checkAccess_ok_of_holds (o := { base := 2, size := 1 }) (by simp [hm, touching])
        rfl (by decide)⟩
  have hstore : ∃ mem', touching.llvmStore ⟨1⟩ (.vec 8 #[.val 0, .val 0]) = .ok mem' := by
    simp [MemoryState.llvmStore, MemoryState.storeInt, storeBits_eq, MemoryState.store_eq, access,
      Data.Pointer.null, Data.Pointer.lane, bitsBytes_size]
  obtain ⟨mem', hstore⟩ := hstore
  obtain ⟨val, poison, hsize, hc, -⟩ := h _ _ _ _ hstore
  rw [hsize] at hc
  unfold MemoryState.checkAccess at hc
  rw [ite_eq_right (by decide), ite_eq_right (by rw [← Array.any_toList]; decide)] at hc
  cases hc

end Veir
