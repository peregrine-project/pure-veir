module

public import PureVeir.Proof.Mpn.Rep
public import PureVeir.Proof.Mpn.Kernels
public import PureVeir.Proof.InlineDec.Basic
public import PureVeir.Proof.ApplyAgree
public import PureVeir.Proof.Load32
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The seven conversions as VeIR functions

* `ofWordFn name` (`lean_big_usize_to_nat`, `lean_big_uint64_to_nat`): two calls of `pg_alloc`, the
  stores of header, sign, count, limb and pointer.
* `toWordFn name w` (`lean_uint8/16/32_of_big_nat`) and `toWord64Fn name` (`lean_uint64_of_big_nat`,
  `lean_usize_of_big_nat`): two loads, and a truncation for `w < 64`.

**The frame of a call.** `RtModels` asks an entry point to leave every live object of the memory
unchanged, for every memory with `HeapInv`. VeIR runs a function one frame deeper and kills the
objects of that frame on return (`popFrame`). In a memory that already has a live object of a frame
deeper than its depth, which no run reaches, a function kills that object. So the fields of
`RtModels` are false for the plain run of a VeIR function (`usizeOfNat_run_false`,
`usizeToNat_run_false`, whatever the function is allowed to return). They hold on the memories with
`NLA` (`InlineDec/Basic.lean`: no live object above the depth; `ofWord_run_spec`,
`toWord_run_spec`), and for `guardRun`, which runs the function on these memories and fails on the
others (`ofWord_model`, `toWord_model`, `toWord64_model`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-! ## The functions -/

/-- `lean_big_usize_to_nat(x)`: a number object with the one limb `x`. -/
def ofWordFn (name : String) : MFunc :=
  { name := name, params := [.i 64], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .i 64)],
        ops := #[
          .const "c1" (.i 64) mpzBytes,
          .call "p2" .ptr "pg_alloc" [("c1", .i 64)],
          .const "c3" (.i 64) (headerWord 250 0),
          .store "c3" (.i 64) "p2",
          .const "c4" (.i 64) 0,
          .gep "a5" "p2" signOff,
          .store "c4" (.i 64) "a5",
          .const "c6" (.i 64) 1,
          .gep "a7" "p2" sizeOff,
          .store "c6" (.i 64) "a7",
          .const "c8" (.i 64) 8,
          .call "p9" .ptr "pg_alloc" [("c8", .i 64)],
          .store "x0" (.i 64) "p9",
          .gep "a10" "p2" digitsOff,
          .store "p9" .ptr "a10"],
        term := .ret ("p2", .ptr) }] }

/-- `lean_uint<w>_of_big_nat(p)`, `w < 64`: the lowest limb, truncated. -/
def toWordFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.ptr], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .ptr)],
        ops := #[
          .gep "a1" "x0" digitsOff,
          .load "p2" .ptr "a1",
          .load "v3" (.i 64) "p2",
          .cast "v4" "trunc" (.i 64) (.i w) "v3"],
        term := .ret ("v4", .i w) }] }

/-- `lean_uint64_of_big_nat(p)`: the lowest limb. -/
def toWord64Fn (name : String) : MFunc :=
  { name := name, params := [.ptr], ret := .i 64,
    blocks := [
      { label := "entry", args := [("x0", .ptr)],
        ops := #[
          .gep "a1" "x0" digitsOff,
          .load "p2" .ptr "a1",
          .load "v3" (.i 64) "p2"],
        term := .ret ("v3", .i 64) }] }

/-! ## Their runs -/


theorem ptrAt_self (p : Pointer) : ptrAt p.address.toNat = p := by
  show (⟨UInt64.ofNat p.address.toNat⟩ : Pointer) = p; simp

/-- The memory in which the body of a function called from `m` runs. -/
abbrev enter (m : MemoryState) : MemoryState := { m with depth := m.depth + 1 }

/-- The run of `ofWordFn` is the construction `mkObj` of the list `[x]`, one frame deeper. -/
theorem run_ofWord (T : MTy → TypeAttr) (call : CallOracle)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (k : Nat) (name : String)
    (m : MemoryState) (x : BitVec 64) :
    runFuncCFG T call (k + 1) (ofWordFn name) #[.int 64 (.val x)] m =
      (mkObj (enter m) [x.toNat] >>= fun r =>
        .ok (r.1.popFrame m.depth, #[.addr (.val r.2)])) := by
  simp only [runFuncCFG, ofWordFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, hal, pgAlloc, mkObj, storeLimbs,
    gepSem_nat, ptrAt_self]
  rfl

/-- The limb pointer and the lowest limb of an object, as the loads of the functions read them. -/
theorem loads {T : MTy → TypeAttr} (hTi : ∀ w, ∃ sg : IntegerType.Signedness,
      (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) {m : MemoryState}
    (hinv : HeapInv m) {a n : Nat} (hn : limbRep.At m a n) :
    ∃ q : Pointer, m.llvmLoad (ptrAt (a + digitsOff)) (T .ptr) = .ok (.addr (.val q)) ∧
      m.llvmLoad q (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 n))) := by
  obtain ⟨pa, hpa⟩ := hTp
  obtain ⟨sg, hsg⟩ := hTi 64
  obtain ⟨h63, d, ls, ho, hN, hv⟩ := hn
  have ha : a + digitsOff ≠ 0 := by simp [digitsOff]
  refine ⟨ptrAt d, llvmLoad_ptr_of_wordAt ho.digits ha hpa, ?_⟩
  cases ls with
  | nil => simp at hv; omega
  | cons y ys =>
    have hw := ho.limbs.word (k := 0) (by simp)
    have hd : d ≠ 0 := live_ne_zero hinv ho.limbs.words.1 (by simp)
    rw [Nat.mul_zero, Nat.add_zero] at hw
    have h := llvmLoad_i64_of_wordAt hw hd hsg
    rw [h]
    congr 3
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← hv, head_eq_mod hN.1]
    exact Nat.mod_eq_of_lt (limbs_cons.mp hN.1).1

theorem run_toWord64 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String)
    (m : MemoryState) (p q : Pointer) (v : BitVec 64)
    (h1 : (enter m).llvmLoad (ptrAt (p.address.toNat + digitsOff)) (T .ptr) = .ok (.addr (.val q)))
    (h2 : (enter m).llvmLoad q (T (.i 64)) = .ok (.int 64 (.val v))) :
    runFuncCFG T call (k + 1) (toWord64Fn name) #[.addr (.val p)] m =
      .ok ((enter m).popFrame m.depth, #[.int 64 (.val v)]) := by
  simp only [enter] at h1 h2
  simp only [runFuncCFG, toWord64Fn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, gepSem_nat, h1, h2]

theorem run_toWord (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name : String) {w : Nat}
    (hw : w < 64) (m : MemoryState) (p q : Pointer) (v : BitVec 64)
    (h1 : (enter m).llvmLoad (ptrAt (p.address.toNat + digitsOff)) (T .ptr) = .ok (.addr (.val q)))
    (h2 : (enter m).llvmLoad q (T (.i 64)) = .ok (.int 64 (.val v))) :
    runFuncCFG T call (k + 1) (toWordFn name w) #[.addr (.val p)] m =
      .ok ((enter m).popFrame m.depth, #[.int w (.val (v.truncate w))]) := by
  simp only [enter] at h1 h2
  simp only [runFuncCFG, toWordFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, gepSem_nat, h1, h2, castSem, hw,
    LLVM.Int.trunc, Id.run]

/-! ## The specifications on the memories with `NLA` -/

/-- The return from a call: the frame condition of the body is that of the call, when no live
    object lies above the depth of the caller. -/
theorem rtAlloc_return {m m' : MemoryState} (hn : NLA m) (h : RtAlloc (enter m) m') :
    RtAlloc m (m'.popFrame m.depth) := by
  refine ⟨((extends_depth m _).trans h.ext).trans (extends_popFrame _ _),
    heapInv_popFrame h.heap _, fun i o hi => ?_, fun a ha => h.bytes a ha, rfl⟩
  have h1 := h.objects i o hi
  by_cases hf : o.frame = some (m.depth + 1)
  · have hl := hn o (Array.mem_of_getElem? hi) _ hf (Nat.lt_succ_self _)
    simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some, hf, ite_true]
    cases o; simp_all
  · simp only [MemoryState.popFrame, Array.getElem?_map, h1, Option.map_some, hf, ite_false]

/-- **`ofWordFn` represents its argument** (the model `NatOfWord` on memories with `NLA`). -/
theorem ofWord_run_spec {T : MTy → TypeAttr} {call : CallOracle}
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (k : Nat) (name : String)
    {m : MemoryState} {x : BitVec 64} (hinv : HeapInv m) (hn : NLA m) (hx : 2 ^ 63 ≤ x.toNat) :
    OkOrFail (runFuncCFG T call (k + 1) (ofWordFn name) #[.int 64 (.val x)] m) fun r =>
      RtAlloc m r.1 ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
        NatObj limbRep r.1 p'.address.toNat x.toNat := by
  have hN : Norm [x.toNat] := norm_singleton_iff.mpr ⟨x.isLt, by omega⟩
  rw [run_ofWord T call hal]
  rcases mkObj_spec (heapInv_depth hinv (m.depth + 1)) hN.1 (by simp) with
    ⟨⟨e, he⟩, -⟩ | ⟨m', p, d, he, hr, ho⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · refine .inr ⟨_, by rw [he]; rfl, rtAlloc_return hn hr, p, rfl, .inr ⟨hx, ?_⟩⟩
    exact limbRep.mono (extends_popFrame _ _) ⟨hx, d, _, ho, hN, lval_singleton _⟩

/-- **`toWord64Fn` returns the number modulo `2^64`**, in the same memory. -/
theorem toWord64_run_spec {T : MTy → TypeAttr} {call : CallOracle}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (k : Nat) (name : String)
    {m : MemoryState} {p : Pointer} {n : Nat} (hinv : HeapInv m) (hn : NLA m)
    (h : limbRep.At m p.address.toNat n) :
    runFuncCFG T call (k + 1) (toWord64Fn name) #[.addr (.val p)] m =
      .ok (m, #[.int 64 (.val (BitVec.ofNat 64 n))]) := by
  obtain ⟨q, h1, h2⟩ := loads hTi hTp (heapInv_depth hinv (m.depth + 1))
    (limbRep.mono (extends_depth m (m.depth + 1)) h)
  rw [run_toWord64 T call k name m p q _ h1 h2, popFrame_depth_nla hn]

/-- **`toWordFn` returns the number modulo `2^w`**, in the same memory. -/
theorem toWord_run_spec {T : MTy → TypeAttr} {call : CallOracle}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (k : Nat) (name : String)
    {w : Nat} (hw : w < 64) {m : MemoryState} {p : Pointer} {n : Nat} (hinv : HeapInv m)
    (hn : NLA m) (h : limbRep.At m p.address.toNat n) :
    runFuncCFG T call (k + 1) (toWordFn name w) #[.addr (.val p)] m =
      .ok (m, #[.int w (.val (BitVec.ofNat w n))]) := by
  obtain ⟨q, h1, h2⟩ := loads hTi hTp (heapInv_depth hinv (m.depth + 1))
    (limbRep.mono (extends_depth m (m.depth + 1)) h)
  have e : (BitVec.ofNat 64 n).truncate w = BitVec.ofNat w n := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))
  rw [run_toWord T call k name hw m p q _ h1 h2, popFrame_depth_nla hn, e]

/-! ## The fields of `RtModels` -/

/-- `NLA`, as a test. -/
def nlaB (m : MemoryState) : Bool :=
  m.objects.all fun o => match o.frame with
    | none => true
    | some k => decide (k ≤ m.depth) || !o.live

theorem nlaB_iff {m : MemoryState} : nlaB m = true ↔ NLA m := by
  simp only [nlaB, Array.all_eq_true_iff_forall_mem, NLA]
  constructor
  · intro h o ho k hk hlt
    have := h o ho
    rw [hk] at this
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    rcases this with h | h
    · omega
    · exact h
  · intro h o ho
    split
    · rfl
    · rename_i k hk
      simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      rcases Nat.lt_or_ge m.depth k with hlt | hge
      · exact .inr (h o ho k hk hlt)
      · exact .inl hge

/-- The run of a VeIR function on the memories with `NLA` (every memory of a run); a failure on
    the others. -/
def guardRun (T : MTy → TypeAttr) (call : CallOracle) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  if nlaB m then runFuncCFG T call fuel fn args m else .fail none

theorem guardRun_eq {T : MTy → TypeAttr} {call : CallOracle} {fuel : Nat} {fn : MFunc}
    {args : Array RuntimeValue} {m : MemoryState} (h : NLA m) :
    guardRun T call fuel fn args m = runFuncCFG T call fuel fn args m := by
  rw [guardRun, ite_eq_left (nlaB_iff.mpr h)]

theorem guardRun_or (T : MTy → TypeAttr) (call : CallOracle) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) :
    guardRun T call fuel fn args m = .fail none ∨
      (NLA m ∧ guardRun T call fuel fn args m = runFuncCFG T call fuel fn args m) := by
  by_cases h : nlaB m = true
  · exact .inr ⟨nlaB_iff.mp h, guardRun_eq (nlaB_iff.mp h)⟩
  · exact .inl (by rw [guardRun, ite_eq_right h])

/-- The fields `usizeToNat` and `uint64ToNat` for the VeIR function `ofWordFn`. -/
theorem ofWord_model {T : MTy → TypeAttr} {call : CallOracle}
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (k : Nat) (name : String) :
    NatOfWord limbRep (guardRun T call (k + 1) (ofWordFn name)) := by
  intro m x hinv hx
  rcases guardRun_or T call (k + 1) (ofWordFn name) #[.int 64 (.val x)] m with h | ⟨hn, h⟩
  · exact .inl ⟨none, h⟩
  · rw [h]; exact ofWord_run_spec hal k name hinv hn hx

/-- The fields `uint8OfNat`, `uint16OfNat`, `uint32OfNat` for the VeIR function `toWordFn`. -/
theorem toWord_model {T : MTy → TypeAttr} {call : CallOracle}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (k : Nat) (name : String)
    {w : Nat} (hw : w < 64) :
    UOfBigNat limbRep w (guardRun T call (k + 1) (toWordFn name w)) := by
  intro m p n hinv _ h
  rcases guardRun_or T call (k + 1) (toWordFn name w) #[.addr (.val p)] m with h' | ⟨hn, h'⟩
  · exact .inl ⟨none, h'⟩
  · exact .inr ⟨_, h'.trans (toWord_run_spec hTi hTp k name hw hinv hn h), rfl, rfl⟩

/-- The fields `uint64OfNat`, `usizeOfNat` for the VeIR function `toWord64Fn`. -/
theorem toWord64_model {T : MTy → TypeAttr} {call : CallOracle}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (k : Nat) (name : String) :
    UOfBigNat limbRep 64 (guardRun T call (k + 1) (toWord64Fn name)) := by
  intro m p n hinv _ h
  rcases guardRun_or T call (k + 1) (toWord64Fn name) #[.addr (.val p)] m with h' | ⟨hn, h'⟩
  · exact .inl ⟨none, h'⟩
  · exact .inr ⟨_, h'.trans (toWord64_run_spec hTi hTp k name hinv hn h), rfl, rfl⟩

/-! ## The plain run does not meet the fields -/

/-- A live object of size 0 in the frame above the depth. -/
def deadFrame (m : MemoryState) : MemoryObject := { base := 0, size := 0, frame := some (m.depth + 1) }

/-- `m` with that object. No run reaches such a memory. -/
def withFrame (m : MemoryState) : MemoryState := { m with objects := m.objects.push (deadFrame m) }

theorem withFrame_ext {m : MemoryState} (hinv : HeapInv m) :
    Extends m (withFrame m) ∧ HeapInv (withFrame m) := by
  have hobj : ∀ i < m.objects.size, (withFrame m).objects[i]? = m.objects[i]? := fun i hi => by
    simp only [withFrame]
    rw [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi]
  have hga := globalAt?_congr (m' := withFrame m) hinv.1 rfl hobj
  refine ⟨⟨fun i o hi _ => ?_, fun _ _ => rfl, fun q s hq => by rw [hga]; exact hq, rfl⟩, ?_, ?_⟩
  · have : i < m.objects.size := by
      rcases Nat.lt_or_ge i m.objects.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hi; cases hi
    rw [hobj i this]; exact hi
  · intro s i hs
    have := hinv.1 s i hs
    simp only [withFrame, Array.size_push]; omega
  · intro o ho
    simp only [withFrame, Array.mem_push] at ho
    rcases ho with ho | rfl
    · exact hinv.2 o ho
    · exact ⟨by simp [deadFrame], fun h => by simp [deadFrame] at h⟩

/-- A return to the depth of `withFrame m` kills the object. -/
theorem withFrame_killed {m m' : MemoryState}
    (h : ∀ (i : Nat) (o : MemoryObject), (withFrame m).objects[i]? = some o → (m'.popFrame m.depth).objects[i]? = some o) :
    False := by
  have h1 := h m.objects.size (deadFrame m) (by simp [withFrame])
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at h1
  obtain ⟨o, -, h2⟩ := h1
  split at h2
  · have := congrArg MemoryObject.live h2
    simp [deadFrame] at this
  · rename_i hf
    rw [h2] at hf; exact hf rfl

theorem heapInv_empty : HeapInv MemoryState.empty := by
  refine ⟨fun s i hs => ?_, fun o ho => ?_⟩
  · simp [MemoryState.empty] at hs
  · simp only [MemoryState.empty, List.mem_toArray, List.mem_singleton] at ho
    subst ho
    exact ⟨by simp, fun h => by simp at h⟩

/-- The empty memory has room. -/
theorem empty_room : MemoryState.empty.nextBase = 65536 ∧
    MemoryState.empty.heapLimit = 2 ^ 64 := by
  constructor
  · rw [nextBase_eq]; rfl
  · rfl

/-- **The field `usizeOfNat` is false for the plain run of `toWord64Fn`**, at every positive fuel:
    the frame of the call is popped in a memory that has a live object of that frame. -/
theorem usizeOfNat_run_false {T : MTy → TypeAttr} {call : CallOracle}
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (k : Nat) (name : String) :
    ¬ UOfBigNat limbRep 64 (runFuncCFG T call (k + 1) (toWord64Fn name)) := by
  intro h
  obtain ⟨r1, r2⟩ := empty_room
  have hN : Norm [2 ^ 63] := norm_singleton_iff.mpr ⟨by decide, by decide⟩
  obtain ⟨m, p, hr, hA⟩ : ∃ (m : MemoryState) (p : Pointer), RtAlloc MemoryState.empty m ∧
      limbRep.At m p.address.toNat (2 ^ 63) := by
    rcases mkObj_spec heapInv_empty hN.1 (by simp) with ⟨-, h'⟩ | ⟨m, p, d, -, hr, ho⟩
    · exact absurd ⟨by rw [r1]; simp, by rw [r1, r2]; simp⟩ h'
    · exact ⟨m, p, hr, Nat.le_refl _, d, _, ho, hN, lval_singleton _⟩
  obtain ⟨he, hinv⟩ := withFrame_ext hr.heap
  have hA' := limbRep.mono he hA
  obtain ⟨q, h1, h2⟩ := loads hTi hTp (heapInv_depth hinv ((withFrame m).depth + 1))
    (limbRep.mono (extends_depth _ ((withFrame m).depth + 1)) hA')
  rcases h (withFrame m) p (2 ^ 63) hinv (Nat.le_refl _) hA' with ⟨e, h3⟩ | ⟨r, h3, h4, -⟩
  · rw [run_toWord64 T call k name _ p q _ h1 h2] at h3; cases h3
  · rw [run_toWord64 T call k name _ p q _ h1 h2] at h3
    cases h3
    exact withFrame_killed (m := m) (m' := enter (withFrame m)) fun i o hi => by
      have h5 : (enter (withFrame m)).popFrame m.depth = withFrame m := h4
      rw [h5]; exact hi

/-- **The field `usizeToNat` is false for the plain run of `ofWordFn`**, for the same reason. -/
theorem usizeToNat_run_false {T : MTy → TypeAttr} {call : CallOracle}
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (k : Nat) (name : String) :
    ¬ NatOfWord limbRep (runFuncCFG T call (k + 1) (ofWordFn name)) := by
  intro h
  obtain ⟨-, hinv⟩ := withFrame_ext heapInv_empty
  have hnb : (withFrame MemoryState.empty).nextBase = 65536 := by rw [nextBase_eq]; rfl
  have hx : (2 ^ 63 : Nat) ≤ (BitVec.ofNat 64 (2 ^ 63)).toNat := by decide
  rcases h (withFrame MemoryState.empty) (BitVec.ofNat 64 (2 ^ 63)) hinv hx with
    ⟨e, h3⟩ | ⟨r, h3, h4, -⟩
  · rw [run_ofWord T call hal] at h3
    rcases mkObj_spec (heapInv_depth hinv ((withFrame MemoryState.empty).depth + 1))
        (ls := [(BitVec.ofNat 64 (2 ^ 63)).toNat])
        (limbs_cons.mpr ⟨BitVec.isLt _, Limbs.nil⟩) (by simp) with ⟨-, h'⟩ | ⟨m', p, d, h5, -, -⟩
    · refine h' ⟨?_, ?_⟩
      · show (withFrame MemoryState.empty).nextBase + _ + _ ≤ _
        rw [hnb]; simp
      · show (withFrame MemoryState.empty).nextBase + _ + _ ≤ (2 ^ 64 : Nat)
        rw [hnb]; simp
    · rw [h5] at h3; cases h3
  · rw [run_ofWord T call hal] at h3
    obtain ⟨⟨m', p⟩, -, h5⟩ := Interp.bind_eq_ok h3
    cases h5
    exact withFrame_killed (m := MemoryState.empty) h4.objects

end PureVeir.Proof.Mpn
