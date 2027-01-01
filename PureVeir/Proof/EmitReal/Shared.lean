module

public import PureVeir.Proof.EmitReal.Wrap2
public import PureVeir.Proof.RCLink
public import PureVeir.Proof.ReuseInv.Avoid
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The realised updates on the route without reference counts

The code of the route without reference counts (`compileProg … (realInc := true)`, the route of
pass B's output) counts no reference, so a program may use an array after an update of it, while
Lean's runtime allocates arrays with `m_rc = 1` and updates an exclusive array in place. The
emitted function of a realised update is therefore `realIncFn`: `pg_arr_inc` (`arrIncFn`: `pg_inc`
without the test for the largest count) on the array, then the entry point. After the increment the count word is
not `1` (`ArrShared`), so the update model's shared case applies (`UpdOk`, the runtime copies) and
the specification needs no `Unreached`:

* `CountFree R E I T M a`: no value related at a reference of `T` depends on the four bytes of
  the count word at `a` (the frame of the increment). Unlike `Unreached`, it holds for an array
  that a caller still holds: `ArrObjAt` reads no count byte (`countFree_arr`).
* `arrInc_spec`: the run of `pg_arr_inc` on an array object keeps the values at `T`, the array
  object, and leaves the array shared, for a count word below `2^32 − 1` (`CountOk`).
* `pushInc_fn_spec`, …: the specifications of the emitted updates, without `Unreached`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The frame of the count word -/

/-- No value (with its scalar fields inside its objects) related at a reference of `T` depends on
    the count word (the four bytes from `a`): every memory that differs from `M` at most there
    keeps those relations. -/
def CountFree (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (M : MemoryState) (a : Nat) :
    Prop :=
  ∀ m, SameOutside M m a 4 → ∀ (v : IVal) (b : Nat), b ∈ T → XVal R v → RX R E I M v b →
    RX R E I m v b

/-- The count word of the object at `a` is below `2^32 − 1` (the increment does not wrap). -/
def CountOk (M : MemoryState) (a : Nat) : Prop := ∃ c, ScalarAt M a 4 c ∧ c + 1 < 2 ^ 32

section
variable {R : RtCtx} {E : REnc} {I : IntRep}

theorem CountFree.sub {T T' : List Nat} {M : MemoryState} {a : Nat} (h : CountFree R E I T M a)
    (hs : ∀ b ∈ T', b ∈ T) : CountFree R E I T' M a :=
  fun m hm v b hb hx hv => h m hm v b (hs b hb) hx hv

theorem sameOutside_depth {M m : MemoryState} {a n d : Nat}
    (h : SameOutside { M with depth := d } m a n) : SameOutside M m a n :=
  ⟨h.objects, h.globals, h.bytes⟩

/-- The memory one frame deeper keeps `CountFree`. -/
theorem CountFree.depth {T : List Nat} {M : MemoryState} {a : Nat} (h : CountFree R E I T M a)
    (d : Nat) : CountFree R E I T { M with depth := d } a :=
  fun m hs v b hb hx hv =>
    h m (sameOutside_depth hs) v b hb hx (hv.mono (extends_depth { M with depth := d } M.depth))

theorem CountOk.depth {M : MemoryState} {a : Nat} (h : CountOk M a) (d : Nat) :
    CountOk { M with depth := d } a :=
  let ⟨c, hc, hl⟩ := h; ⟨c, hc.mono (extends_depth M d), hl⟩

theorem heapInv_sameOutside {M m : MemoryState} {a n : Nat} (h : HeapInv M)
    (hs : SameOutside M m a n) : HeapInv m := by
  unfold HeapInv GlobalsInRange at *
  rw [hs.objects, hs.globals]; exact h

/-- A read that starts at or after the count word's end is kept by a change of the count word. -/
theorem ScalarAt.of_sameOutside {M m : MemoryState} {a y k w : Nat} (hs : SameOutside M m a 4)
    (h : ScalarAt M y k w) (hy : a + 4 ≤ y) : ScalarAt m y k w := by
  refine ScalarAt.of_bytes hs.objects h fun j hj => hs.bytes _ ?_ (.inr (by omega))
  obtain ⟨o, -, -, -, -, h2, h3⟩ := h.2.1
  simp only [leBytes_length] at h2
  omega

/-- **An array object reads no byte of its count word.** -/
theorem arrObjAt_sameOutside {M m : MemoryState} {a : Nat} {ps : List Nat}
    (hs : SameOutside M m a 4) (h : ArrObjAt M a ps) : ArrObjAt m a ps := by
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hc, hhh, hel⟩ := h
  exact ⟨hev, h7.of_sameOutside hs (by omega), h6.of_sameOutside hs (by omega),
    hsz.of_sameOutside hs (by omega), cap, hcap, hc.of_sameOutside hs (by omega),
    hhh.of_objects hs.objects,
    fun k hk => (hel k hk).of_sameOutside hs (by unfold arrDataOff; omega)⟩

end

/-! ## `pg_arr_inc` -/

section
variable {T : MTy → TypeAttr} {call : CallOracle}

/-- `pg_arr_inc` on an object with count 0, as `incFnLit_zero`. -/
theorem arrIncFn_zero {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0) (h0 : a.address.toNat ≠ 0)
    (hs : ScalarAt m a.address.toNat 4 0) :
    runFuncCFG T call (f + 3) arrIncFn #[.addr (.val a)] m = .ok (callMem m, #[.addr (.val a)]) := by
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, arrIncFn, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32 hT h0 hs]

/-- `pg_arr_inc` on an object with the count `k + 1`, as `incFnLit_count`. -/
theorem arrIncFn_count {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (a : Pointer) (m : MemoryState) (f : Nat) (h : a.address.toNat % 2 = 0)
    (h0 : a.address.toNat ≠ 0) {k : Nat} (hs : ScalarAt m a.address.toNat 4 (k + 1))
    (hk : k + 2 < 2 ^ 32) :
    ∃ m', runFuncCFG T call (f + 4) arrIncFn #[.addr (.val a)] m =
        .ok (m'.popFrame m.depth, #[.addr (.val a)]) ∧
      ScalarAt m' a.address.toNat 4 (k + 2) ∧
      SameOutside ({ m with depth := m.depth + 1 } : MemoryState) m' a.address.toNat 4 := by
  obtain ⟨m', hst, hsc, hso⟩ := store_count (m := ({ m with depth := m.depth + 1 } : MemoryState))
    hs h0 hk
  rw [ptrAt_toNat] at hst
  refine ⟨m', ?_, hsc, hso⟩
  have h' : a.address.toBitVec.toNat % 2 = 0 := by simpa using h
  simp [runFuncCFG, arrIncFn, runFrom, execOps, execOp, regs_set_apply, castSem, binopSem, Regs.int,
    LLVM.IntPred.fromNat, blockOf, bindInto, bindArgs, LLVM.Int.and, LLVM.Int.icmp, LLVM.IntPred.eval,
    lowbit_and, h', h, Id.run, load_depth_i32' hT h0 hs, ofNat32_succ_ne_zero (k := k) (by omega),
    LLVM.Int.add, ofNat32_add_one, hst]

variable {R : RtCtx} {E : REnc} {I : IntRep}

/-- An array object's address is not `0` (objects of positive size start past the arena). -/
theorem arrObjAt_ne_zero {M : MemoryState} {a : Nat} {ps : List Nat} (hinv : HeapInv M)
    (h : ArrObjAt M a ps) : a ≠ 0 := by
  obtain ⟨-, -, -, -, cap, -, -, ⟨o, ho, -, -, h1, h2, -⟩, -⟩ := h
  have := (hinv.2 o ho).2 (by unfold arrDataOff at h2; omega)
  omega

/-- **The increment of an array's count**: `pg_arr_inc` on an array object at `a` (count below
    `2^32 − 1`) returns `a`, keeps the values at `T` (`CountFree`), the array object and `HeapInv`,
    and leaves the array shared. -/
theorem arrInc_spec {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (f : Nat) {Ts : List Nat} {M : MemoryState} {a : Pointer} {ps : List Nat} (hinv : HeapInv M)
    (hobj : ArrObjAt M (adr a) ps) (hc : CountOk M (adr a)) (hf : CountFree R E I Ts M (adr a)) :
    OkOrFail (runFuncCFG T call (f + 4) arrIncFn #[ptrV a] M) fun r =>
      r.2 = #[ptrV a] ∧ ExtendsX R E I Ts M r.1 ∧ HeapInv r.1 ∧ ArrObjAt r.1 (adr a) ps ∧
        ArrShared r.1 (adr a) := by
  have h0 := arrObjAt_ne_zero hinv hobj
  have hev : a.address.toNat % 2 = 0 := hobj.1
  obtain ⟨c, hsc, hcl⟩ := hc
  cases c with
  | zero =>
    rw [ptrV, arrIncFn_zero hT a M (f + 1) hev h0 hsc]
    obtain ⟨hext, hinv'⟩ := callMem_extends hinv
    exact .inr ⟨_, rfl, rfl, hext.toX R E I Ts, hinv', hobj.mono hext,
      ⟨0, hsc.mono hext, by decide⟩⟩
  | succ k =>
    obtain ⟨m', hrun, hsc', hso⟩ := arrIncFn_count hT (call := call) a M f hev h0 hsc (by omega)
    rw [ptrV, hrun]
    have hso' : SameOutside M m' (adr a) 4 := sameOutside_depth hso
    have hpop := extends_popFrame m' M.depth
    refine .inr ⟨_, rfl, rfl, ⟨fun i o hi hfr => ?_, fun p s hp => ?_, ?_, fun v b hb hx hv => ?_⟩,
      heapInv_popFrame (heapInv_sameOutside hinv hso') _,
      (arrObjAt_sameOutside hso' hobj).mono hpop, ⟨k + 2, hsc'.mono hpop, by omega⟩⟩
    · exact hpop.objects i o (by rw [hso'.objects]; exact hi) hfr
    · exact hpop.globalAt p s (by rw [globalAt_of_objects hso'.objects hso'.globals p]; exact hp)
    · rw [hpop.globals, hso'.globals]
    · exact (hf m' hso' v b hb hx hv).mono hpop

end

/-! ## The run of `realIncFn` -/

/-- The part of the run of `realIncFn` after the increment: the call of the entry point and the
    return of its value. -/
def afterInc (d : Nat) (x : MemoryState → Interp (MemoryState × Array RuntimeValue))
    (r : MemoryState × Array RuntimeValue) : Interp (MemoryState × Array RuntimeValue) :=
  match r.2.toList with
  | [_] => retOf d (x r.1)
  | _ => .fail none

set_option maxRecDepth 20000 in
/-- The run of `realIncFn` with 3 parameters, the array at 1, passing those at [1, 2]. -/
theorem run_realIncFn_3_12 (Tt : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 : Pointer) :
    runFuncCFG Tt call (k + 1) (realIncFn name 3 1 [1, 2] g) #[ptrV p0, ptrV p1, ptrV p2] m =
      (call (sym "pg_arr_inc") #[ptrV p1] { m with depth := m.depth + 1 } >>=
        afterInc m.depth fun m' => call (sym g) #[ptrV p1, ptrV p2] m') := by
  simp only [runFuncCFG, realIncFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym "pg_arr_inc") #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m1, rs1⟩ <;> simp
  rcases h1 : rs1.toList with _ | ⟨rv1, _ | ⟨_, _⟩⟩ <;> simp [Regs.set, afterInc, retOf, h1]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2)] m1 with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-! ## The emitted function of a realised builtin -/

/-- Without `realInc` the emitter's function of a realised builtin is `realFn`. -/
theorem realFnOf_false (name : String) (ar : Nat) (sel : List Nat) (g : String) :
    realFnOf false name ar sel g = realFn name ar sel g := by
  simp [realFnOf]

/-- With `realInc` (the route without reference counts) a realised update is `realIncFn` on its
    first selected argument, the array. -/
theorem realFnOf_upd {name : String} {ar : Nat} {a : Nat} {sel : List Nat} {g : String}
    (hg : realUpdG g = true) :
    realFnOf true name ar (a :: sel) g = realIncFn name ar a (a :: sel) g := by
  simp [realFnOf, hg]

/-- With `realInc` the other realised builtins (reads, allocations, `Int`) are `realFn`. -/
theorem realFnOf_nupd {inc : Bool} {name : String} {ar : Nat} {sel : List Nat} {g : String}
    (hg : realUpdG g = false) : realFnOf inc name ar sel g = realFn name ar sel g := by
  simp [realFnOf, hg]

/-! ## The emitted updates, without `Unreached` -/

/-- The oracle runs the module's `pg_arr_inc` (at a fuel of at least 4, as the owned-only knots run
    `pg_inc`). -/
def RunsArrInc (Tt : MTy → TypeAttr) (call : CallOracle) : Prop :=
  ∃ f, ∀ args m, call (sym "pg_arr_inc") args m = runFuncCFG Tt call (f + 4) arrIncFn args m

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- The increment before an update, in the frame of the emitted function: from the caller's
    memory `M`, the oracle's `pg_arr_inc` at `{M with depth := M.depth + 1}` keeps the values at
    `Ts`, the array object and `HeapInv`, and leaves the array shared. -/
theorem arrInc_call {sg : IntegerType.Signedness} (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩)
    (hinc : RunsArrInc Tt call) {Ts : List Nat} {M : MemoryState} {a : Pointer} {ps : List Nat}
    (hinv : HeapInv M) (hobj : ArrObjAt M (adr a) ps) (hc : CountOk M (adr a))
    (hf : CountFree R E I Ts M (adr a)) :
    OkOrFail (call (sym "pg_arr_inc") #[ptrV a] { M with depth := M.depth + 1 }) fun r =>
      r.2 = #[ptrV a] ∧ ExtendsX R E I Ts { M with depth := M.depth + 1 } r.1 ∧ HeapInv r.1 ∧
        ArrObjAt r.1 (adr a) ps ∧ ArrShared r.1 (adr a) := by
  obtain ⟨f, hf'⟩ := hinc
  rw [hf']
  exact arrInc_spec hT f (heapInv_depth hinv _) (hobj.mono (extends_depth M _)) (hc.depth _)
    (hf.depth _)

/-- **The emitted `Array.push` on the route without reference counts** (`realIncFn`,
    `lean_array_push`): for the array value `va` (elements `xs`) and the value `vv`, the result
    realises every value that encodes `xs ++ [vv]`, and the values at `T` are kept, with no
    condition on who else holds the array: the count of the array before the update is
    incremented, so the runtime copies it. -/
theorem pushInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a v : Pointer} {va vv : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv) (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 3 1 [1, 2] "lean_array_push")
      #[ptrV p0, ptrV a, ptrV v] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs ++ [vv]) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_3_12]
    obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
    have he := extends_depth M (M.depth + 1)
    refine OkOrFail.bind (arrInc_call Tt hT hinc hinv hobj hc (hcf ps hobj)) ?_
    rintro ⟨m1, rs1⟩ ⟨hrs, hx1, hi1, hobj1, hsh1⟩
    simp only at hrs
    subst hrs
    simp only [afterInc, ptrV]
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    have hxs1 := rxl_frame hx1 (fun q hq => by simp [hq]) hXs (hxs.mono he)
    have hv1 := hx1.vals _ _ (by simp) hXv (hv.mono he)
    refine OkOrFail.mono (push_rx hm.arrPush hi1 hva (.arr hva hobj1 hxs1) hv1 hXs hXv
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi, p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi, p, hp, hq⟩

end

/-! ## `CountFree` for a held array of boxed elements -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep}

/-- A one-byte or four-byte scalar is unique. -/
theorem ScalarAt.unique_le4 {m : MemoryState} {a k w w' : Nat} (hk : k ≤ 4)
    (h : ScalarAt m a k w) (h' : ScalarAt m a k w') : w = w' := by
  have hb : ∀ i, i < k → (w / 2 ^ (8 * i)) % 256 = (w' / 2 ^ (8 * i)) % 256 := by
    intro i hi
    have e1 := h.2.2 i (by simpa using hi)
    have e2 := h'.2.2 i (by simpa using hi)
    rw [e1] at e2
    simp only [leBytes_getElem] at e2
    injection e2 with e3
    have := congrArg UInt8.toNat e3
    simpa [UInt8.toNat_ofNat] using this
  have h1 := h.1
  have h2 := h'.1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · simp at h1 h2; omega
  · have := hb 0 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega); have := hb 2 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega); have := hb 2 (by omega)
    have := hb 3 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega

/-- **A value related at a box reads no memory** (for integer representations without objects):
    it stays related in every memory. -/
theorem rx_box_free (hI : ∀ m b z, ¬ I.At m b z) {M m : MemoryState} {v : IVal} {b : Nat}
    (h : RX R E I M v b) (hb : b % 2 = 1) : RX R E I m v b := by
  cases h with
  | arr _ hobj => exact absurd hobj.1 (by omega)
  | int h1 h2 h3 =>
    rcases h3 with h3 | ⟨-, h3⟩
    · exact .int h1 h2 (.inl h3)
    · exact absurd h3 (hI _ _ _)
  | byt _ _ _ hobj => exact absurd hobj.1 (by omega)
  | erased h1 h2 => exact .erased h1 h2
  | num h1 h2 =>
    rcases h2 with h2 | ⟨-, h2⟩
    · exact .num h1 (.inl h2)
    · exact absurd (R.nat.tag h2).2.1 (by omega)
  | ctorBox h1 h2 h3 h4 h5 h6 => exact .ctorBox h1 h2 h3 h4 h5 h6
  | ctor _ hhd => exact absurd hhd.2.2.2 (by omega)
  | pap _ hcl => exact absurd hcl.1.2.2.2 (by omega)

theorem rxl_box_free (hI : ∀ m b z, ¬ I.At m b z) {M m : MemoryState} :
    ∀ {vs : List IVal} {ps : List Nat}, RXL R E I M vs ps → (∀ p ∈ ps, p % 2 = 1) →
      RXL R E I m vs ps
  | [], [], _, _ => .lnil
  | _ :: _, [], h, _ => by cases h
  | [], _ :: _, h, _ => by cases h
  | _ :: _, _ :: _, h, hp => by
    cases h with
    | lcons h1 h2 =>
      exact .lcons (rx_box_free hI h1 (hp _ (by simp)))
        (rxl_box_free hI h2 fun p hq => hp p (by simp [hq]))

theorem arrObjAt_unique' {m : MemoryState} {a : Nat} {ps qs : List Nat} (h : ArrObjAt m a ps)
    (h' : ArrObjAt m a qs) : ps = qs := by
  obtain ⟨_, _, _, hsz, _, _, _, _, hel⟩ := h
  obtain ⟨_, _, _, hsz', _, _, _, _, hel'⟩ := h'
  have hl : ps.length = qs.length := PtrAt.unique hsz hsz'
  exact List.ext_getElem hl fun k h1 h2 => PtrAt.unique (hel k h1) (hel' k h2)

/-- **`CountFree` for a held array**: for an array object at `a` with a count word other than `0`
    (Lean's runtime allocates arrays with `m_rc = 1`) and boxed elements, and references `Ts` that
    are `a` or boxes, no value at `Ts` reads the count word (an integer representation without
    objects). In particular the array itself may be among the references the caller holds after
    the update. -/
theorem countFree_arr (hI : ∀ m b z, ¬ I.At m b z) {Ts : List Nat} {M : MemoryState} {a : Nat}
    {ps : List Nat} (hobj : ArrObjAt M a ps) (hcnt : ∃ c, ScalarAt M a 4 c ∧ c ≠ 0)
    (hps : ∀ p ∈ ps, p % 2 = 1) (hTs : ∀ b ∈ Ts, b = a ∨ b % 2 = 1) :
    CountFree R E I Ts M a := by
  intro m hs v b hb _ hv
  rcases hTs b hb with rfl | hodd
  · obtain ⟨c, hc, hc0⟩ := hcnt
    have hev : b % 2 = 0 := hobj.1
    cases hv with
    | arr h1 hobj' hxs =>
      have := arrObjAt_unique' hobj hobj'
      subst this
      exact .arr h1 (arrObjAt_sameOutside hs hobj') (rxl_box_free hI hxs hps)
    | int h1 h2 h3 =>
      rcases h3 with ⟨-, h3⟩ | ⟨-, h3⟩
      · unfold intBoxWord at h3; omega
      · exact absurd h3 (hI _ _ _)
    | byt _ _ _ hobj' =>
      have := ScalarAt.unique_le4 (by omega) hobj'.2.1 hobj.2.1
      simp [arrTag, bytTag] at this
    | erased _ h2 => unfold boxWord at h2; omega
    | num h1 h2 =>
      rcases h2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · unfold boxWord at h2; omega
      · have := ScalarAt.unique_le4 (by omega) (R.nat.tag h2).2.2 hobj.2.1
        simp [arrTag] at this
    | ctorBox _ _ _ _ _ h6 => unfold boxWord at h6; omega
    | ctor _ hhd => exact absurd (ScalarAt.unique_le4 (by omega) hhd.count_zero hc) (by omega)
    | pap _ hcl => exact absurd (ScalarAt.unique_le4 (by omega) hcl.1.count_zero hc) (by omega)
  · exact rx_box_free hI hv hodd

end

/-! ## A program that uses an array after updating it -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- **The use of an array after an update of it** (`let b := a.push v; … a …`, which Lean's own
    IR compiles with an `inc a` before the push): the emitted `Array.push` of the route without
    reference counts returns the pushed array and keeps the old one, which is still related to
    its value `va` in the memory after the call, so a later read of `a` (`size_fn_spec`,
    `getInternal_fn_spec`, …) sees the elements before the push. -/
theorem pushInc_keeps_arg {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {M : MemoryState} {p0 a v : Pointer}
    {va vv : IVal} {xs : List IVal} (hinv : HeapInv M) (hva : E.arr va = some xs)
    (ha : RX R E I M va (adr a)) (hv : RX R E I M vv (adr v)) (hXs : XVals R xs)
    (hXv : XVal R vv) (hXa : XVal R va) (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (adr a :: adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 3 1 [1, 2] "lean_array_push")
      #[ptrV p0, ptrV a, ptrV v] M) fun r => HeapInv r.1 ∧ RX R E I r.1 va (adr a) ∧
        ∃ p : Pointer, r.2 = #[ptrV p] ∧ ∀ w, E.arr w = some (xs ++ [vv]) → RX R E I r.1 w (adr p) :=
  OkOrFail.mono (pushInc_fn_spec Tt (T := [adr a]) hT hm hinc k name hinv hva ha hv hXs hXv hc hcf)
    fun _ ⟨hx, hi, p, hp, hq⟩ => ⟨hi, hx.vals _ _ (by simp) hXa ha, p, hp, hq⟩

/-- The same for an array of boxed elements with a count other than `0` (as Lean's runtime
    allocates it) and a boxed pushed value, for an integer representation without objects:
    `CountFree` is discharged by `countFree_arr`. -/
theorem pushInc_keeps_arg_boxes {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (hI : ∀ m b z, ¬ I.At m b z) (k : Nat) (name : String)
    {M : MemoryState} {p0 a v : Pointer} {va vv : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv) (hXa : XVal R va)
    (hcnt : ∃ c, ScalarAt M (adr a) 4 c ∧ c ≠ 0 ∧ c + 1 < 2 ^ 32)
    (hps : ∀ ps, ArrObjAt M (adr a) ps → ∀ p ∈ ps, p % 2 = 1) (hvb : adr v % 2 = 1) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 3 1 [1, 2] "lean_array_push")
      #[ptrV p0, ptrV a, ptrV v] M) fun r => HeapInv r.1 ∧ RX R E I r.1 va (adr a) ∧
        ∃ p : Pointer, r.2 = #[ptrV p] ∧ ∀ w, E.arr w = some (xs ++ [vv]) → RX R E I r.1 w (adr p) := by
  obtain ⟨c, hc, hc0, hc1⟩ := hcnt
  refine pushInc_keeps_arg Tt hT hm hinc k name hinv hva ha hv hXs hXv hXa ⟨c, hc, hc1⟩
    fun ps hobj => countFree_arr hI hobj ⟨c, hc, hc0⟩ (hps ps hobj) fun b hb => ?_
  simp only [List.mem_cons] at hb
  rcases hb with rfl | rfl | hb
  · exact .inl rfl
  · exact .inr hvb
  · exact .inr (hps ps hobj b hb)

end

end PureVeir.Proof
