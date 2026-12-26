module

public import PureVeir.Proof.EmitReal.Models
public import PureVeir.Proof.PrimSpec
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The emitted functions of the realised builtins

The emitter compiles a realised `Array` or `Int` builtin `f` of `realCall?` to `realFn`: one call
of the runtime's entry point on the arguments that the entry point takes (the erased type
arguments and proofs that pass B passes are dropped). This file gives the run of `realFn`
(`run_realFn`) and, per entry, its specification over `RX` (`RealFnSpec`): for arguments related
to the λpure arguments `vs` and the λpure result `w = fI vs`, the run fails or returns a word
related to `w`, the values at the held references `T` kept.

The λpure meaning `fI` is pass B's (`gFOI`, lean-to-lambdabox); here it is a parameter, with the
statement that it computes the operation on the encodings (`PushAgree`, …), which
lean-to-lambdabox proves for its table.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The run of `realFn` -/

/-- The return of the value of a call: the part of the run of `realFn` after the call. -/
def retOf (d : Nat) (x : Interp (MemoryState × Array RuntimeValue)) :
    Interp (MemoryState × Array RuntimeValue) :=
  x >>= fun r => match r.2.toList with
    | [rv] => .ok (r.1.popFrame d, #[rv])
    | _ => .fail none

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 1 parameters passing those at [0]. -/
theorem run_realFn_1_0 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 1 [0] g) #[ptrV p0] m =
      retOf m.depth (call (sym g) #[ptrV p0] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p0)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 2 parameters passing those at [1]. -/
theorem run_realFn_2_1 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 2 [1] g) #[ptrV p0, ptrV p1] m =
      retOf m.depth (call (sym g) #[ptrV p1] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 2 parameters passing those at [0, 1]. -/
theorem run_realFn_2_01 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 2 [0, 1] g) #[ptrV p0, ptrV p1] m =
      retOf m.depth (call (sym g) #[ptrV p0, ptrV p1] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p0), .addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 3 parameters passing those at [1, 2]. -/
theorem run_realFn_3_12 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 3 [1, 2] g) #[ptrV p0, ptrV p1, ptrV p2] m =
      retOf m.depth (call (sym g) #[ptrV p1, ptrV p2] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 3 parameters passing those at [0, 1]. -/
theorem run_realFn_3_01 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 3 [0, 1] g) #[ptrV p0, ptrV p1, ptrV p2] m =
      retOf m.depth (call (sym g) #[ptrV p0, ptrV p1] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p0), .addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 4 parameters passing those at [1, 2]. -/
theorem run_realFn_4_12 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 4 [1, 2] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3] m =
      retOf m.depth (call (sym g) #[ptrV p1, ptrV p2] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 4 parameters passing those at [1, 2, 3]. -/
theorem run_realFn_4_123 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 4 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3] m =
      retOf m.depth (call (sym g) #[ptrV p1, ptrV p2, ptrV p3] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 5 parameters passing those at [1, 2, 3]. -/
theorem run_realFn_5_123 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 p4 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 5 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3, ptrV p4] m =
      retOf m.depth (call (sym g) #[ptrV p1, ptrV p2, ptrV p3] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realFn` with 6 parameters passing those at [1, 2, 3]. -/
theorem run_realFn_6_123 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 p4 p5 : Pointer) :
    runFuncCFG T call (k + 1) (realFn name 6 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3, ptrV p4, ptrV p5] m =
      retOf m.depth (call (sym g) #[ptrV p1, ptrV p2, ptrV p3] { m with depth := m.depth + 1 }) := by
  simp only [runFuncCFG, realFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

/-! ## The frame across the call -/

/-- The postcondition of a realised builtin: the frame `ExtendsX T` from `M`, and a result word
    with the property `Q`. -/
def RealPost (R : RtCtx) (E : REnc) (I : IntRep) (T : List Nat) (M : MemoryState)
    (Q : MemoryState → Nat → Prop) (r : MemoryState × Array RuntimeValue) : Prop :=
  ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ Q r.1 (adr p)


section
variable {R : RtCtx} {E : REnc} {I : IntRep}

/-- The memory one frame deeper keeps the values, the array objects and `Unreached`. -/
theorem Unreached.depth {T : List Nat} {M : MemoryState} {a : Nat} (h : Unreached R E I T M a)
    (d : Nat) : Unreached R E I T { M with depth := d } a := by
  intro m hs v b hb hx hv
  have hs' : InPlaceAt M m a := ⟨hs.objects, hs.globalAt, hs.globals, hs.bytes⟩
  exact h m hs' v b hb hx (hv.mono (extends_depth { M with depth := d } M.depth))

/-- **The postcondition of a realised builtin from the model of its entry point**: the run of
    `realFn` returns the entry point's result, with the frame `ExtendsX T` from the caller's
    memory. -/
theorem retOf_spec {T : List Nat} {m : MemoryState} {x : Interp (MemoryState × Array RuntimeValue)}
    (Q : MemoryState → Nat → Prop) (hQ : ∀ m₁ m₂ a, Extends m₁ m₂ → Q m₁ a → Q m₂ a)
    (hc : OkOrFail x (RealPost R E I T { m with depth := m.depth + 1 } Q)) :
    OkOrFail (retOf m.depth x) (RealPost R E I T m Q) := by
  rcases hc with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hx, hi, p, hrs, hq⟩
  · exact .inl ⟨e, by rw [retOf, he]; rfl⟩
  · simp only at hrs; subst hrs
    refine .inr ⟨(m'.popFrame m.depth, #[ptrV p]), by rw [retOf, he]; rfl, ?_, ?_, p, rfl, ?_⟩
    · exact (((extends_depth m _).toX R E I T).trans hx).trans
        ((extends_popFrame _ _).toX R E I T)
    · exact heapInv_popFrame hi _
    · exact hQ _ _ _ (extends_popFrame _ _) hq

/-- The postcondition of an `Int` entry point (`RtAlloc`) gives the frame for every `T`. -/
theorem rtAlloc_post {T : List Nat} {m₁ : MemoryState} {x : Interp (MemoryState × Array RuntimeValue)}
    {Q : MemoryState → Nat → Prop}
    (h : OkOrFail x fun r => RtAlloc m₁ r.1 ∧ ∃ p : Pointer, r.2 = #[ptrV p] ∧ Q r.1 (adr p)) :
    OkOrFail x (RealPost R E I T m₁ Q) :=
  OkOrFail.mono h fun _ ⟨ha, p, hp, hq⟩ => ⟨ha.ext.toX R E I T, ha.heap, p, hp, hq⟩

end

/-! ## The specification of the emitted functions, per entry -/

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- The emitted `Array.push` (`lean_array_push`): for the array value `va` (elements `xs`) and
    the value `vv`, the result realises every value that encodes `xs ++ [vv]`. -/
theorem push_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a v : Pointer} {va vv : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 3 [1, 2] "lean_array_push")
      #[ptrV p0, ptrV a, ptrV v] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs ++ [vv]) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_3_12]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact push_rx hm.arrPush (heapInv_depth hinv _) hva (ha.mono he) (hv.mono he) hXs hXv
      (fun ps hps => .inl ((hu ps (by
        have := hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth); exact this)).depth _))

/-- The emitted `Array.set!` (`lean_array_set`). -/
theorem setBang_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i v : Pointer} {va vv : IVal} {xs : List IVal} {n : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 4 [1, 2, 3] "lean_array_set")
      #[ptrV p0, ptrV a, ptrV i, ptrV v] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs.set n vv) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_4_123]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact set_rx hm.arrSet (heapInv_depth hinv _) hva (ha.mono he) (hi.mono he) (hv.mono he) hXs hXv
      (fun ps hps => .inl ((hu ps (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth))).depth _))

/-- The emitted `Array.set` (`lean_array_fset`, index in bounds). -/
theorem set_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i v p4 : Pointer} {va vv : IVal} {xs : List IVal} {n : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hn : n < xs.length) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 5 [1, 2, 3] "lean_array_fset")
      #[ptrV p0, ptrV a, ptrV i, ptrV v, ptrV p4] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs.set n vv) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_5_123]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact fset_rx hm.arrFSet (heapInv_depth hinv _) hva (ha.mono he) (hi.mono he) hn (hv.mono he)
      hXs hXv
      (fun ps hps => .inl ((hu ps (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth))).depth _))

/-- The emitted `Array.pop` (`lean_array_pop`). -/
theorem pop_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hXs : XVals R xs)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 2 [1] "lean_array_pop") #[ptrV p0, ptrV a] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some xs.dropLast → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_2_1]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact pop_rx hm.arrPop (heapInv_depth hinv _) hva (ha.mono he) hXs
      (fun ps hps => .inl ((hu ps (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth))).depth _))

/-- The emitted `Array.size` (`lean_array_get_size`). -/
theorem size_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hn : E.Plain (.num xs.length)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 2 [1] "lean_array_get_size") #[ptrV p0, ptrV a] M)
      (RealPost R E I T M fun m' q => RX R E I m' (.num xs.length) q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_2_1]
    have he := extends_depth M (M.depth + 1)
    exact retOf_spec _ (fun _ _ _ he' (h : RX R E I _ _ _) => h.mono he')
      (size_rx hm.arrSize (heapInv_depth hinv _) hva (ha.mono he) hn)

/-- The emitted `Array.getInternal` (`lean_array_fget`, index in bounds), when the element words
    are among the held references `T`. -/
theorem getInternal_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i p3 : Pointer} {va : IVal} {xs : List IVal} {n : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hn : n < xs.length) (hXs : XVals R xs)
    (hT : ∀ ps, ArrObjAt M (adr a) ps → ∀ q ∈ ps, q ∈ T) :
    OkOrFail (runFuncCFG Tt call k (realFn name 4 [1, 2] "lean_array_fget")
      #[ptrV p0, ptrV a, ptrV i, ptrV p3] M)
      (RealPost R E I T M fun m' q => RX R E I m' xs[n] q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_4_12]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : RX R E I _ _ _) => h.mono he') ?_
    refine OkOrFail.mono (fget_rx (T := T) hm.arrFGet (heapInv_depth hinv _) hva (ha.mono he)
      (hi.mono he) hn hXs (fun ps hps => hT ps
        (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth)))) fun r h => ?_
    obtain ⟨hx, hi', x, hr, hrx⟩ := h
    exact ⟨hx, hi', x, hr, hrx⟩

/-- The value of an integer word: `RX` at a value that encodes the integer. -/
theorem rx_of_intObj {m : MemoryState} {w : IVal} {z : Int} {a : Nat}
    (h1 : E.arr w = Option.none) (h2 : E.int w = some z) (h : IntObj I m a z) : RX R E I m w a :=
  .int h1 h2 h

/-- The emitted binary `Int` operations (`lean_int_add`, …): for integer values `va`, `vb` the
    result realises every value that encodes `op y z`. -/
theorem int2_fn_spec {g : String} {op : Int → Int → Int} (hmod : IntFn2X I (call (sym g)) op)
    (k : Nat) (name : String) {T : List Nat} {M : MemoryState} {a b : Pointer} {va vb : IVal}
    {y z : Int} (hinv : HeapInv M) (hya : E.arr va = Option.none) (hy : E.int va = some y)
    (hzb : E.arr vb = Option.none) (hz : E.int vb = some z) (ha : RX R E I M va (adr a))
    (hb : RX R E I M vb (adr b)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 2 [0, 1] g) #[ptrV a, ptrV b] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = Option.none → E.int w = some (op y z) →
        RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_2_01]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → _ → RX R E I _ w _) w h1 h2 => (h w h1 h2).mono he') ?_
    exact rtAlloc_post (OkOrFail.mono (hmod _ a b y z (heapInv_depth hinv _)
      (rx_int_inv hy (ha.mono he) hya) (rx_int_inv hz (hb.mono he) hzb))
      fun _ ⟨hr, p, hp, hq⟩ => ⟨hr, p, hp, fun _ h1 h2 => rx_of_intObj h1 h2 hq⟩)

/-- The emitted unary `Int` operation `Int.neg` (`lean_int_neg`). -/
theorem int1_fn_spec {g : String} {op : Int → Int} (hmod : IntFn1X I (call (sym g)) op)
    (k : Nat) (name : String) {T : List Nat} {M : MemoryState} {a : Pointer} {va : IVal}
    {z : Int} (hinv : HeapInv M) (hza : E.arr va = Option.none) (hz : E.int va = some z)
    (ha : RX R E I M va (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 1 [0] g) #[ptrV a] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = Option.none → E.int w = some (op z) →
        RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_1_0]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → _ → RX R E I _ w _) w h1 h2 => (h w h1 h2).mono he') ?_
    exact rtAlloc_post (OkOrFail.mono (hmod _ a z (heapInv_depth hinv _)
      (rx_int_inv hz (ha.mono he) hza))
      fun _ ⟨hr, p, hp, hq⟩ => ⟨hr, p, hp, fun _ h1 h2 => rx_of_intObj h1 h2 hq⟩)

/-- The emitted `Int.ofNat`, `Int.negSucc` (`lean_nat_to_int`, `lean_int_neg_succ_of_nat`). -/
theorem intOfNat_fn_spec {g : String} {op : Nat → Int} (hmod : IntOfNatX R I (call (sym g)) op)
    (k : Nat) (name : String) {T : List Nat} {M : MemoryState} {a : Pointer} {n : Nat}
    (hinv : HeapInv M) (ha : RX R E I M (.num n) (adr a)) (hn : E.Plain (.num n)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 1 [0] g) #[ptrV a] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = Option.none → E.int w = some (op n) →
        RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_1_0]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → _ → RX R E I _ w _) w h1 h2 => (h w h1 h2).mono he') ?_
    exact rtAlloc_post (OkOrFail.mono (hmod _ a n (heapInv_depth hinv _)
      (rx_num_inv (ha.mono he) hn))
      fun _ ⟨hr, p, hp, hq⟩ => ⟨hr, p, hp, fun _ h1 h2 => rx_of_intObj h1 h2 hq⟩)

/-- The emitted `Int.natAbs` (`lean_nat_abs`). -/
theorem natAbs_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {a : Pointer} {va : IVal} {z : Int} (hinv : HeapInv M)
    (hza : E.arr va = Option.none) (hz : E.int va = some z) (ha : RX R E I M va (adr a))
    (hn : E.Plain (.num z.natAbs)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 1 [0] "lean_nat_abs") #[ptrV a] M)
      (RealPost R E I T M fun m' q => RX R E I m' (.num z.natAbs) q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_1_0]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : RX R E I _ _ _) => h.mono he') ?_
    exact rtAlloc_post (OkOrFail.mono (hm.intNatAbs _ a z (heapInv_depth hinv _)
      (rx_int_inv hz (ha.mono he) hza))
      fun _ ⟨hr, p, hp, hq⟩ => ⟨hr, p, hp, .num hn hq⟩)

end

end PureVeir.Proof
