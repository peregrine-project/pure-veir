module

public import PureVeir.Proof.EmitReal.Shared
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The other realised updates on the route without reference counts

The runs of `realIncFn` for the shapes of `Array.set!`, `Array.set`, `Array.swap`,
`Array.swapIfInBounds` and `Array.pop` (`run_realIncFn_4_123`, `_5_123`, `_6_123`, `_2_1`), and
their specifications without `Unreached` (`setBangInc_fn_spec`, `setInc_fn_spec`,
`swapInc_fn_spec`, `swapIfInc_fn_spec`, `popInc_fn_spec`), as `pushInc_fn_spec` in
`Shared.lean`: the increment leaves the array shared, so the update model's shared case applies.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

set_option maxRecDepth 20000 in
/-- The run of `realIncFn` with 4 parameters, the array at 1, passing those at [1, 2, 3]. -/
theorem run_realIncFn_4_123 (Tt : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 : Pointer) :
    runFuncCFG Tt call (k + 1) (realIncFn name 4 1 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3] m =
      (call (sym "pg_arr_inc") #[ptrV p1] { m with depth := m.depth + 1 } >>=
        afterInc m.depth fun m' => call (sym g) #[ptrV p1, ptrV p2, ptrV p3] m') := by
  simp only [runFuncCFG, realIncFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym "pg_arr_inc") #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m1, rs1⟩ <;> simp
  rcases h1 : rs1.toList with _ | ⟨rv1, _ | ⟨_, _⟩⟩ <;> simp [Regs.set, afterInc, retOf, h1]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] m1 with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realIncFn` with 5 parameters, the array at 1, passing those at [1, 2, 3]. -/
theorem run_realIncFn_5_123 (Tt : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 p4 : Pointer) :
    runFuncCFG Tt call (k + 1) (realIncFn name 5 1 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3, ptrV p4] m =
      (call (sym "pg_arr_inc") #[ptrV p1] { m with depth := m.depth + 1 } >>=
        afterInc m.depth fun m' => call (sym g) #[ptrV p1, ptrV p2, ptrV p3] m') := by
  simp only [runFuncCFG, realIncFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym "pg_arr_inc") #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m1, rs1⟩ <;> simp
  rcases h1 : rs1.toList with _ | ⟨rv1, _ | ⟨_, _⟩⟩ <;> simp [Regs.set, afterInc, retOf, h1]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] m1 with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realIncFn` with 6 parameters, the array at 1, passing those at [1, 2, 3]. -/
theorem run_realIncFn_6_123 (Tt : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 p2 p3 p4 p5 : Pointer) :
    runFuncCFG Tt call (k + 1) (realIncFn name 6 1 [1, 2, 3] g) #[ptrV p0, ptrV p1, ptrV p2, ptrV p3, ptrV p4, ptrV p5] m =
      (call (sym "pg_arr_inc") #[ptrV p1] { m with depth := m.depth + 1 } >>=
        afterInc m.depth fun m' => call (sym g) #[ptrV p1, ptrV p2, ptrV p3] m') := by
  simp only [runFuncCFG, realIncFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym "pg_arr_inc") #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m1, rs1⟩ <;> simp
  rcases h1 : rs1.toList with _ | ⟨rv1, _ | ⟨_, _⟩⟩ <;> simp [Regs.set, afterInc, retOf, h1]
  rcases call (sym g) #[.addr (.val p1), .addr (.val p2), .addr (.val p3)] m1 with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

set_option maxRecDepth 20000 in
/-- The run of `realIncFn` with 2 parameters, the array at 1, passing those at [1]. -/
theorem run_realIncFn_2_1 (Tt : MTy → TypeAttr) (call : CallOracle) (k : Nat) (name g : String)
    (m : MemoryState) (p0 p1 : Pointer) :
    runFuncCFG Tt call (k + 1) (realIncFn name 2 1 [1] g) #[ptrV p0, ptrV p1] m =
      (call (sym "pg_arr_inc") #[ptrV p1] { m with depth := m.depth + 1 } >>=
        afterInc m.depth fun m' => call (sym g) #[ptrV p1] m') := by
  simp only [runFuncCFG, realIncFn]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName]
  rcases call (sym "pg_arr_inc") #[.addr (.val p1)] { m with depth := m.depth + 1 } with
    _ | _ | ⟨m1, rs1⟩ <;> simp
  rcases h1 : rs1.toList with _ | ⟨rv1, _ | ⟨_, _⟩⟩ <;> simp [Regs.set, afterInc, retOf, h1]
  rcases call (sym g) #[.addr (.val p1)] m1 with
    _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- The emitted `Array.set!` of the route without reference counts (`lean_array_set`). -/
theorem setBangInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i v : Pointer} {va vv : IVal} {xs : List IVal} {n : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv) (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 4 1 [1, 2, 3] "lean_array_set")
      #[ptrV p0, ptrV a, ptrV i, ptrV v] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs.set n vv) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_4_123]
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
    refine OkOrFail.mono (set_rx hm.arrSet hi1 hva (.arr hva hobj1 hxs1) hi hv1 hXs hXv
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi', p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi', p, hp, hq⟩

/-- The emitted `Array.set` of the route without reference counts (`lean_array_fset`, index in
    bounds). -/
theorem setInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i v p4 : Pointer} {va vv : IVal} {xs : List IVal} {n : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hn : n < xs.length) (hv : RX R E I M vv (adr v))
    (hXs : XVals R xs) (hXv : XVal R vv) (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ adr v :: ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 5 1 [1, 2, 3] "lean_array_fset")
      #[ptrV p0, ptrV a, ptrV i, ptrV v, ptrV p4] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (xs.set n vv) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_5_123]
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
    refine OkOrFail.mono (fset_rx hm.arrFSet hi1 hva (.arr hva hobj1 hxs1) hi hn hv1 hXs hXv
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi', p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi', p, hp, hq⟩

/-- The emitted `Array.swap` of the route without reference counts (`lean_array_fswap`). -/
theorem swapInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i j p4 p5 : Pointer} {va : IVal} {xs : List IVal} {n n' : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hj : NatObj R.nat M (adr j) n') (hXs : XVals R xs)
    (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 6 1 [1, 2, 3] "lean_array_fswap")
      #[ptrV p0, ptrV a, ptrV i, ptrV j, ptrV p4, ptrV p5] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (swapL n n' xs) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_6_123]
    obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
    have he := extends_depth M (M.depth + 1)
    refine OkOrFail.bind (arrInc_call Tt hT hinc hinv hobj hc (hcf ps hobj)) ?_
    rintro ⟨m1, rs1⟩ ⟨hrs, hx1, hi1, hobj1, hsh1⟩
    simp only at hrs
    subst hrs
    simp only [afterInc, ptrV]
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    have hxs1 := rxl_frame hx1 (fun q hq => by simp [hq]) hXs (hxs.mono he)
    refine OkOrFail.mono (swap_rx hm.arrFSwap hi1 hva (.arr hva hobj1 hxs1) hi hj hXs
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi', p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi', p, hp, hq⟩

/-- The emitted `Array.swapIfInBounds` of the route without reference counts
    (`lean_array_swap`). -/
theorem swapIfInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i j : Pointer} {va : IVal} {xs : List IVal} {n n' : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hj : NatObj R.nat M (adr j) n') (hXs : XVals R xs)
    (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 4 1 [1, 2, 3] "lean_array_swap")
      #[ptrV p0, ptrV a, ptrV i, ptrV j] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (swapL n n' xs) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_4_123]
    obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
    have he := extends_depth M (M.depth + 1)
    refine OkOrFail.bind (arrInc_call Tt hT hinc hinv hobj hc (hcf ps hobj)) ?_
    rintro ⟨m1, rs1⟩ ⟨hrs, hx1, hi1, hobj1, hsh1⟩
    simp only at hrs
    subst hrs
    simp only [afterInc, ptrV]
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    have hxs1 := rxl_frame hx1 (fun q hq => by simp [hq]) hXs (hxs.mono he)
    refine OkOrFail.mono (swap_rx hm.arrSwap hi1 hva (.arr hva hobj1 hxs1) hi hj hXs
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi', p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi', p, hp, hq⟩

/-- The emitted `Array.pop` of the route without reference counts (`lean_array_pop`). -/
theorem popInc_fn_spec {sg : IntegerType.Signedness}
    (hT : (Tt (.i 32)).val = .integerType ⟨32, sg⟩) (hm : RtModelsX R E I call)
    (hinc : RunsArrInc Tt call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a : Pointer} {va : IVal} {xs : List IVal} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hXs : XVals R xs)
    (hc : CountOk M (adr a))
    (hcf : ∀ ps, ArrObjAt M (adr a) ps → CountFree R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realIncFn name 2 1 [1] "lean_array_pop") #[ptrV p0, ptrV a] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some xs.dropLast → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realIncFn_2_1]
    obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
    have he := extends_depth M (M.depth + 1)
    refine OkOrFail.bind (arrInc_call Tt hT hinc hinv hobj hc (hcf ps hobj)) ?_
    rintro ⟨m1, rs1⟩ ⟨hrs, hx1, hi1, hobj1, hsh1⟩
    simp only at hrs
    subst hrs
    simp only [afterInc, ptrV]
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    have hxs1 := rxl_frame hx1 (fun q hq => by simp [hq]) hXs (hxs.mono he)
    refine OkOrFail.mono (pop_rx hm.arrPop hi1 hva (.arr hva hobj1 hxs1) hXs
      (fun ps' hps' => .inr hsh1)) fun r ⟨hx, hi', p, hp, hq⟩ =>
        ⟨(hx1.sub fun b hb => by simp [hb]).trans hx, hi', p, hp, hq⟩

end

end PureVeir.Proof
