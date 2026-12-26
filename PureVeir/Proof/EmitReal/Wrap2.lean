module

public import PureVeir.Proof.EmitReal.Wrap

/-!
# The emitted functions of the remaining realised builtins

The specifications of `realFn` for the realised builtins whose models (`Models.lean`) and runs
(`run_realFn_*`, `Wrap.lean`) are given without a specification: `Array.swap`
(`lean_array_fswap`), `Array.swapIfInBounds` (`lean_array_swap`), `Array.emptyWithCapacity` and
`Array.mkEmpty` (both `lean_mk_empty_array_with_capacity`: one theorem, the function's name is a
parameter), `Array.replicate` (`lean_mk_array`) and `Int.divExact` (`lean_int_div_exact`). The
shape is that of `push_fn_spec`: the run fails or returns a word related by `RX` to every value
that encodes the result, with the frame `ExtendsX T` from the caller's memory.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The swap of the entries at `k` and `l` of a list (unchanged when one is out of bounds):
    `swapW` on any list. -/
def swapL {α : Type} (k l : Nat) (xs : List α) : List α :=
  match xs[k]?, xs[l]? with
  | some x, some y => (xs.set k y).set l x
  | _, _ => xs

theorem swapW_eq (k l : Nat) (ps : List Nat) : swapW k l ps = swapL k l ps := by
  unfold swapW swapL; cases ps[k]? <;> cases ps[l]? <;> rfl

section
variable {R : RtCtx} {E : REnc} {I : IntRep} {m : MemoryState}

theorem rxl_swapL {vs : List IVal} {ps : List Nat} (h : RXL R E I m vs ps) (k l : Nat) :
    RXL R E I m (swapL k l vs) (swapL k l ps) := by
  have hlen := h.length
  unfold swapL
  by_cases hk : k < vs.length
  · by_cases hl : l < vs.length
    · obtain ⟨hkp, hrk⟩ := rxl_getElem h hk
      obtain ⟨hlp, hrl⟩ := rxl_getElem h hl
      rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hl,
        List.getElem?_eq_getElem hkp, List.getElem?_eq_getElem hlp]
      exact rxl_set (rxl_set h k hrl) l hrk
    · rw [List.getElem?_eq_none (by omega : vs.length ≤ l),
        List.getElem?_eq_none (by omega : ps.length ≤ l)]
      cases vs[k]? <;> cases ps[k]? <;> exact h
  · rw [List.getElem?_eq_none (by omega : vs.length ≤ k),
      List.getElem?_eq_none (by omega : ps.length ≤ k)]
    exact h

theorem rxl_replicate {v : IVal} {p : Nat} (hv : RX R E I m v p) :
    ∀ n, RXL R E I m (List.replicate n v) (List.replicate n p)
  | 0 => .lnil
  | n + 1 => .lcons hv (rxl_replicate hv n)

/-- **`swap` on values** (`lean_array_fswap`, `lean_array_swap`): the result is related to every
    value that encodes the swapped elements. -/
theorem swap_rx {f : RtFn} (hf : ArrSwapX R E I f) {T : List Nat} {M : MemoryState}
    {a i j : Pointer} {va : IVal} {xs : List IVal} {k l : Nat} {m₀ : MemoryState} (hinv : HeapInv M)
    (hva : E.arr va = some xs) (ha : RX R E I M va (adr a)) (hi : NatObj R.nat m₀ (adr i) k)
    (hj : NatObj R.nat m₀ (adr j) l) (hXs : XVals R xs)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → UpdOk R E I (T ++ ps) M (adr a)) :
    OkOrFail (f #[ptrV a, ptrV i, ptrV j] M) fun r => ExtendsX R E I T M r.1 ∧ HeapInv r.1 ∧
      ∃ p : Pointer, r.2 = #[ptrV p] ∧
        ∀ w, E.arr w = some (swapL k l xs) → RX R E I r.1 w (adr p) := by
  obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
  have := hf i j k l m₀ hi hj (T ++ ps) M a ps hinv hobj (hu ps hobj)
  refine OkOrFail.mono this fun r ⟨hx, hi', p, hp, hobj'⟩ => ⟨hx.sub fun b hb => by simp [hb],
    hi', p, hp, fun w hw => .arr hw (by rw [← swapW_eq]; exact hobj')
      (rxl_swapL (rxl_frame hx (fun q hq => by simp [hq]) hXs hxs) k l)⟩

end

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- The emitted `Array.swap` (`lean_array_fswap`; the bound proofs are the parameters 4, 5). -/
theorem swap_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 a i j p4 p5 : Pointer} {va : IVal} {xs : List IVal} {n n' : Nat}
    (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hj : NatObj R.nat M (adr j) n') (hXs : XVals R xs)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 6 [1, 2, 3] "lean_array_fswap")
      #[ptrV p0, ptrV a, ptrV i, ptrV j, ptrV p4, ptrV p5] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (swapL n n' xs) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_6_123]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact swap_rx hm.arrFSwap (heapInv_depth hinv _) hva (ha.mono he) (hi.mono he) (hj.mono he) hXs
      (fun ps hps => .inl ((hu ps (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth))).depth _))

/-- The emitted `Array.swapIfInBounds` (`lean_array_swap`; out of bounds the array unchanged). -/
theorem swapIfInBounds_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String)
    {T : List Nat} {M : MemoryState} {p0 a i j : Pointer} {va : IVal} {xs : List IVal}
    {n n' : Nat} (hinv : HeapInv M) (hva : E.arr va = some xs) (ha : RX R E I M va (adr a))
    (hi : NatObj R.nat M (adr i) n) (hj : NatObj R.nat M (adr j) n') (hXs : XVals R xs)
    (hu : ∀ ps, ArrObjAt M (adr a) ps → Unreached R E I (T ++ ps) M (adr a)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 4 [1, 2, 3] "lean_array_swap")
      #[ptrV p0, ptrV a, ptrV i, ptrV j] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (swapL n n' xs) → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_4_123]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact swap_rx hm.arrSwap (heapInv_depth hinv _) hva (ha.mono he) (hi.mono he) (hj.mono he) hXs
      (fun ps hps => .inl ((hu ps (hps.mono (extends_depth { M with depth := M.depth + 1 } M.depth))).depth _))

/-- The emitted `Array.emptyWithCapacity` and `Array.mkEmpty`
    (`lean_mk_empty_array_with_capacity`): the result realises every value that encodes the
    empty array. -/
theorem empty_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 c : Pointer} {n : Nat} (hinv : HeapInv M)
    (hc : NatObj R.nat M (adr c) n) :
    OkOrFail (runFuncCFG Tt call k (realFn name 2 [1] "lean_mk_empty_array_with_capacity")
      #[ptrV p0, ptrV c] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some [] → RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_2_1]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact OkOrFail.mono (hm.arrEmpty T _ c n (heapInv_depth hinv _) (hc.mono he))
      fun _ ⟨hx, hi, p, hp, ho⟩ => ⟨hx, hi, p, hp, fun _ hw => .arr hw ho .lnil⟩

/-- The emitted `Array.replicate` (`lean_mk_array`): the result realises every value that
    encodes `n` copies of `vv`. -/
theorem replicate_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 c v : Pointer} {vv : IVal} {n : Nat} (hinv : HeapInv M)
    (hc : NatObj R.nat M (adr c) n) (hv : RX R E I M vv (adr v)) (hXv : XVal R vv) :
    OkOrFail (runFuncCFG Tt call k (realFn name 3 [1, 2] "lean_mk_array")
      #[ptrV p0, ptrV c, ptrV v] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = some (List.replicate n vv) →
        RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_3_12]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → RX R E I _ w _) w hw => (h w hw).mono he') ?_
    exact OkOrFail.mono (hm.arrRepl (T ++ [adr v]) _ c v n (heapInv_depth hinv _) (hc.mono he))
      fun _ ⟨hx, hi, p, hp, ho⟩ => ⟨hx.sub fun b hb => by simp [hb], hi, p, hp,
        fun _ hw => .arr hw ho (rxl_replicate (hx.vals _ _ (by simp) hXv (hv.mono he)) n)⟩

/-- The emitted `Int.divExact` (`lean_int_div_exact`; the divisibility proof is the parameter 2):
    the result realises every value that encodes `y / z`. -/
theorem divExact_fn_spec (hm : RtModelsX R E I call) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {a b p2 : Pointer} {va vb : IVal} {y z : Int} (hinv : HeapInv M)
    (hya : E.arr va = Option.none) (hy : E.int va = some y)
    (hzb : E.arr vb = Option.none) (hz : E.int vb = some z) (ha : RX R E I M va (adr a))
    (hb : RX R E I M vb (adr b)) :
    OkOrFail (runFuncCFG Tt call k (realFn name 3 [0, 1] "lean_int_div_exact")
      #[ptrV a, ptrV b, ptrV p2] M)
      (RealPost R E I T M fun m' q => ∀ w, E.arr w = Option.none → E.int w = some (y / z) →
        RX R E I m' w q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    rw [run_realFn_3_01]
    have he := extends_depth M (M.depth + 1)
    refine retOf_spec _ (fun _ _ _ he' (h : ∀ w, _ → _ → RX R E I _ w _) w h1 h2 => (h w h1 h2).mono he') ?_
    exact rtAlloc_post (OkOrFail.mono (hm.intDivExact _ a b y z (heapInv_depth hinv _)
      (rx_int_inv hy (ha.mono he) hya) (rx_int_inv hz (hb.mono he) hzb))
      fun _ ⟨hr, p, hp, hq⟩ => ⟨hr, p, hp, fun _ h1 h2 => rx_of_intObj h1 h2 hq⟩)

end

end PureVeir.Proof
