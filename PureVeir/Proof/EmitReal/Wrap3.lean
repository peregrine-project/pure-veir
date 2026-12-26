module

public import PureVeir.Proof.EmitReal.Wrap
public import PureVeir.Proof.EmitReal.Plain
public import PureVeir.Proof.Load
public import PureVeir.Proof.GenOps
public import PureVeir.Proof.SimLet
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# The emitted `Array.get!Internal`

Pass B passes `Array.get!Internal □ inst a i` with `inst` its object `Inhabited.mk □ d`; Lean's
runtime takes the default itself (`lean_array_get d a i`). The function for pass B's
representation is `realLoadFn name 4 1 1 [2, 3] "lean_array_get"` (`Emit.lean`): the load of the
object field 1 of `inst`, then the call. `run_realLoadFn_4_1_1_23`: its run, given the field
word; `getBang_fn_spec`: for the `Inhabited` value `.ctor ii [d0, dv] []` at `inst`, an array
value with elements `xs` at `a` and the index `n`, the result realises `xs[n]` in bounds and `dv`
out of bounds. `compileProg` does not emit `realLoadFn`: Lean's own impure LCNF calls
`Array.get!Internal ◾ d a i` with the default itself, and the emitter compiles a builtin by its
name, so one function cannot serve both sources.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

set_option maxRecDepth 20000 in
/-- The run of `realLoadFn` with 4 parameters, the field 1 of the parameter 1 loaded and the
    parameters at [2, 3] passed after it, when the field holds the word `q`. -/
theorem run_realLoadFn_4_1_1_23 (T : MTy → TypeAttr) (call : CallOracle) (k : Nat)
    (name g : String) (m : MemoryState) (p0 p1 p2 p3 : Pointer) {q : Nat}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hq : WordAt { m with depth := m.depth + 1 } (adr p1 + ctorObjOff 1) q) :
    runFuncCFG T call (k + 1) (realLoadFn name 4 1 1 [2, 3] g)
      #[ptrV p0, ptrV p1, ptrV p2, ptrV p3] m =
      retOf m.depth (call (sym g) #[.addr (.val ⟨UInt64.ofNat q⟩), ptrV p2, ptrV p3]
        { m with depth := m.depth + 1 }) := by
  have hlt := (PtrAt.lt hq).2
  have hload : ({ m with depth := m.depth + 1 } : MemoryState).llvmLoad
      ⟨UInt64.ofInt ((p1.address.toNat : Int) + (ctorObjOff 1 : Nat))⟩ (T .ptr) =
      .ok (.addr (.val ⟨UInt64.ofNat q⟩)) := by
    have h := llvmLoad_ptr_of_wordAt hq (by unfold ctorObjOff; omega) hT
    rw [← gepPtr_eq (by simp only [adr] at hlt; omega)] at h
    exact h
  simp only [runFuncCFG, realLoadFn, retOf]
  simp [bindArgs, runFrom, execOps, execOp, Regs.set, ptrV,
    List.range, List.range.loop, realArgName, gepSem]
  simp only [ctorObjOff] at hload ⊢; simp only [UInt64.ofInt_add] at hload; simp only [hload]
  simp [hload]
  rcases call (sym g) #[.addr (.val ⟨UInt64.ofNat q⟩), .addr (.val p2), .addr (.val p3)]
    { m with depth := m.depth + 1 } with _ | _ | ⟨m', rs⟩ <;> simp
  rcases h : rs.toList with _ | ⟨rv, _ | ⟨_, _⟩⟩ <;> simp [Regs.set]

section
variable {R : RtCtx} {E : REnc} {I : IntRep} (Tt : MTy → TypeAttr) {call : CallOracle}

/-- **The emitted `Array.get!Internal`** (`lean_array_get` on the default loaded from pass B's
    `Inhabited` object): the result realises the element at `n`, or the default out of bounds. -/
theorem getBang_fn_spec (hm : RtModelsX R E I call) {pa : LLVM.PointerType}
    (hT : (Tt .ptr).val = .llvmPointerType pa) (k : Nat) (name : String) {T : List Nat}
    {M : MemoryState} {p0 inst a i : Pointer} {ii : CtorInfo} {d0 dv va : IVal}
    {xs : List IVal} {n : Nat} (hinv : HeapInv M) (hpl : E.Plain (.ctor ii [d0, dv] []))
    (hinst : RX R E I M (.ctor ii [d0, dv] []) (adr inst)) (hva : E.arr va = some xs)
    (ha : RX R E I M va (adr a)) (hi : NatObj R.nat M (adr i) n) (hXs : XVals R xs)
    (hXd : XVal R dv) :
    OkOrFail (runFuncCFG Tt call k (realLoadFn name 4 1 1 [2, 3] "lean_array_get")
      #[ptrV p0, ptrV inst, ptrV a, ptrV i] M)
      (RealPost R E I T M fun m' q => RX R E I m' ((xs[n]?).getD dv) q) := by
  cases k with
  | zero => exact .inl (runFuncCFG_zero Tt call _ _ M)
  | succ k =>
    have he := extends_depth M (M.depth + 1)
    -- the default's word, field 1 of the `Inhabited` object
    obtain ⟨q, hq, hdq⟩ : ∃ q, PtrAt M (adr inst + ctorObjOff 1) q ∧ RX R E I M dv q := by
      rcases rx_ctor_inv hpl hinst with ⟨h, -⟩ | ⟨-, -, -, hf, -⟩
      · cases h
      · obtain ⟨q, hq, hr⟩ := rxf_getElem hf (k := 1) (by simp)
        exact ⟨q, by unfold ctorObjOff at hq ⊢; simpa using hq, hr⟩
    have hql := (PtrAt.lt hq).1
    rw [run_realLoadFn_4_1_1_23 Tt call k name _ _ p0 inst a i hT (hq.mono he)]
    refine retOf_spec _ (fun _ _ _ he' (h : RX R E I _ _ _) => h.mono he') ?_
    obtain ⟨ps, hobj, hxs⟩ := rx_arr_inv hva ha
    have hd : adr ⟨UInt64.ofNat q⟩ = q := UInt64.toNat_ofNat_of_lt' hql
    have := hm.arrGet (T ++ ps ++ [q]) _ ⟨UInt64.ofNat q⟩ a i ps n (heapInv_depth hinv _)
      (hobj.mono he) (hi.mono he)
    refine OkOrFail.mono this fun r ⟨hx, hi', x, hr, hxq⟩ =>
      ⟨hx.sub fun b hb => by simp [hb], hi', x, hr, ?_⟩
    rw [hd] at hxq
    rw [hxq]
    by_cases hn : n < xs.length
    · obtain ⟨hnp, hrx⟩ := rxl_getElem hxs hn
      rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem hnp]
      exact hx.vals _ _ (by simp [List.getElem_mem hnp]) ((xvals_iff xs).1 hXs _ (List.getElem_mem hn))
        (hrx.mono he)
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by rw [← hxs.length]; omega)]
      exact hx.vals _ _ (by simp) hXd (hdq.mono he)

end

end PureVeir.Proof
