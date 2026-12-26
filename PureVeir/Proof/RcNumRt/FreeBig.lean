module

public import PureVeir.Proof.RcNumRt.Contract
import all Veir.Interpreter.Memory

/-!
# The code of `pg_free_big` on counted numbers

In a mode where the digits of every number are the start of a heap object (`cntStart`), `CNum` gives what the
code `freeBigFn` needs:

* `freeBigFn_run`: on a counted number, with fuel, the code returns. So it has no undefined behaviour and does not
  fail there. The result is that of the model but for the order of the two deaths.
* `freeBigOK_code`: the code meets the specification `FreeBigOK`, at every fuel.

No premise on the memory is needed: not `NLA`, and not that all objects are apart.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcMain.Free (CNum FreeBigOK StartM cntMode numWord idxs idxs_num dead_two)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntStart cntMode

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem numWord_inj {i j : Nat} (h : numWord i = numWord j) : i = j := by unfold numWord at h; omega

/-- The digits of a counted number are the start of the object that holds them. -/
theorem _root_.PureVeir.Proof.RcMain.Free.CNum.digits {m : MemoryState} {e : CEnt} {n : Nat} (hc : CNum m e n) :
    ∃ j b s, e.ws = [numWord j] ∧ j ≠ e.i ∧ ObjAt m j b s ∧ 0 < s ∧ ObjUniq m j b ∧ WordAt m (e.a + 24) b := by
  obtain ⟨j, b, s, d, l, hw, hji, hoj, -, h24, hb, hx⟩ := hc.arr
  obtain ⟨j', b', s', hw', hoj', h24', -⟩ := hc.start trivial
  have hsz := hc.size
  obtain rfl : j = j' := numWord_inj (by rw [hw] at hw'; simpa using hw')
  obtain ⟨o, h1, -, -, h2, h3, -⟩ := hoj
  obtain ⟨o', h1', -, -, h2', h3', -⟩ := id hoj'
  rw [h1] at h1'; cases h1'
  obtain rfl : b = b' := h2.symm.trans h2'
  obtain rfl : s = s' := h3.symm.trans h3'
  refine ⟨j, b, s, hw, hji, hoj', by omega, fun k o hk hkb _ _ hs => ?_,
    hc.obj.scalarAt (by omega) (by omega) h24'⟩
  refine Classical.byContradiction fun hne => ?_
  have := hx k o hk hne hs
  omega

/-- **The code of `pg_free_big` returns on every counted number**: the digits die, then the object. -/
theorem freeBigFn_run {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa)
    (hfree : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m) {m : MemoryState} {e : CEnt} {n j : Nat}
    (hc : CNum m e n) (hw : e.ws = [numWord j]) (F : Nat) :
    runFuncCFG T call (F + 1) freeBigFn #[argPtr e.a] m =
      .ok ((kill e.i (kill j (enter m))).popFrame m.depth, #[argPtr e.a]) := by
  obtain ⟨j', b, s, hw', hji, hoj, hs, hu, h24⟩ := hc.digits
  obtain rfl : j' = j := numWord_inj (by rw [hw] at hw'; simpa using hw'.symm)
  have hsz := hc.size
  have hlt : e.a < 2 ^ 64 := by have := PureVeir.Proof.RcMain.Free.objAt_lt hc.obj; omega
  have hl : (enter m).llvmLoad (ptrAt (e.a + 24)) (T .ptr) = .ok (.addr (.val (ptrAt b))) :=
    llvmLoad_ptr_of_wordAt (m := enter m) h24 (by omega) hP
  have k1 : pgFreeModel #[.addr (.val (ptrAt b))] (enter m) = .ok (kill j' (enter m), #[.addr (.val (ptrAt b))]) :=
    pgFree_at (m := enter m) hoj hs hu
  have k2 : pgFreeModel #[.addr (.val (ptrAt e.a))] (kill j' (enter m)) =
      .ok (kill e.i (kill j' (enter m)), #[.addr (.val (ptrAt e.a))]) :=
    pgFree_at (objAt_kill (m := enter m) hc.obj hji.symm) (by omega) fun k o hk hb hf hlv hsz => by
      obtain ⟨o₁, h1, h2, h3, h4, h5⟩ := kill_shape hk
      exact hc.uniq k o₁ h1 (h2 ▸ hb) (h4 ▸ hf) (h5 hlv).1 (h3 ▸ hsz)
  have hg : gepSem (.val (ptrAt e.a)) digitsOff = .val (ptrAt (e.a + 24)) := gep_ptr e.a 24 hlt
  simp [runFuncCFG, freeBigFn, bindArgs, bindInto, runFrom_succ, execOps, execOp, Regs.set, argPtr, hg, hl, hfree,
    k1, k2, termExit]

/-- **The code of `pg_free_big` meets its specification on counted numbers**, at every fuel. -/
theorem freeBigOK_code {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa)
    (hfree : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m) (F : Nat) :
    FreeBigOK (runFuncCFG T call F freeBigFn) := by
  intro m e n hc
  cases F with
  | zero => exact .inl ⟨none, by simp [runFuncCFG, freeBigFn, bindArgs, runFrom]⟩
  | succ F =>
    obtain ⟨j, -, -, hw, -⟩ := hc.digits
    have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
    have f1 := RcMain.Free.DFrame.trans (RcMain.Free.DFrame.depth [e] m (m.depth + 1))
      (RcMain.Free.DFrame.kill_idx hj) fun _ h => h
    have f2 := RcMain.Free.DFrame.trans f1 (RcMain.Free.DFrame.kill_at e) fun _ h => h
    refine .inr ⟨_, freeBigFn_run hP hfree hc hw F, rfl,
      RcMain.Free.DFrame.trans f2 (RcMain.Free.DFrame.popFrame [e] _ m.depth) fun _ h => h, fun i hi o ho => ?_⟩
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    have hd : o'.live = false := dead_two (m := enter m) (i := j) (j := e.i) (k := i)
      (by rw [idxs_num hw] at hi; simpa [or_comm] using hi) ho'
    split <;> first | rfl | exact hd

end PureVeir.Proof.Mpn.Cnt
