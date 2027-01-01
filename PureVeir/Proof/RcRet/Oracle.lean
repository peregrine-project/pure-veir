module

public import PureVeir.Proof.RcRet.PrimRun
public import PureVeir.Proof.RcNumRt.MainCnt
import all Veir.Interpreter.Memory

/-!
# The emitted module as one oracle

`runM M T fns` is VeIR's interpreter on the module `M`, where a result that does not have the type of the callee counts as
undefined behaviour. The proofs of the emitted code and of the runtime are about this oracle, so there are no levels of
fuel and no knot. This file gives what they need of it: `pg_inc`, `pg_dec`, `pg_alloc` and `pg_free`, `pg_free_big`,
the entry points, and that a function of the table that returns in the model returns in `M`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain (natPrimsC)
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Free.CntLink (cntTy cntTy_ext cntFns_ty sgDec RcShapedN cntShapesB)
open PureVeir.Proof.RcLink (TOK ConfL RcHandlers sgRt sgRC sgRC_of_rt tyRC tyFor rtBodies fnTyB TyLe runFuncCFG_typed sgRt_ret)
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.Mpn (argPtr)
open PureVeir.Proof.Mpn.Cnt (cntStart cntFns limbFnsC freeBigFn freeBigFn_run)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof

variable {T : MTy → TypeAttr} {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {B : Nat}
  {fns : List (ByteArray × Nat × MFunc)}

/-- The result types of the symbols of the module: those of the table and of the runtime. -/
def tyM (fns : List (ByteArray × Nat × MFunc)) (s : ByteArray) : Option MTy :=
  match tyRC fns s with
  | some t => some t
  | none => cntTy s

/-- **The module as an oracle.** -/
noncomputable def runM (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) : CallOracle :=
  maskOracle M T (tyM fns)

theorem tyM_of {s : ByteArray} {t : MTy} (h : tyRC fns s = some t) : tyM fns s = some t := by unfold tyM; rw [h]

/-- The oracle depends on the types at the symbol only. -/
theorem mask_congr {ty ty' : ByteArray → Option MTy} {s : ByteArray} (h : ty s = ty' s) :
    maskOracle M T ty s = maskOracle M T ty' s := by
  funext a m; unfold maskOracle; rw [h]

/-- The shapes with more types. -/
theorem shaped_mono {ty ty' : ByteArray → Option MTy} (h : ∀ s t, ty s = some t → ty' s = some t) {fn : MFunc}
    (hs : FuncShapedC M T ty fn) : FuncShapedC M T ty' fn := by
  obtain ⟨vm, ptr, f, b0, more, β0, hinj, hb, rest⟩ := hs
  exact ⟨vm, ptr, f, b0, more, β0, hinj, fun c hc => hb c fun s t a m m' rs ht => hc s t a m m' rs (h s t ht), rest⟩

/-! ## The runtime functions -/

theorem tyM_rt {s : ByteArray} (hs : sgRt s = some ([.ptr], .ptr) ∨ sgRt s = some ([.i 64], .ptr)) :
    tyM fns s = some .ptr := by
  refine tyM_of ?_
  unfold tyRC
  rcases hs with h | h <;> rw [sgRC_of_rt h] <;> rfl

theorem runM_alloc (hT : TOK T) (hM : RcHandlers M) (a : Array RuntimeValue) (m : MemoryState) :
    runM M T fns (sym "pg_alloc") a m = pgAlloc a m := by
  unfold runM
  rw [mask_congr (ty' := cntTy) ((tyM_rt (.inr (by decide +kernel))).trans (by decide +kernel))]
  exact mask_alloc hT hM a m

theorem runM_free (hT : TOK T) (hM : RcHandlers M) (a : Array RuntimeValue) (m : MemoryState) :
    runM M T fns (sym "pg_free") a m = pgFreeModel a m := by
  unfold runM
  rw [mask_congr (ty' := cntTy) ((tyM_rt (.inl (by decide +kernel))).trans (by decide +kernel))]
  exact mask_free hT hM a m

/-- The table has no symbol of the runtime. -/
def NoRt (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  fns.find? (fun q => q.1 == sym "pg_free_big") = none ∧ ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none

theorem runM_freeBig (hn : NoRt fns) :
    runM M T fns (sym "pg_free_big") = maskOracle M T cntTy (sym "pg_free_big") := by
  refine mask_congr ?_
  have h1 : tyRC fns (sym "pg_free_big") = none := by
    unfold tyRC sgRC
    rw [show sgRt (sym "pg_free_big") = none by decide +kernel, hn.1]
    decide +kernel
  unfold tyM; rw [h1]

/-- The entry points of the runtime. -/
theorem runM_entry (hn : NoRt fns) {s : String} (hs : s ∈ cntNames) :
    runM M T fns (sym s) = maskOracle M T cntTy (sym s) := by
  refine mask_congr ?_
  have key : ∀ s ∈ cntNames, sgRt (sym s) = none ∧ sym s ≠ sym "pg_unsupported" ∧ s ∈ rtNames ∧
      (rtExterns.find? (fun e => sym e.name == sym s)).map (·.ret) = cntTy (sym s) := by decide +kernel
  obtain ⟨h1, h2, h3, h4⟩ := key s hs
  have h5 : tyRC fns (sym s) = cntTy (sym s) := by
    rw [← h4]
    unfold tyRC sgRC
    rw [h1, hn.2 s h3]
    simp only [ite_eq_right h2, Option.map_map]
    rfl
  unfold tyM; rw [h5]
  cases cntTy (sym s) <;> rfl

theorem tyRC_freeBig (hn : NoRt fns) : tyRC fns (sym "pg_free_big") = none := by
  unfold tyRC sgRC
  rw [show sgRt (sym "pg_free_big") = none by decide +kernel, hn.1]
  decide +kernel

/-- `pg_inc` and `pg_dec` call only functions that return pointers. -/
theorem runM_leA (hn : NoRt fns) : TyLe T ⟨sgDec, false, fun _ => false⟩ (runM M T fns) (maskOracle M T tyPtrAll) := by
  refine ⟨fun s ps rt a m r hs ha hr => ?_, fun h => (by cases h), fun h => (by cases h)⟩
  have hty : tyM fns s = some .ptr ∧ rt = .ptr := by
    have hs' : sgDec s = some (ps, rt) := hs
    unfold sgDec at hs'
    split at hs'
    · rename_i he; cases hs'; subst he
      refine ⟨?_, rfl⟩
      unfold tyM
      rw [tyRC_freeBig hn]
      exact cntFns_ty freeBigFn (by simp [cntFns, limbFnsC])
    · obtain rfl := sgRt_ret hs'
      exact ⟨tyM_of (by unfold tyRC; rw [sgRC_of_rt hs']; rfl), rfl⟩
  have hc := mask_conforms M T (tyM fns) s .ptr a m r.1 r.2 hty.1 hr
  exact ⟨RcLink.mask_ok (mask_oracleLe M T _ _ _ _ _ hr) fun t ht => by cases ht; exact hc, hty.2 ▸ hc⟩

/-- A function that calls only functions that return pointers. -/
theorem runsAt_of (hT : TOK T) (hn : NoRt fns) {fn : MFunc} (hp : fn.params = [.ptr])
    (hty : fnTyB ⟨sgDec, false, fun _ => false⟩ fn = true) (hsh : FuncShapedC M T tyPtrAll fn)
    (hs : sgRt (sym fn.name) = some ([.ptr], .ptr)) : RunsAt T (runM M T fns) fn.name fn := by
  intro ps m r q hl h hq
  obtain ⟨F, h1⟩ := runFuncCFG_lim h
  rw [hp] at hl
  match ps, hl with
  | [p], _ =>
    have ha : ConfL T fn.params ([p].map fun p => RuntimeValue.addr (.val p)).toArray.toList := by
      rw [hp]; exact ⟨tokP hT _, trivial⟩
    obtain ⟨h2, -⟩ := runFuncCFG_typed hT (runM_leA hn) hty ha h1
    refine RcLink.mask_ok (funcLinkMask_of_shaped hsh _ m F r ha.fit h2) fun t ht => ?_
    rw [tyM_rt (.inl hs)] at ht; cases ht
    exact (Res1.conf (t := .ptr) ⟨_, hq, tokP hT _⟩)

theorem runM_inc (hT : TOK T) (hn : NoRt fns) (hsh : RcShapedN M T fns) : RunsAt T (runM M T fns) "pg_inc" incFnLit := by
  have h1 := hsh.1
  unfold tyFor at h1
  rw [ite_eq_left (by decide)] at h1
  exact runsAt_of hT hn rfl (by decide +kernel) h1 (by decide +kernel)

/-- **A function of the table that returns in the model returns in the module.** -/
theorem runM_table (hsh : RcShapedN M T fns) {q : ByteArray × Nat × MFunc} (hq : q ∈ fns) {fn : MFunc} (hfn : q.2.2 = fn)
    (hb : fn.name ∉ rtBodies) (hs : sgRt (sym fn.name) = none)
    (hf : fns.find? (fun q => q.1 == sym fn.name) = some q) :
    Passes T fn.params fn.ret (runFuncCFG T (runM M T fns) 0 fn) (runM M T fns (sym fn.name)) := by
  have h1 := hsh.2.2 q hq
  rw [hfn] at h1
  unfold tyFor at h1
  rw [ite_eq_right hb] at h1
  refine passes_run (funcLinkMask_of_shaped (shaped_mono (fun _ _ => tyM_of) h1)) (fun t ht => ?_) 0
  have : tyRC fns (sym fn.name) = some fn.ret := by
    unfold tyRC sgRC; rw [hs, hf]; simp [hfn]
  rw [tyM_of this] at ht; exact (Option.some.inj ht).symm

section
attribute [local instance] cntStart cntMode

theorem runM_dec (hT : TOK T) (hn : NoRt fns) (hsh : RcShapedN M T fns) : RunsAt T (runM M T fns) "pg_dec" decM := by
  have hd : decM = decFnNLit := rfl
  rw [hd]
  exact runsAt_of hT hn rfl (by decide +kernel) hsh.2.1 (by decide +kernel)

/-- **`pg_free_big` of the module frees a counted number.** -/
theorem runM_freeOK (hT : TOK T) (hM : RcHandlers M) (hn : NoRt fns) (hrun : cntShapesB M T = true) :
    FreeOK (runM M T fns) := by
  obtain ⟨pa, hP⟩ := hT.ptr
  refine ⟨runM_free hT hM, fun _ m e n hc => ?_⟩
  rw [runM_freeBig hn]
  obtain ⟨j, -, -, hw, -⟩ := hc.digits
  have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
  letI : LiveB := ⟨0⟩
  have f1 := DFrame.trans (DFrame.depth [e] m (m.depth + 1)) (DFrame.kill_idx hj) fun _ h => h
  have f2 := DFrame.trans f1 (DFrame.kill_at e) fun _ h => h
  refine passes_cnt hrun (fn := freeBigFn) (by simp [cntFns, limbFnsC]) 0 _ m _ ⟨tokP hT _, trivial⟩
    (fun r h => ⟨_, h.1, tokP hT _⟩)
    ⟨_, runFuncCFG_of 0 (freeBigFn_run hP (mask_free hT hM) hc hw 0), rfl,
      DFrame.trans f2 (DFrame.popFrame [e] _ m.depth) fun _ h => h, fun i hi o ho => ?_⟩
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho
  obtain ⟨o', ho', rfl⟩ := ho
  have hd : o'.live = false := dead_two (m := { m with depth := m.depth + 1 }) (i := j) (j := e.i) (k := i)
    (by rw [idxs_num hw] at hi; simpa [or_comm] using hi) ho'
  split <;> first | rfl | exact hd

/-- **The runtime of the module meets the contract for runs that return.** -/
theorem runM_rt [LimB] (hT : TOK T) (hM : RcHandlers M) (hn : NoRt fns) (hrun : cntShapesB M T = true)
    (hK : EvalKernels M B) (hB : LimB.lim ≤ B) : RtCnt cntRep (runM M T fns) := by
  have h := entry_module (lim := LimB.lim) hT hM hrun hK hB
  have k : ∀ s ∈ cntNames, runM M T fns (sym s) = maskOracle M T cntTy (sym s) := fun s hs => runM_entry hn hs
  refine rtCnt_of_entry ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_, ?_, ?_⟩
  · rw [k _ (by decide)]; exact h.add
  · rw [k _ (by decide)]; exact h.sub
  · rw [k _ (by decide)]; exact h.mul
  · rw [k _ (by decide)]; exact h.div
  · rw [k _ (by decide)]; exact h.mod
  · rw [k _ (by decide)]; exact h.eq
  · rw [k _ (by decide)]; exact h.lt
  · rw [k _ (by decide)]; exact h.le
  · rw [k _ (by decide)]; exact h.word
  · rw [k _ (by decide)]; exact h.ovf
  · rw [k _ (by decide)]; exact h.pow
  · rw [k _ (by decide)]; exact h.shl
  · rw [k _ (by decide)]; exact h.shr
  · rw [k _ (by cases o <;> decide)]; exact h.bit o
  · rw [k _ (by decide)]; exact h.gcd
  · rw [k _ (by decide)]; exact h.log2
  · rw [runM_freeBig hn]; exact h.freeBig

end

end PureVeir.Proof.RcRet
