module

public import PureVeir.Proof.SimCfgCases.CompleteCheck
public import PureVeir.RtHandlers.ApplyModel
public import PureVeir.RtHandlers.ApplyRevModel
import all Veir.Interpreter.Basic
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.Memory
import all Veir.Dialects.LLVM.OpInfo
public import Veir.Interpreter.Lemmas

/-!
# The converse link of `pg_apply_1`

The allocator-split development's converse framework (`OpRev`, `BlockOpsRev`, `funcRev_of_blockRev`) relates the
model's registers to VeIR's variables by one relation at every program point. The operations of
the emitted `pg_apply_1` that the framework did not cover (`gepDyn`, `alloca`, `memcpy`,
`callInd`) have converse links since the model runs them as VeIR does, on poison operands and on
integer operands of every width (`MSem.lean`, the handler development):

* `opRev_gepDyn`, `opRev_alloca`, `opRev_memcpy`: the converse links of the three operations
  without a call, from their forward links (`step_gepDyn_m`, `step_alloca_m`, `step_memcpy_m`) and
  progress (VeIR's step returns, so the model's does); `opRev_callInd`: the indirect call, with the
  guard at the callee from the oracle's result;
* `applyRevB`: the check of the operand types that the converse link of `pg_apply_1` needs, along
  its blocks (`revShapesB` for `applyFnLit`); `opRevIA_of_check`, `opChainRevIA_of_check`;
* `applyRun_of_check`: VeIR's run of the parsed `pg_apply_1` is the model's run of `applyFnLit`
  at every large index (the allocator-split `funcRev_of_blockRev`);
* `argsFitM_of_interpretFunction`: the arguments of a run of a function fit its entry block, so
  its parameters; `knotG_of_ok`: hence the model's guard holds at every call an oracle below
  VeIR's returns from, for functions that pass `shapesB` and `entryArgsB`;
* `applyRev_of_check`: **the converse link of `pg_apply_1`** (`CompleteHyp.apply`), with
  `applyOneFnP_of_runFuncCFG` (`ApplyRevModel.lean`) from the model of `applyFnLit` to
  `applyOneFnP`;
* `completeHyp_of_checks`: `CompleteHyp` from checks and the runtime entry points' clauses.
-/

@[expose] public section

namespace PureVeir.RtHandlers

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean.Order

variable {vctx : WfIRContext OpCode}

/-! ## The operations without a call -/

/-- `r = getelementptr i8, base[idx]`: VeIR's step returns on a pointer and an integer of any
width, and so does the model's. -/
theorem opRev_gepDyn {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base idx : String}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base, idx])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[-2147483648]) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.gepDyn r base idx) := by
  refine opRev_one' hinj ho (Proof.callee?_of_llvm (by decide) hty) hres
    (step_gepDyn_m hinj ho hty hres hop hrt hptr hel hidx)
    fun regs st vals hB hov resV m' act hint _ => ?_
  obtain ⟨vb, vi, hb, hi, rfl⟩ := vals_two hB hop hov
  rw [interpret_of_opType hty] at hint
  cases vb with
  | addr p =>
    cases vi with
    | int w x =>
      by_cases hw : w = 64
      · subst hw
        cases p with
        | val p =>
          cases x with
          | val v =>
            exact ⟨.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩), st.memory,
              fun c => by simp only [execOp, hb, hi]⟩
          | poison => exact ⟨.addr .poison, st.memory, fun c => by simp only [execOp, hb, hi]⟩
        | poison => exact ⟨.addr .poison, st.memory, fun c => by simp only [execOp, hb, hi]⟩
      · cases p with
        | val p =>
          cases x with
          | val v =>
            exact ⟨.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩), st.memory,
              fun c => by simp [execOp, hb, hi, hw]⟩
          | poison => exact ⟨.addr .poison, st.memory, fun c => by simp [execOp, hb, hi]⟩
        | poison => exact ⟨.addr .poison, st.memory, fun c => by simp [execOp, hb, hi]⟩
    | _ =>
      exfalso
      simp only [interpretOp', Llvm.interpretOp', hidx, hel] at hint
      rw [gepDecode_dyn _ (by simp)] at hint
      simp [gepOffsets_i8_dyn, Llvm.gepIndex, Llvm.gepOperand] at hint
  | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint

theorem uint64_mk_eq_ofNat (n : BitVec 64) : (⟨n⟩ : UInt64) = UInt64.ofNat n.toNat := by
  apply UInt64.toBitVec_inj.mp
  simp

/-- `r = alloca i8, n`: VeIR's step returns on a count of any width below `2^64` whose
allocation returns, and so does the model's. -/
theorem opRev_alloca {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r cn : String}
    (hty : o.getOpType! vctx.raw = .llvm .alloca)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [cn])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.alloca r cn) := by
  refine opRev_one' hinj ho (Proof.callee?_of_llvm (by decide) hty) hres
    (step_alloca_m hinj ho hty hres hop hrt hptr hel)
    fun regs st vals hB hov resV m' act hint _ => ?_
  obtain ⟨vn, hn, rfl⟩ := vals_one hB hop hov
  rw [interpret_of_opType hty] at hint
  cases vn with
  | int w x =>
    cases x with
    | val n =>
      by_cases hlt : n.toNat < 2 ^ 64
      · cases hal : st.memory.alloc (UInt64.ofNat n.toNat) (some st.memory.depth) with
        | ok y =>
          obtain ⟨m1, a⟩ := y
          refine ⟨.addr (.val a), m1, fun c => ?_⟩
          by_cases hw : w = 64
          · subst hw
            simp only [execOp, hn, uint64_mk_eq_ofNat, hal]
            rfl
          · simp [execOp, hn, hw, hlt, hal]
        | fail e =>
          exfalso
          simp [interpretOp', Llvm.interpretOp', hel, allocSize_i8, memorySize, hlt, hal] at hint
        | ub e =>
          exfalso
          simp [interpretOp', Llvm.interpretOp', hel, allocSize_i8, memorySize, hlt, hal] at hint
      · exfalso
        simp [interpretOp', Llvm.interpretOp', hel, allocSize_i8, memorySize, hlt] at hint
    | poison => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
  | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint

/-- `memcpy(d, s, n)`: VeIR's step returns on a length 0 with pointers of any kind, or on two
pointers that are not poison and a copy that returns, and so does the model's. -/
theorem opRev_memcpy {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {dn sn ln : String}
    (hty : o.getOpType! vctx.raw = .llvm .intr__memcpy)
    (hnres : o.getNumResults! vctx.raw = 0) (hop : OperandsAre (vctx := vctx) vm o [dn, sn, ln]) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.memcpy dn sn ln) := by
  refine opRev_none ho (Proof.callee?_of_llvm (by decide) hty) hnres
    (step_memcpy_m ho hty hnres hop)
    fun regs st vals hB hov resV m' act hint => ?_
  have hmap := mapM_regs_of_operands hB hop hov
  rw [interpret_of_opType hty] at hint
  cases hd : regs dn with
  | none => simp [hd] at hmap
  | some vd =>
    cases hs : regs sn with
    | none => simp [hd, hs] at hmap
    | some vs =>
      cases hl : regs ln with
      | none => simp [hd, hs, hl] at hmap
      | some vl =>
        have hvals : vals = #[vd, vs, vl] := by
          simp only [List.mapM_cons, hd, hs, hl, List.mapM_nil, Option.bind_eq_bind,
            Option.bind_some, Option.pure_def, Option.some.injEq] at hmap
          apply Array.ext'; simpa using hmap.symm
        subst hvals
        cases vd with
        | addr d =>
          cases vs with
          | addr s =>
            cases vl with
            | int w x =>
              cases x with
              | val len =>
                by_cases h0 : len.toNat = 0
                · refine ⟨st.memory, fun c => ?_⟩
                  by_cases hw : w = 64
                  · subst hw
                    cases d <;> cases s <;> simp [execOp, hd, hs, hl, h0]
                  · simp [execOp, hd, hs, hl, h0, hw]
                · cases d with
                  | val d =>
                    cases s with
                    | val s =>
                      cases hm : st.memory.memcpy d s len.toNat with
                      | ok m1 =>
                        refine ⟨m1, fun c => ?_⟩
                        by_cases hw : w = 64
                        · subst hw
                          simp [execOp, hd, hs, hl, h0, hm]
                        · simp [execOp, hd, hs, hl, h0, hw, hm]
                      | fail e =>
                        exfalso; simp [interpretOp', Llvm.interpretOp', h0, hm] at hint
                      | ub e =>
                        exfalso; simp [interpretOp', Llvm.interpretOp', h0, hm] at hint
                    | poison => exfalso; simp [interpretOp', Llvm.interpretOp', h0] at hint
                  | poison => exfalso; simp [interpretOp', Llvm.interpretOp', h0] at hint
              | poison => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
            | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
          | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
        | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint

/-! ## The indirect call -/

/-- **The converse link of an indirect call** `r = llvm.call fp(args)`, given the guard `G` of the
model at the callee whenever the oracle returns there with the memory invariant: VeIR resolves
the callee from the function pointer (`globalAt?`), as the model does, and the oracle's result is
the model's at every large index (`ReachOk`). -/
theorem opRev_callInd {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {G : ByteArray → Array RuntimeValue → MemoryState → Prop} {g : CallOracle}
    (hR : ReachOk G (knotCall2SE T E fns) g) {vm : VMap} (hinj : vm.Inj)
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r fp : String} {rty : MTy}
    {args : List MArg} (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o (fp :: args.map (·.1)))
    (hcal : o.callee? vctx.raw = some .indirect)
    (Inv : MemoryState → Prop)
    (hInvK : ∀ k s a m r, Inv m → knotCall2SE T E fns k s a m = .ok r → Inv r.1)
    (hG : ∀ s vs m r, Inv m → g s vs m = .ok r → G s vs m) :
    OpRev (vctx := vctx) g (knotCall2SE T E fns) T (RegsRelI Inv vm) o ho
      (.callInd r rty fp args) := by
  intro regs st st1 act hBI hI
  obtain ⟨hB, hInv⟩ := hBI
  cases hov : st.variables.getOperandValues o with
  | none => rw [interpretOp_call_noOperands g st ho hcal hov] at hI; cases hI
  | some vals =>
    obtain ⟨q, s, hq, hgl⟩ := interpretOp_call_indirect_inv g st ho hcal hov hI
    rw [interpretOp_call_indirect g st ho hcal hov hq hgl] at hI
    have hmap : (fp :: args.map (·.1)).mapM regs = some vals.toList :=
      mapM_regs_of_operands hB hop hov
    cases hfp : regs fp with
    | none => simp [hfp] at hmap
    | some v0 =>
      cases hvs : args.mapM (fun a => regs a.1) with
      | none =>
        simp only [List.mapM_cons, hfp, List.mapM_map] at hmap
        rw [show (args.mapM (regs ∘ fun a => a.1)) = args.mapM (fun a => regs a.1) from rfl,
          hvs] at hmap
        simp at hmap
      | some vs =>
        have hvals : vals = (v0 :: vs).toArray := by
          simp only [List.mapM_cons, hfp, List.mapM_map] at hmap
          rw [show (args.mapM (regs ∘ fun a => a.1)) = args.mapM (fun a => regs a.1) from rfl,
            hvs] at hmap
          simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at hmap
          apply Array.ext'; simpa using hmap.symm
        subst hvals
        have hext : (List.toArray (v0 :: vs)).extract 1 = vs.toArray := by
          apply Array.ext'; simp
        obtain rfl : v0 = .addr (.val q) := by simpa using hq
        simp only [Interp.bind_def, Interp.withBlame, hext] at hI
        cases hcl : g s vs.toArray st.memory with
        | fail _ => rw [hcl] at hI; cases hI
        | ub _ => rw [hcl] at hI; cases hI
        | ok x =>
          obtain ⟨m', rs⟩ := x
          rw [hcl] at hI
          simp only at hI
          cases hset : st.variables.setResultValues? o rs ho with
          | none => rw [hset] at hI; cases hI
          | some vars =>
            rw [hset] at hI
            simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hI
            obtain ⟨rfl, rfl⟩ := hI
            obtain ⟨k₀, hk₀⟩ := hR s vs.toArray st.memory (m', rs)
              (hG s vs.toArray st.memory (m', rs) hInv hcl) hcl
            have hsz : rs.size = 1 := by
              unfold VariableState.setResultValues? at hset
              split at hset
              · rename_i hh; rw [hres.1] at hh; simpa using hh
              · cases hset
            obtain ⟨rv, rfl⟩ : ∃ rv, rs = #[rv] := ⟨rs[0], by
              apply Array.ext
              · simp [hsz]
              · intro i h1 h2
                have : i = 0 := by omega
                subst this; simp⟩
            have hv : vars.getVar? (.opResult (o.getResult 0)) = some rv := by
              have := VariableState.getVar?_getResult_of_setResultValues? (i := 0)
                (by rw [hres.1]; decide) hset
              simpa using this
            refine ⟨rfl, regs.set r rv, ⟨k₀, fun k hk => ?_⟩,
              ⟨⟨?_, relB_setResult hinj hB ho hres hset hv⟩, hInvK k₀ _ _ _ _ hInv hk₀⟩⟩
            · simp only [execOp, hfp, hvs, hgl, Interp.bind_def]
              rw [knot_ok_mono hk hk₀]
              rfl
            · intro s' w hs
              by_cases hsr : s' = r
              · subst hsr
                simp only [Regs.set_same, Option.some.injEq] at hs
                subst hs
                exact ⟨_, hres.2, hv⟩
              · rw [Regs.set_other _ _ hsr] at hs
                obtain ⟨p, hp, hg⟩ := hB.1 s' w hs
                refine ⟨p, hp, ?_⟩
                show vars.getVar? p = some w
                rw [VariableState.getVar?_setResultValues? hset]
                rcases p with ⟨op', index⟩ | _
                · simp only
                  split
                  · rename_i hh
                    exfalso
                    obtain ⟨rfl, hi⟩ := hh
                    have hi0 : index = 0 := by rw [hres.1] at hi; omega
                    subst hi0
                    exact hsr (hinj s' r _ hp (by rw [hres.2, OperationPtr.getResult_def]))
                  · exact hg
                · exact hg

/-! ## The check of the converse link of `pg_apply_1` -/

/-- The chain of operations from `o` with the operations of `pg_apply_1` (`opsRevB` with
`opShapedA`). -/
def opsRevAB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fns : List MFunc) (fn : MFunc)
    (vm : VMap) (ptr : String → Option BlockPtr) : OperationPtr → List MOp → MTerm → Bool
  | o, [], term => decide (o.InBounds vctx.raw) && termShapedB (vctx := vctx) vm ptr o term &&
      termRevB (vctx := vctx) T fn o term
  | o, mop :: ops, term =>
    if ho : o.InBounds vctx.raw then
      opShapedA (vctx := vctx) T ty vm o mop && opRevB (vctx := vctx) T fns o mop &&
        (match o.getNextOp vctx.raw ho with
          | some o' => opsRevAB T ty fns fn vm ptr o' ops term
          | none => false)
    else false

/-- One block (`blockRevB` with `opsRevAB`). -/
def blockRevAB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fns : List MFunc) (fn : MFunc)
    (vm : VMap) (ptr : String → Option BlockPtr) (b : MBlock) : Bool :=
  match ptr b.label with
  | some β =>
    if hβ : β.InBounds vctx.raw then
      match β.getFirstOp vctx.raw hβ with
      | some o0 => opsRevAB (vctx := vctx) T ty fns fn vm ptr o0 b.ops.toList b.term
      | none => false
    else false
  | none => false

/-- **The check of the converse link of `pg_apply_1`**: the operand types that the converse link
of the emitted `pg_apply_1` needs (`opRevB`, `termRevB`), along the blocks of `applyFnLit` in the
parsed module, with the lists of `funcShapedA`. -/
def applyRevB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List MFunc) : Bool :=
  applyFnLit.blocks.all (blockRevAB (vctx := vctx) T tyPtrAll fns applyFnLit
    (vmL (vmList M applyFnLit)) (ptrL (ptrList M applyFnLit)))

/-- **The converse link of an operation of `pg_apply_1` that passes the checks**, with the memory
invariant; the guard at the callee of an indirect call comes from the oracle's result (`hGI`). -/
theorem opRevIA_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
      GlobalsOK r.1)
    (hGI : ∀ s vs m r, GlobalsOK m → g s vs m = .ok r → KnotG T fns s vs m)
    {ty : ByteArray → Option MTy} {vm : VMap} (hinj : vm.Inj) (hiw : ∀ w, IsIntTy (T (.i w)) w) :
    ∀ (o : OperationPtr) (ho : o.InBounds vctx.raw) (mop : MOp),
      opShapedA (vctx := vctx) T ty vm o mop = true → opRevB (vctx := vctx) T fns o mop = true →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop
  | o, ho, .gepDyn r b i, h, _ => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
      (opRev_gepDyn hinj ho h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6 h7)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | o, ho, .alloca r n, h, _ => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine OpRev.keepG (fun c regs m regs1 m1 h hg => ?_)
      (opRev_alloca hinj ho h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6)
    simp only [execOp] at h
    split at h
    · obtain ⟨⟨m2, a⟩, ha, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      rw [← h.2]; exact globalsOK_of_gpres hg (gpres_alloc ha)
    · split at h
      · obtain ⟨⟨m2, a⟩, ha, h⟩ := Interp.bind_eq_ok h
        simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact globalsOK_of_gpres hg (gpres_alloc ha)
      · cases h
    · cases h
  | o, ho, .memcpy d s n, h, _ => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    refine OpRev.keepG (fun c regs m regs1 m1 h hg => ?_)
      (opRev_memcpy ho h.1.1 h.1.2 (operandsB_sound h.2))
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hg
      · obtain ⟨m2, hm, h⟩ := Interp.bind_eq_ok h
        simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
        rw [← h.2]; exact globalsOK_of_gpres hg (gpres_memcpy hm)
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact hg
      · split at h
        · obtain ⟨m2, hm, h⟩ := Interp.bind_eq_ok h
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
          rw [← h.2]; exact globalsOK_of_gpres hg (gpres_memcpy hm)
        · cases h
    · cases h
    · cases h
  | o, ho, .callInd r rty fp args, h, _ => by
    simp only [opShapedA, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
    exact opRev_callInd hR hinj ho (resultIsB_sound h1) (operandsB_sound h2) h3 GlobalsOK hInvK hGI
  | o, ho, .const r t v, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .binop r op t a b, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .icmp r p t a b, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .cast r op s d a, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .gep r b off, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .load r t p, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .store v t p, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .call r t f a, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr
  | o, ho, .addressof r s, h, hr => opRevI_of_check (ty := ty) hR hInvK hinj hiw o ho _ h hr

/-- The chain of operations of a block of `pg_apply_1` that passes the checks. -/
theorem opChainRevIA_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
      GlobalsOK r.1)
    (hGI : ∀ s vs m r, GlobalsOK m → g s vs m = .ok r → KnotG T fns s vs m)
    {ty : ByteArray → Option MTy} {fn : MFunc} {vm : VMap} (hinj : vm.Inj)
    {ptr : String → Option BlockPtr} (hiw : ∀ w, IsIntTy (T (.i w)) w) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      opsRevAB (vctx := vctx) T ty fns fn vm ptr o ops term = true →
      OpChainRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm)
        fn.blocks ptr (fun rv => rv.Conforms (T fn.ret)) o ops term
  | [], o, term, h => by
    simp only [opsRevAB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ho, h1⟩, h2⟩ := h
    exact ⟨ho, termRevI_of_check hiw o ho term h1 h2⟩
  | mop :: ops, o, term, h => by
    simp only [opsRevAB] at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      split at h3
      · rename_i o' hn
        exact ⟨ho, opRevIA_of_check hR hInvK hGI hinj hiw o ho mop h1 h2, o', hn,
          opChainRevIA_of_check hR hInvK hGI hinj hiw ops o' term h3⟩
      · cases h3
    · cases h

/-! ## The function -/

/-- **VeIR's run of the parsed `pg_apply_1` is a run of the model of `applyFnLit`'s control-flow
graph**: for a module whose `pg_apply_1` passes `funcShapedA` and `applyRevB`, a result of VeIR's
run with an oracle `g` whose results the model reaches, at arguments that fit and a memory with
well-formed globals, is the result of the model of `applyFnLit` at every large index and block
fuel, and conforms to the pointer type. -/
theorem applyRun_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    (hsh : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (hrv : applyRevB M T fns = true) (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1)
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hGI : ∀ s vs m r, GlobalsOK m → g s vs m = .ok r → KnotG T fns s vs m)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hG : GlobalsOK m) (hfit : ArgsFitM T applyFnLit a)
    (h : symStep M g (sym "pg_apply_1") a m = .ok r) :
    (∃ rv, r.2 = #[rv] ∧ rv.Conforms (T .ptr)) ∧ ∃ i₀ f₀, ∀ i fu, i₀ ≤ i → f₀ ≤ fu →
      runFuncCFG T (knotCall2SE T (interpretSym M) fns i) fu applyFnLit a m = .ok r := by
  have hsh' := hsh
  simp only [funcShapedA, Bool.and_eq_true, decide_eq_true_eq] at hsh'
  obtain ⟨⟨hnd, hbs⟩, hf⟩ := hsh'
  split at hf
  · rename_i f hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
    obtain ⟨hreg, hb⟩ := hf
    split at hb
    · rename_i b0 more hbl
      split at hb
      · rename_i β0 hp0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨h0, hfirst⟩, hty⟩ := hb
        have hInvK : ∀ k s a m r, GlobalsOK m →
            knotCall2SE T (interpretSym M) fns k s a m = .ok r → GlobalsOK r.1 :=
          fun k s a m r hm h => globalsOK_of_gpres hm (knot_gpres hrtG k s a m r h)
        have hinj := vmL_inj hnd
        have h' : interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g) = .ok r := by
          unfold symStep at h; rw [show sym "pg_apply_1" = sym applyFnLit.name from rfl, hfs] at h
          exact h
        have hblk : BlockOpsRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T
            (RegsRelI GlobalsOK (vmL (vmList M applyFnLit))) applyFnLit.blocks
            (ptrL (ptrList M applyFnLit)) (fun rv => rv.Conforms (T applyFnLit.ret)) := by
          intro l b hb
          have hmem : b ∈ applyFnLit.blocks := List.mem_of_find?_eq_some hb
          have hl : b.label = l := by have := List.find?_some hb; simpa using this
          have hb1 := List.all_eq_true.mp hbs b hmem
          have hb2 := List.all_eq_true.mp hrv b hmem
          unfold blockShapedA at hb1
          unfold blockRevAB at hb2
          rw [hl] at hb1 hb2
          split at hb1
          · rename_i β hβp
            rw [hβp] at hb2
            simp only at hb2
            split at hb1
            · rename_i hβ
              rw [dif_pos hβ] at hb2
              simp only [argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb1
              obtain ⟨⟨⟨ha1, ha2⟩, hnd'⟩, _⟩ := hb1
              refine ⟨β, hβp, hβ, fun regs st vals vars hB hfit hset => ?_, ?_⟩
              · obtain ⟨regs', hbind, hB'⟩ := argsRev_of_argsAre hinj hβ ⟨ha1, ha2⟩ hnd' regs st
                  vals vars hB.1 hfit hset
                exact ⟨regs', hbind, hB', hB.2⟩
              · split at hb2
                · rename_i o0 ho0
                  exact ⟨o0, ho0, opChainRevIA_of_check hR hInvK hGI hinj hiw _ _ _ hb2⟩
                · cases hb2
            · cases hb1
          · cases hb1
        have hrel0 : RegsRelI GlobalsOK (vmL (vmList M applyFnLit)) (fun _ => none)
            (⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩ : InterpreterState vctx) :=
          ⟨⟨fun _ _ hv => absurd hv (by simp), fun s p v _ hv => by
            simp only [empty_getVar?] at hv; cases hv⟩, hG⟩
        exact funcRev_of_blockRev (blockRev_of_ops hblk) hreg hbl hp0 h0 hfirst hrel0
          (fun args hfit => argsFit_entry_of_types hty args hfit) hfit h'
      · cases hb
    · cases hb
  · cases hf

/-! ## The arguments of a run -/

/-- **A run of a function of the module fits the entry block's arguments**: VeIR's run binds the
arguments to the entry block (`setArgumentValues?`), which checks their number and their
conformance to the argument types; with the entry block's arguments of the types of `fn`'s
parameters, the arguments fit `fn` (`ArgsFitM`). -/
theorem argsFitM_of_interpretFunction {T : MTy → TypeAttr} {fn : MFunc}
    {f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome}}
    (hreg : f.1.getNumRegions vctx.raw f.2.1 = 1) {β0 : BlockPtr} (h0 : β0.InBounds vctx.raw)
    (hfirst : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0)
    (hn : β0.getNumArguments! vctx.raw = fn.params.length)
    (hty : ∀ j (h : j < fn.params.length),
      (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])
    {a : Array RuntimeValue} {m : MemoryState} {g : CallOracle}
    {r : MemoryState × Array RuntimeValue}
    (h : interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g) = .ok r) :
    ArgsFitM T fn a := by
  unfold interpretFunction at h
  rw [dif_neg (by rw [hreg]; decide)] at h
  unfold interpretRegion at h
  split at h
  · rename_i hh
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock,
      ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at hh
    rw [hfirst] at hh; cases hh
  · rename_i blk hh
    rw [← RegionPtr.getFirstBlock!_eq_getFirstBlock,
      ← FunctionOp.getFunctionBody!_eq_getFunctionBody] at hh
    rw [hfirst] at hh; cases hh
    dsimp only at h
    obtain ⟨⟨st', rs⟩, hcfg, -⟩ := Interp.bind_eq_ok h
    rw [interpretBlockCFG.eq_1] at hcfg
    unfold interpretBlock at hcfg
    cases hset : (VariableState.empty vctx).setArgumentValues? β0 a h0 with
    | none =>
      exfalso
      simp only [hset, Interp.liftOption_none, Interp.bind_def] at hcfg
      cases hcfg
    | some vars =>
      have hsize : a.size = β0.getNumArguments! vctx.raw := by
        unfold VariableState.setArgumentValues? at hset
        split at hset
        · assumption
        · cases hset
      have hconf := (VariableState.setArgumentValues?_isSome_iff_conforms _ hsize).mpr ⟨vars, hset⟩
      refine ⟨by rw [hsize, hn], fun j h1 h2 => ?_⟩
      have := hconf j (by rw [hn]; exact h2)
      rw [hty j h2] at this
      simpa [h1] using this

/-! ## The converse link of `pg_apply_1` -/

theorem conforms_ptr_inv {τ : TypeAttr} {pa : LLVM.PointerType} (h : τ.val = .llvmPointerType pa)
    {v : RuntimeValue} (hc : v.Conforms τ) : ∃ p, v = .addr p := by
  obtain ⟨tv, pf⟩ := τ
  simp only at h; subst h
  cases v <;> simp_all [RuntimeValue.Conforms]

theorem knotCall2SE_alloc (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    ∀ k a m, knotCall2SE T E fns k (sym "pg_alloc") a m = pgAlloc a m
  | 0, a, m => by simp [knotCall2SE]
  | k + 1, a, m => by simp [knotCall2SE]

/-- The model of `applyFnLit` does not return on a poison closure pointer (the load of its arity
through the poison pointer is undefined behaviour). -/
theorem runFuncCFG_applyFnLit_poison {T : MTy → TypeAttr} {call : CallOracle} {fu : Nat}
    {x : LLVM.Ptr} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : runFuncCFG T call fu applyFnLit #[.addr .poison, .addr x] m = .ok r) : False := by
  simp only [runFuncCFG, applyFnLit, bindArgs, Option.map] at h
  obtain ⟨⟨rv, m'⟩, hrun, -⟩ := Interp.bind_eq_ok h
  cases fu with
  | zero => simp [runFrom] at hrun
  | succ f => simp [runFrom, execOps, execOp, gepSem, regs_set_apply] at hrun

/-- **The converse link of `pg_apply_1`** (the field `apply` of `CompleteHyp`): for a module whose
`pg_apply_1` passes `funcShapedA` and `applyRevB`, at every oracle `g` below VeIR's whose results
the model reaches, a result of VeIR's run of `pg_apply_1` at a memory with well-formed globals is
the result of the repaired model `applyOneFnP` at some index. The guard at the callee of the
indirect call comes from the oracle's result (`hGI`). -/
theorem applyRev_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hsh : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (hrv : applyRevB M T fns = true) (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1)
    (hGI : ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ∀ s vs m r, GlobalsOK m → g s vs m = .ok r → KnotG T fns s vs m) :
    ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
      ∀ a m r, KnotG T fns (sym "pg_apply_1") a m → symStep M g (sym "pg_apply_1") a m = .ok r →
        ∃ k, applyOneFnP (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
          RsConform T .ptr r.2 := by
  intro g hle hR a m r hG h
  -- the arguments fit `applyFnLit`
  have hfit : ArgsFitM T applyFnLit a := by
    have hsh' := hsh
    simp only [funcShapedA, Bool.and_eq_true, decide_eq_true_eq] at hsh'
    obtain ⟨⟨-, hbs⟩, hf⟩ := hsh'
    split at hf
    · rename_i f hfs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      obtain ⟨hreg, hb⟩ := hf
      split at hb
      · rename_i b0 more hbl
        split at hb
        · rename_i β0 hp0
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
          obtain ⟨⟨h0, hfirst⟩, hty⟩ := hb
          have hb0 : b0 ∈ applyFnLit.blocks := by rw [hbl]; exact List.mem_cons_self
          have hb1 := List.all_eq_true.mp hbs b0 hb0
          unfold blockShapedA at hb1
          rw [hp0] at hb1
          simp only [dif_pos h0, argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb1
          have hargs : b0.args.length = applyFnLit.params.length := by
            have : b0 = applyFnLit.blocks.head (by simp [applyFnLit]) := by simp [hbl]
            subst this; rfl
          have h' : interpretFunction (ModuleEnv.funcOp f) a m f.2.1 (some g) = .ok r := by
            unfold symStep at h
            rw [show sym "pg_apply_1" = sym applyFnLit.name from rfl, hfs] at h
            exact h
          exact argsFitM_of_interpretFunction hreg h0 hfirst (by rw [hb1.1.1.1, hargs]) hty h'
        · cases hb
      · cases hb
    · cases hf
  obtain ⟨⟨rv, hrv1, hrv2⟩, i₀, f₀, hrun⟩ :=
    applyRun_of_check hsh hrv hiw hrtG hR (hGI g hle) hG.1 hfit h
  have hr := hrun i₀ f₀ (Nat.le_refl _) (Nat.le_refl _)
  -- the arguments are a closure pointer and a pointer value
  obtain ⟨hsz, hcf⟩ := hfit
  have hsz2 : a.size = 2 := hsz
  obtain ⟨p0, hp0⟩ := conforms_ptr_inv hT (hcf 0 (by omega) (by decide))
  obtain ⟨x, hx⟩ := conforms_ptr_inv hT (hcf 1 (by omega) (by decide))
  have ha : a = #[.addr p0, .addr x] := by
    apply Array.ext
    · simp [hsz2]
    · intro i h1 h2
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · simpa using hp0
      · simpa using hx
  subst ha
  cases p0 with
  | poison => exact (runFuncCFG_applyFnLit_poison hr).elim
  | val c =>
    refine ⟨i₀, applyOneFnP_of_runFuncCFG (knotCall2SE_alloc T _ fns i₀) (hiw 16) f₀ c x m r hr,
      fun w hw => ?_⟩
    rw [hrv1] at hw
    simp at hw
    subst hw
    exact hrv2

/-! ## The guard at the callee of the indirect call -/

/-- The entry block of every function of `fns` has as many arguments as the function has
parameters (true of the emitter's functions; a check on the list). -/
def entryArgsB (fns : List MFunc) : Bool :=
  fns.all fun fn => match fn.blocks with
    | b0 :: _ => b0.args.length == fn.params.length
    | [] => true

/-- **The guard of the model at a call from the oracle's result**: for a module whose functions
pass the shape check `shapesB` and `entryArgsB`, a call that an oracle below VeIR's returns from,
with well-formed globals, is admitted by the model's guard (`KnotG`): VeIR's run of an emitted
function binds the arguments to its entry block, so they fit the function. -/
theorem knotG_of_ok {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {ty : ByteArray → Option MTy} (hsh : shapesB M T ty fns = true) (hent : entryArgsB fns = true)
    {g : CallOracle} (hle : ∀ s a m, g s a m ⊑ interpretSym M s a m) {s : ByteArray}
    {vs : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hG : GlobalsOK m) (h : g s vs m = .ok r) : KnotG T fns s vs m := by
  refine ⟨hG, fun fn hf => ?_⟩
  have hI : interpretSym M s vs m = .ok r := by
    rcases Interp.rel_iff.mp (hle s vs m) with h' | h'
    · rw [h] at h'; cases h'
    · rw [← h', h]
  obtain ⟨hmem, rfl⟩ := find?_sym hf
  have hfn := shapesB_func hsh fn hmem
  have hen := List.all_eq_true.mp hent fn hmem
  simp only [funcShapedB, Bool.and_eq_true, decide_eq_true_eq] at hfn
  obtain ⟨⟨-, hbs⟩, hf'⟩ := hfn
  split at hf'
  · rename_i f hfs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hf'
    obtain ⟨hreg, hb⟩ := hf'
    split at hb
    · rename_i b0 more hbl
      split at hb
      · rename_i β0 hp0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨⟨h0, hfirst⟩, hty⟩ := hb
        rw [hbl] at hen
        simp only [beq_iff_eq] at hen
        have hb0 : b0 ∈ fn.blocks := by rw [hbl]; exact List.mem_cons_self
        have hb1 := List.all_eq_true.mp hbs b0 hb0
        unfold blockShapedB at hb1
        rw [hp0] at hb1
        simp only [dif_pos h0, argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb1
        have h' : interpretFunction (ModuleEnv.funcOp f) vs m f.2.1 (some (interpretSym M)) =
            .ok r := by
          rw [interpretSym_eq_symStep] at hI
          unfold symStep at hI
          rw [hfs] at hI
          exact hI
        exact argsFitM_of_interpretFunction hreg h0 hfirst (by rw [hb1.1.1.1, hen]) hty h'
      · cases hb
    · cases hb
  · cases hf'

/-! ## The module-level hypotheses of completeness -/

/-- **`CompleteHyp` from checks and the runtime's clauses**: the allocator-split development's module-level
hypotheses of completeness, with the converse link of `pg_apply_1` (`applyRev_of_check`) in place
of the field `apply`, from the shape checks of the emitted functions (`shapesB`, `revShapesB`,
`entryArgsB`) and of `pg_apply_1` (`funcShapedA`, `applyRevB`), `pg_alloc` the external
`pgAlloc`, and the runtime entry points' clauses (conformance of their results, `hrt`, and the
symbol table and objects kept, `hrtG`). -/
theorem completeHyp_of_checks {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {ty : ByteArray → Option MTy} {pa : LLVM.PointerType} (hT : (T .ptr).val = .llvmPointerType pa)
    (hsh : shapesB M T ty fns = true) (hrv : revShapesB M T ty fns = true)
    (hshA : funcShapedA M T tyPtrAll applyFnLit (vmList M applyFnLit) (ptrList M applyFnLit) = true)
    (hrvA : applyRevB M T fns = true) (hent : entryArgsB fns = true)
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (halloc_fn : M.functions[sym "pg_alloc"]? = none)
    (halloc_ext : M.externals (sym "pg_alloc") = some pgAlloc)
    (hrt : ∀ s a m r, s ≠ sym "pg_alloc" → s ≠ sym "pg_apply_1" →
      fns.find? (fun fn => sym fn.name == s) = none → KnotG T fns s a m →
      interpretSym M s a m = .ok r → ∃ t, rtTy s = some t ∧ RsConform T t r.2)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1) :
    CompleteHyp M T fns :=
  completeHyp_of_check hsh hrv hiw halloc_fn halloc_ext
    (applyRev_of_check hT hshA hrvA hiw hrtG
      fun _ hle _ _ _ _ hG h => knotG_of_ok hsh hent hle hG h) hrt hrtG

end PureVeir.RtHandlers
