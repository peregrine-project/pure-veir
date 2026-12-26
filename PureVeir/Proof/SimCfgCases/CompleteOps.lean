module

public import PureVeir.Proof.SimCfgCases.Complete
public import PureVeir.Proof.OpLink
import all Veir.Interpreter.Basic
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.Memory
import all Veir.IR.Attribute
import all Veir.Dialects.LLVM.OpInfo
public import Veir.Interpreter.Lemmas

/-!
# The converse link of single constructs

`Complete.lean` reduces the completeness of the model for results to the converse link of the
block arguments, the operations (`OpRev`) and the terminators (`TermRev`) of the emitted
functions. This file proves it per construct from the same structural facts of the parsed
operations as the forward link (`OpLink.lean`):

* the block arguments, from `ArgsAre` and distinct names (`argsRev_of_argsAre`);
* the operations without a call that compute one value (`opRev_one`): VeIR is deterministic, so
  when the model's step ends (progress) the forward link gives VeIR's step, which is then the
  step VeIR took; the converse of the register relation follows from VeIR's
  `setResultValues?`. Instances: `opRev_const`, `opRev_addressof`;
* the direct call (`opRev_call`), given the guard `G` of the model at the call: VeIR's operands
  are the model's registers, the oracle's result is reached by the model (`ReachOk`);
* the terminators `return` (`termRev_ret`) and `br` (`termRev_br`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {vctx : WfIRContext OpCode}

/-! ## Operands and results -/

theorem mapM_regs_of_vals {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) :
    ∀ (as : List String) (ps : List ValuePtr) (vs : List RuntimeValue),
      as.mapM vm = some ps → ps.mapM st.variables.getVar? = some vs → as.mapM regs = some vs
  | [], ps, vs, h1, h2 => by
    simp at h1; subst h1; simp at h2; subst h2; rfl
  | a :: as, ps, vs, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h1
    cases ha : vm a with
    | none => simp [ha] at h1
    | some p =>
      cases hps : as.mapM vm with
      | none => simp [ha, hps] at h1
      | some ps' =>
        simp only [ha, hps, Option.bind_some, Option.pure_def, Option.some.injEq] at h1
        subst h1
        simp only [List.mapM_cons, Option.bind_eq_bind] at h2
        cases hp : st.variables.getVar? p with
        | none => simp [hp] at h2
        | some v =>
          cases hvs : ps'.mapM st.variables.getVar? with
          | none => simp [hp, hvs] at h2
          | some vs' =>
            simp only [hp, hvs, Option.bind_some, Option.pure_def, Option.some.injEq] at h2
            subst h2
            simp only [List.mapM_cons, Option.bind_eq_bind, hB.2 a p v ha hp,
              mapM_regs_of_vals hB as ps' vs' hps hvs, Option.bind_some, Option.pure_def]

/-- VeIR's operand values of `o` are the model's registers of the operand names. -/
theorem mapM_regs_of_operands {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {o : OperationPtr} {as : List String} {vals : Array RuntimeValue}
    (hop : OperandsAre (vctx := vctx) vm o as)
    (hov : st.variables.getOperandValues o = some vals) : as.mapM regs = some vals.toList := by
  obtain ⟨ps, hps, ho⟩ := hop
  unfold VariableState.getOperandValues at hov
  rw [ho, Array.mapM_eq_mapM_toList] at hov
  simp only [List.toList_toArray] at hov
  cases hvs : ps.mapM st.variables.getVar? with
  | none => simp [hvs] at hov
  | some vs =>
    simp only [hvs, Option.map_eq_map, Option.map_some, Option.some.injEq] at hov
    subst hov
    simpa using mapM_regs_of_vals hB as ps vs hps hvs

/-- The converse of the register relation after VeIR sets the single result of `o` to `v` and
the model sets the register `r`. -/
theorem relB_setResult {vm : VMap} (hinj : vm.Inj) {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String}
    (hres : ResultIs (vctx := vctx) vm o r) {resV : Array RuntimeValue}
    {vars' : VariableState vctx} (hset : st.variables.setResultValues? o resV ho = some vars')
    {v : RuntimeValue} (hv : vars'.getVar? (.opResult (o.getResult 0)) = some v) :
    ∀ s p w, vm s = some p → vars'.getVar? p = some w → (regs.set r v) s = some w := by
  intro s p w hs hw
  obtain ⟨h1, hr⟩ := hres
  by_cases hsr : s = r
  · subst hsr
    rw [hr] at hs; cases hs
    rw [hv] at hw; cases hw
    exact Regs.set_same _ _ _
  · rw [Regs.set_other _ _ hsr]
    rw [VariableState.getVar?_setResultValues? hset] at hw
    rcases p with ⟨op', index⟩ | _
    · simp only at hw
      split at hw
      · rename_i hh
        exfalso
        obtain ⟨rfl, hi⟩ := hh
        have hi0 : index = 0 := by rw [h1] at hi; omega
        subst hi0
        exact hsr (hinj s r _ hs (by rw [hr, OperationPtr.getResult_def]))
      · exact hB.2 s _ w hs hw
    · exact hB.2 s _ w hs hw

/-- `RegsRelB` with an invariant of VeIR's memory. -/
def RegsRelI (Inv : MemoryState → Prop) (vm : VMap) (regs : Regs) (st : InterpreterState vctx) :
    Prop :=
  RegsRelB vm regs st ∧ Inv st.memory

/-- An operation's converse link with an invariant of the memory that VeIR's step keeps. -/
theorem OpRev.inv {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    {o : OperationPtr} {ho : o.InBounds vctx.raw} {mop : MOp}
    (h : OpRev (vctx := vctx) g K T (RegsRelB vm) o ho mop) (Inv : MemoryState → Prop)
    (hInv : ∀ (st : InterpreterState vctx) st1 act, Inv st.memory →
      interpretOpWith (some g) o st ho = .ok (st1, act) → Inv st1.memory) :
    OpRev (vctx := vctx) g K T (RegsRelI Inv vm) o ho mop := by
  intro regs st st1 act hB hI
  obtain ⟨hact, regs1, hk, hB1⟩ := h regs st st1 act hB.1 hI
  exact ⟨hact, regs1, hk, hB1, hInv st st1 act hB.2 hI⟩

/-- A terminator's converse link with an invariant of the memory (a terminator keeps the
memory). -/
theorem TermRev.inv {g : CallOracle} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop} {o : OperationPtr}
    {ho : o.InBounds vctx.raw} {term : MTerm}
    (h : TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho term) (Inv : MemoryState → Prop) :
    TermRev (vctx := vctx) g (RegsRelI Inv vm) bs ptr retOK o ho term := by
  intro regs st st1 act hB hI
  obtain ⟨cf, e, hact, hte, hm, hret, hbr⟩ := h regs st st1 act hB.1 hI
  refine ⟨cf, e, hact, hte, hm, hret, fun vs β' he => ?_⟩
  obtain ⟨l', args, b', h1, h2, h3, h4, h5, h6⟩ := hbr vs β' he
  exact ⟨l', args, b', h1, h2, h3, h4, ⟨h5, by rw [hm]; exact hB.2⟩, h6⟩

/-! ## Operations without a call -/

/-- **The converse link of an operation without a call that computes one value**, from the
forward link and progress (the model's step ends whenever VeIR's does, setting `r`). -/
theorem opRev_one {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {mop : MOp} {r : String}
    (hcal : o.callee? vctx.raw = none) (hres : ResultIs (vctx := vctx) vm o r)
    (hfwd : ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T g mop (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some g) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st')
    (hprog : ∀ regs (st : InterpreterState vctx) st1 act, RegsRelB vm regs st →
      interpretOp o st ho = .ok (st1, act) →
      ∃ v m1, ∀ c, execOp T c mop (regs, st.memory) = .ok (regs.set r v, m1)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho mop := by
  intro regs st st1 act hB hI
  have hI' : interpretOp o st ho = .ok (st1, act) := by
    rw [← interpretOpWith_noCall ho hcal]; exact hI
  obtain ⟨v, m1, hex⟩ := hprog regs st st1 act hB hI'
  obtain ⟨st', hst', hm', hrel'⟩ := hfwd regs st (regs.set r v) m1 hB.1 (hex g)
  rw [hst'] at hI
  simp only [Interp.ok.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  refine ⟨rfl, regs.set r v, ⟨0, fun k _ => by rw [hex (K k), hm']⟩, hrel', ?_⟩
  -- the converse of the relation
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI'
    simp [hov, Interp.withBlame] at hI'
  | some vals =>
    obtain ⟨resV, -, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI'
    have hv : st'.variables.getVar? (.opResult (o.getResult 0)) = some v := by
      obtain ⟨p, hp, hg⟩ := hrel' r v (Regs.set_same _ _ _)
      rw [hres.2] at hp; cases hp
      exact hg
    exact relB_setResult hinj hB ho hres hset hv

/-- `r = llvm.mlir.constant v`. -/
theorem opRev_const {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {w : Nat} {v : Int}
    (hs : ConstShape (vctx := vctx) T vm o r w v) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.const r (.i w) v) :=
  opRev_one hinj ho (callee?_const hs.1) hs.2.1 (step_const hinj ho hs)
    fun regs st _ _ _ _ => ⟨_, st.memory, fun c => rfl⟩

/-- `r = llvm.mlir.addressof @s`. -/
theorem opRev_addressof {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r sy : String}
    (hty : o.getOpType! vctx.raw = .llvm .mlir__addressof)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    (hsym : (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__addressof)).global_name.getName? =
      some (sym sy)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.addressof r sy) := by
  refine opRev_one hinj ho (callee?_of_llvm (by decide) hty) hres
    (step_addressof hinj ho hty hres hop hrt hptr hsym) fun regs st st1 act hB hI => ?_
  cases hg : st.memory.pointerToGlobal (sym sy) with
  | some p => exact ⟨.addr (.val p), st.memory, fun c => by simp only [execOp, hg]⟩
  | none =>
    exfalso
    have hov : st.variables.getOperandValues o = some #[] := by
      obtain ⟨ps, hps, ho'⟩ := hop
      simp at hps; subst hps
      unfold VariableState.getOperandValues
      rw [ho']; simp
    obtain ⟨resV, hint, -⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    rw [interpret_of_opType hty] at hint
    have hr : st.memory.pointerToGlobalRef
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__addressof)).global_name = none := by
      simp [MemoryState.pointerToGlobalRef, hsym, hg]
    simp only [interpretOp', Llvm.interpretOp', hr] at hint
    cases hint

/-! ## Direct calls -/

/-- **The converse link of a direct call** `r = llvm.call @f(args)`, given the guard `G` of the
model at the call: the operands are the model's registers, and the oracle's result is the
model's at every large index (`ReachOk` and the increase of the model's iterates). -/
theorem opRev_call {T : MTy → TypeAttr} {E : CallOracle} {fns : List MFunc}
    {G : ByteArray → Array RuntimeValue → MemoryState → Prop} {g : CallOracle}
    (hR : ReachOk G (knotCall2SE T E fns) g) {vm : VMap} (hinj : vm.Inj)
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r f : String} {rty : MTy}
    {args : List MArg} (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o (args.map (·.1)))
    (hcal : o.callee? vctx.raw = some (.direct (sym f)))
    (Inv : MemoryState → Prop)
    (hInvK : ∀ k s a m r, Inv m → knotCall2SE T E fns k s a m = .ok r → Inv r.1)
    (hG : ∀ (st : InterpreterState vctx) vals, Inv st.memory →
      st.variables.getOperandValues o = some vals → G (sym f) vals st.memory) :
    OpRev (vctx := vctx) g (knotCall2SE T E fns) T (RegsRelI Inv vm) o ho (.call r rty f args) := by
  intro regs st st1 act hBI hI
  obtain ⟨hB, hInv⟩ := hBI
  cases hov : st.variables.getOperandValues o with
  | none => rw [interpretOp_call_noOperands g st ho hcal hov] at hI; cases hI
  | some vals =>
    rw [interpretOp_call_direct g st ho hcal hov] at hI
    simp only [Interp.bind_def, Interp.withBlame] at hI
    cases hcl : g (sym f) vals st.memory with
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
        obtain ⟨k₀, hk₀⟩ := hR (sym f) vals st.memory (m', rs) (hG st vals hInv hov) hcl
        -- one result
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
        have hmap : (args.map (·.1)).mapM regs = some vals.toList :=
          mapM_regs_of_operands hB hop hov
        have hmap' : args.mapM (fun a => regs a.1) = some vals.toList := by
          rw [List.mapM_map] at hmap; exact hmap
        have hv : vars.getVar? (.opResult (o.getResult 0)) = some rv := by
          have := VariableState.getVar?_getResult_of_setResultValues? (i := 0)
            (by rw [hres.1]; decide) hset
          simpa using this
        refine ⟨rfl, regs.set r rv, ⟨k₀, fun k hk => ?_⟩, ⟨⟨?_, relB_setResult hinj hB ho hres hset hv⟩,
          hInvK k₀ _ _ _ _ hInv hk₀⟩⟩
        · simp only [execOp, hmap', Interp.bind_def]
          rw [show vals.toList.toArray = vals from by simp,
            knot_ok_mono hk hk₀]
          rfl
        · intro s w hs
          by_cases hsr : s = r
          · subst hsr
            simp only [Regs.set_same, Option.some.injEq] at hs
            subst hs
            exact ⟨_, hres.2, hv⟩
          · rw [Regs.set_other _ _ hsr] at hs
            obtain ⟨p, hp, hg⟩ := hB.1 s w hs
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
                exact hsr (hinj s r _ hp (by rw [hres.2, OperationPtr.getResult_def]))
              · exact hg
            · exact hg

/-! ## Terminators -/

/-- `llvm.return v`, with the returned value satisfying `retOK` when it conforms to the type of
the VeIR value of `v`. -/
theorem termRev_ret {g : CallOracle} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {v : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .return) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [v])
    (hok : ∀ p w, vm v = some p → w.Conforms (p.getType! vctx.raw) → retOK w) :
    TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho (.ret (v, ty)) := by
  intro regs st st1 act hB hI
  rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)] at hI
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    rw [interpret_of_opType hty] at hint
    simp only [interpretOp', Llvm.interpretOp', Interp.pure_eq, Interp.bind_ok,
      Interp.ok.injEq, Prod.mk.injEq] at hint
    obtain ⟨rfl, hm, rfl⟩ := hint
    have hmap := mapM_regs_of_operands hB hop hov
    cases hvv : regs v with
    | none => simp [hvv] at hmap
    | some rv =>
      have hvals : vals = #[rv] := by
        simp only [List.mapM_cons, hvv, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def, Option.some.injEq] at hmap
        apply Array.ext'; simpa using hmap.symm
      subst hvals
      obtain ⟨p, hp, hgp⟩ := hB.1 v rv hvv
      refine ⟨.return #[rv], .inl rv, rfl, by simp [termExit, hvv], hm.symm,
        fun rs he => ?_, fun vs β' he => by cases he⟩
      cases he
      exact ⟨rv, rfl, rfl, hok p rv hp (VariableState.getVar?_conforms hgp)⟩

/-- `llvm.br ^l(args)` to a block of `bs`. -/
theorem termRev_br {g : CallOracle} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {l : String} {args : List MArg} {β : BlockPtr}
    (hty0 : o.getOpType! vctx.raw = .llvm .br) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o (args.map (·.1)))
    (hsucc : o.getSuccessors! vctx.raw = #[β]) (hptr : ptr l = some β)
    (hty : ∀ j (h : j < args.length), ∃ p, vm args[j].1 = some p ∧
      (ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw = p.getType! vctx.raw)
    (hblk : ∃ b', blockOf bs l = some b') :
    TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho (.br l args) := by
  intro regs st st1 act hB hI
  rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty0)] at hI
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    rw [interpret_of_opType hty0] at hint
    simp only [interpretOp', Llvm.interpretOp', hsucc] at hint
    simp only [Array.toList, List.toArray, Interp.pure_eq, Interp.bind_ok,
      Interp.ok.injEq, Prod.mk.injEq] at hint
    obtain ⟨rfl, hm, rfl⟩ := hint
    have hvars : st1.variables = st.variables := by
      rw [setResultValues_nil ho hnres] at hset
      exact (Option.some.inj hset).symm
    have hmap := mapM_regs_of_operands hB hop hov
    have hmap' : args.mapM (fun a => regs a.1) = some vals.toList := by
      rw [List.mapM_map] at hmap; exact hmap
    obtain ⟨b', hb'⟩ := hblk
    have hB1 : RegsRelB vm regs st1 := by
      unfold RegsRelB RegsRel at *; rw [hvars]; exact hB
    refine ⟨.branch vals β, .inr (l, args), rfl, rfl, hm.symm, (fun rs he => by cases he),
      fun vs β' he => ?_⟩
    cases he
    exact ⟨l, args, b', rfl, hmap', hptr, hb', hB1, argsFit_of_types hB.1 hmap' hty⟩

/-! ## Block arguments -/

theorem bindInto_exists (regs : Regs) :
    ∀ (as : List MArg) (vs : List RuntimeValue), as.length = vs.length →
      ∃ regs', bindInto regs as vs = some regs'
  | [], [], _ => ⟨regs, rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, v :: vs, h => by
    obtain ⟨r', hr'⟩ := bindInto_exists regs as vs (by simpa using h)
    exact ⟨r'.set a.1 v, by simp [bindInto, hr']⟩

/-- **The converse link of the block arguments**, from `ArgsAre` and distinct names. -/
theorem argsRev_of_argsAre {vm : VMap} (hinj : vm.Inj) {β : BlockPtr} (hβ : β.InBounds vctx.raw)
    {as : List MArg} (hargs : ArgsAre (vctx := vctx) vm β as) (hnd : (as.map (·.1)).Nodup) :
    ∀ regs (st : InterpreterState vctx) (vals : Array RuntimeValue) vars, RegsRelB vm regs st →
      ArgsFit (vctx := vctx) β vals.toList →
      st.variables.setArgumentValues? β vals hβ = some vars →
      ∃ regs', bindInto regs as vals.toList = some regs' ∧
        RegsRelB vm regs' ⟨vars, st.memory⟩ := by
  intro regs st vals vars hB hfit hset
  have hsize : vals.size = β.getNumArguments! vctx.raw := by
    unfold VariableState.setArgumentValues? at hset
    split at hset
    · assumption
    · cases hset
  have hlen : as.length = vals.toList.length := by
    rw [← hargs.1]; simp [hsize]
  obtain ⟨regs', hbind⟩ := bindInto_exists regs as vals.toList hlen
  obtain ⟨vars', hset', hrel'⟩ := blockArgs_bind hinj hβ hargs hnd regs st vals.toList regs'
    hB.1 hbind hfit
  simp only [Array.toArray_toList] at hset'
  rw [hset] at hset'; cases hset'
  refine ⟨regs', hbind, hrel', fun s p w hs hw => ?_⟩
  obtain ⟨hnum, hmap⟩ := hargs
  by_cases hmem : p ∈ β.getArguments! vctx.raw
  · obtain ⟨j, hj, hpj⟩ := BlockPtr.getArguments!.mem_iff_exists_index.mp hmem
    have hja : j < as.length := by rw [← hnum]; exact hj
    have hs' : s = as[j].1 := hinj s as[j].1 p hs (by rw [hmap j hja, ← hpj])
    subst hs'
    have hjv : j < vals.toList.length := by rw [← hlen]; exact hja
    have hgv := VariableState.getVar?_getArgument_of_setArgumentValues? (i := j) hj hset
    rw [← hpj, hgv] at hw
    rw [bindInto_get hbind hnd j hja hjv, ← hw]
    have hjv' : j < vals.size := by simpa using hjv
    simp [hjv']
  · rw [VariableState.getVar?_setArgumentValues?_of_notMem_getArguments! hmem hset] at hw
    have hother : regs' s = regs s := bindInto_other hbind (fun j hj he => by
      apply hmem
      rw [← he] at hs
      rw [hmap j hj] at hs
      cases hs
      exact BlockPtr.getArguments!.mem_iff_exists_index.mpr ⟨j, by rw [hnum]; exact hj, rfl⟩)
    rw [hother]
    exact hB.2 s p w hs hw

end PureVeir.Proof
