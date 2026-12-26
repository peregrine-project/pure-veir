module

public import PureVeir.Proof.SimCfgCases.CompleteOps
import all Veir.Interpreter.Basic
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.Memory
import all Veir.IR.Attribute
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.DataLayout.RISCV64
public import Veir.Interpreter.Lemmas

/-!
# The converse link of further constructs

Progress for the operations of the straight-line fragment that read registers: when VeIR's
step ends, the operand values the model reads have the shape its step needs (VeIR's semantics
fails on the others), so the model's step ends (`opRev_one`). Instances: `getelementptr` with a
constant offset (`opRev_gep`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {vctx : WfIRContext OpCode}

/-- `opRev_one` with progress stated from VeIR's interpretation of the operand values. -/
theorem opRev_one' {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {mop : MOp} {r : String}
    (hcal : o.callee? vctx.raw = none) (hres : ResultIs (vctx := vctx) vm o r)
    (hfwd : ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T g mop (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some g) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st')
    (hprog : ∀ regs (st : InterpreterState vctx) vals, RegsRelB vm regs st →
      st.variables.getOperandValues o = some vals →
      ∀ resV m' act, o.interpret vctx.raw vals st.memory = .ok (resV, m', act) →
      (∃ vars', st.variables.setResultValues? o resV ho = some vars') →
      ∃ v m1, ∀ c, execOp T c mop (regs, st.memory) = .ok (regs.set r v, m1)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho mop := by
  refine opRev_one hinj ho hcal hres hfwd fun regs st st1 act hB hI => ?_
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    exact hprog regs st vals hB hov resV st1.memory act hint ⟨_, hset⟩

theorem vals_one {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {o : OperationPtr} {a : String} {vals : Array RuntimeValue}
    (hop : OperandsAre (vctx := vctx) vm o [a])
    (hov : st.variables.getOperandValues o = some vals) :
    ∃ va, regs a = some va ∧ vals = #[va] := by
  have hmap := mapM_regs_of_operands hB hop hov
  cases ha : regs a with
  | none => simp [ha] at hmap
  | some va =>
    refine ⟨va, rfl, ?_⟩
    simp only [List.mapM_cons, ha, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, Option.some.injEq] at hmap
    apply Array.ext'; simpa using hmap.symm

theorem vals_two {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {o : OperationPtr} {a b : String} {vals : Array RuntimeValue}
    (hop : OperandsAre (vctx := vctx) vm o [a, b])
    (hov : st.variables.getOperandValues o = some vals) :
    ∃ va vb, regs a = some va ∧ regs b = some vb ∧ vals = #[va, vb] := by
  have hmap := mapM_regs_of_operands hB hop hov
  cases ha : regs a with
  | none => simp [ha] at hmap
  | some va =>
    cases hb : regs b with
    | none => simp [ha, hb] at hmap
    | some vb =>
      refine ⟨va, vb, rfl, rfl, ?_⟩
      simp only [List.mapM_cons, ha, hb, List.mapM_nil, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.some.injEq] at hmap
      apply Array.ext'; simpa using hmap.symm

/-- `r = llvm.getelementptr i8 base[off]`. -/
theorem opRev_gep {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base : String} {off : Int}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[off]) (hoff : off ≠ -2147483648) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.gep r base off) := by
  refine opRev_one' hinj ho (callee?_of_llvm (by decide) hty) hres
    (step_gep hinj ho hty hres hop hrt hptr hel hidx hoff) fun regs st vals hB hov resV m' act hint _ => ?_
  obtain ⟨vb, hb, rfl⟩ := vals_one hB hop hov
  cases vb with
  | addr p => exact ⟨.addr (gepSem p off), st.memory, fun c => by simp only [execOp, hb]⟩
  | _ =>
    exfalso
    rw [interpret_of_opType hty] at hint
    simp [interpretOp', Llvm.interpretOp'] at hint

/-- The value VeIR sets for the single result of `o` conforms to its result type. -/
theorem result_conforms {o : OperationPtr} (ho : o.InBounds vctx.raw) {τ : TypeAttr}
    {vars vars' : VariableState vctx} {resV : Array RuntimeValue}
    (h1 : o.getNumResults! vctx.raw = 1) (hrt : o.getResultTypes! vctx.raw = #[τ])
    (hset : vars.setResultValues? o resV ho = some vars') :
    ∃ v, resV = #[v] ∧ v.Conforms τ := by
  have hsz : resV.size = 1 := by
    unfold VariableState.setResultValues? at hset
    split at hset
    · rename_i hh; rw [h1] at hh; simpa using hh
    · cases hset
  obtain ⟨v, rfl⟩ : ∃ v, resV = #[v] := ⟨resV[0], by
    apply Array.ext
    · simp [hsz]
    · intro i h1 h2
      have : i = 0 := by omega
      subst this; simp⟩
  have hg := VariableState.getVar?_getResult_of_setResultValues? (i := 0) (by rw [h1]; decide) hset
  have hc := VariableState.getVar?_conforms (by simpa using hg)
  rw [resultType_of h1 hrt] at hc
  exact ⟨v, rfl, hc⟩

theorem int_conforms_width {τ : TypeAttr} {w bw : Nat} (h : IsIntTy τ w) {x : LLVM.Int bw}
    (hc : (RuntimeValue.int bw x).Conforms τ) : bw = w := by
  obtain ⟨sg, h⟩ := h
  obtain ⟨v, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms] at hc
  exact hc.symm

theorem byte_not_conforms_int {τ : TypeAttr} {w bw : Nat} (h : IsIntTy τ w) {x : LLVM.Byte bw} :
    ¬ (RuntimeValue.byte bw x).Conforms τ := by
  obtain ⟨sg, h⟩ := h
  obtain ⟨v, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms]

theorem ok_one_inj {X v : RuntimeValue} {m m' : MemoryState} {a a' : Option ControlFlowAction}
    (h : (Interp.ok (#[X], m, a) : Interp (Array RuntimeValue × MemoryState × Option ControlFlowAction)) =
      Interp.ok (#[v], m', a')) : v = X := by
  injection h with h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, -, -⟩ := h
  simpa using h1.symm

/-- `r = llvm.<op> a, b : iw` for the binary operations of the fragment. -/
theorem opRev_binop {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r op : String} {w : Nat}
    {a b : String} (hs : BinopShape (vctx := vctx) T vm o r op w a b) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.binop r op (.i w) a b) := by
  obtain ⟨c, hc, hty, hres, hop, hrt, hint, hfl⟩ := hs
  refine opRev_one' hinj ho (callee?_of_llvm (binopCode_ne_call hc) hty) hres
    (step_binop hinj ho ⟨c, hc, hty, hres, hop, hrt, hint, hfl⟩)
    fun regs st vals hB hov resV m' act hI hset => ?_
  obtain ⟨va, vb, ha, hb, rfl⟩ := vals_two hB hop hov
  obtain ⟨vars', hset⟩ := hset
  obtain ⟨v, rfl, hvc⟩ := result_conforms ho hres.1 hrt hset
  suffices hm : ∃ x y, regs.int a w = some x ∧ regs.int b w = some y ∧ (binopSem op x y).isSome by
    obtain ⟨x, y, hx, hy, hz⟩ := hm
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.mp hz
    exact ⟨.int w z, st.memory, fun c => by simp only [execOp, hx, hy, hz]⟩
  rw [interpret_of_opType hty] at hI
  unfold binopCode at hc
  split at hc <;> cases hc <;> (cases va <;> cases vb) <;>
    simp [interpretOp', Llvm.interpretOp'] at hI
  all_goals
    split at hI
    · rename_i hw
      subst hw
      first
      | (have hv := ok_one_inj hI
         subst hv
         have hw' := int_conforms_width hint hvc
         subst hw'
         exact ⟨_, _, Regs.int_of ha, Regs.int_of hb, rfl⟩)
      | (have hv := ok_one_inj hI
         subst hv
         exact absurd hvc (byte_not_conforms_int hint))
      | (split at hI
         · cases hI
         · have hv := ok_one_inj hI
           subst hv
           exact absurd hvc (byte_not_conforms_int hint))
      | (split at hI
         · cases hI
         · rename_i hnot
           have hv := ok_one_inj hI
           subst hv
           have hw' := int_conforms_width hint hvc
           subst hw'
           refine ⟨_, _, Regs.int_of ha, Regs.int_of hb, ?_⟩
           simp only [binopSem]
           rw [if_neg (by simpa using hnot)]
           rfl)
    · cases hI

/-- `r = llvm.load p : ty` with alignment 1. -/
theorem opRev_load {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .load) (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o [pp]) (hrt : o.getResultTypes! vctx.raw = #[T ty])
    (hal : Llvm.accessAlignment .riscv64
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.load)).alignment (T ty).val = 1)
    (hconf : ∀ (m : MemoryState) (q : Pointer) (v : RuntimeValue), m.llvmLoad q (T ty) = .ok v →
      v.Conforms (T ty)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.load r ty pp) := by
  refine opRev_one' hinj ho (callee?_of_llvm (by decide) hty) hres
    (step_load_align1 hinj ho hty hres hop hrt hal hconf)
    fun regs st vals hB hov resV m' act hint _ => ?_
  obtain ⟨vp, hp, rfl⟩ := vals_one hB hop hov
  rw [interpret_of_opType hty] at hint
  cases vp with
  | addr pq =>
    cases pq with
    | val q =>
      cases hl : st.memory.llvmLoad q (T ty) with
      | ok v => exact ⟨v, st.memory, fun c => by simp only [execOp, hp, hl]; rfl⟩
      | fail e =>
        exfalso
        simp [interpretOp', Llvm.interpretOp', hrt, hal, checkAlignment_one, hl] at hint
      | ub e =>
        exfalso
        simp [interpretOp', Llvm.interpretOp', hrt, hal, checkAlignment_one, hl] at hint
    | poison => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
  | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint

/-- The converse link of an operation without a call and without results, from the forward link
and progress. -/
theorem opRev_none {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {mop : MOp}
    (hcal : o.callee? vctx.raw = none) (hnres : o.getNumResults! vctx.raw = 0)
    (hfwd : ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T g mop (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some g) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st')
    (hprog : ∀ regs (st : InterpreterState vctx) vals, RegsRelB vm regs st →
      st.variables.getOperandValues o = some vals →
      ∀ resV m' act, o.interpret vctx.raw vals st.memory = .ok (resV, m', act) →
      ∃ m1, ∀ c, execOp T c mop (regs, st.memory) = .ok (regs, m1)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho mop := by
  intro regs st st1 act hB hI
  have hI' : interpretOp o st ho = .ok (st1, act) := by
    rw [← interpretOpWith_noCall ho hcal]; exact hI
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI'
    simp [hov, Interp.withBlame] at hI'
  | some vals =>
    obtain ⟨resV, hint, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI'
    obtain ⟨m1, hex⟩ := hprog regs st vals hB hov resV st1.memory act hint
    obtain ⟨st', hst', hm', hrel'⟩ := hfwd regs st regs m1 hB.1 (hex g)
    rw [hst'] at hI
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hI
    obtain ⟨rfl, rfl⟩ := hI
    refine ⟨rfl, regs, ⟨0, fun k _ => by rw [hex (K k), hm']⟩, hrel', ?_⟩
    have hsz : resV.size = 0 := by
      unfold VariableState.setResultValues? at hset
      split at hset
      · rename_i hh; rw [hnres] at hh; simpa using hh
      · cases hset
    have hr0 : resV = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst hr0
    rw [setResultValues_nil ho hnres] at hset
    have hv : st'.variables = st.variables := (Option.some.inj hset).symm
    intro s p w hs hw
    rw [hv] at hw
    exact hB.2 s p w hs hw

/-- `llvm.store v, p` with alignment 1. -/
theorem opRev_store {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {vn pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .store) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [vn, pp])
    (hal : ∀ τ : Attribute, Llvm.accessAlignment .riscv64
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment τ = 1) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.store vn ty pp) := by
  refine opRev_none ho (callee?_of_llvm (by decide) hty) hnres
    (step_store_align1 hinj ho hty hnres hop hal)
    fun regs st vals hB hov resV m' act hint => ?_
  obtain ⟨vv, vp, hv, hp, rfl⟩ := vals_two hB hop hov
  rw [interpret_of_opType hty] at hint
  cases vp with
  | addr pq =>
    cases pq with
    | val q =>
      cases hl : st.memory.llvmStore q vv with
      | ok m1 => exact ⟨m1, fun c => by simp only [execOp, hv, hp, hl]; rfl⟩
      | fail e =>
        exfalso
        cases hst : vv.storedType <;>
          simp [interpretOp', Llvm.interpretOp', hal, checkAlignment_one, hl, hst] at hint
      | ub e =>
        exfalso
        cases hst : vv.storedType <;>
          simp [interpretOp', Llvm.interpretOp', hal, checkAlignment_one, hl, hst] at hint
    | poison => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint
  | _ => exfalso; simp [interpretOp', Llvm.interpretOp'] at hint

/-- `llvm.cond_br c, ^t, ^f` without block arguments, to blocks of `bs`. -/
theorem termRev_condBr {g : CallOracle} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {c t f : String} {βt βf : BlockPtr}
    (hty : o.getOpType! vctx.raw = .llvm .cond_br) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [c])
    (hsucc : o.getSuccessors! vctx.raw = #[βt, βf]) (hpt : ptr t = some βt) (hpf : ptr f = some βf)
    (hseg : (o.getProperties! vctx.raw (OpCode.llvm Llvm.cond_br)).operandSegmentSizes.values[1]? =
      some 0)
    (hbt : ∃ b', blockOf bs t = some b') (hbf : ∃ b', blockOf bs f = some b') :
    TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho (.condBr c t [] f []) := by
  intro regs st st1 act hB hI
  rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)] at hI
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    obtain ⟨cv, hc, rfl⟩ := vals_one hB hop hov
    rw [interpret_of_opType hty] at hint
    simp only [interpretOp', Llvm.interpretOp', hsucc, hseg] at hint
    have hB1 : ∀ (hv : st1.variables = st.variables), RegsRelB vm regs st1 := by
      intro hv; unfold RegsRelB RegsRel at *; rw [hv]; exact hB
    cases cv with
    | int bw x =>
      by_cases hw : bw = 1
      · subst hw
        cases x with
        | val b =>
          by_cases hb1 : b = 1#1
          · subst hb1
            simp at hint
            obtain ⟨h1, h2, h3⟩ := hint
            subst h1; subst h3
            rw [setResultValues_nil ho hnres] at hset
            have hv : st1.variables = st.variables := (Option.some.inj hset).symm
            obtain ⟨b', hb'⟩ := hbt
            refine ⟨_, .inr (t, []), rfl, by simp [termExit, hc], h2.symm,
              (fun rs he => by cases he), fun vs β' he => ?_⟩
            cases he
            exact ⟨t, [], b', rfl, by simp, hpt, hb', hB1 hv, fun j hj => absurd hj (by simp)⟩
          · simp [hb1] at hint
            obtain ⟨h1, h2, h3⟩ := hint
            subst h1; subst h3
            rw [setResultValues_nil ho hnres] at hset
            have hv : st1.variables = st.variables := (Option.some.inj hset).symm
            obtain ⟨b', hb'⟩ := hbf
            refine ⟨_, .inr (f, []), rfl, by simp [termExit, hc, hb1], h2.symm,
              (fun rs he => by cases he), fun vs β' he => ?_⟩
            cases he
            exact ⟨f, [], b', rfl, by simp, hpf, hb', hB1 hv, fun j hj => absurd hj (by simp)⟩
        | poison => exfalso; simp at hint
      · exfalso
        simp [hw] at hint
    | _ => exfalso; simp at hint

/-! ## Constructs whose progress follows from the types of their operands

VeIR's values conform to the types of their SSA values (`VariableState.getVar?_conforms`), so an
operand of integer type `iw` holds an integer of width `w`: then the model's step ends. -/

theorem conforms_int_inv {τ : TypeAttr} {w : Nat} (h : IsIntTy τ w) {v : RuntimeValue}
    (hc : v.Conforms τ) : ∃ x, v = .int w x := by
  obtain ⟨sg, h⟩ := h
  obtain ⟨tv, pf⟩ := τ
  simp only at h; subst h
  cases v with
  | int bw x =>
    simp [RuntimeValue.Conforms] at hc
    subst hc; exact ⟨x, rfl⟩
  | _ => simp [RuntimeValue.Conforms] at hc

theorem int_of_conforms {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {T : MTy → TypeAttr} {a : String} {w : Nat}
    (hint : IsIntTy (T (.i w)) w)
    (hty : ∀ p, vm a = some p → p.getType! vctx.raw = T (.i w)) {va : RuntimeValue}
    (ha : regs a = some va) : ∃ x, va = .int w x := by
  obtain ⟨p, hp, hg⟩ := hB.1 a va ha
  have hc := VariableState.getVar?_conforms hg
  rw [hty p hp] at hc
  exact conforms_int_inv hint hc

/-- `r = llvm.icmp pred a, b : iw`, the operands of type `iw`. -/
theorem opRev_icmp {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {pred w : Nat}
    {a b : String} (hs : IcmpShape (vctx := vctx) T vm o r pred w a b)
    (hiw : IsIntTy (T (.i w)) w)
    (hta : ∀ p, vm a = some p → p.getType! vctx.raw = T (.i w))
    (htb : ∀ p, vm b = some p → p.getType! vctx.raw = T (.i w)) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.icmp r pred (.i w) a b) := by
  obtain ⟨hty, hres, hop, hint, hrt, pr, hpr, hprop⟩ := hs
  refine opRev_one' hinj ho (callee?_of_llvm (by decide) hty) hres
    (step_icmp hinj ho ⟨hty, hres, hop, hint, hrt, pr, hpr, hprop⟩)
    fun regs st vals hB hov resV m' act _ _ => ?_
  obtain ⟨va, vb, ha, hb, rfl⟩ := vals_two hB hop hov
  obtain ⟨x, rfl⟩ := int_of_conforms hB hiw hta ha
  obtain ⟨y, rfl⟩ := int_of_conforms hB hiw htb hb
  exact ⟨.int 1 (LLVM.Int.icmp x y pr), st.memory, fun c => by simp only [execOp, Regs.int_of ha, Regs.int_of hb, hpr]⟩

/-- **A terminator's converse link from its forward link** (VeIR is deterministic): progress (the
model's exit ends when VeIR's step does) and the targets of branches being blocks of `bs`. -/
theorem termRev_of_link {g : CallOracle} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {term : MTerm}
    (hcal : o.callee? vctx.raw = none) (hnres : o.getNumResults! vctx.raw = 0)
    (hlink : TermLink (vctx := vctx) g ptr (RegsRel vm) o ho term)
    (hnoret : ∀ regs v, termExit regs term ≠ .ok (.inl v))
    (hprog : ∀ regs (st : InterpreterState vctx) st1 act, RegsRelB vm regs st →
      interpretOp o st ho = .ok (st1, act) →
      ∃ l args, termExit regs term = .ok (.inr (l, args)) ∧
        (∃ vs, args.mapM (fun a => regs a.1) = some vs) ∧ ∃ b', blockOf bs l = some b') :
    TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho term := by
  intro regs st st1 act hB hI
  have hI' : interpretOp o st ho = .ok (st1, act) := by
    rw [← interpretOpWith_noCall ho hcal]; exact hI
  obtain ⟨l, args, hte, ⟨vs, hvs⟩, b', hb'⟩ := hprog regs st st1 act hB hI'
  obtain ⟨-, hbr⟩ := hlink regs st _ hB.1 hte
  obtain ⟨st', β', hp, hst', hm, hrel', hfit⟩ := hbr l args vs rfl hvs
  rw [hst'] at hI
  simp only [Interp.ok.injEq, Prod.mk.injEq] at hI
  obtain ⟨rfl, rfl⟩ := hI
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI'
    simp [hov, Interp.withBlame] at hI'
  | some vals =>
    obtain ⟨resV, -, hset⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI'
    have hsz : resV.size = 0 := by
      unfold VariableState.setResultValues? at hset
      split at hset
      · rename_i hh; rw [hnres] at hh; simpa using hh
      · cases hset
    have hr0 : resV = #[] := Array.eq_empty_of_size_eq_zero hsz
    subst hr0
    rw [setResultValues_nil ho hnres] at hset
    have hv : st'.variables = st.variables := (Option.some.inj hset).symm
    have hB1 : RegsRelB vm regs st' := by
      unfold RegsRelB RegsRel at *; rw [hv]; exact hB
    refine ⟨_, .inr (l, args), rfl, hte, hm, (fun rs he => by cases he), fun vs' β'' he => ?_⟩
    simp only [ControlFlowAction.branch.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨l, args, b', rfl, by simpa using hvs, hp, hb', hB1, by simpa using hfit⟩

/-- `llvm.switch v : iw` with cases `cs` and default `d`, to blocks of `bs`, the operand of type
`iw`. -/
theorem termRev_switch {g : CallOracle} {T : MTy → TypeAttr} {vm : VMap} {bs : List MBlock}
    {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {v d : String} {w : Nat}
    {cs : List (Nat × String)} {βd : BlockPtr} {βs : List BlockPtr}
    (hty : o.getOpType! vctx.raw = .llvm .switch) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [v])
    (hsucc : o.getSuccessors! vctx.raw = (βd :: βs).toArray)
    (hptrd : ptr d = some βd) (hlen : βs.length = cs.length)
    (hptrs : ∀ j (h : j < cs.length) (h2 : j < βs.length), ptr cs[j].2 = some βs[j])
    (hseg : (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).operandSegmentSizes.values[1]? =
      some 0)
    (hsegs : (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).case_operand_segments.values =
      (cs.map fun _ => (0 : Int)).toArray)
    (hcv : (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).caseValues? w =
      some ⟨w, (cs.map (·.1)).toArray⟩)
    (hkeys : ∀ j (h : j < cs.length), cs[j].1 < 2 ^ w)
    (hiw : IsIntTy (T (.i w)) w)
    (htv : ∀ p, vm v = some p → p.getType! vctx.raw = T (.i w))
    (htargets : (∃ b', blockOf bs d = some b') ∧ ∀ c ∈ cs, ∃ b', blockOf bs c.2 = some b') :
    TermRev (vctx := vctx) g (RegsRelB vm) bs ptr retOK o ho (.switch v (.i w) d cs) := by
  refine termRev_of_link ho (callee?_of_llvm (by decide) hty) hnres
    (termLink_switch ho hty hnres hop hsucc hptrd hlen hptrs hseg hsegs hcv hkeys)
    (fun regs rv h => by
      simp only [termExit] at h
      split at h <;> simp at h) fun regs st st1 act hB hI => ?_
  cases hov : st.variables.getOperandValues o with
  | none =>
    exfalso
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, -⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    obtain ⟨vv, hv, rfl⟩ := vals_one hB hop hov
    obtain ⟨x, rfl⟩ := int_of_conforms hB hiw htv hv
    cases x with
    | poison =>
      exfalso
      rw [interpret_of_opType hty] at hint
      simp [interpretOp', Llvm.interpretOp', hsucc, hseg] at hint
    | val x =>
      refine ⟨((cs.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d, [],
        by simp only [termExit, Regs.int_of hv], ⟨[], rfl⟩, ?_⟩
      cases hf : cs.find? fun c => BitVec.ofNat w c.1 == x with
      | none => simpa using htargets.1
      | some c => simpa using htargets.2 c (List.mem_of_find?_eq_some hf)

/-- A cast of the fragment, `r = llvm.<op> a` for `zext`, `trunc`, `inttoptr`, `ptrtoint`, the
operand of the source type. -/
theorem opRev_cast {g : CallOracle} {K : Nat → CallOracle} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {src dst : MTy}
    {op a : String}
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [a])
    (hrt : o.getResultTypes! vctx.raw = #[T dst])
    (hcase :
      (op = "zext" ∧ ∃ wa wb, src = .i wa ∧ dst = .i wb ∧ IsIntTy (T (.i wb)) wb ∧
          o.getOpType! vctx.raw = .llvm .zext ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.zext)).nneg = false) ∨
      (op = "trunc" ∧ ∃ wa wb, src = .i wa ∧ dst = .i wb ∧ IsIntTy (T (.i wb)) wb ∧
          o.getOpType! vctx.raw = .llvm .trunc ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nsw = false ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nuw = false) ∨
      (op = "inttoptr" ∧ src = .i 64 ∧ dst = .ptr ∧ (∃ pa, (T .ptr).val = .llvmPointerType pa) ∧
          o.getOpType! vctx.raw = .llvm .inttoptr) ∨
      (op = "ptrtoint" ∧ src = .ptr ∧ dst = .i 64 ∧ IsIntTy (T (.i 64)) 64 ∧
          o.getOpType! vctx.raw = .llvm .ptrtoint))
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hts : ∀ p, vm a = some p → p.getType! vctx.raw = T src) :
    OpRev (vctx := vctx) g K T (RegsRelB vm) o ho (.cast r op src dst a) := by
  have hcal : o.callee? vctx.raw = none := by
    rcases hcase with ⟨-, -, -, -, -, -, hty, -⟩ | ⟨-, -, -, -, -, -, hty, -⟩ | ⟨-, -, -, -, hty⟩ |
      ⟨-, -, -, -, hty⟩ <;> exact callee?_of_llvm (by decide) hty
  refine opRev_one' hinj ho hcal hres (step_cast hinj ho hres hop hrt hcase)
    fun regs st vals hB hov resV m' act hint _ => ?_
  obtain ⟨va, ha, rfl⟩ := vals_one hB hop hov
  suffices hz : ∃ z, castSem st.memory op src dst va = some z by
    obtain ⟨z, hz⟩ := hz
    exact ⟨z, st.memory, fun c => by simp only [execOp, ha, hz]⟩
  rcases hcase with ⟨rfl, wa, wb, rfl, rfl, hint', hty, hnneg⟩ |
    ⟨rfl, wa, wb, rfl, rfl, hint', hty, hnsw, hnuw⟩ | ⟨rfl, rfl, rfl, ⟨pa, hpa⟩, hty⟩ |
    ⟨rfl, rfl, rfl, hint', hty⟩
  · obtain ⟨x, rfl⟩ := int_of_conforms hB (hiw wa) hts ha
    obtain ⟨sg, hsg⟩ := hint'
    rw [interpret_of_opType hty] at hint
    have hsg' : (T (.i wb)).val = .integerType ⟨wb, sg⟩ := hsg
    simp [interpretOp', Llvm.interpretOp', hrt, hnneg, hsg'] at hint
    rw [attr_of_integerType] at hint
    dsimp only at hint
    split at hint
    · cases hint
    · rename_i hlt
      exact ⟨_, by simp only [castSem]; rw [dif_pos ⟨trivial, by omega⟩]⟩
  · obtain ⟨x, rfl⟩ := int_of_conforms hB (hiw wa) hts ha
    obtain ⟨sg, hsg⟩ := hint'
    rw [interpret_of_opType hty] at hint
    have hsg' : (T (.i wb)).val = .integerType ⟨wb, sg⟩ := hsg
    simp [interpretOp', Llvm.interpretOp', hrt, hnsw, hnuw, hsg'] at hint
    rw [attr_of_integerType] at hint
    dsimp only at hint
    split at hint
    · cases hint
    · rename_i hlt
      exact ⟨_, by simp only [castSem]; rw [dif_pos ⟨trivial, by omega⟩]⟩
  · obtain ⟨x, rfl⟩ := int_of_conforms hB (hiw 64) hts ha
    exact ⟨.addr (st.memory.ptrFromInt x), by simp [castSem]⟩
  · cases va with
    | addr p => exact ⟨_, rfl⟩
    | _ =>
      exfalso
      rw [interpret_of_opType hty] at hint
      simp [interpretOp', Llvm.interpretOp'] at hint

end PureVeir.Proof
