module

public import PureVeir.Proof.SimCfgCases.CompleteKnot
public import PureVeir.Proof.ShapesB
import all Veir.Interpreter.Basic
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.Memory
import all Veir.Dialects.LLVM.OpInfo
public import Veir.Interpreter.Lemmas

/-!
# A check for the converse link of the emitted functions

pure-veir's shape check `shapesB` gives the shapes of the parsed operations that the forward link
needs. The converse link needs, besides, the types of some operands (VeIR's values conform to
their types, so an operand of type `iw` holds an integer of width `w`), that branch targets are
blocks of the function, and the opcode of an `unreachable` terminator (which `termShapedB` does
not check). `revShapesB` checks these along the same chains of operations as `shapesB`;
`funcRevC_of_check` gives `FuncRevC` for every emitted function from the two checks, so the
module-level hypothesis `CompleteHyp` reduces to `revShapesB` and the hypotheses on `pg_apply_1`
and the runtime entry points (`completeHyp_of_check`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean.Order

variable {vctx : WfIRContext OpCode}

/-! ## The check -/

/-- The operand types that the converse link of an operation needs. -/
def opRevB (T : MTy → TypeAttr) (fns : List MFunc) (o : OperationPtr) : MOp → Bool
  | .call _ _ f _ =>
    match fns.find? (fun fn => sym fn.name == sym f) with
    | some fn' => decide (o.getOperandTypes! vctx.raw = (fn'.params.map T).toArray)
    | none => true
  | .icmp _ _ (.i w) _ _ => decide (o.getOperandTypes! vctx.raw = #[T (.i w), T (.i w)])
  | .cast _ _ src _ _ => decide (o.getOperandTypes! vctx.raw = #[T src])
  | _ => true

/-- The facts that the converse link of a terminator of `fn` needs. -/
def termRevB (T : MTy → TypeAttr) (fn : MFunc) (o : OperationPtr) : MTerm → Bool
  | .ret _ => decide (o.getOperandTypes! vctx.raw = #[T fn.ret])
  | .br l _ => (blockOf fn.blocks l).isSome
  | .condBr _ t _ f _ => (blockOf fn.blocks t).isSome && (blockOf fn.blocks f).isSome
  | .switch _ (.i w) d cs => decide (o.getOperandTypes! vctx.raw = #[T (.i w)]) &&
      (blockOf fn.blocks d).isSome && cs.all (fun c => (blockOf fn.blocks c.2).isSome)
  | .unreachable => decide (o.getOpType! vctx.raw = .llvm .unreachable)
  | _ => true

/-- The chain of operations from `o`, as `opsShapedB` walks it. -/
def opsRevB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fns : List MFunc) (fn : MFunc)
    (vm : VMap) (ptr : String → Option BlockPtr) : OperationPtr → List MOp → MTerm → Bool
  | o, [], term => decide (o.InBounds vctx.raw) && termShapedB (vctx := vctx) vm ptr o term &&
      termRevB (vctx := vctx) T fn o term
  | o, mop :: ops, term =>
    if ho : o.InBounds vctx.raw then
      opShapedB (vctx := vctx) T ty vm o mop && opRevB (vctx := vctx) T fns o mop &&
        (match o.getNextOp vctx.raw ho with
          | some o' => opsRevB T ty fns fn vm ptr o' ops term
          | none => false)
    else false

/-- One block, as `blockShapedB`. -/
def blockRevB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fns : List MFunc) (fn : MFunc)
    (vm : VMap) (ptr : String → Option BlockPtr) (b : MBlock) : Bool :=
  match ptr b.label with
  | some β =>
    if hβ : β.InBounds vctx.raw then
      match β.getFirstOp vctx.raw hβ with
      | some o0 => opsRevB (vctx := vctx) T ty fns fn vm ptr o0 b.ops.toList b.term
      | none => false
    else false
  | none => false

/-- **The check of the converse link** for the functions of the knot, with the lists of
`shapesB`. -/
def revShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy)
    (fns : List MFunc) : Bool :=
  fns.all fun fn => fn.blocks.all
    (blockRevB (vctx := vctx) T ty fns fn (vmL (vmList M fn)) (ptrL (ptrList M fn)))

/-! ## Operand types -/

theorem conforms_at {vals : Array RuntimeValue} {tys : Array TypeAttr}
    (h : RuntimeValue.ArrayConforms vals tys) {i : Nat} (hi : i < vals.size) :
    vals[i]!.Conforms tys[i]! := h.2 i hi

theorem operand_ints {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hB : RegsRelB vm regs st) {o : OperationPtr} {T : MTy → TypeAttr} {w : Nat}
    (hiw : IsIntTy (T (.i w)) w)
    (hot : o.getOperandTypes! vctx.raw = #[T (.i w), T (.i w)])
    {a b : String} (hop : OperandsAre (vctx := vctx) vm o [a, b])
    {vals : Array RuntimeValue} (hov : st.variables.getOperandValues o = some vals) :
    ∃ x y, regs a = some (.int w x) ∧ regs b = some (.int w y) := by
  obtain ⟨va, vb, ha, hb, rfl⟩ := vals_two hB hop hov
  have hc := VariableState.getOperandValues_conforms hov
  rw [hot] at hc
  obtain ⟨x, rfl⟩ := conforms_int_inv hiw (by simpa using conforms_at hc (i := 0) (by simp))
  obtain ⟨y, rfl⟩ := conforms_int_inv hiw (by simpa using conforms_at hc (i := 1) (by simp))
  exact ⟨x, y, ha, hb⟩

/-! ## The constructs with the memory invariant -/

section
variable {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc} {g : CallOracle}
  {vm : VMap} {o : OperationPtr} {ho : o.InBounds vctx.raw}

theorem OpRev.keepG {mop : MOp}
    (hm : ∀ c regs m regs1 m1, execOp T c mop (regs, m) = .ok (regs1, m1) → GlobalsOK m →
      GlobalsOK m1)
    (hr : OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelB vm) o ho mop) :
    OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop := by
  intro regs st st1 act hB hI
  obtain ⟨hact, regs1, ⟨k₀, hk⟩, hB1⟩ := hr regs st st1 act hB.1 hI
  exact ⟨hact, regs1, ⟨k₀, hk⟩, hB1, hm _ _ _ _ _ (hk k₀ (Nat.le_refl _)) hB.2⟩

theorem OpRev.keepP {mop : MOp}
    (hm : ∀ c regs m regs1 m1, execOp T c mop (regs, m) = .ok (regs1, m1) → m1 = m)
    (hr : OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelB vm) o ho mop) :
    OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop :=
  hr.keepG fun c regs m regs1 m1 h hg => by rw [hm c regs m regs1 m1 h]; exact hg

end

theorem types_one {vm : VMap} {o : OperationPtr} {a : String} {τ : TypeAttr}
    (hop : OperandsAre (vctx := vctx) vm o [a]) (hot : o.getOperandTypes! vctx.raw = #[τ]) :
    ∀ p, vm a = some p → p.getType! vctx.raw = τ := by
  obtain ⟨ps, hps, ho⟩ := hop
  intro p hp
  simp [hp] at hps
  subst hps
  rw [OperationPtr.getOperandTypes!_def, ho] at hot
  simpa using hot

theorem types_two {vm : VMap} {o : OperationPtr} {a b : String} {τ : TypeAttr}
    (hop : OperandsAre (vctx := vctx) vm o [a, b]) (hot : o.getOperandTypes! vctx.raw = #[τ, τ]) :
    (∀ p, vm a = some p → p.getType! vctx.raw = τ) ∧ ∀ p, vm b = some p → p.getType! vctx.raw = τ := by
  obtain ⟨ps, hps, ho⟩ := hop
  rw [OperationPtr.getOperandTypes!_def, ho] at hot
  cases ha : vm a with
  | none => simp [ha] at hps
  | some pa =>
    cases hb : vm b with
    | none => simp [ha, hb] at hps
    | some pb =>
      simp [ha, hb] at hps
      subst hps
      simp at hot
      exact ⟨fun p hp => by cases hp; exact hot.1, fun p hp => by cases hp; exact hot.2⟩

theorem argsFitM_of_types {T : MTy → TypeAttr} {st : InterpreterState vctx} {o : OperationPtr}
    {fn' : MFunc} (hot : o.getOperandTypes! vctx.raw = (fn'.params.map T).toArray)
    {vals : Array RuntimeValue} (hov : st.variables.getOperandValues o = some vals) :
    ArgsFitM T fn' vals := by
  have hc := VariableState.getOperandValues_conforms hov
  rw [hot] at hc
  obtain ⟨hsz, hcf⟩ := hc
  refine ⟨by simpa using hsz, fun j h1 h2 => ?_⟩
  have := hcf j h1
  simpa [h1, h2] using this

/-- **The converse link of an operation that passes the two checks**, with the memory
invariant. -/
theorem opRevI_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
      GlobalsOK r.1)
    {ty : ByteArray → Option MTy} {vm : VMap} (hinj : vm.Inj) (hiw : ∀ w, IsIntTy (T (.i w)) w) :
    ∀ (o : OperationPtr) (ho : o.InBounds vctx.raw) (mop : MOp),
      opShapedB (vctx := vctx) T ty vm o mop = true → opRevB (vctx := vctx) T fns o mop = true →
      OpRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm) o ho mop
  | o, ho, .const r (.i w) v, h, _ => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    split at h6
    · rename_i ia hia
      refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
        (opRev_const hinj ho ⟨h1, resultIsB_sound h2, operandsB_sound h3, h4, isIntTyB_sound h5,
          ia, hia, of_decide_eq_true h6⟩)
      simp only [execOp, Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h6
  | o, ho, .binop r op (.i w) a b, h, _ => by
    simp only [opShapedB] at h
    split at h
    · rename_i cd hcd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
        (opRev_binop hinj ho ⟨cd, hcd, h1, resultIsB_sound h2, operandsB_sound h3, h4,
          isIntTyB_sound h5, noFlagsB_sound ⟨op, hcd⟩ h6⟩)
      simp only [execOp] at h
      split at h
      · split at h
        · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
        · exact absurd h binopFail_ne_ok
      · cases h
    · cases h
  | o, ho, .icmp r pred (.i w) a b, h, hr => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    simp only [opRevB, decide_eq_true_eq] at hr
    split at h6
    · rename_i pr hpr
      have hop := operandsB_sound (vctx := vctx) h3
      obtain ⟨hta, htb⟩ := types_two hop hr
      refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
        (opRev_icmp hinj ho ⟨h1, resultIsB_sound h2, hop, isIntTyB_sound h4, h5, pr, hpr,
          of_decide_eq_true h6⟩ (hiw w) hta htb)
      simp only [execOp] at h
      split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · cases h
    · cases h6
  | o, ho, .cast r op src dst a, h, hr => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    simp only [opRevB, decide_eq_true_eq] at hr
    have hop := operandsB_sound (vctx := vctx) h2
    refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
      (opRev_cast hinj ho (resultIsB_sound h1) hop h3 (castCaseB_sound h4) hiw (types_one hop hr))
    simp only [execOp] at h
    split at h
    · split at h
      · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
      · cases h
    · cases h
  | o, ho, .gep r base off, h, _ => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
      (opRev_gep hinj ho h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6 h7 h8)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | o, ho, .addressof r sy, h, _ => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
      (opRev_addressof hinj ho h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6)
    simp only [execOp] at h
    split at h
    · simp only [Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
  | o, ho, .load r ty' pp, h, _ => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have hconf : ∀ (m : MemoryState) (q : Pointer) (v : RuntimeValue), m.llvmLoad q (T ty') = .ok v →
        v.Conforms (T ty') := by
      rcases h6 with h6 | h6
      · obtain ⟨w, sg, hsg⟩ := intTyAnyB_sound h6
        exact fun m q v hv => llvmLoad_conforms_int hsg hv
      · obtain ⟨pa, hpa⟩ := isPtrTyB_sound h6
        exact fun m q v hv => llvmLoad_conforms_ptr hpa hv
    refine OpRev.keepP (fun c regs m regs1 m1 h => ?_)
      (opRev_load hinj ho h1 (resultIsB_sound h2) (operandsB_sound h3) h4 h5 hconf)
    simp only [execOp] at h
    split at h
    · obtain ⟨v, -, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h; exact h.2.symm
    · cases h
    · cases h
  | o, ho, .store vn ty' pp, h, _ => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hal : ∀ τ : Attribute, Llvm.accessAlignment .riscv64
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment τ = 1 := by
      intro τ
      unfold Llvm.accessAlignment
      simp only [h4, ne_eq, not_false_eq_true, ↓reduceIte]; exact h5
    refine OpRev.keepG (fun c regs m regs1 m1 h hg => ?_)
      (opRev_store hinj ho h1 h2 (operandsB_sound h3) hal)
    simp only [execOp] at h
    split at h
    · obtain ⟨m2, hs, h⟩ := Interp.bind_eq_ok h
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact globalsOK_of_gpres hg (gpres_store hs)
    · cases h
    · cases h
  | o, ho, .call r rty f args, h, hr => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine opRev_call hR hinj ho (resultIsB_sound h1) (operandsB_sound h2) h3 GlobalsOK hInvK
      fun st vals hInv hov => ⟨hInv, fun fn' hf => ?_⟩
    simp only [opRevB, hf, decide_eq_true_eq] at hr
    exact argsFitM_of_types hr hov
  | _, _, .const _ .ptr _, h, _ => by simp [opShapedB] at h
  | _, _, .binop _ _ .ptr _ _, h, _ => by simp [opShapedB] at h
  | _, _, .icmp _ _ .ptr _ _, h, _ => by simp [opShapedB] at h
  | _, _, .gepDyn .., h, _ => by simp [opShapedB] at h
  | _, _, .callInd .., h, _ => by simp [opShapedB] at h
  | _, _, .alloca .., h, _ => by simp [opShapedB] at h
  | _, _, .memcpy .., h, _ => by simp [opShapedB] at h

/-- `llvm.unreachable`: VeIR's step is UB, so the converse link is vacuous. -/
theorem termRev_unreachable {g : CallOracle} {Rel : Regs → InterpreterState vctx → Prop}
    {bs : List MBlock} {ptr : String → Option BlockPtr} {retOK : RuntimeValue → Prop}
    {o : OperationPtr} (ho : o.InBounds vctx.raw)
    (hty : o.getOpType! vctx.raw = .llvm .unreachable) {term : MTerm} :
    TermRev (vctx := vctx) g Rel bs ptr retOK o ho term := by
  intro regs st st1 act _ hI
  rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)] at hI
  exfalso
  cases hov : st.variables.getOperandValues o with
  | none =>
    unfold interpretOp at hI
    simp [hov, Interp.withBlame] at hI
  | some vals =>
    obtain ⟨resV, hint, -⟩ := (interpretOp_ok_iff_of_getOperandValues_eq_some hov).mp hI
    rw [interpret_of_opType hty] at hint
    simp [interpretOp', Llvm.interpretOp'] at hint

/-- **The converse link of a terminator that passes the two checks**, with the memory
invariant. -/
theorem termRevI_of_check {g : CallOracle} {T : MTy → TypeAttr} {fn : MFunc} {vm : VMap}
    {ptr : String → Option BlockPtr} (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (o : OperationPtr) (ho : o.InBounds vctx.raw) (term : MTerm)
    (h : termShapedB (vctx := vctx) vm ptr o term = true)
    (hr : termRevB (vctx := vctx) T fn o term = true) :
    TermRev (vctx := vctx) g (RegsRelI GlobalsOK vm) fn.blocks ptr
      (fun rv => rv.Conforms (T fn.ret)) o ho term := by
  have hs := termShapedB_sound h
  match term, hs, hr with
  | .ret (v, ty), hs, hr =>
    obtain ⟨h1, h2, h3⟩ := hs
    simp only [termRevB, decide_eq_true_eq] at hr
    have ht := types_one h3 hr
    exact TermRev.inv (termRev_ret ho h1 h2 h3 fun p w hp hw => by rw [ht p hp] at hw; exact hw)
      GlobalsOK
  | .br l args, hs, hr =>
    obtain ⟨h1, h2, h3, β, hsu, hp, hty⟩ := hs
    simp only [termRevB] at hr
    exact TermRev.inv (termRev_br ho h1 h2 h3 hsu hp hty (Option.isSome_iff_exists.mp hr))
      GlobalsOK
  | .condBr c t [] f [], hs, hr =>
    obtain ⟨h1, h2, h3, βt, βf, hsu, hpt, hpf, hseg⟩ := hs
    simp only [termRevB, Bool.and_eq_true] at hr
    exact TermRev.inv (termRev_condBr ho h1 h2 h3 hsu hpt hpf hseg
      (Option.isSome_iff_exists.mp hr.1) (Option.isSome_iff_exists.mp hr.2)) GlobalsOK
  | .switch v (.i w) d cs, hs, hr =>
    obtain ⟨h1, h2, h3, βd, βs, hsu, hpd, hlen, hps, hseg, hsegs, hcv, hkeys⟩ := hs
    simp only [termRevB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
    obtain ⟨⟨hot, hd⟩, hcs⟩ := hr
    exact TermRev.inv (termRev_switch ho h1 h2 h3 hsu hpd hlen hps hseg hsegs hcv hkeys (hiw w)
      (types_one h3 hot) ⟨Option.isSome_iff_exists.mp hd,
        fun c hc => Option.isSome_iff_exists.mp (hcs c hc)⟩) GlobalsOK
  | .unreachable, _, hr =>
    simp only [termRevB, decide_eq_true_eq] at hr
    exact termRev_unreachable ho hr
  | .switch _ .ptr _ _, hs, _ => exact hs.elim
  | .condBr _ _ (_ :: _) _ _, hs, _ => exact hs.elim
  | .condBr _ _ [] _ (_ :: _), hs, _ => exact hs.elim

/-- The chain of operations of a block that passes the checks. -/
theorem opChainRevI_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {g : CallOracle} (hR : ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g)
    (hInvK : ∀ k s a m r, GlobalsOK m → knotCall2SE T (interpretSym M) fns k s a m = .ok r →
      GlobalsOK r.1)
    {ty : ByteArray → Option MTy} {fn : MFunc} {vm : VMap} (hinj : vm.Inj)
    {ptr : String → Option BlockPtr} (hiw : ∀ w, IsIntTy (T (.i w)) w) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      opsRevB (vctx := vctx) T ty fns fn vm ptr o ops term = true →
      OpChainRev (vctx := vctx) g (knotCall2SE T (interpretSym M) fns) T (RegsRelI GlobalsOK vm)
        fn.blocks ptr (fun rv => rv.Conforms (T fn.ret)) o ops term
  | [], o, term, h => by
    simp only [opsRevB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨ho, h1⟩, h2⟩ := h
    exact ⟨ho, termRevI_of_check hiw o ho term h1 h2⟩
  | mop :: ops, o, term, h => by
    simp only [opsRevB] at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      split at h3
      · rename_i o' hn
        exact ⟨ho, opRevI_of_check hR hInvK hinj hiw o ho mop h1 h2, o', hn,
          opChainRevI_of_check hR hInvK hinj hiw ops o' term h3⟩
      · cases h3
    · cases h

/-- **`FuncRevC` from the two checks**, the integer types of the model, and the runtime entry
points keeping the symbol table and the objects. -/
theorem funcRevC_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {ty : ByteArray → Option MTy} {fn : MFunc} {L : List (String × ValuePtr)}
    {P : List (String × BlockPtr)} (hsh : funcShapedB M T ty fn L P = true)
    (hrv : fn.blocks.all (blockRevB (vctx := vctx) T ty fns fn (vmL L) (ptrL P)) = true)
    (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1) :
    FuncRevC M T fns fn := by
  have hsh' := hsh
  simp only [funcShapedB, Bool.and_eq_true, decide_eq_true_eq] at hsh'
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
        refine ⟨vmL L, ptrL P, f, b0, more, β0, hfs, hreg, hbl, hp0, h0, hfirst,
          fun m hm => ⟨⟨fun _ _ hv => absurd hv (by simp), fun s p v _ hv => ?_⟩, hm⟩,
          fun args hfit => argsFit_entry_of_types hty args hfit, fun g hle hR => ?_⟩
        · simp only [empty_getVar?] at hv; cases hv
        · have hInvK : ∀ k s a m r, GlobalsOK m →
              knotCall2SE T (interpretSym M) fns k s a m = .ok r → GlobalsOK r.1 :=
            fun k s a m r hm h => globalsOK_of_gpres hm (knot_gpres hrtG k s a m r h)
          have hinj := vmL_inj hnd
          intro l b hb
          have hmem : b ∈ fn.blocks := List.mem_of_find?_eq_some hb
          have hl : b.label = l := by have := List.find?_some hb; simpa using this
          have hb1 := List.all_eq_true.mp hbs b hmem
          have hb2 := List.all_eq_true.mp hrv b hmem
          unfold blockShapedB at hb1
          unfold blockRevB at hb2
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
              · obtain ⟨regs', hbind, hB'⟩ := argsRev_of_argsAre hinj hβ ⟨ha1, ha2⟩ hnd' regs st vals
                  vars hB.1 hfit hset
                exact ⟨regs', hbind, hB', hB.2⟩
              · split at hb2
                · rename_i o0 ho0
                  exact ⟨o0, ho0, opChainRevI_of_check hR hInvK hinj hiw _ _ _ hb2⟩
                · cases hb2
            · cases hb1
          · cases hb1
      · cases hb
    · cases hb
  · cases hf

/-- **The module-level hypotheses of completeness from the checks** `shapesB` and `revShapesB`
and the hypotheses on `pg_alloc`, `pg_apply_1` and the runtime entry points. -/
theorem completeHyp_of_check {M : ModuleEnv vctx} {T : MTy → TypeAttr} {fns : List MFunc}
    {ty : ByteArray → Option MTy} (hsh : shapesB M T ty fns = true)
    (hrv : revShapesB M T ty fns = true) (hiw : ∀ w, IsIntTy (T (.i w)) w)
    (halloc_fn : M.functions[sym "pg_alloc"]? = none)
    (halloc_ext : M.externals (sym "pg_alloc") = some pgAlloc)
    (happly : ∀ g : CallOracle, (∀ s a m, g s a m ⊑ interpretSym M s a m) →
      ReachOk (KnotG T fns) (knotCall2SE T (interpretSym M) fns) g →
      ∀ a m r, KnotG T fns (sym "pg_apply_1") a m → symStep M g (sym "pg_apply_1") a m = .ok r →
        ∃ k, RtHandlers.applyOneFnP (knotCall2SE T (interpretSym M) fns k) (T (.i 16)) (T .ptr) a m = .ok r ∧
          RsConform T .ptr r.2)
    (hrt : ∀ s a m r, s ≠ sym "pg_alloc" → s ≠ sym "pg_apply_1" →
      fns.find? (fun fn => sym fn.name == s) = none → KnotG T fns s a m →
      interpretSym M s a m = .ok r → ∃ t, rtTy s = some t ∧ RsConform T t r.2)
    (hrtG : ∀ s t a m r, rtTy s = some t → interpretSym M s a m = .ok r → GPres m r.1) :
    CompleteHyp M T fns :=
  ⟨halloc_fn, halloc_ext, happly, hrt, fun fn hfn _ _ =>
    funcRevC_of_check (shapesB_func hsh fn hfn) (List.all_eq_true.mp hrv fn hfn) hiw hrtG⟩

end PureVeir.Proof
