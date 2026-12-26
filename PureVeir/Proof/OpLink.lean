module

public import PureVeir.Proof.SimLinkBlocks
import all Veir.Interpreter.Basic
import all Veir.Interpreter.VariableState
import all Veir.Interpreter.Memory
import all Veir.IR.Attribute
import all Veir.Dialects.LLVM.OpInfo
import all Veir.Interfaces.DataLayoutInterfaces
import all Veir.DataLayout.RISCV64
public import Veir.Interpreter.Lemmas

/-!
# The link of single operations

`BlockOpsLink` (`SimLinkBlocks.lean`) asks, for every model operation, that the VeIR operation at
the same place does the same thing to related states. This file proves that per operation from
*structural* facts of the VeIR operation (its opcode, operands, results, result types and the
properties that the semantics reads), for the operations and terminators the emitter produces.

The relation between register files and interpreter states is `RegsRel vm`: every register `s`
with a value has a VeIR value `vm s` holding the same runtime value; `vm` is injective on the
names it maps (`VMap.Inj`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {vctx : WfIRContext OpCode}

/-- The VeIR value of each SSA name of a function. -/
abbrev VMap := String → Option ValuePtr

def VMap.Inj (vm : VMap) : Prop := ∀ s t p, vm s = some p → vm t = some p → s = t

/-- Register files and VeIR states: every register with a value has a VeIR value holding it. -/
def RegsRel (vm : VMap) (regs : Regs) (st : InterpreterState vctx) : Prop :=
  ∀ s v, regs s = some v → ∃ p, vm s = some p ∧ st.variables.getVar? p = some v

/-- The operands of a VeIR operation are the VeIR values of the names `as`. -/
def OperandsAre (vm : VMap) (o : OperationPtr) (as : List String) : Prop :=
  ∃ ps, as.mapM vm = some ps ∧ o.getOperands! vctx.raw = ps.toArray

/-- The single result of a VeIR operation is the VeIR value of `r`. -/
def ResultIs (vm : VMap) (o : OperationPtr) (r : String) : Prop :=
  o.getNumResults! vctx.raw = 1 ∧ vm r = some (.opResult (o.getResult 0))

theorem mapM_regs_vals {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hrel : RegsRel vm regs st) : ∀ (as : List String) (ps : List ValuePtr) (vs : List RuntimeValue),
    as.mapM vm = some ps → as.mapM regs = some vs → ps.mapM st.variables.getVar? = some vs
  | [], ps, vs, h1, h2 => by
    simp at h1 h2; subst h1; subst h2; rfl
  | a :: as, ps, vs, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h1 h2
    cases ha : vm a with
    | none => simp [ha] at h1
    | some p =>
      cases hr : regs a with
      | none => simp [hr] at h2
      | some v =>
        simp only [ha, hr, Option.bind_some] at h1 h2
        cases hps : as.mapM vm with
        | none => simp [hps] at h1
        | some ps' =>
          cases hvs : as.mapM regs with
          | none => simp [hvs] at h2
          | some vs' =>
            simp only [hps, hvs, Option.bind_some, Option.pure_def, Option.some.injEq] at h1 h2
            subst h1; subst h2
            obtain ⟨p', hp', hg⟩ := hrel a v hr
            rw [ha] at hp'; cases hp'
            simp only [List.mapM_cons, hg, mapM_regs_vals hrel as ps' vs' hps hvs, Option.bind_eq_bind,
              Option.bind_some, Option.pure_def]

theorem getOperandValues_of {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hrel : RegsRel vm regs st) {o : OperationPtr} {as : List String} {vs : List RuntimeValue}
    (hop : OperandsAre (vctx := vctx) vm o as) (hvs : as.mapM regs = some vs) :
    st.variables.getOperandValues o = some vs.toArray := by
  obtain ⟨ps, hps, ho⟩ := hop
  unfold VariableState.getOperandValues
  rw [ho, Array.mapM_eq_mapM_toList]
  simp [mapM_regs_vals hrel as ps vs hps hvs]

/-- Setting the single result of an operation keeps the relation, for the register file with
    `r` set. -/
theorem setResult_rel {vm : VMap} (hinj : vm.Inj) {regs : Regs} {st : InterpreterState vctx}
    (hrel : RegsRel vm regs st) {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String}
    (hres : ResultIs (vctx := vctx) vm o r) {v : RuntimeValue}
    (hconf : v.Conforms ((ValuePtr.opResult (o.getResult 0)).getType! vctx.raw)) (m : MemoryState) :
    ∃ vars', st.variables.setResultValues? o #[v] ho = some vars' ∧
      RegsRel vm (regs.set r v) (⟨vars', m⟩ : InterpreterState vctx) := by
  obtain ⟨h1, hr⟩ := hres
  have hsome : ∃ vars', st.variables.setResultValues? o #[v] ho = some vars' := by
    unfold VariableState.setResultValues?
    rw [dite_eq_left_of_eq_true (by simp [h1])]
    simp only [h1]
    unfold VariableState.setResultValues?_loop
    have hc : v.Conforms ((ValuePtr.opResult (o.getResult 0)).getType! vctx.raw) := hconf
    simp only [Option.bind_eq_bind]
    rw [VariableState.setVar?_eq_some_setVar (by simpa using hc)]
    exact ⟨_, rfl⟩
  obtain ⟨vars', hset⟩ := hsome
  refine ⟨vars', hset, fun s w hs => ?_⟩
  by_cases hsr : s = r
  · subst hsr
    simp only [Regs.set_same, Option.some.injEq] at hs
    subst hs
    refine ⟨_, hr, ?_⟩
    rw [VariableState.getVar?_setResultValues? hset]
    simp [OperationPtr.getResult_def, h1]
  · rw [Regs.set_other _ _ hsr] at hs
    obtain ⟨p, hp, hg⟩ := hrel s w hs
    refine ⟨p, hp, ?_⟩
    show vars'.getVar? p = some w
    rw [VariableState.getVar?_setResultValues? hset]
    rcases p with ⟨op', index⟩ | _
    · simp only
      split
      · rename_i hh
        exfalso
        obtain ⟨rfl, hi⟩ := hh
        have hi0 : index = 0 := by rw [h1] at hi; omega
        subst hi0
        exact hsr (hinj s r _ hp (by rw [hr, OperationPtr.getResult_def]))
      · exact hg
    · exact hg

/-- `interpret` of an operation of opcode `c`. -/
theorem interpret_of_opType {o : OperationPtr} {c : OpCode} (h : o.getOpType! vctx.raw = c)
    (vals : Array RuntimeValue) (m : MemoryState) :
    o.interpret vctx.raw vals m =
      interpretOp' c (o.getProperties! vctx.raw c) (o.getResultTypes! vctx.raw) vals
        (o.getSuccessors! vctx.raw) m := by
  unfold OperationPtr.interpret
  revert h
  generalize o.getOpType! vctx.raw = x
  intro h; subst h; rfl

/-- An operation that is no call, run with an oracle, is `interpretOp`. -/
theorem interpretOpWith_noCall {call : CallOracle} {o : OperationPtr} (ho : o.InBounds vctx.raw)
    (h : o.callee? vctx.raw = none) (st : InterpreterState vctx) :
    interpretOpWith (some call) o st ho = interpretOp o st ho :=
  Veir.interpretOpWith_noCall ho h st

/-- The VeIR step of an operation without a call that computes one value `v` and the memory
    `m'`. -/
theorem interpretOp_one {vm : VMap} (hinj : vm.Inj) {regs : Regs} {st : InterpreterState vctx}
    (hrel : RegsRel vm regs st) {call : CallOracle} {o : OperationPtr} (ho : o.InBounds vctx.raw)
    (hcal : o.callee? vctx.raw = none) {as : List String} {vs : List RuntimeValue}
    (hop : OperandsAre (vctx := vctx) vm o as) (hvs : as.mapM regs = some vs) {r : String}
    (hres : ResultIs (vctx := vctx) vm o r) {v : RuntimeValue} {m' : MemoryState}
    (hint : o.interpret vctx.raw vs.toArray st.memory = .ok (#[v], m', none))
    (hconf : v.Conforms ((ValuePtr.opResult (o.getResult 0)).getType! vctx.raw)) :
    ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
      RegsRel vm (regs.set r v) st' := by
  obtain ⟨vars', hset, hrel'⟩ := setResult_rel hinj hrel ho hres hconf m'
  refine ⟨⟨vars', m'⟩, ?_, rfl, hrel'⟩
  rw [interpretOpWith_noCall ho hcal]
  rw [interpretOp_ok_iff_of_getOperandValues_eq_some (getOperandValues_of hrel hop hvs)]
  exact ⟨#[v], hint, hset⟩

theorem resultType_of {o : OperationPtr} {τ : TypeAttr} (h1 : o.getNumResults! vctx.raw = 1)
    (ht : o.getResultTypes! vctx.raw = #[τ]) :
    (ValuePtr.opResult (o.getResult 0)).getType! vctx.raw = τ := by
  have := OperationPtr.getResultTypes!.getElem!_eq (ctx := vctx.raw) (op := o) (index := 0)
    (by rw [h1]; omega)
  rw [ht] at this
  simp only [ValuePtr.getType!_opResult]
  simpa using this.symm

/-- `iN` as a VeIR type. -/
def IsIntTy (τ : TypeAttr) (w : Nat) : Prop := ∃ sg, τ.val = .integerType ⟨w, sg⟩

theorem conforms_int {τ : TypeAttr} {w : Nat} (h : IsIntTy τ w) (x : LLVM.Int w) :
    (RuntimeValue.int w x).Conforms τ := by
  obtain ⟨sg, h⟩ := h
  obtain ⟨v, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms]

/-- `!llvm.ptr` as a VeIR type. -/
def IsPtrTy (τ : TypeAttr) : Prop := ∃ pa : LLVM.PointerType, τ.val = .llvmPointerType pa

theorem conforms_addr {τ : TypeAttr} (h : IsPtrTy τ) (p : LLVM.Ptr) :
    (RuntimeValue.addr p).Conforms τ := by
  obtain ⟨pa, h⟩ := h
  obtain ⟨v, pf⟩ := τ
  simp only at h; subst h
  simp [RuntimeValue.Conforms]

/-! ## Constants -/

/-- The VeIR operation `o` is `r = llvm.mlir.constant v : iw`. -/
def ConstShape {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (vm : VMap) (o : OperationPtr)
    (r : String) (w : Nat) (v : Int) : Prop :=
  o.getOpType! vctx.raw = .llvm .mlir__constant ∧ ResultIs (vctx := vctx) vm o r ∧
    OperandsAre (vctx := vctx) vm o [] ∧ o.getResultTypes! vctx.raw = #[T (.i w)] ∧ IsIntTy (T (.i w)) w ∧
    ∃ ia : IntegerAttr, (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__constant)).value = .integer ia ∧
      BitVec.ofInt w ia.value = BitVec.ofInt w v

theorem callee?_const {o : OperationPtr} (h : o.getOpType! vctx.raw = .llvm .mlir__constant) :
    o.callee? vctx.raw = none := Veir.callee?_of_llvm (by decide) h

theorem step_const {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {w : Nat} {v : Int}
    (hs : ConstShape (vctx := vctx) T vm o r w v) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.const r (.i w) v) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  obtain ⟨hty, hres, hop, hrt, hint, ia, hia, hbv⟩ := hs
  simp only [execOp, Interp.ok.injEq, Prod.mk.injEq] at hex
  obtain ⟨rfl, rfl⟩ := hex
  have hcal := callee?_const hty
  obtain ⟨sg, hsg⟩ := hint
  refine interpretOp_one hinj hrel ho hcal hop (vs := []) rfl hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp']
    rw [hrt]
    simp only [Array.getElem?_singleton, hia, if_true, reduceIte]
    simp only [hsg]
    simp [hbv]
  · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _

/-! ## Binary operations -/

/-- The LLVM opcode of a model `binop` name, for the operations the emitter produces without
    flags. -/
def binopCode : String → Option Llvm
  | "add" => some .add
  | "sub" => some .sub
  | "mul" => some .mul
  | "and" => some .and
  | "or" => some .or
  | "xor" => some .xor
  | "shl" => some .shl
  | "lshr" => some .lshr
  | "udiv" => some .udiv
  | "urem" => some .urem
  | _ => none

/-- The flags of the properties that the semantics of `c` reads are off, as the emitter prints
    them (it prints no flag attribute, and the parser's default is off). -/
def NoFlags {vctx : WfIRContext OpCode} (o : OperationPtr) : Llvm → Prop
  | .add => (o.getProperties! vctx.raw (OpCode.llvm Llvm.add)).nsw = false ∧
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.add)).nuw = false
  | .sub => (o.getProperties! vctx.raw (OpCode.llvm Llvm.sub)).nsw = false ∧
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.sub)).nuw = false
  | .mul => (o.getProperties! vctx.raw (OpCode.llvm Llvm.mul)).nsw = false ∧
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.mul)).nuw = false
  | .shl => (o.getProperties! vctx.raw (OpCode.llvm Llvm.shl)).nsw = false ∧
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.shl)).nuw = false
  | .lshr => (o.getProperties! vctx.raw (OpCode.llvm Llvm.lshr)).exact = false
  | .udiv => (o.getProperties! vctx.raw (OpCode.llvm Llvm.udiv)).exact = false
  | .or => (o.getProperties! vctx.raw (OpCode.llvm Llvm.or)).disjoint = false
  | _ => True

/-- The VeIR operation `o` is `r = llvm.<op> a, b : iw`, with the flags of the properties off
    (`nsw`, `nuw`, `exact`, `disjoint`), as the emitter prints them. -/
def BinopShape {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (vm : VMap) (o : OperationPtr)
    (r : String) (op : String) (w : Nat) (a b : String) : Prop :=
  ∃ c, binopCode op = some c ∧ o.getOpType! vctx.raw = .llvm c ∧
    ResultIs (vctx := vctx) vm o r ∧ OperandsAre (vctx := vctx) vm o [a, b] ∧
    o.getResultTypes! vctx.raw = #[T (.i w)] ∧ IsIntTy (T (.i w)) w ∧
    NoFlags (vctx := vctx) o c

theorem callee?_of_llvm {o : OperationPtr} {c : Llvm} (hc : c ≠ .call)
    (h : o.getOpType! vctx.raw = .llvm c) : o.callee? vctx.raw = none :=
  Veir.callee?_of_llvm hc h

theorem binopCode_ne_call {op : String} {c : Llvm} (h : binopCode op = some c) : c ≠ .call := by
  unfold binopCode at h
  split at h <;> first | (cases h; decide) | cases h

theorem step_binop {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r op : String} {w : Nat} {a b : String}
    (hs : BinopShape (vctx := vctx) T vm o r op w a b) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.binop r op (.i w) a b) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  obtain ⟨c, hc, hty, hres, hop, hrt, hint, hfl⟩ := hs
  simp only [execOp] at hex
  cases hx : regs.int a w with
  | none => rw [hx] at hex; cases hex
  | some x =>
    cases hy : regs.int b w with
    | none => rw [hx, hy] at hex; cases hex
    | some y =>
      rw [hx, hy] at hex
      simp only at hex
      cases hz : binopSem op x y with
      | none => rw [hz] at hex; exact absurd hex binopFail_ne_ok
      | some z =>
        rw [hz] at hex
        simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        have hra : regs a = some (.int w x) := by
          unfold Regs.int at hx; split at hx <;> rename_i heq <;> try cases hx
          rename_i w' x'
          split at hx
          · rename_i hw; subst hw; cases hx; exact heq
          · cases hx
        have hrb : regs b = some (.int w y) := by
          unfold Regs.int at hy; split at hy <;> rename_i heq <;> try cases hy
          rename_i w' y'
          split at hy
          · rename_i hw; subst hw; cases hy; exact heq
          · cases hy
        have hvs : [a, b].mapM regs = some [.int w x, .int w y] := by
          simp [hra, hrb]
        have hcal := callee?_of_llvm (binopCode_ne_call hc) hty
        obtain ⟨sg, hsg⟩ := hint
        refine interpretOp_one hinj hrel ho hcal hop hvs hres ?_ ?_
        · rw [interpret_of_opType hty]
          unfold binopCode at hc
          split at hc
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl.1, hfl.2]
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl.1, hfl.2]
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl.1, hfl.2]
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp']
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl]
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp']
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl.1, hfl.2]
            simp
          · cases hc
            simp only [binopSem, Option.some.injEq] at hz
            cases hz
            simp only [NoFlags] at hfl
            simp only [interpretOp', Llvm.interpretOp', hfl]
            simp
          · cases hc
            simp only [binopSem] at hz
            split at hz
            · cases hz
            · rename_i hub
              simp only [Option.some.injEq] at hz
              cases hz
              simp only [NoFlags] at hfl
              simp only [interpretOp', Llvm.interpretOp', hfl]
              simp [hub]
          · cases hc
            simp only [binopSem] at hz
            split at hz
            · cases hz
            · rename_i hub
              simp only [Option.some.injEq] at hz
              cases hz
              simp only [interpretOp', Llvm.interpretOp']
              simp [hub]
          · cases hc
        · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _

/-! ## Comparisons -/

/-- The VeIR operation `o` is `r = llvm.icmp pred a, b : iw` (result `i1`). -/
def IcmpShape {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (vm : VMap) (o : OperationPtr)
    (r : String) (pred : Nat) (w : Nat) (a b : String) : Prop :=
  o.getOpType! vctx.raw = .llvm .icmp ∧ ResultIs (vctx := vctx) vm o r ∧
    OperandsAre (vctx := vctx) vm o [a, b] ∧ IsIntTy (T (.i 1)) 1 ∧
    o.getResultTypes! vctx.raw = #[T (.i 1)] ∧
    ∃ pr, LLVM.IntPred.fromNat pred = some pr ∧
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.icmp)).predicate = pr

theorem regs_int_val {regs : Regs} {a : String} {w : Nat} {x : LLVM.Int w}
    (h : regs.int a w = some x) : regs a = some (.int w x) := by
  unfold Regs.int at h
  split at h <;> rename_i heq <;> try cases h
  rename_i w' x'
  split at h
  · rename_i hw; subst hw; cases h; exact heq
  · cases h

theorem step_icmp {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {pred w : Nat} {a b : String}
    (hs : IcmpShape (vctx := vctx) T vm o r pred w a b) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.icmp r pred (.i w) a b) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  obtain ⟨hty, hres, hop, hint, hrt, pr, hpr, hprop⟩ := hs
  simp only [execOp, hpr] at hex
  cases hx : regs.int a w with
  | none => rw [hx] at hex; cases hex
  | some x =>
    cases hy : regs.int b w with
    | none => rw [hx, hy] at hex; cases hex
    | some y =>
      rw [hx, hy] at hex
      simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      have hvs : [a, b].mapM regs = some [.int w x, .int w y] := by
        simp [regs_int_val hx, regs_int_val hy]
      obtain ⟨sg, hsg⟩ := hint
      refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop hvs hres ?_ ?_
      · rw [interpret_of_opType hty]
        simp only [interpretOp', Llvm.interpretOp', hprop]
        simp
      · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _

/-! ## Casts -/

/-- The model's `zext` applies to an integer of the source width, below the target width. -/
theorem castSem_zext_inv {m : MemoryState} {wa wb : Nat} {v z : RuntimeValue}
    (h : castSem m "zext" (.i wa) (.i wb) v = some z) :
    ∃ (x : LLVM.Int wa) (hlt : wa < wb), v = .int wa x ∧
      z = .int wb (LLVM.Int.zext x wb false (by omega)) := by
  cases v with
  | int wv x =>
    simp only [castSem] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := hc
      cases h
      exact ⟨x, hlt, rfl, rfl⟩
    · cases h
  | _ => simp [castSem] at h

theorem castSem_trunc_inv {m : MemoryState} {wa wb : Nat} {v z : RuntimeValue}
    (h : castSem m "trunc" (.i wa) (.i wb) v = some z) :
    ∃ (x : LLVM.Int wa) (hlt : wb < wa), v = .int wa x ∧
      z = .int wb (LLVM.Int.trunc x wb false false (by omega)) := by
  cases v with
  | int wv x =>
    simp only [castSem] at h
    split at h
    · rename_i hc
      obtain ⟨rfl, hlt⟩ := hc
      cases h
      exact ⟨x, hlt, rfl, rfl⟩
    · cases h
  | _ => simp [castSem] at h

theorem castSem_inttoptr_inv {m : MemoryState} {v z : RuntimeValue}
    (h : castSem m "inttoptr" (.i 64) .ptr v = some z) :
    ∃ x : LLVM.Int 64, v = .int 64 x ∧ z = .addr (m.ptrFromInt x) := by
  cases v with
  | int wv x =>
    simp only [castSem] at h
    split at h
    · rename_i hc
      subst hc
      cases h
      exact ⟨x, rfl, rfl⟩
    · cases h
  | _ => simp [castSem] at h

theorem castSem_ptrtoint_inv {m : MemoryState} {v z : RuntimeValue}
    (h : castSem m "ptrtoint" .ptr (.i 64) v = some z) :
    ∃ p : LLVM.Ptr, v = .addr p ∧ z = .int 64 p.toInt := by
  cases v with
  | addr p => simp only [castSem] at h; cases h; exact ⟨p, rfl, rfl⟩
  | _ => simp [castSem] at h

/-- A cast of the fragment: the step of `r = llvm.<op> a` for `zext`, `trunc`, `inttoptr`,
    `ptrtoint`. -/
theorem step_cast {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r : String} {src dst : MTy} {op a : String}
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
          o.getOpType! vctx.raw = .llvm .ptrtoint)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.cast r op src dst a) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  cases hra : regs a with
  | none => rw [hra] at hex; cases hex
  | some v =>
    rw [hra] at hex
    simp only at hex
    cases hcs : castSem st.memory op src dst v with
    | none => rw [hcs] at hex; cases hex
    | some z =>
      rw [hcs] at hex
      simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      rcases hcase with ⟨rfl, wa, wb, rfl, rfl, hint, hty, hnneg⟩ |
        ⟨rfl, wa, wb, rfl, rfl, hint, hty, hnsw, hnuw⟩ | ⟨rfl, rfl, rfl, ⟨pa, hpa⟩, hty⟩ |
        ⟨rfl, rfl, rfl, hint, hty⟩
      · obtain ⟨x, hlt, rfl, rfl⟩ := castSem_zext_inv hcs
        obtain ⟨sg, hsg⟩ := hint
        refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
          (vs := [.int wa x]) (by simp [hra]) hres ?_ ?_
        · rw [interpret_of_opType hty]
          simp only [interpretOp', Llvm.interpretOp', hrt, hnneg, Array.getElem?_singleton,
            ite_true, Option.bind_some, hsg]
          rw [dif_neg (by omega)]
          rfl
        · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _
      · obtain ⟨x, hlt, rfl, rfl⟩ := castSem_trunc_inv hcs
        obtain ⟨sg, hsg⟩ := hint
        refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
          (vs := [.int wa x]) (by simp [hra]) hres ?_ ?_
        · rw [interpret_of_opType hty]
          simp only [interpretOp', Llvm.interpretOp', hrt, hnsw, hnuw, Array.getElem?_singleton,
            ite_true, Option.bind_some, hsg]
          rw [dif_neg (by omega)]
          rfl
        · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _
      · obtain ⟨x, rfl, rfl⟩ := castSem_inttoptr_inv hcs
        refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
          (vs := [.int 64 x]) (by simp [hra]) hres ?_ ?_
        · rw [interpret_of_opType hty]
          simp only [interpretOp', Llvm.interpretOp', hrt, Array.getElem?_singleton, ite_true,
            Option.bind_some, hpa]
          rw [dif_pos trivial]
          simp [LLVM.Int.cast_self]
        · rw [resultType_of hres.1 hrt]; exact conforms_addr ⟨pa, hpa⟩ _
      · obtain ⟨pp, rfl, rfl⟩ := castSem_ptrtoint_inv hcs
        obtain ⟨sg, hsg⟩ := hint
        refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
          (vs := [.addr pp]) (by simp [hra]) hres ?_ ?_
        · rw [interpret_of_opType hty]
          simp only [interpretOp', Llvm.interpretOp', hrt, Array.getElem?_singleton, ite_true,
            Option.bind_some, hsg]
          simp
        · rw [resultType_of hres.1 hrt]; exact conforms_int ⟨sg, hsg⟩ _

/-! ## `addressof` -/

theorem step_addressof {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r sy : String}
    (hty : o.getOpType! vctx.raw = .llvm .mlir__addressof)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    (hsym : (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__addressof)).global_name.getName? = some (sym sy)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.addressof r sy) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  cases hg : st.memory.pointerToGlobal (sym sy) with
  | none => rw [hg] at hex; cases hex
  | some p =>
    rw [hg] at hex
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop (vs := []) rfl hres
      ?_ ?_
    · rw [interpret_of_opType hty]
      simp only [interpretOp', Llvm.interpretOp', MemoryState.pointerToGlobalRef, hsym,
        Option.bind_eq_bind, Option.bind_some, hg]
      rfl
    · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-! ## Direct calls -/

/-- The step of `r = llvm.call @f(args)`: the oracle is the same in the model and in VeIR. -/
theorem step_call {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r f : String} {rty : MTy}
    {args : List MArg} (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o (args.map (·.1)))
    (hcal : o.callee? vctx.raw = some (.direct (sym f)))
    (hrt : o.getResultTypes! vctx.raw = #[T rty])
    (hconf : ∀ vs m m' rv, call (sym f) vs m = .ok (m', #[rv]) → rv.Conforms (T rty)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.call r rty f args) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  cases hvs : args.mapM (fun a => regs a.1) with
  | none => rw [hvs] at hex; cases hex
  | some vs =>
    rw [hvs] at hex
    simp only [Interp.bind_def] at hex
    cases hcl : call (sym f) vs.toArray st.memory with
    | fail _ => rw [hcl] at hex; cases hex
    | ub _ => rw [hcl] at hex; cases hex
    | ok a =>
      obtain ⟨m', rs⟩ := a
      rw [hcl] at hex
      simp only at hex
      cases hrl : rs.toList with
      | nil => rw [hrl] at hex; cases hex
      | cons rv t =>
        cases t with
        | cons _ _ => rw [hrl] at hex; cases hex
        | nil =>
          rw [hrl] at hex
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          have hrs : rs = #[rv] := by
            apply Array.ext'
            simpa using hrl
          have hmap : (args.map (·.1)).mapM regs = some vs := by
            rw [List.mapM_map] at *
            exact hvs
          have hov : st.variables.getOperandValues o = some vs.toArray :=
            getOperandValues_of hrel hop hmap
          obtain ⟨vars', hset, hrel'⟩ := setResult_rel hinj hrel ho hres
            (v := rv) (by
              rw [resultType_of hres.1 hrt]
              exact hconf vs.toArray st.memory m' rv (by rw [hcl, hrs])) m'
          refine ⟨⟨vars', m'⟩, ?_, rfl, hrel'⟩
          rw [interpretOp_call_direct call st ho hcal hov]
          simp only [Interp.bind_def, Interp.withBlame]
          rw [hrs] at hcl
          simp only [hcl]
          simp only [hset]
          rfl

/-! ## Loads and stores

VeIR's `llvm.load` and `llvm.store` check the alignment of the address (`Pointer.checkAlignment`
against `Llvm.accessAlignment`, which without an `alignment` attribute is the ABI alignment of the
type in the data layout) and are UB when it fails; the straight-line simulation model (`execOp`) does not. The step
lemmas below therefore carry an alignment premise on the address; it is the one place where the
link of an operation is not a structural fact of the parsed operation alone.
-/

/-- The value `llvmLoad` reads at an integer type is an integer of that width. -/
theorem llvmLoad_conforms_int {m : MemoryState} {p : Pointer} {τ : TypeAttr} {w : Nat}
    {sg : IntegerType.Signedness} (hτ : τ.val = .integerType ⟨w, sg⟩) {v : RuntimeValue}
    (h : m.llvmLoad p τ = .ok v) : v.Conforms τ := by
  have key : ∃ x, v = .int w x := by
    obtain ⟨val, pf⟩ := τ
    simp only at hτ
    subst hτ
    unfold MemoryState.llvmLoad at h
    split at h
    · cases h
    · split at h <;> (try cases h) <;> grind
  obtain ⟨x, rfl⟩ := key
  exact conforms_int ⟨sg, hτ⟩ x

/-- The value `llvmLoad` reads at a pointer type is an address. -/
theorem llvmLoad_conforms_ptr {m : MemoryState} {p : Pointer} {τ : TypeAttr}
    {pa : LLVM.PointerType} (hτ : τ.val = .llvmPointerType pa) {v : RuntimeValue}
    (h : m.llvmLoad p τ = .ok v) : v.Conforms τ := by
  have key : ∃ q, v = .addr q := by
    obtain ⟨val, pf⟩ := τ
    simp only at hτ
    subst hτ
    unfold MemoryState.llvmLoad at h
    split at h
    · cases h
    · split at h <;> (try cases h) <;> grind
  obtain ⟨q, rfl⟩ := key
  exact conforms_addr ⟨pa, hτ⟩ q

/-- The step of `r = llvm.load p : !llvm.ptr -> ty`, under the alignment premise. -/
theorem step_load {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .load) (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o [pp]) (hrt : o.getResultTypes! vctx.raw = #[T ty])
    (hconf : ∀ (m : MemoryState) (q : Pointer) (v : RuntimeValue), m.llvmLoad q (T ty) = .ok v →
      v.Conforms (T ty)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      (∀ q : Pointer, regs pp = some (.addr (.val q)) →
        q.address.toNat %
          Llvm.accessAlignment .riscv64
            (o.getProperties! vctx.raw (OpCode.llvm Llvm.load)).alignment (T ty).val = 0) →
      execOp T call (.load r ty pp) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hal hex
  simp only [execOp] at hex
  cases hrp : regs pp with
  | none => rw [hrp] at hex; cases hex
  | some pv =>
    rw [hrp] at hex
    cases pv with
    | addr q =>
      cases q with
      | poison => simp only at hex; cases hex
      | val q =>
        simp only [Interp.bind_def] at hex
        cases hld : st.memory.llvmLoad q (T ty) with
        | fail _ => rw [hld] at hex; cases hex
        | ub _ => rw [hld] at hex; cases hex
        | ok v =>
          rw [hld] at hex
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
            (vs := [.addr (.val q)]) (by simp [hrp]) hres ?_ ?_
          · rw [interpret_of_opType hty]
            simp only [interpretOp', Llvm.interpretOp', hrt]
            simp only [Data.Pointer.checkAlignment]
            rw [if_pos (Or.inr (hal q hrp))]
            simp only [Interp.bind_def, hld]
            rfl
          · rw [resultType_of hres.1 hrt]; exact hconf st.memory q v hld
    | int _ _ => simp only at hex; cases hex
    | byte _ _ => simp only at hex; cases hex
    | float _ _ => simp only at hex; cases hex
    | reg _ => simp only at hex; cases hex
    | felt _ _ => simp only at hex; cases hex
    | vec _ _ => simp only at hex; cases hex
    | ioAddr _ => simp only at hex; cases hex

/-- The step of `llvm.store v, p`, under the alignment premise. -/
theorem step_store {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {vn pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .store) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [vn, pp]) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      (∀ (q : Pointer) (v : RuntimeValue) (τ : Attribute), regs pp = some (.addr (.val q)) →
        regs vn = some v → v.storedType = some τ →
        q.address.toNat %
          Llvm.accessAlignment .riscv64
            (o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment τ = 0) →
      execOp T call (.store vn ty pp) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hal hex
  simp only [execOp] at hex
  cases hrv : regs vn with
  | none => rw [hrv] at hex; cases hex
  | some v =>
    cases hrp : regs pp with
    | none => rw [hrv, hrp] at hex; cases hex
    | some pv =>
      rw [hrv, hrp] at hex
      cases pv with
      | int _ _ => simp only at hex; cases hex
      | byte _ _ => simp only at hex; cases hex
      | float _ _ => simp only at hex; cases hex
      | reg _ => simp only at hex; cases hex
      | felt _ _ => simp only at hex; cases hex
      | vec _ _ => simp only at hex; cases hex
      | ioAddr _ => simp only at hex; cases hex
      | addr q =>
        cases q with
        | poison => simp only at hex; cases hex
        | val q =>
          simp only [Interp.bind_def] at hex
          cases hst : st.memory.llvmStore q v with
          | fail _ => rw [hst] at hex; cases hex
          | ub _ => rw [hst] at hex; cases hex
          | ok m' =>
            rw [hst] at hex
            simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
            obtain ⟨rfl, rfl⟩ := hex
            have hov : st.variables.getOperandValues o = some #[v, .addr (.val q)] :=
              getOperandValues_of hrel hop (by simp [hrv, hrp])
            have hset : st.variables.setResultValues? o #[] ho = some st.variables := by
              unfold VariableState.setResultValues?
              rw [dif_pos (by simp [hnres])]
              simp only [hnres]
              rfl
            refine ⟨⟨st.variables, m'⟩, ?_, rfl, fun s w hs => ?_⟩
            · rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
              rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
              refine ⟨#[], ?_, hset⟩
              rw [interpret_of_opType hty]
              simp only [interpretOp', Llvm.interpretOp']
              simp only [Data.Pointer.checkAlignment]
              cases hsty : v.storedType with
              | none => simp only [hsty, Interp.bind_def, hst]; rfl
              | some τ =>
                simp only [hsty, Option.bind_some]
                rw [if_pos (Or.inr (hal q v τ hrp hrv hsty))]
                simp only [Interp.bind_def, hst]
                rfl
            · obtain ⟨pv, hpv, hg⟩ := hrel s w hs
              exact ⟨pv, hpv, hg⟩
          

/-! ## Terminators -/

theorem setResultValues_nil {o : OperationPtr} (ho : o.InBounds vctx.raw)
    (hnres : o.getNumResults! vctx.raw = 0) (vars : VariableState vctx) :
    vars.setResultValues? o #[] ho = some vars := by
  unfold VariableState.setResultValues?
  rw [dif_pos (by simp [hnres])]
  simp only [hnres]
  rfl

/-- `llvm.return v`: the model's `ret` exit. -/
theorem termLink_ret {call : CallOracle} {vm : VMap} {ptr : String → Option BlockPtr}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {v : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .return) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [v]) :
    TermLink call ptr (RegsRel vm) o ho (.ret (v, ty)) := by
  intro regs st e hrel hte
  simp only [termExit] at hte
  cases hv : regs v with
  | none => rw [hv] at hte; cases hte
  | some rv =>
    rw [hv] at hte
    simp only [Interp.ok.injEq] at hte
    subst hte
    refine ⟨fun rv' he => ?_, fun l' args vs he _ => by simp at he⟩
    simp only [Sum.inl.injEq] at he
    subst he
    refine ⟨⟨st.variables, st.memory⟩, ?_, rfl⟩
    rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
    rw [interpretOp_ok_iff_of_getOperandValues_eq_some
      (getOperandValues_of hrel hop (by simp [hv] : [v].mapM regs = some [rv]))]
    refine ⟨#[], ?_, setResultValues_nil ho hnres _⟩
    rw [interpret_of_opType hty]
    rfl

/-- The `j`-th value of a successful `List.mapM` in `Option`. -/
theorem mapM_get {α β : Type} {f : α → Option β} : ∀ (l : List α) (vs : List β),
    l.mapM f = some vs → ∀ j (h1 : j < l.length) (h2 : j < vs.length), f l[j] = some vs[j]
  | [], vs, h, j, h1, _ => absurd h1 (by simp)
  | a :: l, vs, h, j, h1, h2 => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some v =>
      rw [ha] at h
      simp only [Option.bind_some] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp at h
      | some vs' =>
        rw [hl] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        cases j with
        | zero => simpa using ha
        | succ j =>
          simp only [List.getElem_cons_succ]
          exact mapM_get l vs' hl j (by simpa using h1) (by simpa using h2)

theorem mapM_length {α β : Type} {f : α → Option β} : ∀ (l : List α) (vs : List β),
    l.mapM f = some vs → l.length = vs.length
  | [], vs, h => by
    have : vs = [] := by simpa using h.symm
    subst this; rfl
  | a :: l, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind] at h
    cases ha : f a with
    | none => rw [ha] at h; simp at h
    | some v =>
      rw [ha] at h
      simp only [Option.bind_some] at h
      cases hl : l.mapM f with
      | none => rw [hl] at h; simp at h
      | some vs' =>
        rw [hl] at h
        simp only [Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        simp only [List.length_cons]
        rw [mapM_length l vs' hl]

/-- The values a `br` passes fit the arguments of the target block when the type of each argument
    of the target is the type of the VeIR value of the name the branch passes (VeIR's verifier
    enforces this agreement on the parsed module): the value in the VeIR state conforms to the
    type of its value (`VariableState.getVar?_conforms`). -/
theorem argsFit_of_types {vm : VMap} {regs : Regs} {st : InterpreterState vctx}
    (hrel : RegsRel vm regs st) {β' : BlockPtr} {args : List MArg} {vs : List RuntimeValue}
    (hvs : args.mapM (fun a => regs a.1) = some vs)
    (hty : ∀ j (h : j < args.length), ∃ p, vm args[j].1 = some p ∧
      (ValuePtr.blockArgument (β'.getArgument j)).getType! vctx.raw = p.getType! vctx.raw) :
    ArgsFit (vctx := vctx) β' vs := by
  intro j hj
  have hlen : args.length = vs.length := mapM_length args vs hvs
  have hja : j < args.length := by rw [hlen]; exact hj
  have hg : regs args[j].1 = some vs[j] := mapM_get args vs hvs j hja hj
  obtain ⟨p, hp, hpt⟩ := hty j hja
  obtain ⟨p', hp', hgv⟩ := hrel _ _ hg
  rw [hp] at hp'; cases hp'
  rw [hpt]
  exact VariableState.getVar?_conforms hgv

/-- `llvm.br ^l(args)`: the model's `br` exit. -/
theorem termLink_br {call : CallOracle} {vm : VMap} {ptr : String → Option BlockPtr}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {l : String} {args : List MArg} {β : BlockPtr}
    (hty0 : o.getOpType! vctx.raw = .llvm .br) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o (args.map (·.1)))
    (hsucc : o.getSuccessors! vctx.raw = #[β]) (hptr : ptr l = some β)
    (hty : ∀ j (h : j < args.length), ∃ p, vm args[j].1 = some p ∧
      (ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw = p.getType! vctx.raw) :
    TermLink call ptr (RegsRel vm) o ho (.br l args) := by
  intro regs st e hrel hte
  simp only [termExit, Interp.ok.injEq] at hte
  subst hte
  refine ⟨fun rv he => by simp at he, fun l' args' vs he hvs => ?_⟩
  simp only [Sum.inr.injEq, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have hmap : (args.map (·.1)).mapM regs = some vs := by
    rw [List.mapM_map]; exact hvs
  refine ⟨⟨st.variables, st.memory⟩, β, hptr, ?_, rfl, hrel, argsFit_of_types hrel hvs hty⟩
  rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty0)]
  rw [interpretOp_ok_iff_of_getOperandValues_eq_some (getOperandValues_of hrel hop hmap)]
  refine ⟨#[], ?_, setResultValues_nil ho hnres _⟩
  rw [interpret_of_opType hty0]
  simp only [interpretOp', Llvm.interpretOp', hsucc]
  rfl

/-- `llvm.unreachable`: the model's exit is UB, so the link is vacuous. -/
theorem termLink_unreachable {call : CallOracle} {vm : VMap} {ptr : String → Option BlockPtr}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) :
    TermLink call ptr (RegsRel vm) o ho .unreachable := by
  intro regs st e hrel hte
  simp only [termExit] at hte
  cases hte

/-! ## `getelementptr i8` with a constant offset -/

theorem gepDecode_const {α : Type} [Inhabited α] (off : Int) (h : off ≠ -2147483648)
    (dyn : Array α) : GEPIndex.decode #[off] dyn = #[.const off] := by
  unfold GEPIndex.decode
  simp [h]

theorem attr_of_arrayType (x : LLVM.ArrayType) :
    Attribute.of LLVM.ArrayType x = .llvmArrayType x := by with_unfolding_all rfl

theorem attr_of_integerType (x : IntegerType) :
    Attribute.of IntegerType x = .integerType x := by with_unfolding_all rfl

/-- `i8` is one byte in the RV64 layout. -/
theorem queryAlloc_i8 (sg : IntegerType.Signedness) :
    (DataLayout.riscv64.query (Attribute.of IntegerType ⟨8, sg⟩)).map (·.allocSize) = some 1 := by
  rw [attr_of_integerType]
  unfold DataLayout.riscv64 DataLayout.queryRISCV64
  unfold DataLayout.scalarInfo DataLayout.rv64IntegerAlignment
  simp [DataLayoutTypeInfo.allocSize, alignTo]

/-- One constant index over `i8`: the byte offset is the index. -/
theorem gepOffsets_i8 (sg : IntegerType.Signedness) (off : Int) :
    DataLayout.gepOffsets DataLayout.riscv64 (Attribute.of IntegerType ⟨8, sg⟩)
        #[GEPIndex.const off]
      = some (off, (#[] : Array (Option Nat × Nat))) := by
  unfold DataLayout.gepOffsets
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, bind_pure_comp,
    Option.map_eq_map]
  simp [DataLayout.getTypeAllocSize, queryAlloc_i8]

theorem step_gep {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base : String} {off : Int}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[off]) (hoff : off ≠ -2147483648) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.gep r base off) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  cases hrb : regs base with
  | none => rw [hrb] at hex; cases hex
  | some bv =>
    rw [hrb] at hex
    cases bv with
    | int _ _ => simp only at hex; cases hex
    | byte _ _ => simp only at hex; cases hex
    | float _ _ => simp only at hex; cases hex
    | reg _ => simp only at hex; cases hex
    | felt _ _ => simp only at hex; cases hex
    | vec _ _ => simp only at hex; cases hex
    | ioAddr _ => simp only at hex; cases hex
    | addr q =>
      simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
        (vs := [.addr q]) (by simp [hrb]) hres ?_ ?_
      · rw [interpret_of_opType hty]
        simp only [interpretOp', Llvm.interpretOp', hidx, hel, gepDecode_const off hoff,
          gepOffsets_i8]
        cases q with
        | poison => simp [gepSem]
        | val p => simp [gepSem, UInt64.ofInt]
      · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-! ## The `switch` loop

VeIR's `llvm.switch` walks the case values with a `for` loop that returns at the first match;
the model's `termExit` takes the first matching entry of its list of cases. The two auxiliary
lemmas below bridge them: `forIn_find_loop` evaluates such a loop to the first index at which
the loop body returns, and `find_range_eq` turns a `find?` over the indices of a list into the
`find?` over the list.
-/

theorem forIn_find_loop {α : Type} {f : Nat → (Option α × Nat) → Interp (ForInStep (Option α × Nat))}
    {P : Nat → Bool} {r : Nat → α} :
    ∀ (l : List Nat) (b : Nat),
      (∀ i ∈ l, ∀ b, P i = true → f i (none, b) = .ok (.done (some (r i), b))) →
      (∀ i ∈ l, ∀ b, P i = false → ∃ b', f i (none, b) = .ok (.yield (none, b'))) →
      ∃ s : Option α × Nat, forIn l ((none : Option α), b) f = .ok s ∧
        s.1 = (l.find? P).map r := by
  intro l
  induction l with
  | nil => intro b _ _; exact ⟨(none, b), rfl, by simp⟩
  | cons i t ih =>
    intro b hyes hno
    rw [List.forIn_cons]
    by_cases h : P i = true
    · rw [hyes i (by simp) b h]
      refine ⟨(some (r i), b), rfl, ?_⟩
      simp [h]
    · obtain ⟨b', hb'⟩ := hno i (by simp) b (by simpa using h)
      rw [hb']
      obtain ⟨s, hs, hs1⟩ := ih b' (fun j hj => hyes j (by simp [hj])) (fun j hj => hno j (by simp [hj]))
      refine ⟨s, by simpa using hs, ?_⟩
      rw [hs1]; simp [h]

/-- `forIn_find_loop` in the form of the bind that follows the loop: the continuation `k` is
    applied to a state whose first component is the first match. -/
theorem forIn_find_bind {α γ : Type}
    {f : Nat → (Option α × Nat) → Interp (ForInStep (Option α × Nat))} {P : Nat → Bool}
    {r : Nat → α} {l : List Nat} {b : Nat} {k : Option α × Nat → Interp γ} {res : Interp γ}
    (hyes : ∀ i ∈ l, ∀ b, P i = true → f i (none, b) = .ok (.done (some (r i), b)))
    (hno : ∀ i ∈ l, ∀ b, P i = false → ∃ b', f i (none, b) = .ok (.yield (none, b')))
    (hk : ∀ s : Option α × Nat, s.1 = (l.find? P).map r → k s = res) :
    (forIn l ((none : Option α), b) f >>= k) = res := by
  obtain ⟨s, hs, hs1⟩ := forIn_find_loop l b hyes hno
  rw [hs]
  simpa using hk s hs1

/-- A `find?` over the indices of a list, with the predicate and the result read through the
    list, is the `find?` over the list. -/
theorem find_range_eq {β α : Type} (cs : List β) (p : β → Bool) (rr : β → α)
    (P : Nat → Bool) (R : Nat → α)
    (hP : ∀ j (h : j < cs.length), P j = p cs[j]) (hR : ∀ j (h : j < cs.length), R j = rr cs[j]) :
    ∀ k, k ≤ cs.length →
      ((List.range' k (cs.length - k)).find? P).map R = ((cs.drop k).find? p).map rr := by
  have key : ∀ (n k : Nat), k + n = cs.length →
      ((List.range' k n).find? P).map R = ((cs.drop k).find? p).map rr := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have : cs.drop k = [] := List.drop_eq_nil_iff.mpr (by omega)
      simp [this]
    | succ n ih =>
      intro k hk
      have hklt : k < cs.length := by omega
      rw [List.range'_succ, List.find?_cons]
      rw [List.drop_eq_getElem_cons hklt, List.find?_cons]
      rw [hP k hklt]
      by_cases h : p cs[k] = true
      · simp [h, hR k hklt]
      · simp only [Bool.not_eq_true] at h
        simp only [h, Bool.false_eq_true, if_false]
        exact ih (k + 1) (by omega)
  intro k hk
  exact key (cs.length - k) k (by omega)

/-- `llvm.switch v : iw [default, cases]` with no block arguments, as the emitter prints it:
    the model's `switch` exit. -/
theorem termLink_switch {call : CallOracle} {vm : VMap} {ptr : String → Option BlockPtr}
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
    (hkeys : ∀ j (h : j < cs.length), cs[j].1 < 2 ^ w) :
    TermLink call ptr (RegsRel vm) o ho (.switch v (.i w) d cs) := by
  intro regs st e hrel hte
  simp only [termExit] at hte
  cases hx : regs.int v w with
  | none => rw [hx] at hte; cases hte
  | some xx =>
    cases xx with
    | poison => rw [hx] at hte; cases hte
    | val x =>
      rw [hx] at hte
      simp only [Interp.ok.injEq] at hte
      subst hte
      refine ⟨fun rv he => by simp at he, fun l' args vs he hvs => ?_⟩
      simp only [Sum.inr.injEq, Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      have hvs0 : vs = [] := by simpa using hvs.symm
      subst hvs0
      have hov : st.variables.getOperandValues o = some #[.int w (.val x)] :=
        getOperandValues_of hrel hop (by simp [regs_int_val hx])
      have hint : ∀ vals, o.interpret vctx.raw vals st.memory =
          interpretOp' (.llvm .switch) (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch))
            (o.getResultTypes! vctx.raw) vals (o.getSuccessors! vctx.raw) st.memory :=
        fun vals => interpret_of_opType hty vals st.memory
      -- the index of the first matching case, if any
      have hbj : ∀ j (h : j < cs.length), ((cs.map (·.1)).toArray)[j]! = cs[j].1 := by
        intro j h
        simp [h]
      have hkey : ∀ j (h : j < cs.length),
          (decide (x.toNat = ((cs.map (·.1)).toArray)[j]!)) = (BitVec.ofNat w cs[j].1 == x) := by
        intro j h
        rw [hbj j h]
        have hlt := hkeys j h
        have hb : (BitVec.ofNat w cs[j].1 == x) = decide (x.toNat = cs[j].1) := by
          by_cases hh : BitVec.ofNat w cs[j].1 = x
          · subst hh
            simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
          · have hne : x.toNat ≠ cs[j].1 := by
              intro he
              exact hh (by rw [← he, BitVec.ofNat_toNat]; simp)
            simp [hh, hne]
        rw [hb]
      have hRfact : ∀ j (h : j < cs.length),
          (βd :: βs).toArray[j + 1]! = (ptr cs[j].2).getD βd := by
        intro j h
        have hjb : j < βs.length := by omega
        rw [hptrs j h hjb]
        simp [List.getElem!_eq_getElem?_getD, hjb]
      have hbridge := find_range_eq cs (fun c => BitVec.ofNat w c.1 == x)
        (fun c => (ptr c.2).getD βd) (fun i => decide (x.toNat = ((cs.map (·.1)).toArray)[i]!))
        (fun i => (βd :: βs).toArray[i + 1]!) hkey hRfact 0 (by omega)
      simp only [Nat.sub_zero, List.drop_zero] at hbridge
      have hcomp : interpretOp' (OpCode.llvm Llvm.switch)
            (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)) (o.getResultTypes! vctx.raw)
            #[.int w (.val x)] (o.getSuccessors! vctx.raw) st.memory
          = .ok (#[], st.memory, some (.branch #[]
              (((((List.range' 0 cs.length)).find?
                  (fun i => decide (x.toNat = ((cs.map (·.1)).toArray)[i]!))).map
                (fun i => (βd :: βs).toArray[i + 1]!)).getD βd))) := by
        simp only [interpretOp', Llvm.interpretOp', hsucc, List.size_toArray, List.length_cons,
          Nat.zero_lt_succ, getElem?_pos, List.getElem_toArray, List.getElem_cons_zero,
          Array.getElem?_singleton, hcv, hseg, hsegs,
          Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
          Nat.add_one_sub_one, Nat.div_one]
        refine forIn_find_bind
          (P := fun i => decide (x.toNat = ((cs.map (·.1)).toArray)[i]!))
          (r := fun i => ((#[] : Array RuntimeValue), st.memory,
            some (ControlFlowAction.branch (#[] : Array RuntimeValue) ((βd :: βs).toArray[i + 1]!))))
          ?_ ?_ ?_
        · intro i hi b hP
          have hilt : i < cs.length := by
            have h1 := List.mem_range'.mp hi
            simp only [List.length_map] at h1
            omega
          have hib : i < βs.length := by omega
          have hPn : x.toNat = cs[i].1 := by
            have h2 := of_decide_eq_true hP
            rwa [hbj i hilt] at h2
          have h0 : ((cs.map fun _ => (0 : Int)).toArray)[i]? = some 0 := by simp [hilt]
          have hd : ((βd :: βs).toArray)[i + 1]? = some ((βd :: βs).toArray[i + 1]!) := by
            simp [hib, List.getElem!_eq_getElem?_getD]
          simp only [List.length_map] at *
          rw [h0]
          simp only [Option.some.injEq]
          rw [hbj i hilt, if_pos hPn, hd]
          simp
        · intro i hi b hP
          have hilt : i < cs.length := by
            have h1 := List.mem_range'.mp hi
            simp only [List.length_map] at h1
            omega
          have hne : ¬ (x.toNat = cs[i].1) := by
            have h2 := of_decide_eq_false hP
            rwa [hbj i hilt] at h2
          have h0 : ((cs.map fun _ => (0 : Int)).toArray)[i]? = some 0 := by simp [hilt]
          refine ⟨b, ?_⟩
          simp only [List.length_map] at *
          rw [h0]
          simp only [Option.some.injEq]
          rw [hbj i hilt, if_neg hne]
          simp
        · intro s hs
          rw [hs]
          simp only [List.length_map]
          cases hfp : (((List.range' 0 cs.length)).find?
              (fun i => decide (x.toNat = ((cs.map (·.1)).toArray)[i]!))) with
          | none => simp [hfp]
          | some i => simp [hfp]
      have hveir : ∃ β', ptr ((Option.map (fun c => c.2)
            (cs.find? fun c => BitVec.ofNat w c.1 == x)).getD d) = some β' ∧
          interpretOp' (OpCode.llvm Llvm.switch) (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch))
            (o.getResultTypes! vctx.raw) #[.int w (.val x)] (o.getSuccessors! vctx.raw) st.memory
            = .ok (#[], st.memory, some (.branch #[] β')) := by
        rw [hcomp, hbridge]
        cases hfind : (cs.find? fun c => BitVec.ofNat w c.1 == x) with
        | none => exact ⟨βd, by simpa [hfind] using hptrd, by simp [hfind]⟩
        | some c =>
          obtain ⟨j, hj, hcj⟩ := List.getElem_of_mem (List.mem_of_find?_eq_some hfind)
          have hjb : j < βs.length := by omega
          have hpc : ptr c.2 = some βs[j] := by rw [← hcj]; exact hptrs j hj hjb
          exact ⟨βs[j], by simp [hfind, hpc], by simp [hfind, hpc]⟩
      obtain ⟨β', hptr', hveir⟩ := hveir
      refine ⟨⟨st.variables, st.memory⟩, β', hptr', ?_, rfl, hrel, fun j hj => absurd hj (by simp)⟩
      rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
      rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
      exact ⟨#[], by rw [hint]; exact hveir, setResultValues_nil ho hnres _⟩

/-! ## Loads and stores at alignment 1

`Llvm.accessAlignment` is the value of the `alignment` attribute when it is not zero, and the
ABI alignment of the accessed type otherwise. An operation whose `alignment` attribute is 1
therefore passes `Pointer.checkAlignment` at every address, and its link needs no alignment
premise. The emitter prints no `alignment` attribute (the attribute is 0, so the ABI alignment
applies); these lemmas are what the link becomes if it prints `alignment = 1`, which LLVM allows.
-/

theorem accessAlignment_one {al : IntegerAttr} (h : al.value = 1) (τ : Attribute) :
    Llvm.accessAlignment .riscv64 al τ = 1 := by
  unfold Llvm.accessAlignment
  rw [h]
  simp

/-- No `alignment` attribute (VeIR's parser records the absence as 0) and a type whose ABI
    alignment under the layout is 1 (`i8`): VeIR then requires the alignment 1, as it does with
    `alignment = 1`. This is how the module the emitter prints today is read — it prints no
    attribute — so it is the form in which the shapes below state the requirement. -/
theorem accessAlignment_abi1 {al : IntegerAttr} (h : al.value = 0) {τ : Attribute}
    (hτ : (DataLayout.riscv64.getTypeABIAlignment τ).getD 1 = 1) :
    Llvm.accessAlignment .riscv64 al τ = 1 := by
  unfold Llvm.accessAlignment
  rw [h]
  simp [hτ]

/-- The ABI alignment of `i8` under the layout of the row is 1: an `llvm.load` of `i8` with no
    `alignment` attribute requires nothing of its address. -/
theorem abiAlignment_i8 (sg : IntegerType.Signedness) :
    (DataLayout.riscv64.getTypeABIAlignment (Attribute.of IntegerType ⟨8, sg⟩)).getD 1 = 1 := by
  unfold DataLayout.getTypeABIAlignment
  rw [attr_of_integerType]
  unfold DataLayout.riscv64 DataLayout.queryRISCV64
  unfold DataLayout.scalarInfo DataLayout.rv64IntegerAlignment
  simp [DataLayoutTypeInfo.abiAlignment]

/-- An `llvm.load` of `i8` with no `alignment` attribute, as the emitter prints the tag byte and
    the `u8` fields: the alignment VeIR requires is 1. -/
theorem accessAlignment_i8 {al : IntegerAttr} (h : al.value = 0) (sg : IntegerType.Signedness) :
    Llvm.accessAlignment .riscv64 al (Attribute.of IntegerType ⟨8, sg⟩) = 1 :=
  accessAlignment_abi1 h (abiAlignment_i8 sg)

theorem checkAlignment_one (p : Pointer) : p.checkAlignment 1 = .ok () := by
  simp [Data.Pointer.checkAlignment, Nat.mod_one]

/-- `r = llvm.load p` where the alignment VeIR requires is 1 (`accessAlignment_one` for
    `alignment = 1`, `accessAlignment_abi1` for no attribute and a type of ABI alignment 1): the
    link holds at every address. -/
theorem step_load_align1 {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .load) (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o [pp]) (hrt : o.getResultTypes! vctx.raw = #[T ty])
    (hal : Llvm.accessAlignment .riscv64
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.load)).alignment (T ty).val = 1)
    (hconf : ∀ (m : MemoryState) (q : Pointer) (v : RuntimeValue), m.llvmLoad q (T ty) = .ok v →
      v.Conforms (T ty)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.load r ty pp) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  refine step_load hinj ho hty hres hop hrt hconf regs st regs1 m1 hrel ?_ hex
  intro q _
  rw [hal]
  exact Nat.mod_one _

/-- `llvm.store v, p` where the alignment VeIR requires is 1 whatever the type of the stored
    value (VeIR takes that type from the value itself, so, unlike a load, this is `alignment = 1`
    unless every type the operation can store has ABI alignment 1). -/
theorem step_store_align1 {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {vn pp : String} {ty : MTy}
    (hty : o.getOpType! vctx.raw = .llvm .store) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [vn, pp])
    (hal : ∀ τ : Attribute, Llvm.accessAlignment .riscv64
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment τ = 1) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.store vn ty pp) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  refine step_store hinj ho hty hnres hop regs st regs1 m1 hrel ?_ hex
  intro q v τ _ _ _
  rw [hal τ]
  exact Nat.mod_one _

/-- `llvm.cond_br c, ^t, ^f` with no block arguments, as the emitter prints it (the conditional
    branches it generates pass no arguments). -/
theorem termLink_condBr {call : CallOracle} {vm : VMap} {ptr : String → Option BlockPtr}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {c t f : String} {βt βf : BlockPtr}
    (hty : o.getOpType! vctx.raw = .llvm .cond_br) (hnres : o.getNumResults! vctx.raw = 0)
    (hop : OperandsAre (vctx := vctx) vm o [c])
    (hsucc : o.getSuccessors! vctx.raw = #[βt, βf]) (hpt : ptr t = some βt) (hpf : ptr f = some βf)
    (hseg : (o.getProperties! vctx.raw (OpCode.llvm Llvm.cond_br)).operandSegmentSizes.values[1]? =
      some 0) :
    TermLink call ptr (RegsRel vm) o ho (.condBr c t [] f []) := by
  intro regs st e hrel hte
  simp only [termExit] at hte
  cases hc : regs c with
  | none => rw [hc] at hte; cases hte
  | some cv =>
    rw [hc] at hte
    match cv, hte with
    | .int 1 (.val b), hte =>
      simp only [Interp.ok.injEq] at hte
      subst hte
      refine ⟨fun rv he => by simp at he, fun l' args vs he hvs => ?_⟩
      simp only [Sum.inr.injEq] at he
      have hov : st.variables.getOperandValues o = some [RuntimeValue.int 1 (.val b)].toArray :=
        getOperandValues_of hrel hop (by simp [hc])
      have hset : st.variables.setResultValues? o #[] ho = some st.variables :=
        setResultValues_nil ho hnres _
      by_cases hb : b = 1
      · subst hb
        simp only at he
        obtain ⟨rfl, rfl⟩ := he
        have hvs0 : vs = [] := by simpa using hvs.symm
        subst hvs0
        refine ⟨⟨st.variables, st.memory⟩, βt, hpt, ?_, rfl, hrel, fun j hj => absurd hj (by simp)⟩
        rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
        rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
        refine ⟨#[], ?_, hset⟩
        rw [interpret_of_opType hty]
        simp only [interpretOp', Llvm.interpretOp', hsucc, hseg]
        simp
      · simp only [if_neg hb] at he
        obtain ⟨rfl, rfl⟩ := he
        have hvs0 : vs = [] := by simpa using hvs.symm
        subst hvs0
        refine ⟨⟨st.variables, st.memory⟩, βf, hpf, ?_, rfl, hrel, fun j hj => absurd hj (by simp)⟩
        rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
        rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
        refine ⟨#[], ?_, hset⟩
        rw [interpret_of_opType hty]
        simp only [interpretOp', Llvm.interpretOp', hsucc, hseg]
        simp only [Array.getElem?_singleton, Int.toNat_zero, Nat.zero_add, ite_true,
          Option.some.injEq]
        rw [if_neg (show ¬ (b = 1#1) by simpa using hb)]
        simp

/-! ## Operations on which the model fails

`execOp` (the straight-line simulation development) fails on the operations outside the straight-line fragment, so their link is
vacuous (`OpShaped.outside`).
-/

/-- A `binop` whose name is not one of the fragment: `binopSem` is `none`, so the model fails. -/
theorem execOp_binop_fail {T : MTy → TypeAttr} {call : CallOracle} {r op : String} {ty : MTy}
    {a b : String} (hop : ∀ (w : Nat) (x y : LLVM.Int w), binopSem op x y = none) :
    ∀ regs m regs1 m1, execOp T call (.binop r op ty a b) (regs, m) ≠ .ok (regs1, m1) := by
  intro regs m regs1 m1 h
  cases ty with
  | ptr => simp only [execOp] at h; cases h
  | i w =>
    simp only [execOp] at h
    split at h
    · rename_i x y hx hy
      rw [hop w x y] at h
      exact absurd h binopFail_ne_ok
    · cases h

theorem binopSem_umulh {w : Nat} (x y : LLVM.Int w) : binopSem "intr.umulh" x y = none := rfl

/-! ## The operations of `pg_apply_1`

The four operations that the emitted `pg_apply_1` uses besides those above: VeIR's
interpretation from the values of the operands, and the step against the model (`execOp`).
-/

/-! ## `getelementptr i8` with one dynamic index -/

/-- One dynamic index: the index takes the first dynamic operand. -/
theorem gepDecode_dyn {α : Type} [Inhabited α] (dyn : Array α) (h : 0 < dyn.size) :
    GEPIndex.decode #[-2147483648] dyn = #[.dynamic dyn[0]] := by
  unfold GEPIndex.decode
  simp [getElem!_pos dyn 0 h]

/-- One dynamic index over `i8`: no constant offset, stride 1. -/
theorem gepOffsets_i8_dyn {α : Type} (sg : IntegerType.Signedness) (a : α) :
    DataLayout.gepOffsets DataLayout.riscv64 (Attribute.of IntegerType ⟨8, sg⟩)
        #[GEPIndex.dynamic a]
      = some (0, #[(a, 1)]) := by
  unfold DataLayout.gepOffsets
  simp only [← Array.forIn_toList, List.forIn_cons, List.forIn_nil, bind_pure_comp,
    Option.map_eq_map]
  simp [DataLayout.getTypeAllocSize, queryAlloc_i8]

/-- `r = getelementptr i8, base[idx]`: the address of `base` plus the signed value of `idx`. -/
theorem step_gepDyn {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base idx : String}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base, idx])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[-2147483648]) :
    ∀ regs (st : InterpreterState vctx) (p : Pointer) (v : BitVec 64), RegsRel vm regs st →
      regs base = some (.addr (.val p)) → regs idx = some (.int 64 (.val v)) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = st.memory ∧
        RegsRel vm (regs.set r (.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩)))
          st' := by
  intro regs st p v hrel hb hi
  refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
    (vs := [.addr (.val p), .int 64 (.val v)]) (by simp [hb, hi]) hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp', hidx, hel]
    rw [gepDecode_dyn _ (by simp)]
    simp [gepOffsets_i8_dyn, Llvm.gepIndex, Llvm.gepOperand]
    decide
  · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-- `r = getelementptr i8, base[idx]` with an index of any width (sign-extended; the handler development). -/
theorem step_gepDynW {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base idx : String}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base, idx])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[-2147483648]) :
    ∀ regs (st : InterpreterState vctx) (p : Pointer) {w : Nat} (v : BitVec w), RegsRel vm regs st →
      regs base = some (.addr (.val p)) → regs idx = some (.int w (.val v)) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = st.memory ∧
        RegsRel vm (regs.set r (.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩)))
          st' := by
  intro regs st p w v hrel hb hi
  refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
    (vs := [.addr (.val p), .int w (.val v)]) (by simp [hb, hi]) hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp', hidx, hel]
    rw [gepDecode_dyn _ (by simp)]
    simp [gepOffsets_i8_dyn, Llvm.gepIndex, Llvm.gepOperand]
    decide
  · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-- `r = getelementptr i8, base[idx]` with a poison base or a poison index: the poison pointer
. -/
theorem step_gepDynP {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base idx : String}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base, idx])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[-2147483648]) :
    ∀ regs (st : InterpreterState vctx) (p : LLVM.Ptr) {w : Nat} (v : LLVM.Int w),
      RegsRel vm regs st → regs base = some (.addr p) → regs idx = some (.int w v) →
      (∀ p' v', p = .val p' → v = .val v' → False) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = st.memory ∧
        RegsRel vm (regs.set r (.addr .poison)) st' := by
  intro regs st p w v hrel hb hi hnp
  refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
    (vs := [.addr p, .int w v]) (by simp [hb, hi]) hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp', hidx, hel]
    rw [gepDecode_dyn _ (by simp)]
    cases p with
    | poison => cases v <;> simp [gepOffsets_i8_dyn, Llvm.gepIndex, Llvm.gepOperand]
    | val p' =>
      cases v with
      | poison => simp [gepOffsets_i8_dyn, Llvm.gepIndex, Llvm.gepOperand]
      | val v' => exact absurd rfl (hnp p' v' rfl)
  · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-! ## `llvm.intr.memcpy` -/

/-- `memcpy dst, src, len`: no change for the length 0, else VeIR's `MemoryState.memcpy`. -/
theorem step_memcpy {vm : VMap} {call : CallOracle} {o : OperationPtr} (ho : o.InBounds vctx.raw)
    {dn sn ln : String} (hty : o.getOpType! vctx.raw = .llvm .intr__memcpy)
    (hnres : o.getNumResults! vctx.raw = 0) (hop : OperandsAre (vctx := vctx) vm o [dn, sn, ln]) :
    ∀ regs (st : InterpreterState vctx) (d s : Pointer) (len : BitVec 64) (m' : MemoryState),
      RegsRel vm regs st → regs dn = some (.addr (.val d)) → regs sn = some (.addr (.val s)) →
      regs ln = some (.int 64 (.val len)) →
      (if len.toNat = 0 then .ok st.memory else st.memory.memcpy d s len.toNat) = .ok m' →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
        RegsRel vm regs st' := by
  intro regs st d s len m' hrel hd hs hl hm
  have hov : st.variables.getOperandValues o =
      some #[.addr (.val d), .addr (.val s), .int 64 (.val len)] :=
    getOperandValues_of hrel hop (by simp [hd, hs, hl])
  have hset : st.variables.setResultValues? o #[] ho = some st.variables :=
    setResultValues_nil ho hnres _
  refine ⟨⟨st.variables, m'⟩, ?_, rfl, fun x w hx => ?_⟩
  · rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
    rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
    refine ⟨#[], ?_, hset⟩
    rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp']
    by_cases h0 : len.toNat = 0
    · simp only [h0, ite_true] at hm; cases hm; simp [h0]
    · simp only [h0, ite_false] at hm; simp [h0, hm]
  · obtain ⟨pv, hpv, hg⟩ := hrel x w hx
    exact ⟨pv, hpv, hg⟩

/-! ## `llvm.alloca` of `i8` -/

theorem allocSize_i8 (sg : IntegerType.Signedness) :
    DataLayout.riscv64.getTypeAllocSize (Attribute.of IntegerType ⟨8, sg⟩) = some 1 := by
  simp [DataLayout.getTypeAllocSize, queryAlloc_i8]

/-- `memcpy(d, s, n)` with a length of any width. -/
theorem step_memcpyW {vm : VMap} {call : CallOracle} {o : OperationPtr} (ho : o.InBounds vctx.raw)
    {dn sn ln : String} (hty : o.getOpType! vctx.raw = .llvm .intr__memcpy)
    (hnres : o.getNumResults! vctx.raw = 0) (hop : OperandsAre (vctx := vctx) vm o [dn, sn, ln]) :
    ∀ regs (st : InterpreterState vctx) (d s : Pointer) {w : Nat} (len : BitVec w)
      (m' : MemoryState),
      RegsRel vm regs st → regs dn = some (.addr (.val d)) → regs sn = some (.addr (.val s)) →
      regs ln = some (.int w (.val len)) →
      (if len.toNat = 0 then .ok st.memory else st.memory.memcpy d s len.toNat) = .ok m' →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
        RegsRel vm regs st' := by
  intro regs st d s w len m' hrel hd hs hl hm
  have hov : st.variables.getOperandValues o =
      some #[.addr (.val d), .addr (.val s), .int w (.val len)] :=
    getOperandValues_of hrel hop (by simp [hd, hs, hl])
  have hset : st.variables.setResultValues? o #[] ho = some st.variables :=
    setResultValues_nil ho hnres _
  refine ⟨⟨st.variables, m'⟩, ?_, rfl, fun x w hx => ?_⟩
  · rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
    rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
    refine ⟨#[], ?_, hset⟩
    rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp']
    by_cases h0 : len.toNat = 0
    · simp only [h0, ite_true] at hm; cases hm; simp [h0]
    · simp only [h0, ite_false] at hm; simp [h0, hm]
  · obtain ⟨pv, hpv, hg⟩ := hrel x w hx
    exact ⟨pv, hpv, hg⟩

/-- `memcpy(d, s, n)` of length 0 with pointers of any kind (poison included): no change (the handler development). -/
theorem step_memcpy0 {vm : VMap} {call : CallOracle} {o : OperationPtr} (ho : o.InBounds vctx.raw)
    {dn sn ln : String} (hty : o.getOpType! vctx.raw = .llvm .intr__memcpy)
    (hnres : o.getNumResults! vctx.raw = 0) (hop : OperandsAre (vctx := vctx) vm o [dn, sn, ln]) :
    ∀ regs (st : InterpreterState vctx) (d s : LLVM.Ptr) {w : Nat} (len : BitVec w),
      RegsRel vm regs st → regs dn = some (.addr d) → regs sn = some (.addr s) →
      regs ln = some (.int w (.val len)) → len.toNat = 0 →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = st.memory ∧
        RegsRel vm regs st' := by
  intro regs st d s w len hrel hd hs hl h0
  have hov : st.variables.getOperandValues o =
      some #[.addr d, .addr s, .int w (.val len)] :=
    getOperandValues_of hrel hop (by simp [hd, hs, hl])
  have hset : st.variables.setResultValues? o #[] ho = some st.variables :=
    setResultValues_nil ho hnres _
  refine ⟨⟨st.variables, st.memory⟩, ?_, rfl, fun x w hx => ?_⟩
  · rw [interpretOpWith_noCall ho (callee?_of_llvm (by decide) hty)]
    rw [interpretOp_ok_iff_of_getOperandValues_eq_some hov]
    refine ⟨#[], ?_, hset⟩
    rw [interpret_of_opType hty]
    simp [interpretOp', Llvm.interpretOp', h0]
  · obtain ⟨pv, hpv, hg⟩ := hrel x w hx
    exact ⟨pv, hpv, hg⟩

/-- `r = alloca i8, n`: a stack object of `n` bytes in the current frame. -/
theorem step_alloca {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r cn : String}
    (hty : o.getOpType! vctx.raw = .llvm .alloca)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [cn])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩) :
    ∀ regs (st : InterpreterState vctx) (n : BitVec 64) (m' : MemoryState) (a : Pointer),
      RegsRel vm regs st → regs cn = some (.int 64 (.val n)) →
      st.memory.alloc ⟨n⟩ (some st.memory.depth) = .ok (m', a) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
        RegsRel vm (regs.set r (.addr (.val a))) st' := by
  intro regs st n m' a hrel hn hal
  refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
    (vs := [.int 64 (.val n)]) (by simp [hn]) hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp', hel, allocSize_i8]
    have hlt : n.toNat < 18446744073709551616 := n.isLt
    simp [memorySize, hlt, hal]
  · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-- `r = alloca i8, n` with a count of any width below `2^64`. -/
theorem step_allocaW {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r cn : String}
    (hty : o.getOpType! vctx.raw = .llvm .alloca)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [cn])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩) :
    ∀ regs (st : InterpreterState vctx) {w : Nat} (n : BitVec w) (m' : MemoryState) (a : Pointer),
      RegsRel vm regs st → regs cn = some (.int w (.val n)) → n.toNat < 2 ^ 64 →
      st.memory.alloc (UInt64.ofNat n.toNat) (some st.memory.depth) = .ok (m', a) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
        RegsRel vm (regs.set r (.addr (.val a))) st' := by
  intro regs st w n m' a hrel hn hlt hal
  refine interpretOp_one hinj hrel ho (callee?_of_llvm (by decide) hty) hop
    (vs := [.int w (.val n)]) (by simp [hn]) hres ?_ ?_
  · rw [interpret_of_opType hty]
    simp only [interpretOp', Llvm.interpretOp', hel, allocSize_i8]
    simp [memorySize, hlt, hal]
  · rw [resultType_of hres.1 hrt]; exact conforms_addr hptr _

/-! ## The indirect call -/

/-- `r = call fp(args)` with the callee a function pointer: VeIR resolves the symbol of the object
    that `fp` points to (`globalAt?`) and calls it with the other operands. -/
theorem step_callInd {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r fp : String} {rty : MTy} {args : List MArg}
    (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o (fp :: args.map (·.1)))
    (hcal : o.callee? vctx.raw = some .indirect) (hrt : o.getResultTypes! vctx.raw = #[T rty]) :
    ∀ regs (st : InterpreterState vctx) (q : Pointer) (s : ByteArray) (vs : List RuntimeValue)
      (m' : MemoryState) (rv : RuntimeValue), RegsRel vm regs st →
      regs fp = some (.addr (.val q)) → args.mapM (fun a => regs a.1) = some vs →
      st.memory.globalAt? q = some s → call s vs.toArray st.memory = .ok (m', #[rv]) →
      rv.Conforms (T rty) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m' ∧
        RegsRel vm (regs.set r rv) st' := by
  intro regs st q s vs m' rv hrel hq hvs hg hcl hconf
  have hmap : (fp :: args.map (·.1)).mapM regs = some (.addr (.val q) :: vs) := by
    simp only [List.mapM_cons, hq, List.mapM_map]
    rw [show (args.mapM (regs ∘ fun a => a.1)) = args.mapM (fun a => regs a.1) from rfl, hvs]
    rfl
  have hov : st.variables.getOperandValues o = some (RuntimeValue.addr (.val q) :: vs).toArray :=
    getOperandValues_of hrel hop hmap
  obtain ⟨vars', hset, hrel'⟩ := setResult_rel hinj hrel ho hres
    (v := rv) (by rw [resultType_of hres.1 hrt]; exact hconf) m'
  refine ⟨⟨vars', m'⟩, ?_, rfl, hrel'⟩
  have hext : (List.toArray (RuntimeValue.addr (.val q) :: vs)).extract 1 = vs.toArray := by
    apply Array.ext'; simp
  rw [interpretOp_call_indirect call st ho hcal hov (by simp) hg]
  simp only [Interp.bind_def, Interp.withBlame, hext, hcl]
  simp only [hset]
  rfl

/-! ### The four operations against the model -/

theorem step_gepDyn_m {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r base idx : String}
    (hty : o.getOpType! vctx.raw = .llvm .getelementptr)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [base, idx])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩)
    (hidx : (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
      #[-2147483648]) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.gepDyn r base idx) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  split at hex
  · rename_i p v hb hi
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact step_gepDyn hinj ho hty hres hop hrt hptr hel hidx regs st p v hrel hb hi
  · rename_i p w v _ hb hi
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact step_gepDynW hinj ho hty hres hop hrt hptr hel hidx regs st p v hrel hb hi
  · rename_i p w v _ hnp hb hi
    simp only [Interp.ok.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact step_gepDynP hinj ho hty hres hop hrt hptr hel hidx regs st p v hrel hb hi hnp
  · cases hex

theorem step_alloca_m {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r cn : String}
    (hty : o.getOpType! vctx.raw = .llvm .alloca)
    (hres : ResultIs (vctx := vctx) vm o r) (hop : OperandsAre (vctx := vctx) vm o [cn])
    (hrt : o.getResultTypes! vctx.raw = #[T .ptr]) (hptr : IsPtrTy (T .ptr))
    {sg : IntegerType.Signedness}
    (hel : (o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
      Attribute.of IntegerType ⟨8, sg⟩) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.alloca r cn) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  split at hex
  · rename_i v hn
    obtain ⟨⟨m', a⟩, hal, hex⟩ := Interp.bind_eq_ok hex
    simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
    obtain ⟨rfl, rfl⟩ := hex
    exact step_alloca hinj ho hty hres hop hrt hptr hel regs st v m' a hrel hn hal
  · rename_i w v _ hn
    split at hex
    · rename_i hlt
      obtain ⟨⟨m', a⟩, hal, hex⟩ := Interp.bind_eq_ok hex
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact step_allocaW hinj ho hty hres hop hrt hptr hel regs st v m' a hrel hn hlt hal
    · cases hex
  · cases hex

theorem step_memcpy_m {T : MTy → TypeAttr} {vm : VMap} {call : CallOracle} {o : OperationPtr}
    (ho : o.InBounds vctx.raw) {dn sn ln : String}
    (hty : o.getOpType! vctx.raw = .llvm .intr__memcpy)
    (hnres : o.getNumResults! vctx.raw = 0) (hop : OperandsAre (vctx := vctx) vm o [dn, sn, ln]) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.memcpy dn sn ln) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  split at hex
  · rename_i d s len hd hs hl
    by_cases h0 : len.toNat = 0
    · simp only [h0, ite_true, Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact step_memcpy ho hty hnres hop regs st d s len st.memory hrel hd hs hl (by simp [h0])
    · simp only [h0, ite_false] at hex
      obtain ⟨m', hm, hex⟩ := Interp.bind_eq_ok hex
      simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact step_memcpy ho hty hnres hop regs st d s len m' hrel hd hs hl (by simp [h0, hm])
  · rename_i d s w len _ hd hs hl
    by_cases h0 : len.toNat = 0
    · simp only [h0, ite_true, Interp.ok.injEq, Prod.mk.injEq] at hex
      obtain ⟨rfl, rfl⟩ := hex
      exact step_memcpy0 ho hty hnres hop regs st d s len hrel hd hs hl h0
    · simp only [h0, ite_false] at hex
      cases d with
      | val dp =>
        cases s with
        | val sp =>
          obtain ⟨m', hm, hex⟩ := Interp.bind_eq_ok hex
          simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
          obtain ⟨rfl, rfl⟩ := hex
          exact step_memcpyW ho hty hnres hop regs st dp sp len m' hrel hd hs hl (by simp [h0, hm])
        | poison => simp at hex
      | poison => cases s <;> simp at hex
  · cases hex
  · cases hex

theorem step_callInd_m {T : MTy → TypeAttr} {vm : VMap} (hinj : vm.Inj) {call : CallOracle}
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {r fp : String} {rty : MTy} {args : List MArg}
    (hres : ResultIs (vctx := vctx) vm o r)
    (hop : OperandsAre (vctx := vctx) vm o (fp :: args.map (·.1)))
    (hcal : o.callee? vctx.raw = some .indirect) (hrt : o.getResultTypes! vctx.raw = #[T rty])
    (hconf : ∀ s vs m m' rv, call s vs m = .ok (m', #[rv]) → rv.Conforms (T rty)) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call (.callInd r rty fp args) (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  intro regs st regs1 m1 hrel hex
  simp only [execOp] at hex
  split at hex
  · rename_i q vs hq hvs
    split at hex
    · rename_i s hs
      obtain ⟨⟨m', rs⟩, hcl, hex⟩ := Interp.bind_eq_ok hex
      simp only at hex
      split at hex
      · rename_i rv hrl
        simp only [Interp.pure_eq, Interp.ok.injEq, Prod.mk.injEq] at hex
        obtain ⟨rfl, rfl⟩ := hex
        have hrs : rs = #[rv] := by apply Array.ext'; simpa using hrl
        rw [hrs] at hcl
        exact step_callInd hinj ho hres hop hcal hrt regs st q s vs m' rv hrel hq hvs hs hcl
          (hconf _ _ _ _ _ hcl)
      · cases hex
    · cases hex
  all_goals cases hex

/-! ## The block arguments

`BlocksShaped` asks that VeIR's `setArgumentValues?` bind the arguments of the VeIR block as the
model's `bindInto` binds them. That follows from the structural facts `ArgsAre` (the block has as
many arguments as the model block, and the `j`-th is the VeIR value of the `j`-th model name) and
the conformance of the bound values to the types of the block's arguments, which VeIR's
`setArgumentValues?` checks and the model's `bindInto` does not. The values a branch passes are
register values, so their conformance is a consequence of VeIR's own invariant
(`VariableState.getVar?_conforms`) once the types of the branch operands and of the block
arguments agree, which VeIR's verifier enforces on the parsed module.
-/

/-- The block arguments of the VeIR block `β` are the values of the names of the model block's
    arguments: the structural side of the binding clause of `BlocksShaped`. -/
def ArgsAre (vm : VMap) (β : BlockPtr) (as : List MArg) : Prop :=
  β.getNumArguments! vctx.raw = as.length ∧
    ∀ j (h : j < as.length), vm as[j].1 = some (.blockArgument (β.getArgument j))

theorem bindInto_length_eq {regs r : Regs} : ∀ {as : List MArg} {vs : List RuntimeValue},
    bindInto regs as vs = some r → as.length = vs.length
  | [], [], _ => rfl
  | (s, t) :: as, v :: vs, h => by
    simp only [bindInto, Option.map_eq_map] at h
    cases hb : bindInto regs as vs with
    | none => rw [hb] at h; simp at h
    | some r' => simp only [List.length_cons]; rw [bindInto_length_eq hb]
  | [], _ :: _, h => by simp [bindInto] at h
  | _ :: _, [], h => by simp [bindInto] at h

theorem bindInto_get {regs r : Regs} : ∀ {as : List MArg} {vs : List RuntimeValue},
    bindInto regs as vs = some r → (as.map (·.1)).Nodup →
    ∀ j (h1 : j < as.length) (h2 : j < vs.length), r as[j].1 = some vs[j]
  | [], [], _, _, j, h1, _ => absurd h1 (by simp)
  | (s, t) :: as, v :: vs, h, hnd, j, h1, h2 => by
    simp only [bindInto, Option.map_eq_map] at h
    cases hb : bindInto regs as vs with
    | none => rw [hb] at h; simp at h
    | some r' =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      cases j with
      | zero => simpa using Regs.set_same r' s v
      | succ j =>
        have hj1 : j < as.length := by simpa using h1
        have hj2 : j < vs.length := by simpa using h2
        simp only [List.getElem_cons_succ]
        obtain ⟨hnd1, hnd2⟩ : (¬ ∃ x ∈ as, x.1 = s) ∧ (as.map (·.1)).Nodup := by
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
          exact ⟨fun ⟨x, hx, he⟩ => hnd.1 ⟨x, hx, he⟩, hnd.2⟩
        have hne : as[j].1 ≠ s := fun he => hnd1 ⟨as[j], List.getElem_mem hj1, he⟩
        rw [Regs.set_other _ _ hne]
        exact bindInto_get hb hnd2 j hj1 hj2
  | [], _ :: _, h, _, _, _, _ => by simp [bindInto] at h
  | _ :: _, [], h, _, _, _, _ => by simp [bindInto] at h
theorem bindInto_other {regs r : Regs} {s : String} : ∀ {as : List MArg} {vs : List RuntimeValue},
    bindInto regs as vs = some r → (∀ j (h : j < as.length), as[j].1 ≠ s) → r s = regs s
  | [], [], h, _ => by simp only [bindInto, Option.some.injEq] at h; rw [← h]
  | (a, t) :: as, v :: vs, h, hno => by
    simp only [bindInto] at h
    cases hb : bindInto regs as vs with
    | none => rw [hb] at h; simp at h
    | some r' =>
      rw [hb] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have hne : s ≠ a := fun he => hno 0 (by simp) (by simpa using he.symm)
      rw [Regs.set_other _ _ hne]
      exact bindInto_other hb (fun j hj => by
        have := hno (j + 1) (by simpa using hj)
        simpa using this)
  | [], _ :: _, h, _ => by simp [bindInto] at h
  | _ :: _, [], h, _ => by simp [bindInto] at h

/-- The binding clause of `BlocksShaped` from the structural facts `ArgsAre` and the conformance
    of the bound values to the types of the block's arguments (VeIR's `setArgumentValues?` checks
    it; the model's `bindInto` does not). -/
theorem blockArgs_bind {vm : VMap} (hinj : vm.Inj) {β : BlockPtr} (hβ : β.InBounds vctx.raw)
    {as : List MArg} (hargs : ArgsAre (vctx := vctx) vm β as)
    (hnd : (as.map (·.1)).Nodup) :
    ∀ (regs : Regs) (st : InterpreterState vctx) (vals : List RuntimeValue) (regs' : Regs),
      RegsRel vm regs st → bindInto regs as vals = some regs' →
      (∀ j (h : j < vals.length), (vals[j]).Conforms
        ((ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw)) →
      ∃ vars, st.variables.setArgumentValues? β vals.toArray hβ = some vars ∧
        RegsRel vm regs' ⟨vars, st.memory⟩ := by
  intro regs st vals regs' hrel hbind hconf
  obtain ⟨hnum, hmap⟩ := hargs
  have hlen : as.length = vals.length := bindInto_length_eq hbind
  have hsize : vals.toArray.size = β.getNumArguments! vctx.raw := by
    rw [hnum, hlen]; simp
  obtain ⟨vars, hset⟩ :=
    (VariableState.setArgumentValues?_isSome_iff_conforms st.variables hsize).mp (by
      intro j hj
      have hjv : j < vals.length := by rw [← hlen, ← hnum]; exact hj
      have hg : vals.toArray[j]! = vals[j] := by
        simp [List.getElem!_eq_getElem?_getD, hjv]
      rw [hg]
      exact hconf j hjv)
  refine ⟨vars, hset, fun s v hs => ?_⟩
  by_cases hmem : ∃ j, ∃ h : j < as.length, as[j].1 = s
  · obtain ⟨j, hj, rfl⟩ := hmem
    have hjv : j < vals.length := by rw [← hlen]; exact hj
    have hv : regs' as[j].1 = some vals[j] := bindInto_get hbind hnd j hj hjv
    rw [hv] at hs
    cases hs
    refine ⟨.blockArgument (β.getArgument j), hmap j hj, ?_⟩
    have hjn : j < β.getNumArguments! vctx.raw := by rw [hnum]; exact hj
    have hgv := VariableState.getVar?_getArgument_of_setArgumentValues? (i := j) hjn hset
    show vars.getVar? (.blockArgument (β.getArgument j)) = some vals[j]
    rw [hgv]
    simp [List.getElem!_eq_getElem?_getD, hjv]
  · have hother : regs' s = regs s := bindInto_other hbind (fun j hj he => hmem ⟨j, hj, he⟩)
    rw [hother] at hs
    obtain ⟨p, hp, hg⟩ := hrel s v hs
    refine ⟨p, hp, ?_⟩
    have hnotmem : p ∉ β.getArguments! vctx.raw := by
      intro hin
      obtain ⟨j, hj, hpj⟩ := BlockPtr.getArguments!.mem_iff_exists_index.mp hin
      have hjas : j < as.length := by rw [← hnum]; exact hj
      have := hmap j hjas
      rw [← hpj] at hp
      exact hmem ⟨j, hjas, hinj _ _ _ this hp⟩
    show vars.getVar? p = some v
    rw [VariableState.getVar?_setArgumentValues?_of_notMem_getArguments! hnotmem hset]
    exact hg


/-! ## From per-operation shapes to the chain

`OpShaped` collects the shapes above as one predicate on a VeIR operation and a model operation,
and `OpsShaped` threads it along the chain of VeIR operations (`getNextOp`) of a block, ending
in the shape of the terminator. `opChain_of_shaped` then gives `OpChain`
(`SimLinkBlocks.lean`), from which `BlockOpsLink` and `FuncLinkCFG` follow for blocks of this
shape. Loads and stores are not among the shapes: their link needs the alignment premise of
`step_load`/`step_store`, which is a fact about the states the run reaches, not about the parsed
operation (see the report).
-/

/-- The VeIR operation `o` computes the model operation `mop`. -/
inductive OpShaped {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (call : CallOracle)
    (vm : VMap) (o : OperationPtr) : MOp → Prop
  | const {r : String} {w : Nat} {v : Int} :
      ConstShape (vctx := vctx) T vm o r w v → OpShaped T call vm o (.const r (.i w) v)
  | binop {r op : String} {w : Nat} {a b : String} :
      BinopShape (vctx := vctx) T vm o r op w a b → OpShaped T call vm o (.binop r op (.i w) a b)
  | icmp {r : String} {pred w : Nat} {a b : String} :
      IcmpShape (vctx := vctx) T vm o r pred w a b →
      OpShaped T call vm o (.icmp r pred (.i w) a b)
  | cast {r op a : String} {src dst : MTy} :
      ResultIs (vctx := vctx) vm o r → OperandsAre (vctx := vctx) vm o [a] →
      o.getResultTypes! vctx.raw = #[T dst] →
      ((op = "zext" ∧ ∃ wa wb, src = .i wa ∧ dst = .i wb ∧ IsIntTy (T (.i wb)) wb ∧
          o.getOpType! vctx.raw = .llvm .zext ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.zext)).nneg = false) ∨
        (op = "trunc" ∧ ∃ wa wb, src = .i wa ∧ dst = .i wb ∧ IsIntTy (T (.i wb)) wb ∧
          o.getOpType! vctx.raw = .llvm .trunc ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nsw = false ∧
          (o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nuw = false) ∨
        (op = "inttoptr" ∧ src = .i 64 ∧ dst = .ptr ∧
          (∃ pa, (T .ptr).val = .llvmPointerType pa) ∧
          o.getOpType! vctx.raw = .llvm .inttoptr) ∨
        (op = "ptrtoint" ∧ src = .ptr ∧ dst = .i 64 ∧ IsIntTy (T (.i 64)) 64 ∧
          o.getOpType! vctx.raw = .llvm .ptrtoint)) →
      OpShaped T call vm o (.cast r op src dst a)
  | gep {r base : String} {off : Int} {sg : IntegerType.Signedness} :
      o.getOpType! vctx.raw = .llvm .getelementptr → ResultIs (vctx := vctx) vm o r →
      OperandsAre (vctx := vctx) vm o [base] → o.getResultTypes! vctx.raw = #[T .ptr] →
      IsPtrTy (T .ptr) →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
        Attribute.of IntegerType ⟨8, sg⟩ →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
        #[off] → off ≠ -2147483648 → OpShaped T call vm o (.gep r base off)
  | addressof {r sy : String} :
      o.getOpType! vctx.raw = .llvm .mlir__addressof → ResultIs (vctx := vctx) vm o r →
      OperandsAre (vctx := vctx) vm o [] → o.getResultTypes! vctx.raw = #[T .ptr] →
      IsPtrTy (T .ptr) →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__addressof)).global_name.getName? = some (sym sy) →
      OpShaped T call vm o (.addressof r sy)
  | load {r pp : String} {ty : MTy} {w : Nat} :
      o.getOpType! vctx.raw = .llvm .load → ResultIs (vctx := vctx) vm o r →
      OperandsAre (vctx := vctx) vm o [pp] → o.getResultTypes! vctx.raw = #[T ty] →
      Llvm.accessAlignment .riscv64
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.load)).alignment (T ty).val = 1 →
      (IsIntTy (T ty) w ∨ IsPtrTy (T ty)) →
      OpShaped T call vm o (.load r ty pp)
  | store {vn pp : String} {ty : MTy} :
      o.getOpType! vctx.raw = .llvm .store → o.getNumResults! vctx.raw = 0 →
      OperandsAre (vctx := vctx) vm o [vn, pp] →
      (∀ τ : Attribute, Llvm.accessAlignment .riscv64
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment τ = 1) →
      OpShaped T call vm o (.store vn ty pp)
  | call {r f : String} {rty : MTy} {args : List MArg} :
      ResultIs (vctx := vctx) vm o r → OperandsAre (vctx := vctx) vm o (args.map (·.1)) →
      o.callee? vctx.raw = some (.direct (sym f)) → o.getResultTypes! vctx.raw = #[T rty] →
      (∀ vs m m' rv, call (sym f) vs m = .ok (m', #[rv]) → rv.Conforms (T rty)) →
      OpShaped T call vm o (.call r rty f args)
  /-- The operations of `pg_apply_1`. -/
  | gepDyn {r base idx : String} {sg : IntegerType.Signedness} :
      o.getOpType! vctx.raw = .llvm .getelementptr → ResultIs (vctx := vctx) vm o r →
      OperandsAre (vctx := vctx) vm o [base, idx] → o.getResultTypes! vctx.raw = #[T .ptr] →
      IsPtrTy (T .ptr) →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
        Attribute.of IntegerType ⟨8, sg⟩ →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
        #[-2147483648] →
      OpShaped T call vm o (.gepDyn r base idx)
  | alloca {r cn : String} {sg : IntegerType.Signedness} :
      o.getOpType! vctx.raw = .llvm .alloca → ResultIs (vctx := vctx) vm o r →
      OperandsAre (vctx := vctx) vm o [cn] → o.getResultTypes! vctx.raw = #[T .ptr] →
      IsPtrTy (T .ptr) →
      (o.getProperties! vctx.raw (OpCode.llvm Llvm.alloca)).elem_type.val =
        Attribute.of IntegerType ⟨8, sg⟩ →
      OpShaped T call vm o (.alloca r cn)
  | memcpy {dn sn ln : String} :
      o.getOpType! vctx.raw = .llvm .intr__memcpy → o.getNumResults! vctx.raw = 0 →
      OperandsAre (vctx := vctx) vm o [dn, sn, ln] →
      OpShaped T call vm o (.memcpy dn sn ln)
  | callInd {r fp : String} {rty : MTy} {args : List MArg} :
      ResultIs (vctx := vctx) vm o r → OperandsAre (vctx := vctx) vm o (fp :: args.map (·.1)) →
      o.callee? vctx.raw = some .indirect → o.getResultTypes! vctx.raw = #[T rty] →
      (∀ s vs m m' rv, call s vs m = .ok (m', #[rv]) → rv.Conforms (T rty)) →
      OpShaped T call vm o (.callInd r rty fp args)
  /-- An operation on which the model fails (`execOp`): a `binop` whose name is not one of the
      fragment. The link is then vacuous; such operations occur only in the builtins, which keep
      their own specifications. -/
  | outside {mop : MOp} :
      (∀ regs m regs1 m1, execOp T call mop (regs, m) ≠ .ok (regs1, m1)) →
      OpShaped T call vm o mop

/-- The VeIR operation `o` is the terminator `term` (`condBr` and a `switch` on a pointer are
    outside the fragment). -/
def TermShaped {vctx : WfIRContext OpCode} (vm : VMap) (ptr : String → Option BlockPtr)
    (o : OperationPtr) : MTerm → Prop
  | .ret (v, _) => o.getOpType! vctx.raw = .llvm .return ∧ o.getNumResults! vctx.raw = 0 ∧
      OperandsAre (vctx := vctx) vm o [v]
  | .br l args => o.getOpType! vctx.raw = .llvm .br ∧ o.getNumResults! vctx.raw = 0 ∧
      OperandsAre (vctx := vctx) vm o (args.map (·.1)) ∧
      ∃ β, o.getSuccessors! vctx.raw = #[β] ∧ ptr l = some β ∧
        ∀ j (h : j < args.length), ∃ p, vm args[j].1 = some p ∧
          (ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw = p.getType! vctx.raw
  | .switch v (.i w) d cs => o.getOpType! vctx.raw = .llvm .switch ∧
      o.getNumResults! vctx.raw = 0 ∧ OperandsAre (vctx := vctx) vm o [v] ∧
      ∃ βd βs, o.getSuccessors! vctx.raw = (βd :: βs).toArray ∧ ptr d = some βd ∧
        βs.length = cs.length ∧
        (∀ j (h : j < cs.length) (h2 : j < βs.length), ptr cs[j].2 = some βs[j]) ∧
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).operandSegmentSizes.values[1]? =
          some 0 ∧
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).case_operand_segments.values =
          (cs.map fun _ => (0 : Int)).toArray ∧
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).caseValues? w =
          some ⟨w, (cs.map (·.1)).toArray⟩ ∧
        ∀ j (h : j < cs.length), cs[j].1 < 2 ^ w
  | .condBr c t [] f [] => o.getOpType! vctx.raw = .llvm .cond_br ∧
      o.getNumResults! vctx.raw = 0 ∧ OperandsAre (vctx := vctx) vm o [c] ∧
      ∃ βt βf, o.getSuccessors! vctx.raw = #[βt, βf] ∧ ptr t = some βt ∧ ptr f = some βf ∧
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.cond_br)).operandSegmentSizes.values[1]? =
          some 0
  | .unreachable => True
  | _ => False

/-- The chain of VeIR operations from `o` has the shapes of the model operations `ops` and of the
    terminator `term`. -/
def OpsShaped {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (call : CallOracle) (vm : VMap)
    (ptr : String → Option BlockPtr) : OperationPtr → List MOp → MTerm → Prop
  | o, [], term => ∃ _ : o.InBounds vctx.raw, TermShaped (vctx := vctx) vm ptr o term
  | o, mop :: ops, term => ∃ ho : o.InBounds vctx.raw, OpShaped (vctx := vctx) T call vm o mop ∧
      ∃ o', o.getNextOp vctx.raw ho = some o' ∧
        OpsShaped (vctx := vctx) T call vm ptr o' ops term

theorem termLink_of_shaped {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap}
    {ptr : String → Option BlockPtr} {o : OperationPtr} (ho : o.InBounds vctx.raw) {term : MTerm}
    (h : TermShaped (vctx := vctx) vm ptr o term) : TermLink call ptr (RegsRel vm) o ho term := by
  match term, h with
  | .ret (v, ty), h => exact termLink_ret ho h.1 h.2.1 h.2.2
  | .br l args, h =>
    obtain ⟨h1, h2, h3, β, hs, hp, hty⟩ := h
    exact termLink_br ho h1 h2 h3 hs hp hty
  | .switch v (.i w) d cs, h =>
    obtain ⟨h1, h2, h3, βd, βs, hs, hpd, hlen, hps, hseg, hsegs, hcv, hkeys⟩ := h
    exact termLink_switch ho h1 h2 h3 hs hpd hlen hps hseg hsegs hcv hkeys
  | .unreachable, _ => exact termLink_unreachable ho
  | .switch _ .ptr _ _, h => exact h.elim
  | .condBr c t [] f [], h =>
    obtain ⟨h1, h2, h3, βt, βf, hs, hpt, hpf, hseg⟩ := h
    exact termLink_condBr ho h1 h2 h3 hs hpt hpf hseg
  | .condBr _ _ (_ :: _) _ _, h => exact h.elim
  | .condBr _ _ [] _ (_ :: _), h => exact h.elim

theorem opStep_of_shaped {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap} (hinj : vm.Inj)
    {o : OperationPtr} (ho : o.InBounds vctx.raw) {mop : MOp}
    (h : OpShaped (vctx := vctx) T call vm o mop) :
    ∀ regs (st : InterpreterState vctx) regs1 m1, RegsRel vm regs st →
      execOp T call mop (regs, st.memory) = .ok (regs1, m1) →
      ∃ st', interpretOpWith (some call) o st ho = .ok (st', none) ∧ st'.memory = m1 ∧
        RegsRel vm regs1 st' := by
  cases h with
  | const hs => exact step_const hinj ho hs
  | binop hs => exact step_binop hinj ho hs
  | icmp hs => exact step_icmp hinj ho hs
  | cast hres hop hrt hcase => exact step_cast hinj ho hres hop hrt hcase
  | gep hty hres hop hrt hptr hel hidx hoff =>
    exact step_gep hinj ho hty hres hop hrt hptr hel hidx hoff
  | addressof hty hres hop hrt hptr hsym => exact step_addressof hinj ho hty hres hop hrt hptr hsym
  | load hty hres hop hrt hal hcon =>
    refine step_load_align1 hinj ho hty hres hop hrt hal ?_
    rcases hcon with ⟨sg, hsg⟩ | ⟨pa, hpa⟩
    · exact fun m q v hv => llvmLoad_conforms_int hsg hv
    · exact fun m q v hv => llvmLoad_conforms_ptr hpa hv
  | store hty hnres hop hal => exact step_store_align1 hinj ho hty hnres hop hal
  | call hres hop hcal hrt hconf => exact step_call hinj ho hres hop hcal hrt hconf
  | gepDyn hty hres hop hrt hptr hel hidx => exact step_gepDyn_m hinj ho hty hres hop hrt hptr hel hidx
  | alloca hty hres hop hrt hptr hel => exact step_alloca_m hinj ho hty hres hop hrt hptr hel
  | memcpy hty hnres hop => exact step_memcpy_m ho hty hnres hop
  | callInd hres hop hcal hrt hconf => exact step_callInd_m hinj ho hres hop hcal hrt hconf
  | outside hfail => exact fun regs st regs1 m1 _ hex => absurd hex (hfail regs st.memory regs1 m1)

/-- `OpChain` from the shapes of the operations and of the terminator. -/
theorem opChain_of_shaped {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap} (hinj : vm.Inj)
    {ptr : String → Option BlockPtr} :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      OpsShaped (vctx := vctx) T call vm ptr o ops term →
      OpChain (vctx := vctx) call T ptr (RegsRel vm) o ops term
  | [], o, term, h => by
    obtain ⟨ho, hterm⟩ := h
    exact ⟨ho, termLink_of_shaped (T := T) (call := call) ho hterm⟩
  | mop :: ops, o, term, h => by
    obtain ⟨ho, hop, o', hnext, hrest⟩ := h
    exact ⟨ho, opStep_of_shaped hinj ho hop, o', hnext, opChain_of_shaped hinj ops o' term hrest⟩

/-- Every block of `bs` is a VeIR block whose arguments are bound as the model binds them and
    whose operations and terminator have the shapes above. -/
def BlocksShaped {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (call : CallOracle) (vm : VMap)
    (bs : List MBlock) (ptr : String → Option BlockPtr) : Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    (∀ regs st vals regs', RegsRel vm regs st → ArgsFit (vctx := vctx) β vals →
      bindInto regs b.args vals = some regs' →
      ∃ vars, st.variables.setArgumentValues? β vals.toArray hβ = some vars ∧
        RegsRel vm regs' ⟨vars, st.memory⟩) ∧
    ∃ o0, β.getFirstOp vctx.raw hβ = some o0 ∧
      OpsShaped (vctx := vctx) T call vm ptr o0 b.ops.toList b.term

/-- `BlockOpsLink` from the shapes of the blocks. -/
theorem blockOpsLink_of_shaped {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap}
    (hinj : vm.Inj) {bs : List MBlock} {ptr : String → Option BlockPtr}
    (h : BlocksShaped (vctx := vctx) T call vm bs ptr) :
    BlockOpsLink (vctx := vctx) call T bs ptr (RegsRel vm) := by
  intro l b hb
  obtain ⟨β, hp, hβ, harg, o0, hfirst, hchain⟩ := h l b hb
  exact ⟨β, hp, hβ, harg, o0, hfirst, opChain_of_shaped hinj _ _ _ hchain⟩

/-- The entry block of the parsed function has the argument types of the parameters of `fn`:
    then arguments that conform to those types (`ArgsFitM`, which `argsFitM_of_rv` gives for the
    arguments of a run of a compiled declaration) fit the entry block, which is the `hfit0`
    premise of `funcLinkCFG_of_shaped`. -/
theorem argsFit_entry_of_types {T : MTy → TypeAttr} {fn : MFunc} {β0 : BlockPtr}
    (hty : ∀ j (h : j < fn.params.length),
      (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])
    (args : Array RuntimeValue) (hfit : ArgsFitM T fn args) :
    ArgsFit (vctx := vctx) β0 args.toList := by
  obtain ⟨hsize, hconf⟩ := hfit
  intro j hj
  have hj' : j < args.size := by simpa using hj
  have hjp : j < fn.params.length := by rw [← hsize]; exact hj'
  rw [show args.toList[j] = args[j] from by simp, hty j hjp]
  exact hconf j hj' hjp

/-- The multi-block link of a function whose blocks have the shapes above and whose entry is the
    first block of its body: `FuncLinkCFG`, hence the theorems through VeIR's `interpretSym`
    (`compileDecl_cfg_interp` and the others of `SimLinkCFG.lean`). -/
theorem funcLinkCFG_of_shaped {M : ModuleEnv vctx} {T : MTy → TypeAttr} {vm : VMap}
    (hinj : vm.Inj) {fn : MFunc} {ptr : String → Option BlockPtr}
    (hblocks : BlocksShaped (vctx := vctx) T (interpretSym M) vm fn.blocks ptr)
    {f : {op : OperationPtr // op.InBounds vctx.raw ∧ (FunctionOp.of? op vctx.raw).isSome}}
    (hf : M.functions[sym fn.name]? = some f) (hreg : f.1.getNumRegions vctx.raw f.2.1 = 1)
    {b0 : MBlock} {more : List MBlock} (hbs : fn.blocks = b0 :: more) {β0 : BlockPtr}
    (hp0 : ptr b0.label = some β0) (h0 : β0.InBounds vctx.raw)
    (hfirst : ((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0)
    (hrel0 : ∀ m : MemoryState,
      RegsRel vm (fun _ => none) ⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩)
    (hfit0 : ∀ args : Array RuntimeValue, ArgsFitM T fn args →
      ArgsFit (vctx := vctx) β0 args.toList) :
    FuncLinkCFG M T fn :=
  funcLinkCFG_of_structure (blockOpsLink_of_shaped hinj hblocks) hf hreg hbs hp0 h0 hfirst hrel0
    hfit0

/-- `BlocksShaped` with the binding clause replaced by the structural facts about the block's
    arguments: the block has as many arguments as the model block, the `j`-th is the VeIR value of
    the `j`-th model name (`ArgsAre`), and the model names are distinct. The conformance of the
    values is no longer needed here: it travels with the branches (`ArgsFit`). -/
def BlocksShapedA {vctx : WfIRContext OpCode} (T : MTy → TypeAttr) (call : CallOracle) (vm : VMap)
    (bs : List MBlock) (ptr : String → Option BlockPtr) : Prop :=
  ∀ l b, blockOf bs l = some b → ∃ β, ptr l = some β ∧ ∃ hβ : β.InBounds vctx.raw,
    ArgsAre (vctx := vctx) vm β b.args ∧ (b.args.map (·.1)).Nodup ∧
      ∃ o0, β.getFirstOp vctx.raw hβ = some o0 ∧
        OpsShaped (vctx := vctx) T call vm ptr o0 b.ops.toList b.term

theorem blocksShaped_of_argsAre {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap}
    (hinj : vm.Inj) {bs : List MBlock} {ptr : String → Option BlockPtr}
    (h : BlocksShapedA (vctx := vctx) T call vm bs ptr) :
    BlocksShaped (vctx := vctx) T call vm bs ptr := by
  intro l b hb
  obtain ⟨β, hp, hβ, hargs, hnd, o0, hfirst, hchain⟩ := h l b hb
  refine ⟨β, hp, hβ, ?_, o0, hfirst, hchain⟩
  intro regs st vals regs' hrel hfit hbind
  exact blockArgs_bind hinj hβ hargs hnd regs st vals regs' hrel hbind hfit

/-- `BlockOpsLink` from the shapes of the blocks, with the block arguments by their structural
    facts. -/
theorem blockOpsLink_of_argsAre {T : MTy → TypeAttr} {call : CallOracle} {vm : VMap}
    (hinj : vm.Inj) {bs : List MBlock} {ptr : String → Option BlockPtr}
    (h : BlocksShapedA (vctx := vctx) T call vm bs ptr) :
    BlockOpsLink (vctx := vctx) call T bs ptr (RegsRel vm) :=
  blockOpsLink_of_shaped hinj (blocksShaped_of_argsAre hinj h)

end PureVeir.Proof
