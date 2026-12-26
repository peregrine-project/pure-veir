module

public import PureVeir.Proof.LinkMask
import all Veir.Dialects.LLVM.OpInfo

/-!
# The shapes of a parsed function as a `Bool`

`funcShapedB M T ty fn L P` decides, for an explicit name-to-value list `L` and label-to-block
list `P`, the premises that `FuncShapedC M T ty fn` asks of the parsed module, and
`funcShapedB_sound` proves `FuncShapedC` from it. The lists are computed from the parsed module by
`vmList`/`ptrList` (positional, as `#veir_shapes` pairs the blocks and operations); the
soundness lemma does not depend on how they are computed. `shapesB M T ty fns` is the check for
all functions of the knot.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {vctx : WfIRContext OpCode}

/-! ## Names and labels -/

/-- The name-to-value map of a list. -/
def vmL (L : List (String × ValuePtr)) : VMap := fun s => L.lookup s

/-- The label-to-block map of a list. -/
def ptrL (P : List (String × BlockPtr)) : String → Option BlockPtr := fun s => P.lookup s

theorem lookup_mem {α : Type} : ∀ {L : List (String × α)} {s : String} {p : α},
    L.lookup s = some p → (s, p) ∈ L
  | [], _, _, h => by simp [List.lookup] at h
  | (a, b) :: L, s, p, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hab
      have : s = a := by simpa using hab
      cases h; subst this; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (lookup_mem h)

theorem nodup_snd_eq {α β : Type} : ∀ {L : List (α × β)}, (L.map (·.2)).Nodup →
    ∀ {a a' : α} {b : β}, (a, b) ∈ L → (a', b) ∈ L → a = a'
  | [], _, _, _, _, h, _ => by simp at h
  | (x, y) :: L, hnd, a, a', b, h1, h2 => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp h1 with e1 | h1 <;> rcases List.mem_cons.mp h2 with e2 | h2
    · cases e1; cases e2; rfl
    · cases e1; exact absurd ⟨_, h2, rfl⟩ hnd.1
    · cases e2; exact absurd ⟨_, h1, rfl⟩ hnd.1
    · exact nodup_snd_eq hnd.2 h1 h2

theorem vmL_inj {L : List (String × ValuePtr)} (h : (L.map (·.2)).Nodup) : (vmL L).Inj :=
  fun _ _ _ h1 h2 => nodup_snd_eq h (lookup_mem h1) (lookup_mem h2)

/-! ## Operands, results, types -/

def operandsB (vm : VMap) (o : OperationPtr) (as : List String) : Bool :=
  match as.mapM vm with
  | some ps => decide (o.getOperands! vctx.raw = ps.toArray)
  | none => false

theorem operandsB_sound {vm : VMap} {o : OperationPtr} {as : List String}
    (h : operandsB (vctx := vctx) vm o as = true) : OperandsAre (vctx := vctx) vm o as := by
  unfold operandsB at h
  split at h
  · rename_i ps hps; exact ⟨ps, hps, of_decide_eq_true h⟩
  · cases h

def resultIsB (vm : VMap) (o : OperationPtr) (r : String) : Bool :=
  decide (o.getNumResults! vctx.raw = 1) && decide (vm r = some (.opResult (o.getResult 0)))

theorem resultIsB_sound {vm : VMap} {o : OperationPtr} {r : String}
    (h : resultIsB (vctx := vctx) vm o r = true) : ResultIs (vctx := vctx) vm o r := by
  simp only [resultIsB, Bool.and_eq_true, decide_eq_true_eq] at h; exact h

def isIntTyB (τ : TypeAttr) (w : Nat) : Bool :=
  match τ.val with
  | .integerType it => decide (it.bitwidth = w)
  | _ => false

theorem isIntTyB_sound {τ : TypeAttr} {w : Nat} (h : isIntTyB τ w = true) : IsIntTy τ w := by
  unfold isIntTyB at h
  split at h
  · rename_i it hit
    obtain ⟨bw, sg⟩ := it
    simp only [decide_eq_true_eq] at h; subst h
    exact ⟨sg, hit⟩
  · cases h

def isPtrTyB (τ : TypeAttr) : Bool :=
  match τ.val with
  | .llvmPointerType _ => true
  | _ => false

theorem isPtrTyB_sound {τ : TypeAttr} (h : isPtrTyB τ = true) : IsPtrTy τ := by
  unfold isPtrTyB at h
  split at h
  · rename_i pa hpa; exact ⟨pa, hpa⟩
  · cases h

def intTyAnyB (τ : TypeAttr) : Bool :=
  match τ.val with
  | .integerType _ => true
  | _ => false

theorem intTyAnyB_sound {τ : TypeAttr} (h : intTyAnyB τ = true) : ∃ w, IsIntTy τ w := by
  unfold intTyAnyB at h
  split at h
  · rename_i it hit
    obtain ⟨bw, sg⟩ := it
    exact ⟨bw, sg, hit⟩
  · cases h

/-! ## Operations -/

def noFlagsB (o : OperationPtr) : Llvm → Bool
  | .add => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.add)).nsw &&
      !(o.getProperties! vctx.raw (OpCode.llvm Llvm.add)).nuw
  | .sub => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.sub)).nsw &&
      !(o.getProperties! vctx.raw (OpCode.llvm Llvm.sub)).nuw
  | .mul => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.mul)).nsw &&
      !(o.getProperties! vctx.raw (OpCode.llvm Llvm.mul)).nuw
  | .shl => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.shl)).nsw &&
      !(o.getProperties! vctx.raw (OpCode.llvm Llvm.shl)).nuw
  | .lshr => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.lshr)).exact
  | .udiv => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.udiv)).exact
  | .or => !(o.getProperties! vctx.raw (OpCode.llvm Llvm.or)).disjoint
  | _ => true

theorem noFlagsB_sound {o : OperationPtr} {c : Llvm} (hc : ∃ op, binopCode op = some c)
    (h : noFlagsB (vctx := vctx) o c = true) : NoFlags (vctx := vctx) o c := by
  obtain ⟨op, hop⟩ := hc
  unfold binopCode at hop
  split at hop <;> cases hop <;> simp_all [noFlagsB, NoFlags]

def castCaseB (T : MTy → TypeAttr) (o : OperationPtr) (op : String) (src dst : MTy) : Bool :=
  if op = "zext" then
    match src, dst with
    | .i _, .i wb => isIntTyB (T (.i wb)) wb && decide (o.getOpType! vctx.raw = .llvm .zext) &&
        !(o.getProperties! vctx.raw (OpCode.llvm Llvm.zext)).nneg
    | _, _ => false
  else if op = "trunc" then
    match src, dst with
    | .i _, .i wb => isIntTyB (T (.i wb)) wb && decide (o.getOpType! vctx.raw = .llvm .trunc) &&
        !(o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nsw &&
        !(o.getProperties! vctx.raw (OpCode.llvm Llvm.trunc)).nuw
    | _, _ => false
  else if op = "inttoptr" then
    decide (src = .i 64) && decide (dst = .ptr) && isPtrTyB (T .ptr) &&
      decide (o.getOpType! vctx.raw = .llvm .inttoptr)
  else if op = "ptrtoint" then
    decide (src = .ptr) && decide (dst = .i 64) && isIntTyB (T (.i 64)) 64 &&
      decide (o.getOpType! vctx.raw = .llvm .ptrtoint)
  else false

/-- The shape of one operation, without the oracle: the result type of a call is the type `ty`
    gives for its callee. -/
def opShapedB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap) (o : OperationPtr) :
    MOp → Bool
  | .const r (.i w) v =>
    decide (o.getOpType! vctx.raw = .llvm .mlir__constant) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [] && decide (o.getResultTypes! vctx.raw = #[T (.i w)]) &&
      isIntTyB (T (.i w)) w &&
      (match (o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__constant)).value with
        | .integer ia => decide (BitVec.ofInt w ia.value = BitVec.ofInt w v)
        | _ => false)
  | .binop r op (.i w) a b =>
    match binopCode op with
    | some c => decide (o.getOpType! vctx.raw = .llvm c) && resultIsB (vctx := vctx) vm o r &&
        operandsB (vctx := vctx) vm o [a, b] && decide (o.getResultTypes! vctx.raw = #[T (.i w)]) &&
        isIntTyB (T (.i w)) w && noFlagsB (vctx := vctx) o c
    | none => false
  | .icmp r pred (.i _) a b =>
    decide (o.getOpType! vctx.raw = .llvm .icmp) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [a, b] && isIntTyB (T (.i 1)) 1 &&
      decide (o.getResultTypes! vctx.raw = #[T (.i 1)]) &&
      (match LLVM.IntPred.fromNat pred with
        | some pr => decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.icmp)).predicate = pr)
        | none => false)
  | .cast r op src dst a =>
    resultIsB (vctx := vctx) vm o r && operandsB (vctx := vctx) vm o [a] &&
      decide (o.getResultTypes! vctx.raw = #[T dst]) && castCaseB (vctx := vctx) T o op src dst
  | .gep r base off =>
    decide (o.getOpType! vctx.raw = .llvm .getelementptr) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [base] && decide (o.getResultTypes! vctx.raw = #[T .ptr]) &&
      isPtrTyB (T .ptr) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).elem_type.val =
        Attribute.of IntegerType ⟨8, .signless⟩) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.getelementptr)).rawConstantIndices.values =
        #[off]) && decide (off ≠ -2147483648)
  | .addressof r sy =>
    decide (o.getOpType! vctx.raw = .llvm .mlir__addressof) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [] && decide (o.getResultTypes! vctx.raw = #[T .ptr]) &&
      isPtrTyB (T .ptr) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.mlir__addressof)).global_name.getName? =
        some (sym sy))
  | .load r ty' pp =>
    decide (o.getOpType! vctx.raw = .llvm .load) && resultIsB (vctx := vctx) vm o r &&
      operandsB (vctx := vctx) vm o [pp] && decide (o.getResultTypes! vctx.raw = #[T ty']) &&
      decide (Llvm.accessAlignment .riscv64
        (o.getProperties! vctx.raw (OpCode.llvm Llvm.load)).alignment (T ty').val = 1) &&
      (intTyAnyB (T ty') || isPtrTyB (T ty'))
  | .store vn _ pp =>
    decide (o.getOpType! vctx.raw = .llvm .store) && decide (o.getNumResults! vctx.raw = 0) &&
      operandsB (vctx := vctx) vm o [vn, pp] &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment.value ≠ 0) &&
      decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.store)).alignment.value.toNat = 1)
  | .call r rty f args =>
    resultIsB (vctx := vctx) vm o r && operandsB (vctx := vctx) vm o (args.map (·.1)) &&
      decide (o.callee? vctx.raw = some (.direct (sym f))) &&
      decide (o.getResultTypes! vctx.raw = #[T rty]) && decide (ty (sym f) = some rty)
  | _ => false

theorem castCaseB_sound {T : MTy → TypeAttr} {o : OperationPtr} {op : String} {src dst : MTy}
    (h : castCaseB (vctx := vctx) T o op src dst = true) :
    (op = "zext" ∧ ∃ wa wb, src = .i wa ∧ dst = .i wb ∧ IsIntTy (T (.i wb)) wb ∧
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
          o.getOpType! vctx.raw = .llvm .ptrtoint) := by
  unfold castCaseB at h
  by_cases h1 : op = "zext"
  · simp only [h1, ↓reduceIte] at h
    refine .inl ⟨h1, ?_⟩
    match src, dst, h with
    | .i wa, .i wb, h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact ⟨wa, wb, rfl, rfl, isIntTyB_sound h.1.1, h.1.2, h.2⟩
  simp only [h1, ↓reduceIte] at h
  by_cases h2 : op = "trunc"
  · simp only [h2, ↓reduceIte] at h
    refine .inr (.inl ⟨h2, ?_⟩)
    match src, dst, h with
    | .i wa, .i wb, h =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
      exact ⟨wa, wb, rfl, rfl, isIntTyB_sound h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  simp only [h2, ↓reduceIte] at h
  by_cases h3 : op = "inttoptr"
  · simp only [h3, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr (.inr (.inl ⟨h3, h.1.1.1, h.1.1.2, isPtrTyB_sound h.1.2, h.2⟩))
  simp only [h3, ↓reduceIte] at h
  by_cases h4 : op = "ptrtoint"
  · simp only [h4, ↓reduceIte] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact .inr (.inr (.inr ⟨h4, h.1.1.1, h.1.1.2, isIntTyB_sound h.1.2, h.2⟩))
  simp only [h4, ↓reduceIte] at h; cases h

theorem opShapedB_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {o : OperationPtr} {c : CallOracle} (hc : OracleConforms T ty c) :
    ∀ {mop : MOp}, opShapedB (vctx := vctx) T ty vm o mop = true →
      OpShaped (vctx := vctx) T c vm o mop
  | .const r (.i w) v, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    split at h6
    · rename_i ia hia
      exact .const ⟨h1, resultIsB_sound h2, operandsB_sound h3, h4, isIntTyB_sound h5, ia, hia,
        of_decide_eq_true h6⟩
    · cases h6
  | .binop r op (.i w) a b, h => by
    simp only [opShapedB] at h
    split at h
    · rename_i cd hcd
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
      exact .binop ⟨cd, hcd, h1, resultIsB_sound h2, operandsB_sound h3, h4, isIntTyB_sound h5,
        noFlagsB_sound ⟨op, hcd⟩ h6⟩
    · cases h
  | .icmp r pred (.i w) a b, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    split at h6
    · rename_i pr hpr
      exact .icmp ⟨h1, resultIsB_sound h2, operandsB_sound h3, isIntTyB_sound h4, h5, pr, hpr,
        of_decide_eq_true h6⟩
    · cases h6
  | .cast r op src dst a, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    exact .cast (resultIsB_sound h1) (operandsB_sound h2) h3 (castCaseB_sound h4)
  | .gep r base off, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
    exact .gep h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6 h7 h8
  | .addressof r sy, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact .addressof h1 (resultIsB_sound h2) (operandsB_sound h3) h4 (isPtrTyB_sound h5) h6
  | .load r ty' pp, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    rcases h6 with h6 | h6
    · obtain ⟨w, hw⟩ := intTyAnyB_sound h6
      exact .load (w := w) h1 (resultIsB_sound h2) (operandsB_sound h3) h4 h5 (.inl hw)
    · exact .load (w := 0) h1 (resultIsB_sound h2) (operandsB_sound h3) h4 h5
        (.inr (isPtrTyB_sound h6))
  | .store vn ty' pp, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine .store h1 h2 (operandsB_sound h3) fun τ => ?_
    unfold Llvm.accessAlignment
    simp only [h4, ne_eq, not_false_eq_true, ↓reduceIte]; exact h5
  | .call r rty f args, h => by
    simp only [opShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    refine .call (resultIsB_sound h1) (operandsB_sound h2) h3 h4 fun vs m m' rv hcall => ?_
    exact hc _ _ _ _ _ _ h5 hcall rv (by simp)
  | .const _ .ptr _, h => by simp [opShapedB] at h
  | .binop _ _ .ptr _ _, h => by simp [opShapedB] at h
  | .icmp _ _ .ptr _ _, h => by simp [opShapedB] at h
  | .gepDyn .., h => by simp [opShapedB] at h
  | .callInd .., h => by simp [opShapedB] at h
  | .alloca .., h => by simp [opShapedB] at h
  | .memcpy .., h => by simp [opShapedB] at h

/-! ## Terminators -/

def brArgB (vm : VMap) (β : BlockPtr) (a : MArg) (j : Nat) : Bool :=
  match vm a.1 with
  | some p =>
    decide ((ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw = p.getType! vctx.raw)
  | none => false

def termShapedB (vm : VMap) (ptr : String → Option BlockPtr) (o : OperationPtr) : MTerm → Bool
  | .ret (v, _) => decide (o.getOpType! vctx.raw = .llvm .return) &&
      decide (o.getNumResults! vctx.raw = 0) && operandsB (vctx := vctx) vm o [v]
  | .br l args => decide (o.getOpType! vctx.raw = .llvm .br) &&
      decide (o.getNumResults! vctx.raw = 0) && operandsB (vctx := vctx) vm o (args.map (·.1)) &&
      (match ptr l with
        | some β => decide (o.getSuccessors! vctx.raw = #[β]) &&
            decide (∀ j (h : j < args.length), brArgB (vctx := vctx) vm β args[j] j = true)
        | none => false)
  | .switch v (.i w) d cs => decide (o.getOpType! vctx.raw = .llvm .switch) &&
      decide (o.getNumResults! vctx.raw = 0) && operandsB (vctx := vctx) vm o [v] &&
      (match (o.getSuccessors! vctx.raw).toList with
        | βd :: βs => decide (ptr d = some βd) && decide (βs.length = cs.length) &&
            decide (∀ j (h : j < cs.length) (h2 : j < βs.length), ptr cs[j].2 = some βs[j]) &&
            decide ((o.getProperties! vctx.raw
              (OpCode.llvm Llvm.switch)).operandSegmentSizes.values[1]? = some 0) &&
            decide ((o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).case_operand_segments.values =
              (cs.map fun _ => (0 : Int)).toArray) &&
            (match (o.getProperties! vctx.raw (OpCode.llvm Llvm.switch)).caseValues? w with
              | some cv => decide (cv.width = w) && decide (cv.bits = (cs.map (·.1)).toArray)
              | none => false) &&
            decide (∀ j (h : j < cs.length), cs[j].1 < 2 ^ w)
        | [] => false)
  | .condBr c t [] f [] => decide (o.getOpType! vctx.raw = .llvm .cond_br) &&
      decide (o.getNumResults! vctx.raw = 0) && operandsB (vctx := vctx) vm o [c] &&
      (match (o.getSuccessors! vctx.raw).toList with
        | [βt, βf] => decide (ptr t = some βt) && decide (ptr f = some βf) &&
            decide ((o.getProperties! vctx.raw
              (OpCode.llvm Llvm.cond_br)).operandSegmentSizes.values[1]? = some 0)
        | _ => false)
  -- the opcode of `unreachable`: the printed text fixes it
  | .unreachable => decide (o.getOpType! vctx.raw = .llvm .unreachable)
  | _ => false

theorem termShapedB_sound {vm : VMap} {ptr : String → Option BlockPtr} {o : OperationPtr} :
    ∀ {term : MTerm}, termShapedB (vctx := vctx) vm ptr o term = true →
      TermShaped (vctx := vctx) vm ptr o term
  | .ret (v, _), h => by
    simp only [termShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, operandsB_sound h.2⟩
  | .br l args, h => by
    simp only [termShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    split at h4
    · rename_i β hβ
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      refine ⟨h1, h2, operandsB_sound h3, β, h4.1, hβ, fun j hj => ?_⟩
      have := h4.2 j hj
      unfold brArgB at this
      split at this
      · rename_i p hp; exact ⟨p, hp, of_decide_eq_true this⟩
      · cases this
    · cases h4
  | .switch v (.i w) d cs, h => by
    simp only [termShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    split at h4
    · rename_i βd βs hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩ := h4
      refine ⟨h1, h2, operandsB_sound h3, βd, βs, ?_, h5, h6, h7, h8, h9, ?_, h11⟩
      · rw [← hs]
      · split at h10
        · rename_i cv hcv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h10
          rw [hcv]; obtain ⟨cw, cb⟩ := cv; simp only at h10; rw [h10.1, h10.2]
        · cases h10
    · cases h4
  | .condBr c t [] f [], h => by
    simp only [termShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    split at h4
    · rename_i βt βf hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h4
      refine ⟨h1, h2, operandsB_sound h3, βt, βf, ?_, h4.1.1, h4.1.2, h4.2⟩
      rw [← hs]
    · cases h4
  | .unreachable, _ => trivial
  | .switch _ .ptr _ _, h => by simp [termShapedB] at h
  | .condBr _ _ (_ :: _) _ _, h => by simp [termShapedB] at h
  | .condBr _ _ [] _ (_ :: _), h => by simp [termShapedB] at h

/-! ## Chains, blocks, functions -/

def opsShapedB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap)
    (ptr : String → Option BlockPtr) : OperationPtr → List MOp → MTerm → Bool
  | o, [], term => decide (o.InBounds vctx.raw) && termShapedB (vctx := vctx) vm ptr o term
  | o, mop :: ops, term =>
    if ho : o.InBounds vctx.raw then
      opShapedB (vctx := vctx) T ty vm o mop &&
        (match o.getNextOp vctx.raw ho with
          | some o' => opsShapedB T ty vm ptr o' ops term
          | none => false)
    else false

theorem opsShapedB_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {c : CallOracle} (hc : OracleConforms T ty c) :
    ∀ (ops : List MOp) (o : OperationPtr) (term : MTerm),
      opsShapedB (vctx := vctx) T ty vm ptr o ops term = true →
      OpsShaped (vctx := vctx) T c vm ptr o ops term
  | [], o, term, h => by
    simp only [opsShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, termShapedB_sound h.2⟩
  | mop :: ops, o, term, h => by
    simp only [opsShapedB] at h
    split at h
    · rename_i ho
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      split at h2
      · rename_i o' hn
        exact ⟨ho, opShapedB_sound hc h1, o', hn, opsShapedB_sound hc ops o' term h2⟩
      · cases h2
    · cases h

def argsAreB (vm : VMap) (β : BlockPtr) (as : List MArg) : Bool :=
  decide (β.getNumArguments! vctx.raw = as.length) &&
    decide (∀ j (h : j < as.length), vm as[j].1 = some (.blockArgument (β.getArgument j)))

def blockShapedB (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (vm : VMap)
    (ptr : String → Option BlockPtr) (b : MBlock) : Bool :=
  match ptr b.label with
  | some β =>
    if hβ : β.InBounds vctx.raw then
      argsAreB (vctx := vctx) vm β b.args && decide ((b.args.map (·.1)).Nodup) &&
        (match β.getFirstOp vctx.raw hβ with
          | some o0 => opsShapedB (vctx := vctx) T ty vm ptr o0 b.ops.toList b.term
          | none => false)
    else false
  | none => false

theorem blocksShapedB_sound {T : MTy → TypeAttr} {ty : ByteArray → Option MTy} {vm : VMap}
    {ptr : String → Option BlockPtr} {bs : List MBlock}
    (h : bs.all (blockShapedB (vctx := vctx) T ty vm ptr) = true) {c : CallOracle}
    (hc : OracleConforms T ty c) : BlocksShapedA (vctx := vctx) T c vm bs ptr := by
  intro l b hb
  have hmem : b ∈ bs := List.mem_of_find?_eq_some hb
  have hl : b.label = l := by
    have := List.find?_some hb; simpa using this
  have hb' := List.all_eq_true.mp h b hmem
  unfold blockShapedB at hb'
  rw [hl] at hb'
  split at hb'
  · rename_i β hβp
    split at hb'
    · rename_i hβ
      simp only [argsAreB, Bool.and_eq_true, decide_eq_true_eq] at hb'
      obtain ⟨⟨⟨ha1, ha2⟩, hnd⟩, hops⟩ := hb'
      refine ⟨β, hβp, hβ, ⟨ha1, ha2⟩, hnd, ?_⟩
      split at hops
      · rename_i o0 ho0; exact ⟨o0, ho0, opsShapedB_sound hc _ _ _ hops⟩
      · cases hops
    · cases hb'
  · cases hb'

/-- The check of `FuncShapedC` for one function, with the name-to-value list `L` and the
    label-to-block list `P`. -/
def funcShapedB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy) (fn : MFunc)
    (L : List (String × ValuePtr)) (P : List (String × BlockPtr)) : Bool :=
  decide ((L.map (·.2)).Nodup) && fn.blocks.all (blockShapedB (vctx := vctx) T ty (vmL L) (ptrL P)) &&
    match M.functions[sym fn.name]? with
    | some f => decide (f.1.getNumRegions vctx.raw f.2.1 = 1) &&
        (match fn.blocks with
          | b0 :: _ =>
            match ptrL P b0.label with
            | some β0 => decide (β0.InBounds vctx.raw) &&
                decide (((ModuleEnv.funcOp f).getFunctionBody!).getFirstBlock! vctx.raw = some β0) &&
                decide (∀ j (h : j < fn.params.length),
                  (ValuePtr.blockArgument (β0.getArgument j)).getType! vctx.raw = T fn.params[j])
            | none => false
          | [] => false)
    | none => false

/-- **Soundness of the shape check.** -/
theorem funcShapedB_sound {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fn : MFunc} {L : List (String × ValuePtr)} {P : List (String × BlockPtr)}
    (h : funcShapedB M T ty fn L P = true) : FuncShapedC M T ty fn := by
  simp only [funcShapedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hnd, hbs⟩, hf⟩ := h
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
        have hrel : ∀ m : MemoryState, RegsRel (vmL L) (fun _ => none)
            (⟨VariableState.empty vctx, { m with depth := m.depth + 1 }⟩ : InterpreterState vctx) :=
          fun _ _ _ hv => absurd hv (by simp)
        exact ⟨vmL L, ptrL P, f, b0, more, β0, vmL_inj hnd,
          fun c hc => blocksShapedB_sound hbs hc, hfs, hreg, hbl, hp0, h0, hfirst, hrel, hty⟩
      · cases hb
    · cases hb
  · cases hf

/-! ## The lists, computed from the parsed module -/

/-- The name of the result of a model operation. -/
def mopRes? : MOp → Option String
  | .const r .. | .binop r .. | .icmp r .. | .cast r .. | .gep r .. | .gepDyn r .. | .load r ..
  | .call r .. | .callInd r .. | .addressof r .. | .alloca r .. => some r
  | .store .. | .memcpy .. => none

/-- The blocks of a region, in order (at most `fuel`). -/
def blocksFrom (ctx : IRContext OpCode) : Nat → Option BlockPtr → List BlockPtr
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some b => b :: blocksFrom ctx n (b.getNextBlock! ctx)

/-- The operations of a block, in order (at most `fuel`). -/
def opsFrom (ctx : IRContext OpCode) : Nat → Option OperationPtr → List OperationPtr
  | 0, _ => []
  | _ + 1, none => []
  | n + 1, some o => o :: opsFrom ctx n (o.getNextOp! ctx)

/-- The parsed blocks of the function of `fn`, paired positionally with `fn`'s blocks. -/
def parsedBlocks (M : ModuleEnv vctx) (fn : MFunc) : List (MBlock × BlockPtr) :=
  match M.functions[sym fn.name]? with
  | some f =>
    fn.blocks.zip (blocksFrom vctx.raw fn.blocks.length
      ((f.1.getRegion! vctx.raw 0).getFirstBlock! vctx.raw))
  | none => []

/-- The label-to-block list. -/
def ptrList (M : ModuleEnv vctx) (fn : MFunc) : List (String × BlockPtr) :=
  (parsedBlocks M fn).map fun (mb, β) => (mb.label, β)

/-- The name-to-value list: block arguments and operation results, positionally. -/
def vmList (M : ModuleEnv vctx) (fn : MFunc) : List (String × ValuePtr) :=
  (parsedBlocks M fn).flatMap fun (mb, β) =>
    (mb.args.zipIdx.map fun (a, i) => (a.1, ValuePtr.blockArgument (β.getArgument i))) ++
    ((mb.ops.toList.zip (opsFrom vctx.raw mb.ops.size (β.getFirstOp! vctx.raw))).filterMap
      fun (mop, o) => (mopRes? mop).map fun r => (r, ValuePtr.opResult (o.getResult 0)))

/-- The types of the block arguments of `fn` in the parsed module are the types the text declares
    for them (`funcShapedB`). -/
def argTysB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fn : MFunc) : Bool :=
  fn.blocks.all fun b =>
    match ptrL (ptrList M fn) b.label with
    | some β => decide (∀ j (h : j < b.args.length),
        (ValuePtr.blockArgument (β.getArgument j)).getType! vctx.raw = T b.args[j].2)
    | none => false

/-- The shape check for the functions of the knot. -/
def shapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ty : ByteArray → Option MTy)
    (fns : List MFunc) : Bool :=
  fns.all fun fn => funcShapedB M T ty fn (vmList M fn) (ptrList M fn) && argTysB M T fn

theorem shapesB_argTys {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fns : List MFunc} (h : shapesB M T ty fns = true) : ∀ fn ∈ fns, argTysB M T fn = true :=
  fun fn hfn => (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp h fn hfn).2

theorem shapesB_func {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fns : List MFunc} (h : shapesB M T ty fns = true) :
    ∀ fn ∈ fns, funcShapedB M T ty fn (vmList M fn) (ptrList M fn) = true :=
  fun fn hfn => (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp h fn hfn).1

theorem shapesB_sound {M : ModuleEnv vctx} {T : MTy → TypeAttr} {ty : ByteArray → Option MTy}
    {fns : List MFunc} (h : shapesB M T ty fns = true) : ∀ fn ∈ fns, FuncShapedC M T ty fn :=
  fun fn hfn => funcShapedB_sound (shapesB_func h fn hfn)

end PureVeir.Proof
