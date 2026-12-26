module

public import PureVeir.Proof.RcNumRt.LinkCnt
public import PureVeir.Proof.RcMul.Model
import all Veir.Interpreter.Memory

/-!
# `lean_nat_overflow_mul` of the counted runtime and the assumption `OvfMulOK`

The multiplication development assumes `OvfMulOK` of the linked `lean_nat_overflow_mul`: for a product below `2^63` it returns the box and
**the same memory**. The runtime with counts allocates a work array for the two factors and frees it. A freed
object stays in the list of objects, so the memory is not the same.

* `ovfMul_ne_model`: at every memory with `HeapInv` and `NLA` and every product below `2^63`, the run is not that of
  the model. `not_ovfMulOK`: so `OvfMulOK` is false for the runtime, at every fuel and for all kernels with
  `KernelRuns`. `not_ovfMulOK_interp`: it is false for VeIR's interpreter of a module with the runtime, if the
  runtime returns at least once.
* `OvfMulDead`: the weaker condition. The run fails, or returns the box and a memory with `DeadGrow`: the objects
  of before, live or dead, and their bytes are unchanged, and every new object is dead. `ovfMulDead_cnt`: the
  runtime meets it.

`ovfMulModel` is that of `Proof/RcMul/Model.lean`. The knots of this tree do not assume `OvfMulOK`: they answer by the
linked function where its result is good, and `Proof/RcMul/Cnt.lean` proves from `OvfMulDead` that the results of the
counted runtime are.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- The assumption of the multiplication development. No theorem of the counted chains has it as a hypothesis any more (row
    the joined-number development); it is here for its refutation. -/
def OvfMulOK (f : Ext) : Prop := ∀ a m r, ovfMulModel a m = .ok r → f a m = .ok r

/-- `m'` is `m` with new dead heap objects: the objects of `m`, live or dead, and their bytes are unchanged. -/
structure DeadGrow (m m' : MemoryState) : Prop where
  grow : Grow m m'
  heap : HeapInv m'
  depth : m'.depth = m.depth
  dead : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    o.frame = none ∧ o.live = false

/-- **The condition that the counted runtime meets**: for a product below `2^63`, a failure or the box of the
    product, with new objects only dead ones. -/
def OvfMulDead (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m → x.toNat * y.toNat < 2 ^ 63 →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))] ∧ DeadGrow m r.1

theorem DeadGrow.refl {m : MemoryState} (h : HeapInv m) : DeadGrow m m :=
  ⟨.refl m, h, rfl, fun j o hj hl => by have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

theorem Own.deadGrow {m m' : MemoryState} (h : Own m m' []) : DeadGrow m m' :=
  ⟨h.grow, h.heap, h.depth, fun j o hj hl => ⟨(h.new j o hj hl).1, by
    cases hv : o.live with
    | false => rfl
    | true => exact absurd ((h.new j o hj hl).2 hv) (by simp)⟩⟩

/-- A live object after the call was there before, and is unchanged. -/
theorem DeadGrow.live {m m' : MemoryState} (h : DeadGrow m m') {j : Nat} {o : MemoryObject}
    (hj : m'.objects[j]? = some o) (hl : o.live = true) : m.objects[j]? = some o := by
  rcases Nat.lt_or_ge j m.objects.size with h1 | h1
  · have h2 := h.grow.objs j _ (Array.getElem?_eq_getElem h1)
    rw [hj] at h2; cases h2; exact Array.getElem?_eq_getElem h1
  · rw [(h.dead j o hj h1).2] at hl; cases hl

theorem DeadGrow.trans {m m₁ m₂ : MemoryState} (h : DeadGrow m m₁) (h' : DeadGrow m₁ m₂) : DeadGrow m m₂ := by
  refine ⟨h.grow.trans h'.grow, h'.heap, h'.depth.trans h.depth, fun j o hj hl => ?_⟩
  rcases Nat.lt_or_ge j m₁.objects.size with h1 | h1
  · have h2 := h'.grow.objs j _ (Array.getElem?_eq_getElem h1)
    rw [hj] at h2; cases h2; exact h.dead j _ (Array.getElem?_eq_getElem h1) hl
  · exact h'.dead j o hj h1

theorem ovfMulDead_of_new {f : Ext} (h : OvfNewC f) : OvfMulDead f := fun m x y hinv hnla hs =>
  (h m x y hinv hnla).mono fun r ⟨⟨L, p, _, h2, h3, h4⟩, _⟩ => by
    rcases h4 with ⟨-, rfl, rfl⟩ | ⟨i, j, -, -, -, h5⟩
    · exact ⟨h2, h3.deadGrow⟩
    · exact absurd h5.big (by omega)

theorem ne_model_of_new {f : Ext} (h : OvfNewC f) {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) :
    f #[.int 64 (.val x), .int 64 (.val y)] m ≠ ovfMulModel #[.int 64 (.val x), .int 64 (.val y)] m := by
  intro he
  rw [ovfMulModel_small hs] at he
  rcases h m x y hinv hnla with ⟨e, h1⟩ | ⟨r, h1, -, h2⟩
  · rw [he] at h1; cases h1
  · rw [he] at h1; cases h1; exact absurd h2 (Nat.lt_irrefl _)

/-! ## The runtime -/

section
variable {T : MTy → TypeAttr} {W : Wrapper}

theorem cntRuntime_ovfNew (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) : OvfNewC (cntRuntime W T F K (sym "lean_nat_overflow_mul")) := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨pa, hP⟩ := hTp
  have hC := lowRuntimeC_calls hW hT hP F hK
  have e : cntRuntime W T F K (sym "lean_nat_overflow_mul") =
      W ovfMulFnC (runFuncCFG T (lowRuntimeC W T F K) F ovfMulFnC) :=
    layer_mem W T F _ bigFnsC_names (f := ovfMulFnC) (by simp [bigFnsC])
  rw [e]
  exact fun m x y h1 h2 => hW.ok _ _ _ _ _ (ovfMulFnC_new hC.div.mul hC.limbsMul F m x y h1 h2)

variable (hW : W.Ok) (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
  (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
  {K : CallOracle} (hK : KernelRuns K)
include hW hTi hTp hK

/-- **The counted runtime meets the weaker condition**, at every fuel. -/
theorem ovfMulDead_cnt : OvfMulDead (cntRuntime W T F K (sym "lean_nat_overflow_mul")) :=
  ovfMulDead_of_new (cntRuntime_ovfNew hW hTi hTp F hK)

/-- At no product below `2^63` is the run of the counted runtime that of the model. -/
theorem ovfMul_ne_model {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m) (hnla : NLA m)
    (hs : x.toNat * y.toNat < 2 ^ 63) :
    cntRuntime W T F K (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m ≠
      ovfMulModel #[.int 64 (.val x), .int 64 (.val y)] m :=
  ne_model_of_new (cntRuntime_ovfNew hW hTi hTp F hK) hinv hnla hs

/-- **`OvfMulOK` is false for the counted runtime.** -/
theorem not_ovfMulOK : ¬ OvfMulOK (cntRuntime W T F K (sym "lean_nat_overflow_mul")) := by
  intro h
  have hinv : HeapInv MemoryState.empty :=
    ⟨fun s i hs => by simp [MemoryState.empty] at hs, fun o ho => by
      simp [MemoryState.empty] at ho; subst ho; exact ⟨by decide, by simp⟩⟩
  have hnla : NLA MemoryState.empty := NLA.of_noFrame fun o ho => by
    simp [MemoryState.empty] at ho; subst ho; rfl
  have hs : (0#64).toNat * (0#64).toNat < 2 ^ 63 := by decide
  refine ovfMul_ne_model hW hTi hTp F hK hinv hnla hs ?_
  rw [h _ _ _ (ovfMulModel_small hs MemoryState.empty), ovfMulModel_small hs]

end

end PureVeir.Proof.Mpn.Cnt

namespace PureVeir.Proof.RcMain.Free.CntLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (KernelRuns checkedRun_ok mask_of moduleKernels)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

theorem moduleCnt_ovfNew (hT : TOK T) (hK : KernelRuns (interpretSym M)) (F : Nat) :
    OvfNewC (moduleCnt M T F (sym "lean_nat_overflow_mul")) :=
  cntRuntime_ovfNew (checkedRun_ok T) hT.int hT.ptr F (kernelRuns_obj (hK.check fun _ => rfl))

/-- **The weaker condition for the runtime inside a module.** A run that returns is a run of VeIR's interpreter of the
    module (`moduleCnt_le_mask`), with the same result and memory. -/
theorem ovfMulDead_module (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) :
    OkOrFail (moduleCnt M T F (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      interpretSym M (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .ok r ∧
      r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))] ∧ DeadGrow m r.1 := by
  rcases ovfMulDead_of_new (moduleCnt_ovfNew hT hK F) m x y hinv hnla hs with h | ⟨r, h, h'⟩
  · exact .inl h
  · exact .inr ⟨r, h, mask_oracleLe M T cntTy _ _ _ _ (moduleCnt_le_mask hT hM hrun F _ _ _ _ h), h'⟩

/-- **`OvfMulOK` is false for VeIR's interpreter of a module with the counted runtime**, when the runtime returns at
    one product below `2^63`. -/
theorem not_ovfMulOK_interp (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) {F : Nat} {m : MemoryState} {x y : BitVec 64} (hinv : HeapInv m)
    (hnla : NLA m) (hs : x.toNat * y.toNat < 2 ^ 63) {r : MemoryState × Array RuntimeValue}
    (hr : moduleCnt M T F (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m = .ok r) :
    ¬ OvfMulOK (interpretSym M (sym "lean_nat_overflow_mul")) := by
  intro h
  have h1 := mask_oracleLe M T cntTy _ _ _ _ (moduleCnt_le_mask hT hM hrun F _ _ _ _ hr)
  rw [h _ m _ (ovfMulModel_small hs m)] at h1
  rcases moduleCnt_ovfNew hT hK F m x y hinv hnla with ⟨e, h2⟩ | ⟨r', h2, -, h3⟩
  · rw [hr] at h2; cases h2
  · rw [hr] at h2; cases h2; cases h1; exact absurd h3 (Nat.lt_irrefl _)

end PureVeir.Proof.RcMain.Free.CntLink
