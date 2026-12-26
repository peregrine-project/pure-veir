module

public import PureVeir.Proof.RcNumRt.Runtime
import all Veir.Interpreter.Memory

/-!
# The contracts of the runtime with counts, with the case of each result

`RtCnt` says that an entry point returns a box, an argument or a new number. A simulation needs to know which: the
model of the runtime has to choose as the code does. `RtSpec E` says it for every entry point: the result is a new
number (`RetN`: a box below `2^63`, an object from `2^63` on), but for the remainder, which returns its first
argument exactly in the case `DmCase`. `rtSpec_cntRuntime`: the VeIR functions of the runtime meet it.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcMain.Free (cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- **The contracts of the runtime with counts**, with the case of each result. -/
structure RtSpec (E : CallOracle) : Prop where
  add : FnC2 (E (sym "lean_nat_big_add")) Big2 (· + ·)
  sub : FnC2 (E (sym "lean_nat_big_sub")) Big2 (· - ·)
  mul : FnC2 (E (sym "lean_nat_big_mul")) (fun _ _ => True) (· * ·)
  div : FnM2 (E (sym "lean_nat_big_div")) true
  mod : FnM2 (E (sym "lean_nat_big_mod")) false
  eq : NatCmp2N cntRep (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : NatCmp2N cntRep (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : NatCmp2N cntRep (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  word : WordSpecC (E (sym "lean_big_usize_to_nat"))
  ovf : OvfSpecC (E (sym "lean_nat_overflow_mul"))
  pow : FnC2 (E (sym "lean_nat_pow")) (fun _ _ => True) (· ^ ·)
  shiftl : FnC2 (E (sym "lean_nat_shiftl")) (fun _ _ => True) (· <<< ·)
  shiftr : FnC2 (E (sym "lean_nat_big_shiftr")) (fun _ _ => True) (· >>> ·)
  bit : ∀ o : BitOp, FnC2 (E (sym o.big)) Big2 o.sem
  gcd : FnC2 (E (sym "lean_nat_gcd")) (fun _ _ => True) Nat.gcd
  log2 : NatBox1N cntRep (E (sym "lean_nat_log2")) Nat.log2

variable {T : MTy → TypeAttr} {W : Wrapper}

theorem FnM2.wrap (hW : W.Ok) {fn : MFunc} {f : Ext} {w : Bool} (h : FnM2 f w) : FnM2 (W fn f) w :=
  fun m x y as bs h1 h2 h3 h4 h5 h6 h7 => hW.ok _ _ _ _ _ (h m x y as bs h1 h2 h3 h4 h5 h6 h7)

/-- **The runtime with counts meets its contracts**, at every fuel. -/
theorem rtSpec_cntRuntime (hW : W.Ok)
    (hTi : ∀ w, ∃ sg : IntegerType.Signedness, (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hTp : ∃ pa : LLVM.PointerType, (T .ptr).val = .llvmPointerType pa) (F : Nat)
    {K : CallOracle} (hK : KernelRuns K) : RtSpec (cntRuntime W T F K) := by
  obtain ⟨sg, hT⟩ := hTi 64
  obtain ⟨sg32, hT32⟩ := hTi 32
  obtain ⟨pa, hP⟩ := id hTp
  have hC := lowRuntimeC_calls hW hT hP F hK
  have hM := hC.div.mul
  have big : ∀ f ∈ bigFnsC, bigRuntimeC W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => layer_mem W T F _ bigFnsC_names hf
  have fn : ∀ f ∈ bigFnsC, cntRuntime W T F K (sym f.name) =
      W f (runFuncCFG T (lowRuntimeC W T F K) F f) := fun f hf => by
    unfold cntRuntime
    rw [layer_none _ _ _ _ ((show ∀ f ∈ bigFnsC, ∀ g ∈ glFnsC, f.name ≠ g.name by decide) f hf), big f hf]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun o => ?_, ?_, ?_⟩
  · exact fn Mpn.addFn (by simp [bigFnsC]) ▸ (addFn_specC hM.limb F).wrap hW
  · exact fn subFnC (by simp [bigFnsC]) ▸ (subFnC_spec hM.limb F).wrap hW
  · unfold cntRuntime bigRuntimeC
    rw [layer_none _ _ _ _ (by decide), layer_none _ _ _ _ (by decide)]; exact hC.bigMul
  · exact fn bigDivFnC (by simp [bigFnsC]) ▸ (divModFnC_case hT hT32 hC.div _ true F).wrap hW
  · exact fn bigModFnC (by simp [bigFnsC]) ▸ (divModFnC_case hT hT32 hC.div _ false F).wrap hW
  · exact fn eqFn (by simp [bigFnsC]) ▸ (eqFn_specC hC.cmp F).wrap hW
  · exact fn ltFn (by simp [bigFnsC]) ▸ (ltFn_specC hC.cmp F).wrap hW
  · exact fn leFn (by simp [bigFnsC]) ▸ (leFn_specC hC.cmp F).wrap hW
  · exact fn ofWordFnC (by simp [bigFnsC]) ▸ (ofWordFnC_spec hM.limb.alloc hM.limb.nat F).wrap hW
  · exact fn ovfMulFnC (by simp [bigFnsC]) ▸ (ovfMulFnC_spec hM hC.limbsMul F).wrap hW
  · exact fn powFnC (by simp [bigFnsC]) ▸ (powFnC_spec hM hC.bigMul hC.drop hC.dropSame F).wrap hW
  · exact fn shiftlFn (by simp [bigFnsC]) ▸ (shiftlFn_specC hM F).wrap hW
  · exact fn shiftrFnC (by simp [bigFnsC]) ▸ (shiftrFnC_spec hM F).wrap hW
  · have h := fn o.fn (by cases o <;> simp [bigFnsC, BitOp.fn])
    rw [o.fn_name] at h
    rw [h]
    exact (bitFn_specC hM o F).wrap hW
  · rw [show cntRuntime W T F K (sym "lean_nat_gcd") = W gcdFnC (runFuncCFG T (bigRuntimeC W T F K) F gcdFnC) from
      layer_mem W T F _ glFnsC_names (f := gcdFnC) (by simp [glFnsC])]
    refine (gcdFnC_spec ?_ ?_ ?_ ?_ F).wrap hW
    · exact big Mpn.addFn (by simp [bigFnsC]) ▸ (addFn_specC hM.limb F).wrap hW
    · exact big shiftlFn (by simp [bigFnsC]) ▸ (shiftlFn_specC hM F).wrap hW
    · exact big bigModFnC (by simp [bigFnsC]) ▸ (divModFnC_all hT hT32 hC.div _ false F).wrap hW
    · unfold bigRuntimeC; rw [layer_none _ _ _ _ (by decide)]; exact hC.drop
  · exact fn log2Fn (by simp [bigFnsC]) ▸ (log2Fn_specC hT hP hM hC.div.clz F).wrap hW

end PureVeir.Proof.Mpn.Cnt
