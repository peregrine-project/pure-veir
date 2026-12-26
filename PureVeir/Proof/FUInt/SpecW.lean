module

public import PureVeir.Proof.UIntPassB.Spec64
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Specifications of the `UInt8`, `UInt16` and `UInt32` builtins

The builtin-specification development specified, of the fixed-width builtins at widths 8, 16 and 32, `UInt8.add`, `sub`,
`mul`, `xor`, `div`, `UInt16.add`, `UInt32.add`, `UInt32.decLt` and `ofNat`, `toNat` of the three
types (`PrimFixed.lean`). This file specifies the other operations of the route's fixed-width
fragment at these widths, on the functions the emitter emits for them (`uintBody`,
`PureVeir/Compiler/Emit.lean`), as the 64-bit builtin `Spec64.lean` does at 64 bits: each is an instance
of the width-generic lemma of its operation family (`uBin_spec`, `uDiv_spec`, `uShl_spec`,
`uShr_spec`, `uNot_spec`, `uNeg_spec`, `uCmp_spec`), at the width of the type. Each specification
is `PrimFnSpec`: the function, run in VeIR's semantics on words related by `Rv` at `.u w` to the
λpure arguments, returns the word of the λpure meaning (`Mono.uintOp`).

The table of their emitted functions is `primLitW` (`TableW.lean`), whose arms `primLitU` lists;
their names are in `specPrims`. The λpure-side wrappers of these types in lean-to-lambdabox are
the narrow builtins of the compiler's repository.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem u8mod_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.mod [.u 8, .u 8] (.u 8) (uDivFn (mangle (nameStr ``UInt8.mod)) 8 false) :=
  uDiv_spec R T _ false (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u8land_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.land [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.land)) 8 "and") :=
  uBin_spec R T _ (f := (· &&& ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_and 8)

theorem u8lor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.lor [.u 8, .u 8] (.u 8) (uBinFn (mangle (nameStr ``UInt8.lor)) 8 "or") :=
  uBin_spec R T _ (f := (· ||| ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_or 8)

theorem u8shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.shiftLeft [.u 8, .u 8] (.u 8) (uShlFn (mangle (nameStr ``UInt8.shiftLeft)) 8) :=
  uShl_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u8shiftRight_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.shiftRight [.u 8, .u 8] (.u 8) (uShrFn (mangle (nameStr ``UInt8.shiftRight)) 8) :=
  uShr_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u8complement_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.complement [.u 8] (.u 8) (uNotFn (mangle (nameStr ``UInt8.complement)) 8) :=
  uNot_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u8neg_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.neg [.u 8] (.u 8) (uNegFn (mangle (nameStr ``UInt8.neg)) 8) :=
  uNeg_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u8decEq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.decEq [.u 8, .u 8] (.u 8) (uCmpFn (mangle (nameStr ``UInt8.decEq)) 8 0) :=
  uCmp_spec R T _ (pr := .eq) rfl (f := (· == ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp only [LLVM.IntPred.eval]
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [beq_false_of_ne h, beq_false_of_ne this]

theorem u8decLt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.decLt [.u 8, .u 8] (.u 8) (uCmpFn (mangle (nameStr ``UInt8.decLt)) 8 6) :=
  uCmp_spec R T _ (pr := .ult) rfl (f := fun a b => decide (a < b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ult]

theorem u8decLe_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt8.decLe [.u 8, .u 8] (.u 8) (uCmpFn (mangle (nameStr ``UInt8.decLe)) 8 7) :=
  uCmp_spec R T _ (pr := .ule) rfl (f := fun a b => decide (a ≤ b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ule]

theorem u16sub_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.sub [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.sub)) 16 "sub") :=
  uBin_spec R T _ (f := fun a b => a + (2 ^ 16 - b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_sub 16)

theorem u16mul_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.mul [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.mul)) 16 "mul") :=
  uBin_spec R T _ (f := (· * ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_mul 16)

theorem u16div_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.div [.u 16, .u 16] (.u 16) (uDivFn (mangle (nameStr ``UInt16.div)) 16 true) :=
  uDiv_spec R T _ true (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16xor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.xor [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.xor)) 16 "xor") :=
  uBin_spec R T _ (f := (· ^^^ ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_xor 16)

theorem u16mod_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.mod [.u 16, .u 16] (.u 16) (uDivFn (mangle (nameStr ``UInt16.mod)) 16 false) :=
  uDiv_spec R T _ false (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16land_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.land [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.land)) 16 "and") :=
  uBin_spec R T _ (f := (· &&& ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_and 16)

theorem u16lor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.lor [.u 16, .u 16] (.u 16) (uBinFn (mangle (nameStr ``UInt16.lor)) 16 "or") :=
  uBin_spec R T _ (f := (· ||| ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_or 16)

theorem u16shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.shiftLeft [.u 16, .u 16] (.u 16) (uShlFn (mangle (nameStr ``UInt16.shiftLeft)) 16) :=
  uShl_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16shiftRight_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.shiftRight [.u 16, .u 16] (.u 16) (uShrFn (mangle (nameStr ``UInt16.shiftRight)) 16) :=
  uShr_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16complement_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.complement [.u 16] (.u 16) (uNotFn (mangle (nameStr ``UInt16.complement)) 16) :=
  uNot_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16neg_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.neg [.u 16] (.u 16) (uNegFn (mangle (nameStr ``UInt16.neg)) 16) :=
  uNeg_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u16decEq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.decEq [.u 16, .u 16] (.u 8) (uCmpFn (mangle (nameStr ``UInt16.decEq)) 16 0) :=
  uCmp_spec R T _ (pr := .eq) rfl (f := (· == ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp only [LLVM.IntPred.eval]
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [beq_false_of_ne h, beq_false_of_ne this]

theorem u16decLt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.decLt [.u 16, .u 16] (.u 8) (uCmpFn (mangle (nameStr ``UInt16.decLt)) 16 6) :=
  uCmp_spec R T _ (pr := .ult) rfl (f := fun a b => decide (a < b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ult]

theorem u16decLe_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt16.decLe [.u 16, .u 16] (.u 8) (uCmpFn (mangle (nameStr ``UInt16.decLe)) 16 7) :=
  uCmp_spec R T _ (pr := .ule) rfl (f := fun a b => decide (a ≤ b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ule]

theorem u32sub_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.sub [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.sub)) 32 "sub") :=
  uBin_spec R T _ (f := fun a b => a + (2 ^ 32 - b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_sub 32)

theorem u32mul_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.mul [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.mul)) 32 "mul") :=
  uBin_spec R T _ (f := (· * ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_mul 32)

theorem u32div_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.div [.u 32, .u 32] (.u 32) (uDivFn (mangle (nameStr ``UInt32.div)) 32 true) :=
  uDiv_spec R T _ true (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32xor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.xor [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.xor)) 32 "xor") :=
  uBin_spec R T _ (f := (· ^^^ ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_xor 32)

theorem u32mod_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.mod [.u 32, .u 32] (.u 32) (uDivFn (mangle (nameStr ``UInt32.mod)) 32 false) :=
  uDiv_spec R T _ false (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32land_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.land [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.land)) 32 "and") :=
  uBin_spec R T _ (f := (· &&& ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_and 32)

theorem u32lor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.lor [.u 32, .u 32] (.u 32) (uBinFn (mangle (nameStr ``UInt32.lor)) 32 "or") :=
  uBin_spec R T _ (f := (· ||| ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_or 32)

theorem u32shiftLeft_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.shiftLeft [.u 32, .u 32] (.u 32) (uShlFn (mangle (nameStr ``UInt32.shiftLeft)) 32) :=
  uShl_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32shiftRight_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.shiftRight [.u 32, .u 32] (.u 32) (uShrFn (mangle (nameStr ``UInt32.shiftRight)) 32) :=
  uShr_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32complement_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.complement [.u 32] (.u 32) (uNotFn (mangle (nameStr ``UInt32.complement)) 32) :=
  uNot_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32neg_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.neg [.u 32] (.u 32) (uNegFn (mangle (nameStr ``UInt32.neg)) 32) :=
  uNeg_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u32decEq_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.decEq [.u 32, .u 32] (.u 8) (uCmpFn (mangle (nameStr ``UInt32.decEq)) 32 0) :=
  uCmp_spec R T _ (pr := .eq) rfl (f := (· == ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp only [LLVM.IntPred.eval]
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [beq_false_of_ne h, beq_false_of_ne this]

theorem u32decLe_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt32.decLe [.u 32, .u 32] (.u 8) (uCmpFn (mangle (nameStr ``UInt32.decLe)) 32 7) :=
  uCmp_spec R T _ (pr := .ule) rfl (f := fun a b => decide (a ≤ b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ule]

end PureVeir.Proof
