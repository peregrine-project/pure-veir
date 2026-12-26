module

public import PureVeir.Proof.PrimFixed
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Interpreter.Memory

/-!
# Specifications of the remaining 64-bit builtins

The builtin-specification development specified the `UInt64` builtins `add`, `mul`, `mod`, `shiftLeft`, `decEq`, `ofNat`,
`toNat` and the `USize` builtins `mul`, `sub`, `ofNat`, `toNat` (`PrimFixed.lean`). This file
specifies the other operations of the route's fixed-width fragment at 64 bits, on the functions
the emitter emits for them (`uintBody`, `PureVeir/Compiler/Emit.lean`): `sub`, `div`, `land`,
`lor`, `xor` (one LLVM binary operation, `uBinFn`; the division with the zero test of `uDivFn`,
so that `x / 0 = 0` as Lean defines it, instead of LLVM's undefined `udiv` by zero), `shiftRight`
(`urem` of the amount by 64, then `lshr`: `uShrFn`), `decLt`, `decLe` (`icmp ult`/`ule`,
`uCmpFn`), `complement` (`xor` with `2^64 - 1`: `uNotFn`), `neg` (`sub` from `0`: `uNegFn`), for
`UInt64`, and the same for `USize` under `System.Platform.numBits = 64`. Each specification is
`PrimFnSpec`: the function, run in VeIR's semantics on words related by `Rv` at `.u 64` to the
λpure arguments, returns the word of the λpure meaning (`Mono.uintOp`).
-/

@[expose] public section

set_option linter.unusedSimpArgs false

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The binary operations `and`, `or` -/

theorem hop_and (w : Nat) (x y : BitVec w) : binopSem "and" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat &&& y.toNat))) := by
  simp only [binopSem, LLVM.Int.and, Id.run]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left x.isLt)]

theorem hop_or (w : Nat) (x y : BitVec w) : binopSem "or" (LLVM.Int.val x) (LLVM.Int.val y) =
    some (.val (BitVec.ofNat w (x.toNat ||| y.toNat))) := by
  simp only [binopSem, LLVM.Int.or, Id.run, Bool.false_eq_true, false_and, ↓reduceIte]
  congr 2; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (Nat.or_lt_two_pow x.isLt y.isLt)]

/-! ## The shift `shiftRight` -/

/-- The function the emitter emits for `UIntN.shiftRight`. -/
def uShrFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.i w, .i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w), ("x1", .i w)],
        ops := #[.const "c2" (.i w) w, .binop "v3" "urem" (.i w) "x1" "c2",
          .binop "v4" "lshr" (.i w) "x0" "v3"],
        term := .ret ("v4", .i w) }] }

theorem uShr_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (hw : 0 < w) (hw' : w < 2 ^ w)
    (h0 : impurePrims false g = some (ofMono (Mono.u2 w fun a b => a >>> (b % w)))) :
    PrimFnSpec R T g [.u w, .u w] (.u w) (uShrFn name w) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, b, rfl, rfl⟩ := primRes_u2 h0 hres
  obtain ⟨x, y, rfl, rfl, rfl⟩ := rvList_u2 hrl
  have hwv : (BitVec.ofNat w w).toNat = w := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']
  have hne : BitVec.ofNat w w ≠ 0#w := fun h => by
    have := congrArg BitVec.toNat h; rw [hwv] at this; simp at this; omega
  have hub : (LLVM.Int.val (BitVec.ofNat w w)).isUnsignedDivisionUB = false := by
    simp [LLVM.Int.isUnsignedDivisionUB, hne]
  have hlt : ¬ (y % BitVec.ofNat w w ≥ BitVec.ofNat w w) := by
    intro h
    simp only [GE.ge, BitVec.le_def, BitVec.toNat_umod, hwv] at h
    have := Nat.mod_lt y.toNat hw; omega
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uShrFn name w)
        [RuntimeValue.int w (.val x), .int w (.val y)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val (x >>> (y % BitVec.ofNat w w)))]) := by
      simp [runFuncCFG, uShrFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, binopSem,
        LLVM.Int.urem, LLVM.Int.lshr, Id.run, hub, hne, hlt]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight, BitVec.toNat_umod, hwv]
    rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) x.isLt)]

/-! ## `complement` and `neg` -/

/-- The function the emitter emits for `UIntN.complement`: `xor` with `2^w - 1`. -/
def uNotFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w)],
        ops := #[.const "c1" (.i w) (2 ^ w - 1), .binop "v2" "xor" (.i w) "x0" "c1"],
        term := .ret ("v2", .i w) }] }

/-- The function the emitter emits for `UIntN.neg`: `sub` from `0`. -/
def uNegFn (name : String) (w : Nat) : MFunc :=
  { name := name, params := [.i w], ret := .i w,
    blocks := [
      { label := "entry", args := [("x0", .i w)],
        ops := #[.const "c1" (.i w) 0, .binop "v2" "sub" (.i w) "c1" "x0"],
        term := .ret ("v2", .i w) }] }

theorem ofInt_ones (w : Nat) : BitVec.ofInt w (2 ^ w - 1) = BitVec.allOnes w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_allOnes]
  have h2 : ((2:Int) ^ w) = ((2 ^ w : Nat) : Int) := by norm_cast
  rw [h2]
  have hp : 0 < 2 ^ w := Nat.two_pow_pos w
  generalize 2 ^ w = N at hp ⊢
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem uNot_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (h0 : impurePrims false g = some (ofMono (Mono.u1 w fun a => 2 ^ w - 1 - a))) :
    PrimFnSpec R T g [.u w] (.u w) (uNotFn name w) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨x, rfl, rfl⟩ := rvList_u1 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uNotFn name w) [RuntimeValue.int w (.val x)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val (x ^^^ BitVec.ofInt w (2 ^ w - 1)))]) := by
      simp [runFuncCFG, uNotFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, binopSem,
        LLVM.Int.xor, Id.run]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    have hx := x.isLt
    rw [ofInt_ones, BitVec.xor_allOnes, BitVec.toNat_not, Nat.mod_eq_of_lt (by omega)]

theorem uNeg_spec (R : RtCtx) (T : MTy → TypeAttr) {g : Name} (name : String) {w : Nat}
    (h0 : impurePrims false g = some (ofMono (Mono.u1 w fun a => 2 ^ w - a))) :
    PrimFnSpec R T g [.u w] (.u w) (uNegFn name w) := by
  intro _ call _ _ k m vs args v hinv hrl hres
  obtain ⟨a, rfl, rfl⟩ := primRes_u1 h0 hres
  obtain ⟨x, rfl, rfl⟩ := rvList_u1 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    have hrun : runFuncCFG T call (k + 1) (uNegFn name w) [RuntimeValue.int w (.val x)].toArray m =
        .ok (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth,
          #[.int w (.val (BitVec.ofNat w 0 - x))]) := by
      simp [runFuncCFG, uNegFn, bindArgs, runFrom, execOps, execOp, Regs.int, Regs.set, binopSem,
        LLVM.Int.sub, Id.run]
    rw [hrun]
    refine .inr ⟨_, rfl, prim_post hinv fun m' => ⟨rfl, ?_⟩⟩
    simp [BitVec.toNat_sub]

/-! ## Instances: `UInt64` -/

theorem u64sub_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.sub [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.sub)) 64 "sub") :=
  uBin_spec R T _ (f := fun a b => a + (2 ^ 64 - b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_sub 64)

theorem u64div_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.div [.u 64, .u 64] (.u 64) (uDivFn (mangle (nameStr ``UInt64.div)) 64 true) :=
  uDiv_spec R T _ true (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u64land_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.land [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.land)) 64 "and") :=
  uBin_spec R T _ (f := (· &&& ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_and 64)

theorem u64lor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.lor [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.lor)) 64 "or") :=
  uBin_spec R T _ (f := (· ||| ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_or 64)

theorem u64xor_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.xor [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``UInt64.xor)) 64 "xor") :=
  uBin_spec R T _ (f := (· ^^^ ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) (hop_xor 64)

theorem u64shiftRight_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.shiftRight [.u 64, .u 64] (.u 64) (uShrFn (mangle (nameStr ``UInt64.shiftRight)) 64) :=
  uShr_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u64decLt_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.decLt [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``UInt64.decLt)) 64 6) :=
  uCmp_spec R T _ (pr := .ult) rfl (f := fun a b => decide (a < b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ult]

theorem u64decLe_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.decLe [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``UInt64.decLe)) 64 7) :=
  uCmp_spec R T _ (pr := .ule) rfl (f := fun a b => decide (a ≤ b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ule]

theorem u64complement_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.complement [.u 64] (.u 64) (uNotFn (mangle (nameStr ``UInt64.complement)) 64) :=
  uNot_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

theorem u64neg_spec (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``UInt64.neg [.u 64] (.u 64) (uNegFn (mangle (nameStr ``UInt64.neg)) 64) :=
  uNeg_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp]))

/-! ## Instances: `USize`, on a 64-bit platform -/

theorem usizeAdd_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.add [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.add)) 64 "add") :=
  uBin_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_add 64)

theorem usizeDiv_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.div [.u 64, .u 64] (.u 64) (uDivFn (mangle (nameStr ``USize.div)) 64 true) :=
  uDiv_spec R T _ true (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

theorem usizeMod_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.mod [.u 64, .u 64] (.u 64) (uDivFn (mangle (nameStr ``USize.mod)) 64 false) :=
  uDiv_spec R T _ false (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

theorem usizeLand_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.land [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.land)) 64 "and") :=
  uBin_spec R T _ (f := (· &&& ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_and 64)

theorem usizeLor_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.lor [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.lor)) 64 "or") :=
  uBin_spec R T _ (f := (· ||| ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_or 64)

theorem usizeXor_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.xor [.u 64, .u 64] (.u 64) (uBinFn (mangle (nameStr ``USize.xor)) 64 "xor") :=
  uBin_spec R T _ (f := (· ^^^ ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) (hop_xor 64)

theorem usizeShiftLeft_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.shiftLeft [.u 64, .u 64] (.u 64) (uShlFn (mangle (nameStr ``USize.shiftLeft)) 64) :=
  uShl_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

theorem usizeShiftRight_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.shiftRight [.u 64, .u 64] (.u 64) (uShrFn (mangle (nameStr ``USize.shiftRight)) 64) :=
  uShr_spec R T _ (by decide) (by decide) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

theorem usizeDecEq_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.decEq [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``USize.decEq)) 64 0) :=
  uCmp_spec R T _ (pr := .eq) rfl (f := (· == ·)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) fun x y => by
    simp only [LLVM.IntPred.eval]
    by_cases h : x = y
    · subst h; simp
    · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
      rw [beq_false_of_ne h, beq_false_of_ne this]

theorem usizeDecLt_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.decLt [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``USize.decLt)) 64 6) :=
  uCmp_spec R T _ (pr := .ult) rfl (f := fun a b => decide (a < b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ult]

theorem usizeDecLe_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.decLe [.u 64, .u 64] (.u 8) (uCmpFn (mangle (nameStr ``USize.decLe)) 64 7) :=
  uCmp_spec R T _ (pr := .ule) rfl (f := fun a b => decide (a ≤ b)) (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb])) fun x y => by
    simp [LLVM.IntPred.eval, BitVec.ule]

theorem usizeComplement_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.complement [.u 64] (.u 64) (uNotFn (mangle (nameStr ``USize.complement)) 64) :=
  uNot_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

theorem usizeNeg_spec (hnb : System.Platform.numBits = 64) (R : RtCtx) (T : MTy → TypeAttr) :
    PrimFnSpec R T ``USize.neg [.u 64] (.u 64) (uNegFn (mangle (nameStr ``USize.neg)) 64) :=
  uNeg_spec R T _ (impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp, hnb]))

end PureVeir.Proof
