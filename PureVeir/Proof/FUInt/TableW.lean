module

public import PureVeir.Proof.FUInt.SpecW

/-!
# The emitted functions of the specified 8-, 16- and 32-bit builtins

`primLitW g` is the function the emitter emits for each builtin specified in `SpecW.lean`
(`PureVeirTest/FUIntEmit.lean` checks in the kernel that `compileBuiltin` emits it), `wPrims` their
names, and `primSpecsW` their specifications at the signature of `builtinSig`, in the form of
`primSpecs` (`PrimTable.lean`), whose table `primLitU` lists these arms.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The emitted function of each builtin of `SpecW.lean`. -/
def primLitW : Name → Option MFunc
  | ``UInt8.mod => some (uDivFn (mangle (nameStr ``UInt8.mod)) 8 false)
  | ``UInt8.land => some (uBinFn (mangle (nameStr ``UInt8.land)) 8 "and")
  | ``UInt8.lor => some (uBinFn (mangle (nameStr ``UInt8.lor)) 8 "or")
  | ``UInt8.shiftLeft => some (uShlFn (mangle (nameStr ``UInt8.shiftLeft)) 8)
  | ``UInt8.shiftRight => some (uShrFn (mangle (nameStr ``UInt8.shiftRight)) 8)
  | ``UInt8.complement => some (uNotFn (mangle (nameStr ``UInt8.complement)) 8)
  | ``UInt8.neg => some (uNegFn (mangle (nameStr ``UInt8.neg)) 8)
  | ``UInt8.decEq => some (uCmpFn (mangle (nameStr ``UInt8.decEq)) 8 0)
  | ``UInt8.decLt => some (uCmpFn (mangle (nameStr ``UInt8.decLt)) 8 6)
  | ``UInt8.decLe => some (uCmpFn (mangle (nameStr ``UInt8.decLe)) 8 7)
  | ``UInt16.sub => some (uBinFn (mangle (nameStr ``UInt16.sub)) 16 "sub")
  | ``UInt16.mul => some (uBinFn (mangle (nameStr ``UInt16.mul)) 16 "mul")
  | ``UInt16.div => some (uDivFn (mangle (nameStr ``UInt16.div)) 16 true)
  | ``UInt16.xor => some (uBinFn (mangle (nameStr ``UInt16.xor)) 16 "xor")
  | ``UInt16.mod => some (uDivFn (mangle (nameStr ``UInt16.mod)) 16 false)
  | ``UInt16.land => some (uBinFn (mangle (nameStr ``UInt16.land)) 16 "and")
  | ``UInt16.lor => some (uBinFn (mangle (nameStr ``UInt16.lor)) 16 "or")
  | ``UInt16.shiftLeft => some (uShlFn (mangle (nameStr ``UInt16.shiftLeft)) 16)
  | ``UInt16.shiftRight => some (uShrFn (mangle (nameStr ``UInt16.shiftRight)) 16)
  | ``UInt16.complement => some (uNotFn (mangle (nameStr ``UInt16.complement)) 16)
  | ``UInt16.neg => some (uNegFn (mangle (nameStr ``UInt16.neg)) 16)
  | ``UInt16.decEq => some (uCmpFn (mangle (nameStr ``UInt16.decEq)) 16 0)
  | ``UInt16.decLt => some (uCmpFn (mangle (nameStr ``UInt16.decLt)) 16 6)
  | ``UInt16.decLe => some (uCmpFn (mangle (nameStr ``UInt16.decLe)) 16 7)
  | ``UInt32.sub => some (uBinFn (mangle (nameStr ``UInt32.sub)) 32 "sub")
  | ``UInt32.mul => some (uBinFn (mangle (nameStr ``UInt32.mul)) 32 "mul")
  | ``UInt32.div => some (uDivFn (mangle (nameStr ``UInt32.div)) 32 true)
  | ``UInt32.xor => some (uBinFn (mangle (nameStr ``UInt32.xor)) 32 "xor")
  | ``UInt32.mod => some (uDivFn (mangle (nameStr ``UInt32.mod)) 32 false)
  | ``UInt32.land => some (uBinFn (mangle (nameStr ``UInt32.land)) 32 "and")
  | ``UInt32.lor => some (uBinFn (mangle (nameStr ``UInt32.lor)) 32 "or")
  | ``UInt32.shiftLeft => some (uShlFn (mangle (nameStr ``UInt32.shiftLeft)) 32)
  | ``UInt32.shiftRight => some (uShrFn (mangle (nameStr ``UInt32.shiftRight)) 32)
  | ``UInt32.complement => some (uNotFn (mangle (nameStr ``UInt32.complement)) 32)
  | ``UInt32.neg => some (uNegFn (mangle (nameStr ``UInt32.neg)) 32)
  | ``UInt32.decEq => some (uCmpFn (mangle (nameStr ``UInt32.decEq)) 32 0)
  | ``UInt32.decLe => some (uCmpFn (mangle (nameStr ``UInt32.decLe)) 32 7)
  | _ => none

/-- The names of the builtins of `primLitW`. -/
def wPrims : List Name := [``UInt8.mod, ``UInt8.land, ``UInt8.lor, ``UInt8.shiftLeft, ``UInt8.shiftRight, ``UInt8.complement, ``UInt8.neg, ``UInt8.decEq, ``UInt8.decLt, ``UInt8.decLe, ``UInt16.sub, ``UInt16.mul, ``UInt16.div, ``UInt16.xor, ``UInt16.mod, ``UInt16.land, ``UInt16.lor, ``UInt16.shiftLeft, ``UInt16.shiftRight, ``UInt16.complement, ``UInt16.neg, ``UInt16.decEq, ``UInt16.decLt, ``UInt16.decLe, ``UInt32.sub, ``UInt32.mul, ``UInt32.div, ``UInt32.xor, ``UInt32.mod, ``UInt32.land, ``UInt32.lor, ``UInt32.shiftLeft, ``UInt32.shiftRight, ``UInt32.complement, ``UInt32.neg, ``UInt32.decEq, ``UInt32.decLe]

theorem primLitW_name {g : Name} {fn : MFunc} (h : primLitW g = some fn) :
    fn.name = mangle (nameStr g) := by
  unfold primLitW at h
  split at h <;> (try cases h) <;> rfl

theorem primLitW_mem {g : Name} {fn : MFunc} (h : primLitW g = some fn) : g ∈ wPrims := by
  unfold primLitW at h
  split at h <;> first | (cases h; done) | simp [wPrims]

/-- The specification of each builtin of `primLitW`, at the signature of `builtinSig`. -/
theorem primSpecsW : ∀ g fn, primLitW g = some fn → ∃ ps' rt, builtinSig g = some (ps', rt) ∧
    fn.name = mangle (nameStr g) ∧ fn.ret = rt.mty ∧ ∀ R T, PrimFnSpec R T g ps' rt fn := by
  intro g fn h
  unfold primLitW at h
  split at h <;> (try cases h)
  · exact ⟨_, _, rfl, rfl, rfl, u8mod_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8land_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8lor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8shiftLeft_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8shiftRight_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8complement_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8neg_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8decEq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8decLt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u8decLe_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16sub_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16mul_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16div_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16xor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16mod_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16land_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16lor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16shiftLeft_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16shiftRight_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16complement_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16neg_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16decEq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16decLt_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u16decLe_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32sub_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32mul_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32div_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32xor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32mod_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32land_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32lor_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32shiftLeft_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32shiftRight_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32complement_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32neg_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32decEq_spec⟩
  · exact ⟨_, _, rfl, rfl, rfl, u32decLe_spec⟩

end PureVeir.Proof
