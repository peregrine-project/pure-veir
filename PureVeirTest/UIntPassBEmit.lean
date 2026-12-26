import PureVeir.Proof.PrimTable
import PureVeir.Compiler.Emit

/-!
# The emitted 64-bit builtins are the functions of `primLit` (kernel)

For each builtin added to `specPrims` by the 64-bit builtin development (`PureVeir/Proof/UIntPassB/Spec64.lean`),
the function the emitter emits (`compileBuiltin`) is the function `primLit` specifies, as
`PureVeirTest/PrimNonVacuity.lean` checks for the builtin-specification builtins.
-/

open Lean PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace PureVeirTest.UIntPassBEmit

/-- A program without declarations or builtins. -/
def P0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

theorem emit_u64sub : (compileBuiltin P0 ``UInt64.sub).toOption = primLit ``UInt64.sub := by
  decide +kernel
theorem emit_u64div : (compileBuiltin P0 ``UInt64.div).toOption = primLit ``UInt64.div := by
  decide +kernel
theorem emit_u64land : (compileBuiltin P0 ``UInt64.land).toOption = primLit ``UInt64.land := by
  decide +kernel
theorem emit_u64lor : (compileBuiltin P0 ``UInt64.lor).toOption = primLit ``UInt64.lor := by
  decide +kernel
theorem emit_u64xor : (compileBuiltin P0 ``UInt64.xor).toOption = primLit ``UInt64.xor := by
  decide +kernel
theorem emit_u64shiftRight : (compileBuiltin P0 ``UInt64.shiftRight).toOption = primLit ``UInt64.shiftRight := by
  decide +kernel
theorem emit_u64decLt : (compileBuiltin P0 ``UInt64.decLt).toOption = primLit ``UInt64.decLt := by
  decide +kernel
theorem emit_u64decLe : (compileBuiltin P0 ``UInt64.decLe).toOption = primLit ``UInt64.decLe := by
  decide +kernel
theorem emit_u64complement : (compileBuiltin P0 ``UInt64.complement).toOption = primLit ``UInt64.complement := by
  decide +kernel
theorem emit_u64neg : (compileBuiltin P0 ``UInt64.neg).toOption = primLit ``UInt64.neg := by
  decide +kernel
theorem emit_usizeadd : (compileBuiltin P0 ``USize.add).toOption = primLit ``USize.add := by
  decide +kernel
theorem emit_usizediv : (compileBuiltin P0 ``USize.div).toOption = primLit ``USize.div := by
  decide +kernel
theorem emit_usizemod : (compileBuiltin P0 ``USize.mod).toOption = primLit ``USize.mod := by
  decide +kernel
theorem emit_usizeland : (compileBuiltin P0 ``USize.land).toOption = primLit ``USize.land := by
  decide +kernel
theorem emit_usizelor : (compileBuiltin P0 ``USize.lor).toOption = primLit ``USize.lor := by
  decide +kernel
theorem emit_usizexor : (compileBuiltin P0 ``USize.xor).toOption = primLit ``USize.xor := by
  decide +kernel
theorem emit_usizeshiftLeft : (compileBuiltin P0 ``USize.shiftLeft).toOption = primLit ``USize.shiftLeft := by
  decide +kernel
theorem emit_usizeshiftRight : (compileBuiltin P0 ``USize.shiftRight).toOption = primLit ``USize.shiftRight := by
  decide +kernel
theorem emit_usizedecEq : (compileBuiltin P0 ``USize.decEq).toOption = primLit ``USize.decEq := by
  decide +kernel
theorem emit_usizedecLt : (compileBuiltin P0 ``USize.decLt).toOption = primLit ``USize.decLt := by
  decide +kernel
theorem emit_usizedecLe : (compileBuiltin P0 ``USize.decLe).toOption = primLit ``USize.decLe := by
  decide +kernel
theorem emit_usizecomplement : (compileBuiltin P0 ``USize.complement).toOption = primLit ``USize.complement := by
  decide +kernel
theorem emit_usizeneg : (compileBuiltin P0 ``USize.neg).toOption = primLit ``USize.neg := by
  decide +kernel

end PureVeirTest.UIntPassBEmit
