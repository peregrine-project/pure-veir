import PureVeir.Proof.PrimShl

/-!
# The emitter's functions for linked primitives

An entry of `natCalls` is emitted as one function: the call of its symbol on all its arguments, with a short way before it
for `Nat.shiftLeft`. The function
`compileBuiltin` emits for entries with one, two, three and five arguments is checked in the kernel, as
`PureVeirTest/FUIntEmit.lean` does for the fixed-width builtins.
-/

open Lean PureVeir PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace PureVeirTest.NatCallEmit

/-- A program without declarations or primitives. -/
def P0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

/-- The call of the entry point `g` on the arguments `xs`, with the result `v`. -/
def callN (name g : String) (xs : List String) (v : String) : MFunc :=
  { name := name, params := xs.map fun _ => .ptr, ret := .ptr,
    blocks := [
      { label := "entry", args := xs.map (·, .ptr),
        ops := #[.call v .ptr g (xs.map (·, .ptr))],
        term := .ret (v, .ptr) }] }

theorem emit_Nat_log2 : (compileBuiltin P0 ``Nat.log2).toOption =
    some (callN (mangle (nameStr ``Nat.log2)) "lean_nat_log2" ["x0"] "v1") := by decide +kernel

theorem emit_Nat_gcd : (compileBuiltin P0 ``Nat.gcd).toOption =
    some (callN (mangle (nameStr ``Nat.gcd)) "lean_nat_gcd" ["x0", "x1"] "v2") := by decide +kernel

/-- `Nat.shiftLeft` keeps its short way. -/
theorem emit_Nat_shiftLeft : (compileBuiltin P0 ``Nat.shiftLeft).toOption =
    some (shlFn (mangle (nameStr ``Nat.shiftLeft))) := by decide +kernel

theorem emit_subShift : (compileBuiltin P0 `Prim.subShift).toOption =
    some (callN (mangle (nameStr `Prim.subShift)) "prim_sub_shift" ["x0", "x1", "x2"] "v3") := by decide +kernel

theorem emit_subMulAddShift : (compileBuiltin P0 `Prim.subMulAddShift).toOption =
    some (callN (mangle (nameStr `Prim.subMulAddShift)) "prim_sub_mul_add_shift" ["x0", "x1", "x2", "x3", "x4"]
      "v5") := by decide +kernel

theorem sig_Nat_gcd : builtinSig ``Nat.gcd = some ([.obj, .obj], .obj) := rfl

theorem sig_Nat_log2 : builtinSig ``Nat.log2 = some ([.obj], .obj) := rfl

theorem sig_subShift : builtinSig `Prim.subShift = some ([.obj, .obj, .obj], .obj) := rfl

theorem sig_subMulAddShift : builtinSig `Prim.subMulAddShift = some ([.obj, .obj, .obj, .obj, .obj], .obj) := rfl

/-- The meaning of the entries: no two arguments can be exchanged. -/
example : (natCall? `Prim.subShift).map (·.f [100, 4, 5]) = some 3 := rfl
example : (natCall? `Prim.subMulAddShift).map (·.f [20, 7, 5, 3, 2]) = some 17 := rfl

end PureVeirTest.NatCallEmit
