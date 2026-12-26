import PureVeir.Proof.PrimCall

/-!
# The emitter's functions for `Nat.gcd` and `Nat.log2`

`Nat.gcd` is a builtin of `natCallFn?` (one call of `lean_nat_gcd` on both arguments, `callFn`),
`Nat.log2` one of `natCall1Fn?` (one call of `lean_nat_log2` on its argument). The function
`compileBuiltin` emits for each is checked in the kernel, as `PureVeirTest/FUIntEmit.lean` does
for the fixed-width builtins.
-/

open Lean PureVeir.Compiler PureVeir.Proof PureVeir.Impure

namespace PureVeirTest.NatCallEmit

/-- A program without declarations or primitives. -/
def P0 : IProg := { decl? := fun _ => none, prim? := fun _ => none }

/-- The function of a builtin of `natCall1Fn?`: the call of the entry point `g` on the argument. -/
def call1Fn (name g : String) : MFunc :=
  { name := name, params := [.ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .ptr)],
        ops := #[.call "v1" .ptr g [("x0", .ptr)]],
        term := .ret ("v1", .ptr) }] }

theorem emit_Nat_gcd :
    (compileBuiltin P0 ``Nat.gcd).toOption = some (callFn (mangle (nameStr ``Nat.gcd)) "lean_nat_gcd") := by
  decide +kernel

theorem emit_Nat_log2 :
    (compileBuiltin P0 ``Nat.log2).toOption =
      some (call1Fn (mangle (nameStr ``Nat.log2)) "lean_nat_log2") := by
  decide +kernel

theorem sig_Nat_gcd : builtinSig ``Nat.gcd = some ([.obj, .obj], .obj) := rfl

theorem sig_Nat_log2 : builtinSig ``Nat.log2 = some ([.obj], .obj) := rfl

end PureVeirTest.NatCallEmit
