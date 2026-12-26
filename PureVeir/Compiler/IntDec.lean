module

public import PureVeir.Compiler.Emit

/-!
# The emitted functions of the `Decidable` `Int` builtins (`intEq`)

Pass B (lean-to-lambdabox) calls `Int.decEq`, `Int.decLt`, `Int.decLe` and `Int.decNonneg` as
builtins whose result is its `Decidable` object: the constructor object `Decidable.intro □ b □`
of three fields (constructor `0`), whose first and third fields are pass B's `□`, the closure of
its box function without captured arguments, and whose second field is the `Bool` `b`, a box
(`lean_box 0`, `lean_box 1`). The runtime's entry points (`lean_int_dec_eq`, …, `lean.h`) return
a C `bool`. `realFn` cannot serve them (`realCall?` refuses them); `realDecFn` calls the entry
point and builds pass B's object:

* the box of the `bool` (`coerce` from `u8` to an object: `zext`, `shl 1`, `or 1`, `inttoptr`);
* the closure of the box function `bs` (of arity `bar`) without captured arguments, as the
  emitter's `let x := pap f []` allocates it (`allocPap`);
* the constructor object of three fields, as `let x := ctor i ys` allocates it (`allocCtor`).

`realDecCall?` lists the four entries (the arity of the λpure builtin, the indices of the
arguments the entry point takes, the entry point). Counterpart: Lean's own C back end calls the
entry points and uses the `uint8_t` as the `Decidable` value (its `Decidable` is a scalar); none
in CertiRocq or CompCert.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean

/-- The `Decidable` `Int` builtins: arity, the arguments the entry point takes, the entry point
    (`lean.h`, a C `bool` result). -/
def realDecCall? : Name → Option (Nat × List Nat × String)
  | ``Int.decEq => some (2, [0, 1], "lean_int_dec_eq")
  | ``Int.decLt => some (2, [0, 1], "lean_int_dec_lt")
  | ``Int.decLe => some (2, [0, 1], "lean_int_dec_le")
  | ``Int.decNonneg => some (1, [0], "lean_int_dec_nonneg")
  | _ => none

/-- The box of the entry point's `bool` `r`: `inttoptr ((zext r) << 1 | 1)`. -/
def decBoxOps : List MOp :=
  [.cast "z" "zext" (.i 8) (.i 64) "r", .const "one" (.i 64) 1,
   .binop "s" "shl" (.i 64) "z" "one", .binop "o" "or" (.i 64) "s" "one",
   .cast "b" "inttoptr" (.i 64) .ptr "o"]

/-- The closure of the box function `bs` (arity `bar`) without captured arguments, at `f`. -/
def decCloOps (bs : String) (bar : Nat) : List MOp :=
  [.const "n1" (.i 64) (cloObjOff 0), .call "f" .ptr "pg_alloc" [("n1", .i 64)],
   .const "h1" (.i 64) (headerWord cloTag 0), .store "h1" (.i 64) "f",
   .addressof "fp" bs, .gep "f8" "f" cloFunOff, .store "fp" .ptr "f8",
   .const "ar" (.i 16) bar, .gep "f16" "f" cloArityOff, .store "ar" (.i 16) "f16",
   .const "nf" (.i 16) 0, .gep "f18" "f" cloNumFixedOff, .store "nf" (.i 16) "f18"]

/-- The `Decidable` object `ctor 0 [f, b, f]` at `d`. -/
def decObjOps : List MOp :=
  [.const "n2" (.i 64) (ctorBytes 3 0 0), .call "d" .ptr "pg_alloc" [("n2", .i 64)],
   .const "h2" (.i 64) (headerWord 0 3), .store "h2" (.i 64) "d",
   .gep "d8" "d" (ctorObjOff 0), .store "f" .ptr "d8",
   .gep "d16" "d" (ctorObjOff 1), .store "b" .ptr "d16",
   .gep "d24" "d" (ctorObjOff 2), .store "f" .ptr "d24"]

/-- **The emitted function of a `Decidable` `Int` builtin**: the call of the entry point `g` on
    the arguments at the indices `sel` of the `ar` parameters, then pass B's `Decidable` object of
    its `bool`, with the closure of the box function `bs` of arity `bar` as its `□` fields. -/
def realDecFn (name : String) (ar : Nat) (sel : List Nat) (g bs : String) (bar : Nat) : MFunc :=
  { name := name, params := List.replicate ar .ptr, ret := .ptr,
    blocks := [
      { label := "entry", args := (List.range ar).map fun k => (realArgName k, MTy.ptr),
        ops := (MOp.call "r" (.i 8) g (sel.map fun k => (realArgName k, MTy.ptr)) ::
          (decBoxOps ++ decCloOps bs bar ++ decObjOps)).toArray,
        term := .ret ("d", .ptr) }] }

end PureVeir.Compiler
