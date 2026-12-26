module

public import PureVeir.Compiler.Emit

/-!
# `Nat` builtins on the tagged words

A number `n < 2^63` is the word `2n+1`. The functions that `compileBuiltin` emits for `Nat.sub`,
`Nat.add` and the comparisons shift both words right, compute, shift left and set the low bit. The
functions here compute on the words `A = 2a+1`, `B = 2b+1`:

* `Nat.sub`: `A < B ? 1 : A - B + 1`; for `B = 3` (the number 1) `A = 1 ? 1 : A - 2`. The second
  form is there for the predecessor in a branch where `a = 0` was tested before: that test is
  `A = 1` too (`cmpFnT`), so LLVM can drop the clamp without a fact about successors from the
  emitter;
* `Nat.add`: `(A - 1) + B`, with a carry exactly when `a + b ≥ 2^63` (then the call of the runtime
  as before, on the untagged sum);
* comparisons: the same predicate on `A` and `B`;
* `Nat.pred`: `A = 1 ? 1 : A - 2`.

The test that both arguments are small and the call of the runtime for the other case are those of
`compileBuiltin`. `natTag` replaces the functions of a module by name, as `compileProg` leaves them:
a flag of the route, and no change of `compileProg` itself.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean

/-- The first block of a binary builtin (that of `compileBuiltin`): are both arguments boxes? -/
def tagEntry2 : MBlock :=
  { label := "entry", args := [("x0", .ptr), ("x1", .ptr)],
    ops := #[.cast "v2" "ptrtoint" .ptr (.i 64) "x0",
             .cast "v3" "ptrtoint" .ptr (.i 64) "x1",
             .const "c4" (.i 64) 1,
             .binop "v5" "and" (.i 64) "v2" "v3",
             .binop "v6" "and" (.i 64) "v5" "c4",
             .icmp "v7" 0 (.i 64) "v6" "c4"],
    term := .condBr "v7" "small" [] "big" [] }

/-- The slow path of a binary builtin (that of `compileBuiltin`): the runtime's entry point `g`. -/
def tagBig2 (rty : MTy) (g : String) : MBlock :=
  { label := "big", args := [], ops := #[.call "v8" rty g [("x0", .ptr), ("x1", .ptr)]],
    term := .ret ("v8", rty) }

/-- The last block: the word `n` as a pointer. -/
def tagBox (r : String) : MBlock :=
  { label := "box", args := [("n", .i 64)],
    ops := #[.cast r "inttoptr" (.i 64) .ptr "n"], term := .ret (r, .ptr) }

/-- A comparison: the predicate `pred` on the words. -/
def cmpFnT (name : String) (pred : Nat) (g : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .i 8,
    blocks := [tagEntry2, tagBig2 (.i 8) g,
      { label := "small", args := [],
        ops := #[.icmp "v9" pred (.i 64) "v2" "v3",
                 .cast "v10" "zext" (.i 1) (.i 8) "v9"],
        term := .ret ("v10", .i 8) }] }

/-- `Nat.sub`. -/
def subFnT (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [tagEntry2, tagBig2 .ptr "lean_nat_big_sub",
      { label := "small", args := [],
        ops := #[.const "c9" (.i 64) 3, .icmp "v10" 0 (.i 64) "v3" "c9"],
        term := .condBr "v10" "one" [] "gen" [] },
      { label := "one", args := [],
        ops := #[.icmp "v11" 0 (.i 64) "v2" "c4"],
        term := .condBr "v11" "zero" [] "dec" [] },
      { label := "dec", args := [],
        ops := #[.const "c12" (.i 64) 2, .binop "v13" "sub" (.i 64) "v2" "c12"],
        term := .br "box" [("v13", .i 64)] },
      { label := "gen", args := [],
        ops := #[.icmp "v14" 6 (.i 64) "v2" "v3"],
        term := .condBr "v14" "zero" [] "sub" [] },
      { label := "sub", args := [],
        ops := #[.binop "v15" "sub" (.i 64) "v2" "v3", .binop "v16" "add" (.i 64) "v15" "c4"],
        term := .br "box" [("v16", .i 64)] },
      { label := "zero", args := [], ops := #[], term := .br "box" [("c4", .i 64)] },
      tagBox "v17"] }

/-- `Nat.add`. -/
def addFnT (name : String) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .ptr,
    blocks := [tagEntry2, tagBig2 .ptr "lean_nat_big_add",
      { label := "small", args := [],
        ops := #[.binop "v9" "sub" (.i 64) "v2" "c4",
                 .binop "v10" "add" (.i 64) "v9" "v3",
                 .icmp "v11" 6 (.i 64) "v10" "v3"],
        term := .condBr "v11" "ovf" [] "fits" [] },
      { label := "ovf", args := [],
        ops := #[.binop "v12" "lshr" (.i 64) "v2" "c4",
                 .binop "v13" "lshr" (.i 64) "v3" "c4",
                 .binop "v14" "add" (.i 64) "v12" "v13",
                 .call "v15" .ptr "lean_big_usize_to_nat" [("v14", .i 64)]],
        term := .ret ("v15", .ptr) },
      { label := "fits", args := [], ops := #[], term := .br "box" [("v10", .i 64)] },
      tagBox "v16"] }

/-- `Nat.pred`; the slow path is `lean_nat_big_sub(x0, lean_box(1))`, as in `compileBuiltin`. -/
def predFnT (name : String) : MFunc :=
  { name := name, params := [.ptr], ret := .ptr,
    blocks := [
      { label := "entry", args := [("x0", .ptr)],
        ops := #[.cast "v1" "ptrtoint" .ptr (.i 64) "x0",
                 .const "c2" (.i 64) 1,
                 .binop "v3" "and" (.i 64) "v1" "c2",
                 .icmp "v4" 0 (.i 64) "v3" "c2"],
        term := .condBr "v4" "small" [] "big" [] },
      { label := "big", args := [],
        ops := #[.const "c5" (.i 64) 3, .cast "v6" "inttoptr" (.i 64) .ptr "c5",
                 .call "v7" .ptr "lean_nat_big_sub" [("x0", .ptr), ("v6", .ptr)]],
        term := .ret ("v7", .ptr) },
      { label := "small", args := [],
        ops := #[.icmp "v8" 0 (.i 64) "v1" "c2"],
        term := .condBr "v8" "zero" [] "dec" [] },
      { label := "zero", args := [], ops := #[], term := .br "box" [("c2", .i 64)] },
      { label := "dec", args := [],
        ops := #[.const "c9" (.i 64) 2, .binop "v10" "sub" (.i 64) "v1" "c9"],
        term := .br "box" [("v10", .i 64)] },
      tagBox "v11"] }

/-- The function on the words for a builtin, if there is one. -/
def natTagLit : Name → Option MFunc
  | ``Nat.decEq => some (cmpFnT (mangle (nameStr ``Nat.decEq)) 0 "lean_nat_big_eq")
  | ``Nat.beq => some (cmpFnT (mangle (nameStr ``Nat.beq)) 0 "lean_nat_big_eq")
  | ``Nat.decLt => some (cmpFnT (mangle (nameStr ``Nat.decLt)) 6 "lean_nat_big_lt")
  | ``Nat.blt => some (cmpFnT (mangle (nameStr ``Nat.blt)) 6 "lean_nat_big_lt")
  | ``Nat.decLe => some (cmpFnT (mangle (nameStr ``Nat.decLe)) 7 "lean_nat_big_le")
  | ``Nat.ble => some (cmpFnT (mangle (nameStr ``Nat.ble)) 7 "lean_nat_big_le")
  | ``Nat.add => some (addFnT (mangle (nameStr ``Nat.add)))
  | ``Nat.sub => some (subFnT (mangle (nameStr ``Nat.sub)))
  | ``Nat.pred => some (predFnT (mangle (nameStr ``Nat.pred)))
  | _ => none

/-- The builtins with a function on the words. -/
def natTagPrims : List Name :=
  [``Nat.decEq, ``Nat.beq, ``Nat.decLt, ``Nat.blt, ``Nat.decLe, ``Nat.ble, ``Nat.add, ``Nat.sub,
    ``Nat.pred]

/-- The functions that `natTag` puts into a module. -/
def natTagFns : List MFunc := natTagPrims.filterMap natTagLit

/-- A function of the module, with a builtin replaced by its form on the words. -/
def natTagFn (fn : MFunc) : MFunc := (natTagFns.find? (·.name == fn.name)).getD fn

/-- **The flag**: with `on`, the `Nat` builtins of the module compute on the tagged words. -/
def natTag (on : Bool) (C : Compiled) : Compiled :=
  if on then { C with module := { C.module with funcs := C.module.funcs.map natTagFn } } else C

theorem natTag_off (C : Compiled) : natTag false C = C := rfl

end PureVeir.Compiler
