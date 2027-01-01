module

public import PureVeir.Compiler.EmitRCN
public import PureVeir.Proof.RcNumRt.Fns

/-!
# The emitter with reference counting and its number runtime

`compileProgRCN P roots` is `compileProgRCNExt P roots` linked with `cntFns` (`Proof/RcNumRt/Fns.lean`), the
number runtime with counts as VeIR functions: the entry points for addition, subtraction, multiplication, division,
remainder, power, the shifts, the bitwise operations, `gcd`, `log2`, the comparisons, the two conversions of a word,
`pg_free_big`, and the stubs of the primitives on arrays (`arrCalls`). The externals of the module are then `pg_alloc`,
`pg_free`, the seven arithmetic kernels, the kernels on arrays (also when the program does not call them), and the entry points of `rtExterns` that `cntFns` does not have (the conversions to a word), if the program calls them.

`cntFns` is defined beside its proofs, on top of the functions of `Proof/Mpn`; so this file of the compiler
imports files of `Proof`.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean PureVeir.Impure

/-- The declarations of what the number runtime calls: `pg_alloc`, `pg_free`, the arithmetic kernels and the kernels on
    arrays. -/
def numDecls : List MFunc :=
  let k3 (n : String) : MFunc := { name := n, params := [.ptr, .ptr, .ptr, .i 64], ret := .i 64, blocks := [] }
  [{ name := "pg_alloc", params := [.i 64], ret := .ptr, blocks := [] }, freeExtern,
    k3 Proof.Mpn.addName, k3 Proof.Mpn.subName,
    { name := Proof.Mpn.mulName, params := [.ptr, .ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := [] },
    k3 Proof.Mpn.andName, k3 Proof.Mpn.iorName, k3 Proof.Mpn.xorName,
    { name := Proof.Mpn.shiftName, params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := [] }] ++
    arrCalls.map Proof.Prim.Arr.kernelDecl

/-- The module `P` with the number runtime: a function of the runtime takes the place of its declaration. -/
def linkNum (P : MModule) : MModule :=
  let rt := numDecls ++ Proof.Mpn.Cnt.cntFns
  { P with funcs := (P.funcs.filter fun f => !(f.blocks.isEmpty && rt.any fun g => g.name == f.name)) ++ rt }

/-- **`compileProgRC` for numbers of any size**: numbers are counted and freed, and the module contains the number
    runtime. -/
def compileProgRCN (P : IProg) (roots : List Name) : Except CompileError Compiled := do
  let C ← compileProgRCNExt P roots
  return { C with module := linkNum C.module }

/-- The emitted module contains the number runtime. -/
theorem compileProgRCN_rt {P : IProg} {roots : List Name} {C : Compiled} (h : compileProgRCN P roots = .ok C) :
    ∀ fn ∈ Proof.Mpn.Cnt.cntFns, fn ∈ C.module.funcs := by
  intro fn hf
  unfold compileProgRCN at h
  cases h' : compileProgRCNExt P roots with
  | error e => rw [h'] at h; cases h
  | ok C' =>
    rw [h'] at h; cases h
    exact List.mem_append_right _ (List.mem_append_right _ hf)

end PureVeir.Compiler
