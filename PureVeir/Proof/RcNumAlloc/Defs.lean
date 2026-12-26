module

public import PureVeir.Proof.RcNumAlloc.Code
public import PureVeir.Proof.Arena.FrontE
public import PureVeir.Proof.Arena.OvfCnt
import all Veir.Interpreter.Memory

/-!
# Two allocators in one module: the definitions of the statements

* `NumHandlers M`: the module's `pg_num_alloc` and `pg_num_free` are `pgAlloc` and `pgFreeModel`, the model
  allocator that the proofs of the number runtime use. The module's `pg_alloc` and `pg_free` are the
  functions of the arena (`ArHandlers`).
* `ownShapesB M T`: the shape check of the functions of `ownFns` in the parsed module.
* `knotM mu`: the arena's knot `knotAN` with the function `mu` as `lean_nat_overflow_mul`, without the check
  `arMul` of its results.
* `NumFreed m m'`: what the second allocator leaves at the end.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.Arena PureVeir.Proof.Ren
open PureVeir.Proof.Mpn (kernelNames)
open PureVeir.Proof.Mpn.Cnt PureVeir.Proof.RcMain.Free.CntLink

variable {vctx : WfIRContext OpCode}

/-- **The hypotheses on the second allocator of a module.** -/
structure NumHandlers (M : ModuleEnv vctx) : Prop where
  alloc : ∀ a m, interpretSym M (sym "pg_num_alloc") a m = pgAlloc a m
  free : ∀ a m, interpretSym M (sym "pg_num_free") a m = pgFreeModel a m

/-- The result types of the callees of `ownFns`. -/
def ownTy (s : ByteArray) : Option MTy :=
  if s = sym "pg_num_alloc" then some .ptr else
  if s = sym "pg_num_free" then some .ptr else cntTy s

/-- **The shape check of the functions of the runtime in `M`.** -/
def ownShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Bool :=
  ownFns.all fun fn => funcShapedA M T ownTy fn (vmList M fn) (ptrList M fn)

/-- The arena's knot with the function `mu` at `lean_nat_overflow_mul`. -/
noncomputable def knotM (mu : AllocFn) (T : MTy → TypeAttr) (fi : Nat) (fns : List (ByteArray × Nat × MFunc))
    (n : Nat) : CallOracle := knotGN (raAlloc T slowFail) (raFree T) mu (fun _ g => g) T fi fns n

/-- The runtime's `lean_nat_overflow_mul` at the fuel `F`, with the kernels of `M`. -/
noncomputable def numMul (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : AllocFn :=
  moduleCnt M T F (sym "lean_nat_overflow_mul")

/-- **The memory of the second allocator at the end** of a run from `m` to `m'`: every object made by the
    run lies behind all objects of `m`, so outside of the arena, of the arena's state and of the symbols, and
    no heap object made by the run is live. Objects with a frame are the stack objects of the run. -/
def NumFreed (m m' : MemoryState) : Prop :=
  ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    (∀ o₀ ∈ m.objects, o₀.base.toNat + o₀.size < o.base.toNat) ∧ (o.frame = none → o.live = false)

end PureVeir.Proof.NumAlloc
