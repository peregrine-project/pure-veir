module

public import PureVeir.Proof.MSem

/-!
# The emitted `pg_apply_n` and `pg_apply_w<k>`

`applyNFnLit` is the function that `applyNFn` emits, `applyWrapLit k` the function that
`applyWrapFn _ k` emits (checked by evaluation in `PureVeirTest/ApplyNLitCheck.lean`; the
generator's names, `"x" ++ toString n`, are not evaluated by the kernel). The knot runs them by
`runFuncCFG`, as the other emitted functions, and the link of the parsed functions to them is the
`Bool` shape check of the emitted functions (`funcShapedA`).
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Compiler

/-- The emitted `pg_apply_n(x0 = c, x1 = n, x2 = args)`. -/
def applyNFnLit : MFunc :=
{ name := "pg_apply_n",
  params := [MTy.ptr, MTy.i 64, MTy.ptr],
  ret := MTy.ptr,
  blocks := [
    { label := "entry",
      args := [("x0", MTy.ptr), ("x1", MTy.i 64), ("x2", MTy.ptr)],
      ops := #[MOp.gep "a3" "x0" 16,
               MOp.load "v4" (MTy.i 16) "a3",
               MOp.gep "a5" "x0" 18,
               MOp.load "v6" (MTy.i 16) "a5",
               MOp.cast "v7" "zext" (MTy.i 16) (MTy.i 64) "v4",
               MOp.cast "v8" "zext" (MTy.i 16) (MTy.i 64) "v6",
               MOp.const "c9" (MTy.i 64) 8,
               MOp.binop "v10" "sub" (MTy.i 64) "v7" "v8",
               MOp.binop "v11" "mul" (MTy.i 64) "v8" "c9",
               MOp.binop "v12" "mul" (MTy.i 64) "x1" "c9",
               MOp.icmp "v13" 6 (MTy.i 64) "x1" "v10"],
      term := MTerm.condBr "v13" "partial" [] "check" [] },
    { label := "partial",
      args := [],
      ops := #[MOp.const "c14" (MTy.i 64) 24,
               MOp.binop "v15" "add" (MTy.i 64) "v11" "c14",
               MOp.binop "v16" "add" (MTy.i 64) "v15" "v12",
               MOp.call "o17" MTy.ptr "pg_alloc" [("v16", MTy.i 64)],
               MOp.memcpy "o17" "x0" "v15",
               MOp.binop "v18" "add" (MTy.i 64) "v8" "x1",
               MOp.cast "v19" "trunc" (MTy.i 64) (MTy.i 16) "v18",
               MOp.gep "a20" "o17" 18,
               MOp.store "v19" (MTy.i 16) "a20",
               MOp.gepDyn "a21" "o17" "v15",
               MOp.memcpy "a21" "x2" "v12"],
      term := MTerm.ret ("o17", MTy.ptr) },
    { label := "check",
      args := [],
      ops := #[MOp.icmp "v22" 0 (MTy.i 64) "x1" "v10"],
      term := MTerm.condBr "v22" "exact" [] "over" [] },
    { label := "exact",
      args := [],
      ops := #[MOp.binop "v23" "mul" (MTy.i 64) "v7" "c9",
               MOp.alloca "a24" "v23",
               MOp.gep "a25" "x0" 24,
               MOp.memcpy "a24" "a25" "v11",
               MOp.gepDyn "a26" "a24" "v11",
               MOp.memcpy "a26" "x2" "v12",
               MOp.gep "a27" "x0" 8,
               MOp.load "v28" MTy.ptr "a27",
               MOp.callInd "v29" MTy.ptr "v28" [("a24", MTy.ptr)]],
      term := MTerm.ret ("v29", MTy.ptr) },
    { label := "over",
      args := [],
      ops := #[MOp.binop "v30" "sub" (MTy.i 64) "x1" "v10",
               MOp.binop "v31" "mul" (MTy.i 64) "v30" "c9",
               MOp.binop "v32" "mul" (MTy.i 64) "v10" "c9",
               MOp.call "o33" MTy.ptr "pg_alloc" [("v31", MTy.i 64)],
               MOp.gepDyn "a34" "x2" "v32",
               MOp.memcpy "o33" "a34" "v31",
               MOp.binop "v35" "mul" (MTy.i 64) "v7" "c9",
               MOp.alloca "a36" "v35",
               MOp.gep "a37" "x0" 24,
               MOp.memcpy "a36" "a37" "v11",
               MOp.gepDyn "a38" "a36" "v11",
               MOp.memcpy "a38" "x2" "v32",
               MOp.gep "a39" "x0" 8,
               MOp.load "v40" MTy.ptr "a39",
               MOp.callInd "v41" MTy.ptr "v40" [("a36", MTy.ptr)],
               MOp.call "v42" MTy.ptr "pg_apply_n"
                 [("v41", MTy.ptr), ("v30", MTy.i 64), ("o33", MTy.ptr)]],
      term := MTerm.ret ("v42", MTy.ptr) }] }

/-- The `i`-th argument store of `pg_apply_w<k>`: `a{k+3+i} = arr + 8 i; store x{i+1}`. -/
def wrapStoreOps (k i : Nat) : List MOp :=
  [MOp.gep s!"a{k + 3 + i}" s!"a{k + 2}" (8 * i), MOp.store s!"x{i + 1}" MTy.ptr s!"a{k + 3 + i}"]

/-- The operations of `pg_apply_w<k>`. -/
def wrapOps (k : Nat) : List MOp :=
  [MOp.const s!"c{k + 1}" (MTy.i 64) (8 * k), MOp.alloca s!"a{k + 2}" s!"c{k + 1}"] ++
    (List.range k).flatMap (wrapStoreOps k) ++
    [MOp.const s!"c{2 * k + 3}" (MTy.i 64) k,
     MOp.call s!"v{2 * k + 4}" MTy.ptr "pg_apply_n"
       [(s!"x{0}", MTy.ptr), (s!"c{2 * k + 3}", MTy.i 64), (s!"a{k + 2}", MTy.ptr)]]

/-- The emitted `pg_apply_w<k>(x0 = c, x1, …, xk)`. -/
def applyWrapLit (k : Nat) : MFunc :=
{ name := s!"pg_apply_w{k}",
  params := List.replicate (k + 1) MTy.ptr,
  ret := MTy.ptr,
  blocks := [
    { label := "entry",
      args := (List.range (k + 1)).map fun i => (s!"x{i}", MTy.ptr),
      ops := (wrapOps k).toArray,
      term := MTerm.ret (s!"v{2 * k + 4}", MTy.ptr) }] }

end PureVeir.Proof
