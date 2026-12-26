import PureVeirTest.Corpus.CorpusBench
import PureVeirTest.VeirHarness

/-!
# VeIR differential tests (the first emitter development), generated from `ImpureBench.lean`: each `#lcnf_check_impure` replaced by `#veir_check`

The checks of `Test/CorpusBench.lean` (the benchmark programs), with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

/-! The checks of `VeirBench.lean` with `fvar` emitted as one call of `pg_apply_w<k>`
(and `pg_apply_n`); the expected messages are those of `VeirBench.lean`. -/
set_option veirCheck.applyN true

set_option linter.unusedVariables false

namespace PureVeirTest.Bench.Top
end PureVeirTest.Bench.Top
namespace PureVeirTest.Bench.F_binarytrees
namespace BinaryTrees
end BinaryTrees
open BinaryTrees
end PureVeirTest.Bench.F_binarytrees
namespace PureVeirTest.Bench.F_const_fold
namespace Expr
open Nat
end Expr
open Expr
end PureVeirTest.Bench.F_const_fold
namespace PureVeirTest.Bench.F_deriv
namespace Deriv
namespace Expr
end Expr
end Deriv
open Deriv Expr
end PureVeirTest.Bench.F_deriv
namespace PureVeirTest.Bench.F_qsort
namespace Qsort
end Qsort
open Qsort
end PureVeirTest.Bench.F_qsort
namespace PureVeirTest.Bench.F_qsort_fin
namespace QsortFin
end QsortFin
open QsortFin
end PureVeirTest.Bench.F_qsort_fin
namespace PureVeirTest.Bench.F_qsort_single
namespace QsortSingle
end QsortSingle
open QsortSingle
end PureVeirTest.Bench.F_qsort_single
namespace PureVeirTest.Bench.F_rbmap_beans
namespace RBMapBeans
end RBMapBeans
end PureVeirTest.Bench.F_rbmap_beans
namespace PureVeirTest.Bench.F_rbmap_std
namespace RBMapStd
namespace RBNode
open RBColor Nat
section Insert
end Insert
section Erase
end Erase
end RBNode
open RBNode
namespace RBMap
end RBMap
end RBMapStd
end PureVeirTest.Bench.F_rbmap_std
namespace PureVeirTest.Bench.F_rbmap_mono
namespace RBMapMono
namespace RBNode
open RBColor Nat
section Insert
end Insert
section Erase
end Erase
end RBNode
open RBNode
namespace RBMap
end RBMap
end RBMapMono
end PureVeirTest.Bench.F_rbmap_mono
namespace PureVeirTest.Bench.F_rbmap_raw
namespace RBMapRaw
namespace RBNode
open RBColor Nat
section Insert
end Insert
end RBNode
open RBNode
end RBMapRaw
end PureVeirTest.Bench.F_rbmap_raw
namespace PureVeirTest.Bench.F_unionfind
namespace UnionFind
namespace StateT'
end StateT'
namespace ExceptT'
end ExceptT'
end UnionFind
open UnionFind
end PureVeirTest.Bench.F_unionfind
namespace PureVeirTest.Bench.F_unionfind_noinline
namespace UnionFindNoInline
namespace StateT'
end StateT'
namespace ExceptT'
end ExceptT'
end UnionFindNoInline
open UnionFindNoInline
end PureVeirTest.Bench.F_unionfind_noinline
namespace PureVeirTest.Bench.ApplyN
open Top in
section
end
/--
info: unit_t: agree: PUnit.unit
total 1: agree 1
-/
#guard_msgs in
#veir_check unit_t
/--
info: demo0_t: agree: (List.cons PUnit.unit (List.cons PUnit.unit (List.cons PUnit.unit List.nil)))
total 1: agree 1
-/
#guard_msgs in
#veir_check demo0_t
-- `demo1_t` and `demo1_tc_t` (8000 list cells) are not run: VeIR's `MemoryState.alloc` folds over
-- all objects (`nextBase`), and one run exceeds 520 s. The same programs on 800 cells:
def demo1s_t : List Bool := List.replicate 500 true |>.append <| List.replicate 300 false
def demo1s_tc_t : List Bool := List.replicate 500 true ++ List.replicate 300 false
/--
info: demo1s_t: agree: (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check demo1s_t
/--
info: demo1s_tc_t: agree: (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 1 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check demo1s_tc_t
/--
info: demo2_t: agree: (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 1 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check demo2_t
/--
info: cube_t: agree: 27000000
total 1: agree 1
-/
#guard_msgs in
#veir_check cube_t
/--
info: even_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check even_t
/--
info: iflazy_t: agree: 42
total 1: agree 1
-/
#guard_msgs in
#veir_check iflazy_t
/--
info: list_sum_foldl_t: agree: 10
total 1: agree 1
-/
#guard_msgs in
#veir_check list_sum_foldl_t
/--
info: list_sum_foldr_t: unsupported: unsupported: builtin Array.mk
total 1: unsupported 1
-/
#guard_msgs in
#veir_check list_sum_foldr_t
/--
info: list_sum_rev_t: agree: 10
total 1: agree 1
-/
#guard_msgs in
#veir_check list_sum_rev_t
/--
info: triangle_foldl_t: agree: 45
total 1: agree 1
-/
#guard_msgs in
#veir_check triangle_foldl_t
/--
info: triangle_acc_t: agree: 45
total 1: agree 1
-/
#guard_msgs in
#veir_check triangle_acc_t
/--
info: triangle_rec_t: agree: 45
total 1: agree 1
-/
#guard_msgs in
#veir_check triangle_rec_t
/--
info: rbmap_beans_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check rbmap_beans_t
/--
info: rbmap_std_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check rbmap_std_t
/--
info: rbmap_mono_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check rbmap_mono_t
/--
info: rbmap_raw_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check rbmap_raw_t
-- `binarytrees_t`, `unionfind_t`, `unionfind_noinline_t`: `Nat.pow` and the `Array` builtins
-- are emitted as calls of runtime entry points, which the harness does not link: the run
-- fails there
/--
info: binarytrees_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check binarytrees_t
/--
info: const_fold_t: agree: 50
total 1: agree 1
-/
#guard_msgs in
#veir_check const_fold_t
/--
info: deriv_t: unsupported: unsupported: builtin Int.decEq
total 1: unsupported 1
-/
#guard_msgs in
#veir_check deriv_t
/--
info: qsort_t: unsupported: unsupported: builtin Array.get!Internal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check qsort_t
/--
info: qsort_fin_t: unsupported: unsupported: builtin Array.get!Internal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check qsort_fin_t
/--
info: qsort_single_t: unsupported: unsupported: builtin Array.get!Internal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check qsort_single_t
/--
info: unionfind_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check unionfind_t
/--
info: unionfind_noinline_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check unionfind_noinline_t
end PureVeirTest.Bench.ApplyN
