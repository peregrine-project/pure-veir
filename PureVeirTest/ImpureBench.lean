import PureVeirTest.Corpus.CorpusBench
import PureVeirTest.ImpureCheck

/-!
# Differential tests of the impure semantics: the benchmarks

The checks of `Test/CorpusBench.lean` (the benchmark programs), with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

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
namespace PureVeirTest.Bench
open Top in
section
end
/-- info: PureVeirTest.Bench.unit_t = PUnit.unit -/
#guard_msgs in
#lcnf_check_impure unit_t
/--
info: PureVeirTest.Bench.demo0_t = (List.cons PUnit.unit (List.cons PUnit.unit (List.cons PUnit.unit List.nil)))
-/
#guard_msgs in
#lcnf_check_impure demo0_t
#guard_msgs (drop info) in
#lcnf_check_impure demo1_t
#guard_msgs (drop info) in
#lcnf_check_impure demo1_tc_t
#guard_msgs (drop info) in
#lcnf_check_impure demo2_t
/-- info: PureVeirTest.Bench.cube_t = 27000000 -/
#guard_msgs in
#lcnf_check_impure cube_t
/-- info: PureVeirTest.Bench.even_t = 0 -/
#guard_msgs in
#lcnf_check_impure even_t
/-- info: PureVeirTest.Bench.iflazy_t = 42 -/
#guard_msgs in
#lcnf_check_impure iflazy_t
/-- info: PureVeirTest.Bench.list_sum_foldl_t = 10 -/
#guard_msgs in
#lcnf_check_impure list_sum_foldl_t
/-- info: PureVeirTest.Bench.list_sum_foldr_t = 10 -/
#guard_msgs in
#lcnf_check_impure list_sum_foldr_t
/-- info: PureVeirTest.Bench.list_sum_rev_t = 10 -/
#guard_msgs in
#lcnf_check_impure list_sum_rev_t
/-- info: PureVeirTest.Bench.triangle_foldl_t = 45 -/
#guard_msgs in
#lcnf_check_impure triangle_foldl_t
/-- info: PureVeirTest.Bench.triangle_acc_t = 45 -/
#guard_msgs in
#lcnf_check_impure triangle_acc_t
/-- info: PureVeirTest.Bench.triangle_rec_t = 45 -/
#guard_msgs in
#lcnf_check_impure triangle_rec_t
/-- info: PureVeirTest.Bench.rbmap_beans_t = 3 -/
#guard_msgs in
#lcnf_check_impure rbmap_beans_t
/-- info: PureVeirTest.Bench.rbmap_std_t = 3 -/
#guard_msgs in
#lcnf_check_impure rbmap_std_t
/-- info: PureVeirTest.Bench.rbmap_mono_t = 3 -/
#guard_msgs in
#lcnf_check_impure rbmap_mono_t
/-- info: PureVeirTest.Bench.rbmap_raw_t = 3 -/
#guard_msgs in
#lcnf_check_impure rbmap_raw_t
/-- info: PureVeirTest.Bench.binarytrees_t = 610 -/
#guard_msgs in
#lcnf_check_impure binarytrees_t
/-- info: PureVeirTest.Bench.const_fold_t = 50 -/
#guard_msgs in
#lcnf_check_impure const_fold_t
/-- info: PureVeirTest.Bench.deriv_t = 22 -/
#guard_msgs in
#lcnf_check_impure deriv_t
/-- info: PureVeirTest.Bench.qsort_t = 0 -/
#guard_msgs in
#lcnf_check_impure qsort_t
/-- info: PureVeirTest.Bench.qsort_fin_t = 0 -/
#guard_msgs in
#lcnf_check_impure qsort_fin_t
/-- info: PureVeirTest.Bench.qsort_single_t = 0 -/
#guard_msgs in
#lcnf_check_impure qsort_single_t
/-- info: PureVeirTest.Bench.unionfind_t = 10 -/
#guard_msgs in
#lcnf_check_impure unionfind_t
/-- info: PureVeirTest.Bench.unionfind_noinline_t = 10 -/
#guard_msgs in
#lcnf_check_impure unionfind_noinline_t
end PureVeirTest.Bench
