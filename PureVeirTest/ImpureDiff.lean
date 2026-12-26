import PureVeirTest.Corpus.DiffMono
import PureVeirTest.ImpureCheck

/-!
# Differential tests of the impure semantics on the programs of `Test/Diff.lean` and `Test/DiffMono.lean`

Each `#lcnf_check_impure t` replays the compiler on `t` and its dependencies up to `toImpure`,
runs the impure semantics (`PureVeirTest.Impure.evalDecl`) on the result, and compares the value with
native evaluation (`PureVeirTest.Test.ImpureCheck`). Values are printed in the impure representation:
`Bool` and the other enumerations are their tags (`true` is `1`), `Char` and the fixed-width types
are numbers, a structure with one relevant field is that field, and `□` is an erased value.
The last check is a negative control: under `lcnfCheck.perturb`, `Nat.add` is wrong by one.
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Test.Mono
open PureVeirTest.Test

/-- info: PureVeirTest.Test.t01 = 13 -/
#guard_msgs in
#lcnf_check_impure t01
/-- info: PureVeirTest.Test.t02 = 144 -/
#guard_msgs in
#lcnf_check_impure t02
/-- info: PureVeirTest.Test.t03 = 1 -/
#guard_msgs in
#lcnf_check_impure t03
/-- info: PureVeirTest.Test.t04 = 610 -/
#guard_msgs in
#lcnf_check_impure t04
/-- info: PureVeirTest.Test.t05 = 20100 -/
#guard_msgs in
#lcnf_check_impure t05
/--
info: PureVeirTest.Test.t06 = (List.cons 5 (List.cons 4 (List.cons 3 (List.cons 2 (List.cons 1 List.nil)))))
-/
#guard_msgs in
#lcnf_check_impure t06
/-- info: PureVeirTest.Test.t07 = 8 -/
#guard_msgs in
#lcnf_check_impure t07
/-- info: PureVeirTest.Test.t08 = 21 -/
#guard_msgs in
#lcnf_check_impure t08
/-- info: PureVeirTest.Test.t09 = 19 -/
#guard_msgs in
#lcnf_check_impure t09
/--
info: PureVeirTest.Test.t10 = (List.cons 9 (List.cons 8 (List.cons 7 (List.cons 6 (List.cons 5 (List.cons 4 (List.cons 3 List.nil)))))))
-/
#guard_msgs in
#lcnf_check_impure t10
/-- info: PureVeirTest.Test.t11 = 0 -/
#guard_msgs in
#lcnf_check_impure t11
/--
info: PureVeirTest.Test.t12 = (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 0 List.nil)))))
-/
#guard_msgs in
#lcnf_check_impure t12
/--
info: PureVeirTest.Test.t13 = (List.cons 10 (List.cons 21 (List.cons 32 (List.cons 13 (List.cons 24 (List.cons 35 List.nil))))))
-/
#guard_msgs in
#lcnf_check_impure t13
/-- info: PureVeirTest.Test.t14 = 24 -/
#guard_msgs in
#lcnf_check_impure t14
/-- info: PureVeirTest.Test.t15 = 8555 -/
#guard_msgs in
#lcnf_check_impure t15
/-- info: PureVeirTest.Test.t16 = 27 -/
#guard_msgs in
#lcnf_check_impure t16
/-- info: PureVeirTest.Test.t17 = (List.cons 154 (List.cons 254 (List.cons 354 List.nil))) -/
#guard_msgs in
#lcnf_check_impure t17
/-- info: PureVeirTest.Test.t18 = 2311 -/
#guard_msgs in
#lcnf_check_impure t18
/-- info: PureVeirTest.Test.t19 = (List.cons 6 (List.cons 8 (List.cons 10 List.nil))) -/
#guard_msgs in
#lcnf_check_impure t19
/-- info: PureVeirTest.Test.t20 = 15 -/
#guard_msgs in
#lcnf_check_impure t20
/-- info: PureVeirTest.Test.t21 = 49 -/
#guard_msgs in
#lcnf_check_impure t21
/-- info: PureVeirTest.Test.t22 = 13 -/
#guard_msgs in
#lcnf_check_impure t22
/--
info: PureVeirTest.Test.t23 = (List.cons (List.cons 2 (List.cons 3 List.nil)) (List.cons (List.cons 4 List.nil) List.nil))
-/
#guard_msgs in
#lcnf_check_impure t23
/-- info: PureVeirTest.Test.t24 = 1 -/
#guard_msgs in
#lcnf_check_impure t24
/-- info: PureVeirTest.Test.t25 = 2 -/
#guard_msgs in
#lcnf_check_impure t25
/-- info: PureVeirTest.Test.t26 = (Option.some 3) -/
#guard_msgs in
#lcnf_check_impure t26
/-- info: PureVeirTest.Test.t27 = (List.cons (Option.some 5) (List.cons Option.none List.nil)) -/
#guard_msgs in
#lcnf_check_impure t27
/-- info: PureVeirTest.Test.t28 = (Option.some 10) -/
#guard_msgs in
#lcnf_check_impure t28
/-- info: PureVeirTest.Test.t29 = (PureVeirTest.Test.Point.mk 11 22) -/
#guard_msgs in
#lcnf_check_impure t29
/-- info: PureVeirTest.Test.t30 = 25 -/
#guard_msgs in
#lcnf_check_impure t30
/-- info: PureVeirTest.Test.t31 = (Prod.mk 6 0) -/
#guard_msgs in
#lcnf_check_impure t31
/--
info: PureVeirTest.Test.t32 = (PureVeirTest.Test.Tree.node (PureVeirTest.Test.Tree.node PureVeirTest.Test.Tree.leaf 2 PureVeirTest.Test.Tree.leaf) 5 (PureVeirTest.Test.Tree.node PureVeirTest.Test.Tree.leaf 8 PureVeirTest.Test.Tree.leaf))
-/
#guard_msgs in
#lcnf_check_impure t32
/--
info: PureVeirTest.Test.t33 = (List.cons 1 (List.cons 2 (List.cons 3 (List.cons 4 (List.cons 5 (List.cons 6 (List.cons 7 (List.cons 8 (List.cons 9 List.nil)))))))))
-/
#guard_msgs in
#lcnf_check_impure t33
/-- info: PureVeirTest.Test.t34 = 20 -/
#guard_msgs in
#lcnf_check_impure t34
/-- info: PureVeirTest.Test.t35 = "lcnf" -/
#guard_msgs in
#lcnf_check_impure t35
/--
info: PureVeirTest.Test.t36 = (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 0 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 0 (List.cons 0 (List.cons 0 (List.cons 0 (List.cons 0 List.nil))))))))))))))))))
-/
#guard_msgs in
#lcnf_check_impure t36
/-- info: PureVeirTest.Test.t37 = (List.cons 154 (List.cons 254 (List.cons 354 List.nil))) -/
#guard_msgs in
#lcnf_check_impure t37
/-- info: PureVeirTest.Test.t38 = (List.cons 8 (List.cons 9 List.nil)) -/
#guard_msgs in
#lcnf_check_impure t38
/-- info: PureVeirTest.Test.Mono.tu1 = 160 -/
#guard_msgs in
#lcnf_check_impure tu1
/-- info: PureVeirTest.Test.Mono.tu2 = 123456789864197535 -/
#guard_msgs in
#lcnf_check_impure tu2
/-- info: PureVeirTest.Test.Mono.tu3 = 2 -/
#guard_msgs in
#lcnf_check_impure tu3
/-- info: PureVeirTest.Test.Mono.tu4 = 1 -/
#guard_msgs in
#lcnf_check_impure tu4
/-- info: PureVeirTest.Test.Mono.tu5 = 29 -/
#guard_msgs in
#lcnf_check_impure tu5
/-- info: PureVeirTest.Test.Mono.tu6 = 97 -/
#guard_msgs in
#lcnf_check_impure tu6
/-- info: PureVeirTest.Test.Mono.tu7 = 1 -/
#guard_msgs in
#lcnf_check_impure tu7
/-- info: PureVeirTest.Test.Mono.tu8 = 122 -/
#guard_msgs in
#lcnf_check_impure tu8
/-- info: PureVeirTest.Test.Mono.tu9 = 4 -/
#guard_msgs in
#lcnf_check_impure tu9
/-- info: PureVeirTest.Test.Mono.tu10 = (List.cons 1 (List.cons 0 List.nil)) -/
#guard_msgs in
#lcnf_check_impure tu10
/-- info: PureVeirTest.Test.Mono.tv1 = 5 -/
#guard_msgs in
#lcnf_check_impure tv1
/-- info: PureVeirTest.Test.Mono.tv2 = 10 -/
#guard_msgs in
#lcnf_check_impure tv2
/-- info: PureVeirTest.Test.Mono.tv3 = 42 -/
#guard_msgs in
#lcnf_check_impure tv3
/-- info: PureVeirTest.Test.Mono.tv4 = (Int.negSucc 18) -/
#guard_msgs in
#lcnf_check_impure tv4
/-- info: PureVeirTest.Test.Mono.tv5 = 10 -/
#guard_msgs in
#lcnf_check_impure tv5
/-- info: PureVeirTest.Test.Mono.tv6 = 13 -/
#guard_msgs in
#lcnf_check_impure tv6
/--
info: PureVeirTest.Test.Mono.tv7 = (Array.mk (List.cons 1 (List.cons 2 (List.cons 3 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure tv7
/-- info: PureVeirTest.Test.Mono.tv8 = "abcd" -/
#guard_msgs in
#lcnf_check_impure tv8
/-- error: #lcnf_check_impure: PureVeirTest.Test.Mono.tv9: stuck: extern String.length -/
#guard_msgs in
#lcnf_check_impure tv9

/-- error: #lcnf_check_impure: PureVeirTest.Test.t01: disagree: 14 ≠ 13 -/
#guard_msgs in
set_option lcnfCheck.perturb true in
#lcnf_check_impure t01

end PureVeirTest.Test.Mono
