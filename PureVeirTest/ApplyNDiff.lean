import PureVeirTest.Corpus.DiffMono
import PureVeirTest.VeirHarness

/-!
# VeIR differential tests (the first emitter development), generated from `ImpureDiff.lean`: each `#lcnf_check_impure` replaced by `#veir_check`

Each `#veir_check t` replays the compiler on `t` and its dependencies up to `toImpure`,
runs the impure semantics (`PureVeirTest.Impure.evalDecl`) on the result, and compares the value with
native evaluation (`PureVeirTest.Test.ImpureCheck`). Values are printed in the impure representation:
`Bool` and the other enumerations are their tags (`true` is `1`), `Char` and the fixed-width types
are numbers, a structure with one relevant field is that field, and `□` is an erased value.
The last check is a negative control: under `lcnfCheck.perturb`, `Nat.add` is wrong by one.
-/

/-! The checks of `VeirDiff.lean` with `fvar` emitted as one call of `pg_apply_w<k>`
(and `pg_apply_n`); the expected messages are those of `VeirDiff.lean`. -/
set_option veirCheck.applyN true

set_option linter.unusedVariables false

namespace PureVeirTest.Test.Mono.ApplyN
open PureVeirTest.Test

/--
info: t01: agree: 13
total 1: agree 1
-/
#guard_msgs in
#veir_check t01
/--
info: t02: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check t02
/--
info: t03: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check t03
/--
info: t04: agree: 610
total 1: agree 1
-/
#guard_msgs in
#veir_check t04
/--
info: t05: agree: 20100
total 1: agree 1
-/
#guard_msgs in
#veir_check t05
/--
info: t06: agree: (List.cons 5 (List.cons 4 (List.cons 3 (List.cons 2 (List.cons 1 List.nil)))))
total 1: agree 1
-/
#guard_msgs in
#veir_check t06
/--
info: t07: agree: 8
total 1: agree 1
-/
#guard_msgs in
#veir_check t07
/--
info: t08: agree: 21
total 1: agree 1
-/
#guard_msgs in
#veir_check t08
/--
info: t09: agree: 19
total 1: agree 1
-/
#guard_msgs in
#veir_check t09
/--
info: t10: agree: (List.cons 9 (List.cons 8 (List.cons 7 (List.cons 6 (List.cons 5 (List.cons 4 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check t10
/--
info: t11: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check t11
/--
info: t12: agree: (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 0 List.nil)))))
total 1: agree 1
-/
#guard_msgs in
#veir_check t12
/--
info: t13: agree: (List.cons 10 (List.cons 21 (List.cons 32 (List.cons 13 (List.cons 24 (List.cons …
total 1: agree 1
-/
#guard_msgs in
#veir_check t13
/--
info: t14: agree: 24
total 1: agree 1
-/
#guard_msgs in
#veir_check t14
/--
info: t15: agree: 8555
total 1: agree 1
-/
#guard_msgs in
#veir_check t15
/--
info: t16: agree: 27
total 1: agree 1
-/
#guard_msgs in
#veir_check t16
/--
info: t17: agree: (List.cons 154 (List.cons 254 (List.cons 354 List.nil)))
total 1: agree 1
-/
#guard_msgs in
#veir_check t17
/--
info: t18: agree: 2311
total 1: agree 1
-/
#guard_msgs in
#veir_check t18
/--
info: t19: agree: (List.cons 6 (List.cons 8 (List.cons 10 List.nil)))
total 1: agree 1
-/
#guard_msgs in
#veir_check t19
/--
info: t20: agree: 15
total 1: agree 1
-/
#guard_msgs in
#veir_check t20
/--
info: t21: unsupported: unsupported: builtin Array.mk
total 1: unsupported 1
-/
#guard_msgs in
#veir_check t21
/--
info: t22: agree: 13
total 1: agree 1
-/
#guard_msgs in
#veir_check t22
/--
info: t23: agree: (List.cons (List.cons 2 (List.cons 3 List.nil)) (List.cons (List.cons 4 List.nil …
total 1: agree 1
-/
#guard_msgs in
#veir_check t23
/--
info: t24: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check t24
/--
info: t25: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check t25
/--
info: t26: agree: (Option.some 3)
total 1: agree 1
-/
#guard_msgs in
#veir_check t26
/--
info: t27: agree: (List.cons (Option.some 5) (List.cons Option.none List.nil))
total 1: agree 1
-/
#guard_msgs in
#veir_check t27
/--
info: t28: agree: (Option.some 10)
total 1: agree 1
-/
#guard_msgs in
#veir_check t28
/--
info: t29: agree: (PureVeirTest.Test.Point.mk 11 22)
total 1: agree 1
-/
#guard_msgs in
#veir_check t29
/--
info: t30: agree: 25
total 1: agree 1
-/
#guard_msgs in
#veir_check t30
/--
info: t31: agree: (Prod.mk 6 0)
total 1: agree 1
-/
#guard_msgs in
#veir_check t31
/--
info: t32: agree: (PureVeirTest.Test.Tree.node (PureVeirTest.Test.Tree.node PureVeirTest.Test.Tree …
total 1: agree 1
-/
#guard_msgs in
#veir_check t32
/--
info: t33: agree: (List.cons 1 (List.cons 2 (List.cons 3 (List.cons 4 (List.cons 5 (List.cons 6 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check t33
/--
info: t34: agree: 20
total 1: agree 1
-/
#guard_msgs in
#veir_check t34
/--
info: t35: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check t35
/--
info: t36: agree: (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 0 (List.cons 1 (List.cons 1 (L …
total 1: agree 1
-/
#guard_msgs in
#veir_check t36
/--
info: t37: agree: (List.cons 154 (List.cons 254 (List.cons 354 List.nil)))
total 1: agree 1
-/
#guard_msgs in
#veir_check t37
/--
info: t38: agree: (List.cons 8 (List.cons 9 List.nil))
total 1: agree 1
-/
#guard_msgs in
#veir_check t38
/--
info: tu1: agree: 160
total 1: agree 1
-/
#guard_msgs in
#veir_check tu1
/--
info: tu2: agree: 123456789864197535
total 1: agree 1
-/
#guard_msgs in
#veir_check tu2
/--
info: tu3: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check tu3
/--
info: tu4: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check tu4
/--
info: tu5: agree: 29
total 1: agree 1
-/
#guard_msgs in
#veir_check tu5
/--
info: tu6: agree: 97
total 1: agree 1
-/
#guard_msgs in
#veir_check tu6
/--
info: tu7: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check tu7
/--
info: tu8: unsupported: unsupported: builtin UInt32.ofBitVec
total 1: unsupported 1
-/
#guard_msgs in
#veir_check tu8
/--
info: tu9: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check tu9
/--
info: tu10: agree: (List.cons 1 (List.cons 0 List.nil))
total 1: agree 1
-/
#guard_msgs in
#veir_check tu10
/--
info: tv1: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check tv1
/--
info: tv2: agree: 10
total 1: agree 1
-/
#guard_msgs in
#veir_check tv2
/--
info: tv3: agree: 42
total 1: agree 1
-/
#guard_msgs in
#veir_check tv3
-- `tv4`, `tv7`: their `Int` and `Array` builtins are emitted since the array-and-integer development as calls of runtime entry
-- points, which the harness does not link: the run fails there
/--
info: tv4: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check tv4
/--
info: tv5: unsupported: unsupported: builtin Array.uget
total 1: unsupported 1
-/
#guard_msgs in
#veir_check tv5
/--
info: tv6: unsupported: unsupported: builtin Array.get!Internal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check tv6
/--
info: tv7: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check tv7
/--
info: tv8: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check tv8
/--
info: tv9: stuck: λpure: stuck
total 1: stuck 1
-/
#guard_msgs in
#veir_check tv9

/--
info: t01: differ: 14 ≠ box 13
total 1: differ 1
-/
#guard_msgs in
set_option veirCheck.perturb true in
#veir_check t01

end PureVeirTest.Test.Mono.ApplyN
