import PureVeirTest.VeirHarness
import PureVeirTest.ImpureExtra

/-!
# VeIR differential tests (the first emitter development), generated from `ImpureExtra.lean` (whose programs it imports): each `#lcnf_check_impure` replaced by `#veir_check`

Programs that reach what the programs of `Test/Diff.lean` and `Test/DiffMono.lean` do not:
constructors with scalar fields (`sset`, `uset`, `sproj`, `uproj`), a `cases` with a `default`
alternative, an enumeration with more than two constructors, an over-application of a top-level
function (`fap` then `ap`), a partial application of a builtin, and closures stored in a data
structure.
-/

/-! The checks of `VeirExtra.lean` with `fvar` emitted as one call of `pg_apply_w<k>`
(and `pg_apply_n`); the expected messages are those of `VeirExtra.lean`. -/
set_option veirCheck.applyN true

set_option linter.unusedVariables false

namespace PureVeirTest.Extra.ApplyN

/-! ### Checks -/
/--
info: x01: agree: 5028
total 1: agree 1
-/
#guard_msgs in
#veir_check x01
/--
info: x02: agree: (PureVeirTest.Extra.SP.mk 18 #9=16 #1=9000 #11=10)
total 1: agree 1
-/
#guard_msgs in
#veir_check x02
/--
info: x03: agree: 57
total 1: agree 1
-/
#guard_msgs in
#veir_check x03
/--
info: x04: agree: (List.cons 1 (List.cons 2 (List.cons 0 (List.cons 0 List.nil))))
total 1: agree 1
-/
#guard_msgs in
#veir_check x04
/--
info: x05: agree: (List.cons 1 (List.cons 0 List.nil))
total 1: agree 1
-/
#guard_msgs in
#veir_check x05
/--
info: x06: agree: (List.cons 12 (List.cons 12 (List.cons 0 (List.cons 0 List.nil))))
total 1: agree 1
-/
#guard_msgs in
#veir_check x06
/--
info: x07: agree: 19
total 1: agree 1
-/
#guard_msgs in
#veir_check x07
/--
info: x08: agree: (List.cons 11 (List.cons 30 (List.cons 8 (List.cons 11 List.nil))))
total 1: agree 1
-/
#guard_msgs in
#veir_check x08
/--
info: x09: agree: 41
total 1: agree 1
-/
#guard_msgs in
#veir_check x09

end PureVeirTest.Extra.ApplyN
