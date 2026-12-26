import PureVeirTest.Corpus.CorpusTests
import PureVeirTest.Corpus.CorpusDefects
import PureVeirTest.Corpus.BuiltinsCheck
import PureVeirTest.VeirHarness

/-!
# VeIR differential tests (the first emitter development), generated from `ImpureCorpus.lean`: each `#lcnf_check_impure` replaced by `#veir_check`

The checks of `Test/CorpusTests.lean` (the programs of `tests/corpus`), `Test/CorpusDefects.lean` and `Test/BuiltinsCheck.lean`, with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

/-! The checks of `VeirCorpus.lean` with `fvar` emitted as one call of `pg_apply_w<k>`
(and `pg_apply_n`); the expected messages are those of `VeirCorpus.lean`. -/
set_option veirCheck.applyN true

set_option linter.unusedVariables false

namespace PureVeirTest.Corpus.Examples.ApplyN
/--
info: R_zero: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check R_zero
/--
info: R_two: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check R_two
/--
info: R_six: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_six
/--
info: R_eight: agree: 8
total 1: agree 1
-/
#guard_msgs in
#veir_check R_eight
/--
info: R_nine: agree: 9
total 1: agree 1
-/
#guard_msgs in
#veir_check R_nine
/--
info: R_five: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check R_five
/--
info: R_isZeroSix: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check R_isZeroSix
/--
info: R_isZeroZero: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check R_isZeroZero
/--
info: R_notAnd: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check R_notAnd
/--
info: R_pickN: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check R_pickN
/--
info: R_pidTwoLevels: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_pidTwoLevels
/--
info: R_compEx: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_compEx
/--
info: R_pflipEx: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check R_pflipEx
/--
info: R_sixU1: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_sixU1
/--
info: R_fourAt: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_fourAt
/--
info: R_fourF: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_fourF
/--
info: R_fourE': agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_fourE'
/--
info: R_pairEx: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check R_pairEx
/--
info: R_polyEx: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check R_polyEx
/--
info: R_polyExPid: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check R_polyExPid
/--
info: R_theoremFnArg: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check R_theoremFnArg
/--
info: R_lambdaProofArg: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check R_lambdaProofArg
/--
info: R_letVal: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letVal
/--
info: R_letType: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letType
/--
info: R_letFun: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letFun
/--
info: R_haveVal: agree: 9
total 1: agree 1
-/
#guard_msgs in
#veir_check R_haveVal
/--
info: R_letInner: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letInner
/--
info: R_seven: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check R_seven
/--
info: R_opaqueEx: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check R_opaqueEx
/--
info: R_implEx: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_implEx
/--
info: R_attrEx: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check R_attrEx
/--
info: R_lamProofArg': agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_lamProofArg'
/--
info: R_thmProofArg': agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_thmProofArg'
/--
info: R_letProof': agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letProof'
/--
info: R_passProofEx': agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check R_passProofEx'
/--
info: R_mixUEx: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_mixUEx
/--
info: R_letSortAlias: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check R_letSortAlias
/--
info: R_topLet: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check R_topLet
end PureVeirTest.Corpus.Examples.ApplyN
namespace PureVeirTest.Corpus.Defects.ApplyN
/--
info: seven: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.seven
/--
info: f_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.«ns"q».f_t
/--
info: useQ_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.useQ_t
/--
info: collide_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.collide_t
/--
info: strlit: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check Defects.strlit
/--
info: biglit: agree: 5000000000000000000
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.biglit
/--
info: viaCases_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.viaCases_t
/--
info: andElim_t: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.andElim_t
/--
info: castTo_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.castTo_t
/--
info: log2_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.log2_t
/--
info: rsVal_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.rsVal_t
/--
info: fooI_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.fooI_t
/--
info: fastId_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.fastId_t
/--
info: toMy_t: agree: (PureVeirTest.Corpus.Defects.Defects.MyNat.s (PureVeirTest.Corpus.Defects.Defect …
total 1: agree 1
-/
#guard_msgs in
#veir_check Defects.toMy_t
end PureVeirTest.Corpus.Defects.ApplyN
namespace PureVeirTest.Corpus.Names.ApplyN
/--
info: N_R_collision: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check N_R_collision
/--
info: N_R_dotBoth: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check N_R_dotBoth
end PureVeirTest.Corpus.Names.ApplyN
namespace PureVeirTest.Corpus.NearMiss.ApplyN
/--
info: natLit: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check NM.natLit
/--
info: matchEx: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check NM.matchEx
/--
info: NM_R_pairFst: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check NM_R_pairFst
/--
info: NM_R_church3: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check NM_R_church3
end PureVeirTest.Corpus.NearMiss.ApplyN
namespace PureVeirTest.Corpus.PortProbe.ApplyN
/--
info: double_t: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.double_t
/--
info: fact_t: agree: 24
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.fact_t
/--
info: usePred_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.usePred_t
/--
info: useHalf_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.useHalf_t
/--
info: width_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.width_t
/--
info: colorCode_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.colorCode_t
/--
info: secondN_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.secondN_t
/--
info: predOr0_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.predOr0_t
/--
info: ptEqN_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.ptEqN_t
/--
info: shapeEq_t: agree: 111
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.shapeEq_t
/--
info: bigEq_t: agree: 111
total 1: agree 1
-/
#guard_msgs in
#veir_check Tiny.bigEq_t
end PureVeirTest.Corpus.PortProbe.ApplyN

namespace PureVeirTest.Test.Defects.ApplyN
/--
info: d1: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check d1
/--
info: d2: agree: 6
total 1: agree 1
-/
#guard_msgs in
#veir_check d2
#guard_msgs (drop info) in
#veir_check d3
end PureVeirTest.Test.Defects.ApplyN

namespace PureVeirTest.Test.Builtins.ApplyN
/--
info: b14: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b14
/--
info: b15: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check b15
-- `b01`, `b03`, `b05`: their `Int` and `Array` builtins are emitted since the array-and-integer development as calls of runtime
-- entry points, which the harness does not link: the run fails there
/--
info: b01: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check b01
/--
info: b02: unsupported: unsupported: builtin Int.decEq
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b02
/--
info: b03: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check b03
/--
info: b04: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b04
/--
info: b05: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check b05
/--
info: b06: unsupported: unsupported: builtin Array.get!Internal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b06
/--
info: b07: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b07
/--
info: b08: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b08
/--
info: b09: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b09
/--
info: b10: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b10
/--
info: b11: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b11
/--
info: b12: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b12
/--
info: b13: unsupported: unsupported: builtin Array.toList
total 1: unsupported 1
-/
#guard_msgs in
#veir_check b13
end PureVeirTest.Test.Builtins.ApplyN
