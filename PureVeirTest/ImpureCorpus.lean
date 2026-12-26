import PureVeirTest.Corpus.CorpusTests
import PureVeirTest.Corpus.CorpusDefects
import PureVeirTest.Corpus.BuiltinsCheck
import PureVeirTest.ImpureCheck

/-!
# Differential tests of the impure semantics: the corpus

The checks of `Test/CorpusTests.lean` (the programs of `tests/corpus`), `Test/CorpusDefects.lean` and `Test/BuiltinsCheck.lean`, with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Corpus.Examples
namespace Ex
end Ex
/-- info: PureVeirTest.Corpus.Examples.R_zero = 0 -/
#guard_msgs in
#lcnf_check_impure R_zero
/-- info: PureVeirTest.Corpus.Examples.R_two = 2 -/
#guard_msgs in
#lcnf_check_impure R_two
/-- info: PureVeirTest.Corpus.Examples.R_six = 6 -/
#guard_msgs in
#lcnf_check_impure R_six
/-- info: PureVeirTest.Corpus.Examples.R_eight = 8 -/
#guard_msgs in
#lcnf_check_impure R_eight
/-- info: PureVeirTest.Corpus.Examples.R_nine = 9 -/
#guard_msgs in
#lcnf_check_impure R_nine
/-- info: PureVeirTest.Corpus.Examples.R_five = 5 -/
#guard_msgs in
#lcnf_check_impure R_five
/-- info: PureVeirTest.Corpus.Examples.R_isZeroSix = 0 -/
#guard_msgs in
#lcnf_check_impure R_isZeroSix
/-- info: PureVeirTest.Corpus.Examples.R_isZeroZero = 1 -/
#guard_msgs in
#lcnf_check_impure R_isZeroZero
/-- info: PureVeirTest.Corpus.Examples.R_notAnd = 1 -/
#guard_msgs in
#lcnf_check_impure R_notAnd
/-- info: PureVeirTest.Corpus.Examples.R_pickN = 3 -/
#guard_msgs in
#lcnf_check_impure R_pickN
/-- info: PureVeirTest.Corpus.Examples.R_pidTwoLevels = 6 -/
#guard_msgs in
#lcnf_check_impure R_pidTwoLevels
/-- info: PureVeirTest.Corpus.Examples.R_compEx = 6 -/
#guard_msgs in
#lcnf_check_impure R_compEx
/-- info: PureVeirTest.Corpus.Examples.R_pflipEx = 2 -/
#guard_msgs in
#lcnf_check_impure R_pflipEx
/-- info: PureVeirTest.Corpus.Examples.R_sixU1 = 6 -/
#guard_msgs in
#lcnf_check_impure R_sixU1
/-- info: PureVeirTest.Corpus.Examples.R_fourAt = 4 -/
#guard_msgs in
#lcnf_check_impure R_fourAt
/-- info: PureVeirTest.Corpus.Examples.R_fourF = 4 -/
#guard_msgs in
#lcnf_check_impure R_fourF
/-- info: PureVeirTest.Corpus.Examples.R_fourE' = 4 -/
#guard_msgs in
#lcnf_check_impure R_fourE'
/-- info: PureVeirTest.Corpus.Examples.R_pairEx = 1 -/
#guard_msgs in
#lcnf_check_impure R_pairEx
/-- info: PureVeirTest.Corpus.Examples.R_polyEx = 1 -/
#guard_msgs in
#lcnf_check_impure R_polyEx
/-- info: PureVeirTest.Corpus.Examples.R_polyExPid = 1 -/
#guard_msgs in
#lcnf_check_impure R_polyExPid
/-- info: PureVeirTest.Corpus.Examples.R_theoremFnArg = 2 -/
#guard_msgs in
#lcnf_check_impure R_theoremFnArg
/-- info: PureVeirTest.Corpus.Examples.R_lambdaProofArg = 2 -/
#guard_msgs in
#lcnf_check_impure R_lambdaProofArg
/-- info: PureVeirTest.Corpus.Examples.R_letVal = 4 -/
#guard_msgs in
#lcnf_check_impure R_letVal
/-- info: PureVeirTest.Corpus.Examples.R_letType = 3 -/
#guard_msgs in
#lcnf_check_impure R_letType
/-- info: PureVeirTest.Corpus.Examples.R_letFun = 4 -/
#guard_msgs in
#lcnf_check_impure R_letFun
/-- info: PureVeirTest.Corpus.Examples.R_haveVal = 9 -/
#guard_msgs in
#lcnf_check_impure R_haveVal
/-- info: PureVeirTest.Corpus.Examples.R_letInner = 4 -/
#guard_msgs in
#lcnf_check_impure R_letInner
/-- info: PureVeirTest.Corpus.Examples.R_seven = 7 -/
#guard_msgs in
#lcnf_check_impure R_seven
/-- info: PureVeirTest.Corpus.Examples.R_opaqueEx = 3 -/
#guard_msgs in
#lcnf_check_impure R_opaqueEx
/-- info: PureVeirTest.Corpus.Examples.R_implEx = 4 -/
#guard_msgs in
#lcnf_check_impure R_implEx
/-- info: PureVeirTest.Corpus.Examples.R_attrEx = 2 -/
#guard_msgs in
#lcnf_check_impure R_attrEx
/-- info: PureVeirTest.Corpus.Examples.R_lamProofArg' = 6 -/
#guard_msgs in
#lcnf_check_impure R_lamProofArg'
/-- info: PureVeirTest.Corpus.Examples.R_thmProofArg' = 6 -/
#guard_msgs in
#lcnf_check_impure R_thmProofArg'
/-- info: PureVeirTest.Corpus.Examples.R_letProof' = 6 -/
#guard_msgs in
#lcnf_check_impure R_letProof'
/-- info: PureVeirTest.Corpus.Examples.R_passProofEx' = 3 -/
#guard_msgs in
#lcnf_check_impure R_passProofEx'
/-- info: PureVeirTest.Corpus.Examples.R_mixUEx = 6 -/
#guard_msgs in
#lcnf_check_impure R_mixUEx
/-- info: PureVeirTest.Corpus.Examples.R_letSortAlias = 6 -/
#guard_msgs in
#lcnf_check_impure R_letSortAlias
/-- info: PureVeirTest.Corpus.Examples.R_topLet = 4 -/
#guard_msgs in
#lcnf_check_impure R_topLet
end PureVeirTest.Corpus.Examples
namespace PureVeirTest.Corpus.Defects
namespace Defects
end Defects
/-- info: PureVeirTest.Corpus.Defects.Defects.seven = 7 -/
#guard_msgs in
#lcnf_check_impure Defects.seven
/-- info: PureVeirTest.Corpus.Defects.Defects.«ns"q».f_t = 1 -/
#guard_msgs in
#lcnf_check_impure Defects.«ns"q».f_t
/-- info: PureVeirTest.Corpus.Defects.Defects.useQ_t = 0 -/
#guard_msgs in
#lcnf_check_impure Defects.useQ_t
/-- info: PureVeirTest.Corpus.Defects.Defects.collide_t = 3 -/
#guard_msgs in
#lcnf_check_impure Defects.collide_t
/-- info: PureVeirTest.Corpus.Defects.Defects.strlit = "abc" -/
#guard_msgs in
#lcnf_check_impure Defects.strlit
/-- info: PureVeirTest.Corpus.Defects.Defects.biglit = 5000000000000000000 -/
#guard_msgs in
#lcnf_check_impure Defects.biglit
/-- info: PureVeirTest.Corpus.Defects.Defects.viaCases_t = 2 -/
#guard_msgs in
#lcnf_check_impure Defects.viaCases_t
/-- info: PureVeirTest.Corpus.Defects.Defects.andElim_t = 7 -/
#guard_msgs in
#lcnf_check_impure Defects.andElim_t
/-- info: PureVeirTest.Corpus.Defects.Defects.castTo_t = 3 -/
#guard_msgs in
#lcnf_check_impure Defects.castTo_t
/-- info: PureVeirTest.Corpus.Defects.Defects.log2_t = 3 -/
#guard_msgs in
#lcnf_check_impure Defects.log2_t
/-- info: PureVeirTest.Corpus.Defects.Defects.rsVal_t = 3 -/
#guard_msgs in
#lcnf_check_impure Defects.rsVal_t
/-- info: PureVeirTest.Corpus.Defects.Defects.fooI_t = 1 -/
#guard_msgs in
#lcnf_check_impure Defects.fooI_t
/-- info: PureVeirTest.Corpus.Defects.Defects.fastId_t = 2 -/
#guard_msgs in
#lcnf_check_impure Defects.fastId_t
/--
info: PureVeirTest.Corpus.Defects.Defects.toMy_t = (PureVeirTest.Corpus.Defects.Defects.MyNat.s (PureVeirTest.Corpus.Defects.Defects.MyNat.s (PureVeirTest.Corpus.Defects.Defects.MyNat.s (PureVeirTest.Corpus.Defects.Defects.MyNat.s PureVeirTest.Corpus.Defects.Defects.MyNat.z))))
-/
#guard_msgs in
#lcnf_check_impure Defects.toMy_t
end PureVeirTest.Corpus.Defects
namespace PureVeirTest.Corpus.Names
namespace Nm
end Nm
/-- info: PureVeirTest.Corpus.Names.N_R_collision = 3 -/
#guard_msgs in
#lcnf_check_impure N_R_collision
/-- info: PureVeirTest.Corpus.Names.N_R_dotBoth = 6 -/
#guard_msgs in
#lcnf_check_impure N_R_dotBoth
end PureVeirTest.Corpus.Names
namespace PureVeirTest.Corpus.NearMiss
namespace NM
end NM
/-- info: PureVeirTest.Corpus.NearMiss.NM.natLit = 3 -/
#guard_msgs in
#lcnf_check_impure NM.natLit
/-- info: PureVeirTest.Corpus.NearMiss.NM.matchEx = 0 -/
#guard_msgs in
#lcnf_check_impure NM.matchEx
/-- info: PureVeirTest.Corpus.NearMiss.NM_R_pairFst = 2 -/
#guard_msgs in
#lcnf_check_impure NM_R_pairFst
/-- info: PureVeirTest.Corpus.NearMiss.NM_R_church3 = 3 -/
#guard_msgs in
#lcnf_check_impure NM_R_church3
end PureVeirTest.Corpus.NearMiss
namespace PureVeirTest.Corpus.PortProbe
namespace Tiny
end Tiny
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.double_t = 6 -/
#guard_msgs in
#lcnf_check_impure Tiny.double_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.fact_t = 24 -/
#guard_msgs in
#lcnf_check_impure Tiny.fact_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.usePred_t = 2 -/
#guard_msgs in
#lcnf_check_impure Tiny.usePred_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.useHalf_t = 3 -/
#guard_msgs in
#lcnf_check_impure Tiny.useHalf_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.width_t = 3 -/
#guard_msgs in
#lcnf_check_impure Tiny.width_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.colorCode_t = 1 -/
#guard_msgs in
#lcnf_check_impure Tiny.colorCode_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.secondN_t = 1 -/
#guard_msgs in
#lcnf_check_impure Tiny.secondN_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.predOr0_t = 2 -/
#guard_msgs in
#lcnf_check_impure Tiny.predOr0_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.ptEqN_t = 1 -/
#guard_msgs in
#lcnf_check_impure Tiny.ptEqN_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.shapeEq_t = 111 -/
#guard_msgs in
#lcnf_check_impure Tiny.shapeEq_t
/-- info: PureVeirTest.Corpus.PortProbe.Tiny.bigEq_t = 111 -/
#guard_msgs in
#lcnf_check_impure Tiny.bigEq_t
end PureVeirTest.Corpus.PortProbe

namespace PureVeirTest.Test.Defects
/-- info: PureVeirTest.Test.Defects.d1 = 5 -/
#guard_msgs in
#lcnf_check_impure d1
/-- info: PureVeirTest.Test.Defects.d2 = 6 -/
#guard_msgs in
#lcnf_check_impure d2
#guard_msgs (drop info) in
#lcnf_check_impure d3
end PureVeirTest.Test.Defects

namespace PureVeirTest.Test.Builtins
/--
info: PureVeirTest.Test.Builtins.b14 = (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 0 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure b14
/-- info: PureVeirTest.Test.Builtins.b15 = 2 -/
#guard_msgs in
#lcnf_check_impure b15
/--
info: PureVeirTest.Test.Builtins.b01 = (List.cons (Int.ofNat 22) (List.cons (Int.ofNat 12) (List.cons (Int.ofNat 85) (List.cons (Int.ofNat 3) (List.cons (Int.ofNat 2) (List.cons (Int.negSucc 16) (List.cons (Int.negSucc 11) (List.cons (Int.negSucc 21) (List.cons (Int.negSucc 84) (List.cons (Int.negSucc 3) (List.cons (Int.ofNat 3) (List.cons (Int.ofNat 17) (List.cons (Int.ofNat 12) (List.cons (Int.ofNat 22) (List.cons (Int.negSucc 84) (List.cons (Int.negSucc 2) (List.cons (Int.ofNat 2) (List.cons (Int.negSucc 16) (List.cons (Int.negSucc 21) (List.cons (Int.negSucc 11) (List.cons (Int.ofNat 85) (List.cons (Int.ofNat 4) (List.cons (Int.ofNat 3) (List.cons (Int.ofNat 17) (List.cons (Int.ofNat 3) (List.cons (Int.ofNat 3) (List.cons (Int.ofNat 0) (List.cons (Int.ofNat 0) (List.cons (Int.ofNat 3) (List.cons (Int.negSucc 2) List.nil))))))))))))))))))))))))))))))
-/
#guard_msgs in
#lcnf_check_impure b01
/--
info: PureVeirTest.Test.Builtins.b02 = (List.cons 0 (List.cons 1 (List.cons 1 (List.cons 1 (List.cons 0 (List.cons 1 (List.cons 0 (List.cons 0 (List.cons 0 List.nil)))))))))
-/
#guard_msgs in
#lcnf_check_impure b02
/-- info: PureVeirTest.Test.Builtins.b03 = (List.cons 7 (List.cons 7 (List.cons 0 List.nil))) -/
#guard_msgs in
#lcnf_check_impure b03
/--
info: PureVeirTest.Test.Builtins.b04 = (List.cons 0 (List.cons 1 (List.cons 4 (List.cons 9 (List.cons 16 (List.cons 25 List.nil))))))
-/
#guard_msgs in
#lcnf_check_impure b04
/-- info: PureVeirTest.Test.Builtins.b05 = 6 -/
#guard_msgs in
#lcnf_check_impure b05
/--
info: PureVeirTest.Test.Builtins.b06 = (List.cons 9 (List.cons 9 (List.cons 9 (List.cons 99 (List.cons 77 List.nil)))))
-/
#guard_msgs in
#lcnf_check_impure b06
/--
info: PureVeirTest.Test.Builtins.b07 = (List.cons 0 (List.cons 1 (List.cons 100 (List.cons 9 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure b07
/--
info: PureVeirTest.Test.Builtins.b08 = (List.cons 0 (List.cons 50 (List.cons 4 (List.cons 9 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure b08
/--
info: PureVeirTest.Test.Builtins.b09 = (List.cons 16 (List.cons 1 (List.cons 4 (List.cons 9 (List.cons 0 List.nil)))))
-/
#guard_msgs in
#lcnf_check_impure b09
/-- info: PureVeirTest.Test.Builtins.b10 = (List.cons 0 (List.cons 1 (List.cons 4 List.nil))) -/
#guard_msgs in
#lcnf_check_impure b10
/-- info: PureVeirTest.Test.Builtins.b11 = (List.cons 8 (List.cons 8 (List.cons 8 List.nil))) -/
#guard_msgs in
#lcnf_check_impure b11
/-- info: PureVeirTest.Test.Builtins.b12 = (List.cons 4 List.nil) -/
#guard_msgs in
#lcnf_check_impure b12
/--
info: PureVeirTest.Test.Builtins.b13 = (List.cons 1 (List.cons 2 (List.cons 3 (List.cons 5 (List.cons 7 (List.cons 8 (List.cons 9 List.nil)))))))
-/
#guard_msgs in
#lcnf_check_impure b13
end PureVeirTest.Test.Builtins
