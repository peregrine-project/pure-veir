import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.ImpureCheck

/-!
# Differential tests of the impure semantics: tests/regress

The checks of `Test/CorpusRegress.lean` (the programs of `tests/regress`), with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Regress.cases
namespace Cases
end Cases
/-- info: PureVeirTest.Regress.cases.Cases.and_t = 0 -/
#guard_msgs in
#lcnf_check_impure Cases.and_t
/-- info: PureVeirTest.Regress.cases.Cases.eqN_t = 1 -/
#guard_msgs in
#lcnf_check_impure Cases.eqN_t
/-- info: PureVeirTest.Regress.cases.Cases.isRed_t = 0 -/
#guard_msgs in
#lcnf_check_impure Cases.isRed_t
/--
info: PureVeirTest.Regress.cases.Cases.pick_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z))
-/
#guard_msgs in
#lcnf_check_impure Cases.pick_t
/--
info: PureVeirTest.Regress.cases.Cases.leftOr_t = (PureVeirTest.Regress.cases.Cases.Tree.node PureVeirTest.Regress.cases.Cases.Tree.leaf (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z) PureVeirTest.Regress.cases.Cases.Tree.leaf)
-/
#guard_msgs in
#lcnf_check_impure Cases.leftOr_t
/--
info: PureVeirTest.Regress.cases.Cases.root_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z))
-/
#guard_msgs in
#lcnf_check_impure Cases.root_t
/--
info: PureVeirTest.Regress.cases.Cases.second_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z))
-/
#guard_msgs in
#lcnf_check_impure Cases.second_t
/-- info: PureVeirTest.Regress.cases.Cases.colorOf_t = 2 -/
#guard_msgs in
#lcnf_check_impure Cases.colorOf_t
/--
info: PureVeirTest.Regress.cases.Cases.code_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)))
-/
#guard_msgs in
#lcnf_check_impure Cases.code_t
/--
info: PureVeirTest.Regress.cases.Cases.redCode_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z))
-/
#guard_msgs in
#lcnf_check_impure Cases.redCode_t
/-- info: PureVeirTest.Regress.cases.Cases.step_t = 1 -/
#guard_msgs in
#lcnf_check_impure Cases.step_t
/--
info: PureVeirTest.Regress.cases.Cases.stepN_t = (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)
-/
#guard_msgs in
#lcnf_check_impure Cases.stepN_t
/--
info: PureVeirTest.Regress.cases.Cases.applyTo_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)))
-/
#guard_msgs in
#lcnf_check_impure Cases.applyTo_t
/--
info: PureVeirTest.Regress.cases.Cases.viaElim_t = (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z))
-/
#guard_msgs in
#lcnf_check_impure Cases.viaElim_t
/-- info: PureVeirTest.Regress.cases.Cases.check = 1 -/
#guard_msgs in
#lcnf_check_impure Cases.check
/--
info: PureVeirTest.Regress.cases.Cases.optVal_t = (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)
-/
#guard_msgs in
#lcnf_check_impure Cases.optVal_t
/-- info: PureVeirTest.Regress.cases.Cases.isZero_t = 1 -/
#guard_msgs in
#lcnf_check_impure Cases.isZero_t
/-- info: PureVeirTest.Regress.cases.Cases.sub2_t = 3 -/
#guard_msgs in
#lcnf_check_impure Cases.sub2_t
/-- info: PureVeirTest.Regress.cases.Cases.predSub2_t = 2 -/
#guard_msgs in
#lcnf_check_impure Cases.predSub2_t
/-- info: PureVeirTest.Regress.cases.Cases.natCase_t = 3 -/
#guard_msgs in
#lcnf_check_impure Cases.natCase_t
/-- info: PureVeirTest.Regress.cases.Cases.negPart_t = 2 -/
#guard_msgs in
#lcnf_check_impure Cases.negPart_t
/-- info: PureVeirTest.Regress.cases.Cases.natPart_t = 4 -/
#guard_msgs in
#lcnf_check_impure Cases.natPart_t
/-- info: PureVeirTest.Regress.cases.Cases.neg_t = (Int.negSucc 2) -/
#guard_msgs in
#lcnf_check_impure Cases.neg_t
/-- info: PureVeirTest.Regress.cases.Cases.negOr_t = (Int.ofNat 2) -/
#guard_msgs in
#lcnf_check_impure Cases.negOr_t
/-- info: PureVeirTest.Regress.cases.Cases.intCase_t = 4 -/
#guard_msgs in
#lcnf_check_impure Cases.intCase_t
end PureVeirTest.Regress.cases
namespace PureVeirTest.Regress.lcnf
namespace More
end More
/--
info: PureVeirTest.Regress.lcnf.More.add_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)))
-/
#guard_msgs in
#lcnf_check_impure More.add_t
/-- info: PureVeirTest.Regress.lcnf.More.eq_t = 1 -/
#guard_msgs in
#lcnf_check_impure More.eq_t
/-- info: PureVeirTest.Regress.lcnf.More.both_t = 0 -/
#guard_msgs in
#lcnf_check_impure More.both_t
/-- info: PureVeirTest.Regress.lcnf.More.even_t = 0 -/
#guard_msgs in
#lcnf_check_impure More.even_t
/-- info: PureVeirTest.Regress.lcnf.More.odd_t = 1 -/
#guard_msgs in
#lcnf_check_impure More.odd_t
/--
info: PureVeirTest.Regress.lcnf.More.joinPoint_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z))
-/
#guard_msgs in
#lcnf_check_impure More.joinPoint_t
/--
info: PureVeirTest.Regress.lcnf.More.joinShared_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z))))
-/
#guard_msgs in
#lcnf_check_impure More.joinShared_t
/--
info: PureVeirTest.Regress.lcnf.More.swap_t = (PureVeirTest.Regress.lcnf.More.Pt.mk (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z))) (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z))
-/
#guard_msgs in
#lcnf_check_impure More.swap_t
/--
info: PureVeirTest.Regress.lcnf.More.total_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z))
-/
#guard_msgs in
#lcnf_check_impure More.total_t
/--
info: PureVeirTest.Regress.lcnf.More.localFun_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)))))
-/
#guard_msgs in
#lcnf_check_impure More.localFun_t
/--
info: PureVeirTest.Regress.lcnf.More.partialApp_t = (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVeirTest.Regress.lcnf.More.LN.z)))
-/
#guard_msgs in
#lcnf_check_impure More.partialApp_t
/-- info: PureVeirTest.Regress.lcnf.More.allT_t = 0 -/
#guard_msgs in
#lcnf_check_impure More.allT_t
/-- info: PureVeirTest.Regress.lcnf.More.more = 1 -/
#guard_msgs in
#lcnf_check_impure More.more
end PureVeirTest.Regress.lcnf
namespace PureVeirTest.Regress.lcnf_behaviour
namespace LcnfBehaviour
end LcnfBehaviour
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.len_t = 3 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.len_t
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.headOr_t = 4 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.headOr_t
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.headOr_t2 = 7 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.headOr_t2
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.firstOrPanic_t = 3 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.firstOrPanic_t
/--
info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.mapAdd_t = (List.cons 2 (List.cons 3 (List.cons 4 List.nil)))
-/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.mapAdd_t
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.strLen_t = 1 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.strLen_t
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.strLen_t2 = 0 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.strLen_t2
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.sumTo_t = 55 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.sumTo_t
/-- info: PureVeirTest.Regress.lcnf_behaviour.LcnfBehaviour.lam_t = 7 -/
#guard_msgs in
#lcnf_check_impure LcnfBehaviour.lam_t
end PureVeirTest.Regress.lcnf_behaviour
namespace PureVeirTest.Regress.lcnf_pure
namespace LcnfPure
end LcnfPure
/--
info: PureVeirTest.Regress.lcnf_pure.LcnfPure.code_t = PureVeirTest.Regress.lcnf_pure.LcnfPure.N.z
-/
#guard_msgs in
#lcnf_check_impure LcnfPure.code_t
end PureVeirTest.Regress.lcnf_pure
namespace PureVeirTest.Regress.alt_type
namespace AltType
end AltType
/-- info: PureVeirTest.Regress.alt_type.AltType.check = 1 -/
#guard_msgs in
#lcnf_check_impure AltType.check
/-- info: PureVeirTest.Regress.alt_type.AltType.viaAlias_t = 1 -/
#guard_msgs in
#lcnf_check_impure AltType.viaAlias_t
/-- info: PureVeirTest.Regress.alt_type.AltType.viaFamily_t = 1 -/
#guard_msgs in
#lcnf_check_impure AltType.viaFamily_t
end PureVeirTest.Regress.alt_type
namespace PureVeirTest.Regress.alt_type_pure
namespace ATP
end ATP
/-- info: PureVeirTest.Regress.alt_type_pure.ATP.aliasT = 1 -/
#guard_msgs in
#lcnf_check_impure ATP.aliasT
/-- info: PureVeirTest.Regress.alt_type_pure.ATP.famT = 1 -/
#guard_msgs in
#lcnf_check_impure ATP.famT
/-- info: PureVeirTest.Regress.alt_type_pure.ATP.selT = 1 -/
#guard_msgs in
#lcnf_check_impure ATP.selT
end PureVeirTest.Regress.alt_type_pure
namespace PureVeirTest.Regress.arity_type
namespace AT
end AT
/-- info: PureVeirTest.Regress.arity_type.AT.t = 5 -/
#guard_msgs in
#lcnf_check_impure AT.t
/-- info: PureVeirTest.Regress.arity_type.AT.usePT = 3 -/
#guard_msgs in
#lcnf_check_impure AT.usePT
end PureVeirTest.Regress.arity_type
namespace PureVeirTest.Regress.auto_inline
/--
info: PureVeirTest.Regress.auto_inline.run = (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s PureVeirTest.Regress.auto_inline.N.z))))))))))))))))
-/
#guard_msgs in
#lcnf_check_impure run
/--
info: PureVeirTest.Regress.auto_inline.useAll_t = (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s PureVeirTest.Regress.auto_inline.N.z)))))))))))))))
-/
#guard_msgs in
#lcnf_check_impure useAll_t
end PureVeirTest.Regress.auto_inline
namespace PureVeirTest.Regress.block_names
namespace BlockNames
end BlockNames
/-- info: PureVeirTest.Regress.block_names.BlockNames.pick = 1 -/
#guard_msgs in
#lcnf_check_impure BlockNames.pick
/-- info: PureVeirTest.Regress.block_names.BlockNames.useBoth = 0 -/
#guard_msgs in
#lcnf_check_impure BlockNames.useBoth
end PureVeirTest.Regress.block_names
namespace PureVeirTest.Regress.cases_type
namespace CT
end CT
/-- info: PureVeirTest.Regress.cases_type.CT.useD = 0 -/
#guard_msgs in
#lcnf_check_impure CT.useD
end PureVeirTest.Regress.cases_type
namespace PureVeirTest.Regress.collect_deps
namespace F
end F
namespace F
end F
/-- info: PureVeirTest.Regress.collect_deps.neg_t = 1 -/
#guard_msgs in
#lcnf_check_impure neg_t
/-- info: PureVeirTest.Regress.collect_deps.p2_t = 1 -/
#guard_msgs in
#lcnf_check_impure p2_t
/-- info: PureVeirTest.Regress.collect_deps.isZero_t = 0 -/
#guard_msgs in
#lcnf_check_impure isZero_t
/-- info: PureVeirTest.Regress.collect_deps.slowNeg_t = 0 -/
#guard_msgs in
#lcnf_check_impure slowNeg_t
/-- info: PureVeirTest.Regress.collect_deps.ixVal_t = 1 -/
#guard_msgs in
#lcnf_check_impure ixVal_t
/-- info: PureVeirTest.Regress.collect_deps.unitArg_t = 1 -/
#guard_msgs in
#lcnf_check_impure unitArg_t
/-- info: PureVeirTest.Regress.collect_deps.unitCase_t = 1 -/
#guard_msgs in
#lcnf_check_impure unitCase_t
/-- info: PureVeirTest.Regress.collect_deps.F.mz = PureVeirTest.Regress.collect_deps.F.M2.z -/
#guard_msgs in
#lcnf_check_impure F.mz
/-- info: PureVeirTest.Regress.collect_deps.F.Q.q' = PureVeirTest.Regress.collect_deps.«F.Q».q -/
#guard_msgs in
#lcnf_check_impure F.Q.q'
/-- info: PureVeirTest.Regress.collect_deps.useQs_t = PureVeirTest.Regress.collect_deps.F.Q.q -/
#guard_msgs in
#lcnf_check_impure useQs_t
/-- info: PureVeirTest.Regress.collect_deps.useBlk = 0 -/
#guard_msgs in
#lcnf_check_impure useBlk
/-- info: PureVeirTest.Regress.collect_deps.RB.y = PureVeirTest.Regress.collect_deps.RB.x -/
#guard_msgs in
#lcnf_check_impure RB.y
end PureVeirTest.Regress.collect_deps
namespace PureVeirTest.Regress.compiler_api
namespace Api
end Api
/--
info: PureVeirTest.Regress.compiler_api.Api.ptSum_t = (PureVeirTest.Regress.compiler_api.Api.N.s (PureVeirTest.Regress.compiler_api.Api.N.s (PureVeirTest.Regress.compiler_api.Api.N.s PureVeirTest.Regress.compiler_api.Api.N.z)))
-/
#guard_msgs in
#lcnf_check_impure Api.ptSum_t
/--
info: PureVeirTest.Regress.compiler_api.Api.names_t = (PureVeirTest.Regress.compiler_api.Api.Pt.mk PureVeirTest.Regress.compiler_api.Api.N.z (PureVeirTest.Regress.compiler_api.Api.N.s PureVeirTest.Regress.compiler_api.Api.N.z))
-/
#guard_msgs in
#lcnf_check_impure Api.names_t
/-- info: PureVeirTest.Regress.compiler_api.Api.slowIf_t = PureVeirTest.Regress.compiler_api.Api.N.z -/
#guard_msgs in
#lcnf_check_impure Api.slowIf_t
end PureVeirTest.Regress.compiler_api
namespace PureVeirTest.Regress.entry_route
namespace ER
end ER
/-- info: PureVeirTest.Regress.entry_route.ER.useMN = 0 -/
#guard_msgs in
#lcnf_check_impure ER.useMN
/-- info: PureVeirTest.Regress.entry_route.ER.nvp = 1 -/
#guard_msgs in
#lcnf_check_impure ER.nvp
/-- info: PureVeirTest.Regress.entry_route.ER.nvk = 1 -/
#guard_msgs in
#lcnf_check_impure ER.nvk
end PureVeirTest.Regress.entry_route
namespace PureVeirTest.Regress.irreducible
namespace Irr
end Irr
/--
error: #lcnf_check_impure: PureVeirTest.Regress.irreducible.Irr.useFI: the replay of [PureVeirTest.Regress.irreducible.Irr.useFI] fails: function expected
  Irr.negI Irr.B.f
-/
#guard_msgs in
#lcnf_check_impure Irr.useFI
end PureVeirTest.Regress.irreducible
namespace PureVeirTest.Regress.meta_quot_rec
namespace MQR
end MQR
/-- info: PureVeirTest.Regress.meta_quot_rec.MQR.useLift = 7 -/
#guard_msgs in
#lcnf_check_impure MQR.useLift
/-- info: PureVeirTest.Regress.meta_quot_rec.MQR.usePart = 7 -/
#guard_msgs in
#lcnf_check_impure MQR.usePart
/-- info: PureVeirTest.Regress.meta_quot_rec.MQR.useOver = 7 -/
#guard_msgs in
#lcnf_check_impure MQR.useOver
/-- info: PureVeirTest.Regress.meta_quot_rec.MQR.useQuotient = 7 -/
#guard_msgs in
#lcnf_check_impure MQR.useQuotient
end PureVeirTest.Regress.meta_quot_rec
namespace PureVeirTest.Regress.mli
/-- info: PureVeirTest.Regress.mli.rInt_t = (Int.negSucc 2) -/
#guard_msgs in
#lcnf_check_impure rInt_t
/-- info: PureVeirTest.Regress.mli.rOpt_t = (Option.some 4) -/
#guard_msgs in
#lcnf_check_impure rOpt_t
/--
info: PureVeirTest.Regress.mli.rArr_t = (Array.mk (List.cons 1 (List.cons 2 (List.cons 3 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure rArr_t
/-- info: PureVeirTest.Regress.mli.rPair_t = (Prod.mk 3 1) -/
#guard_msgs in
#lcnf_check_impure rPair_t
/-- info: PureVeirTest.Regress.mli.rNestL_t = (Prod.mk (Prod.mk 1 2) 3) -/
#guard_msgs in
#lcnf_check_impure rNestL_t
/-- info: PureVeirTest.Regress.mli.rNestR_t = (Prod.mk 1 (Prod.mk 2 3)) -/
#guard_msgs in
#lcnf_check_impure rNestR_t
/--
info: PureVeirTest.Regress.mli.rListPair_t = (List.cons (Prod.mk 1 2) (List.cons (Prod.mk 3 4) List.nil))
-/
#guard_msgs in
#lcnf_check_impure rListPair_t
/-- info: PureVeirTest.Regress.mli.rStr_t = "hi" -/
#guard_msgs in
#lcnf_check_impure rStr_t
/-- info: PureVeirTest.Regress.mli.idNat_t = 7 -/
#guard_msgs in
#lcnf_check_impure idNat_t
end PureVeirTest.Regress.mli
namespace PureVeirTest.Regress.mutual_block
namespace MB
end MB
/-- info: PureVeirTest.Regress.mutual_block.MB.usePf = 1 -/
#guard_msgs in
#lcnf_check_impure MB.usePf
/-- info: PureVeirTest.Regress.mutual_block.MB.useSingle = 1 -/
#guard_msgs in
#lcnf_check_impure MB.useSingle
end PureVeirTest.Regress.mutual_block
namespace PureVeirTest.Regress.peano_literal
namespace PeanoLiteral
end PeanoLiteral
/-- info: PureVeirTest.Regress.peano_literal.PeanoLiteral.small = 3 -/
#guard_msgs in
#lcnf_check_impure PeanoLiteral.small
/-- info: PureVeirTest.Regress.peano_literal.PeanoLiteral.huge = 18446744073709551616 -/
#guard_msgs in
#lcnf_check_impure PeanoLiteral.huge
/-- info: PureVeirTest.Regress.peano_literal.PeanoLiteral.hugeIfZero_t1 = 1 -/
#guard_msgs in
#lcnf_check_impure PeanoLiteral.hugeIfZero_t1
/-- info: PureVeirTest.Regress.peano_literal.PeanoLiteral.hugeIfZero_t0 = 18446744073709551616 -/
#guard_msgs in
#lcnf_check_impure PeanoLiteral.hugeIfZero_t0
end PureVeirTest.Regress.peano_literal
namespace PureVeirTest.Regress.proj_large_elim
namespace PLE
end PLE
/-- info: PureVeirTest.Regress.proj_large_elim.PLE.useSnd = 1 -/
#guard_msgs in
#lcnf_check_impure PLE.useSnd
end PureVeirTest.Regress.proj_large_elim
namespace PureVeirTest.Regress.prop_cases
namespace PropCases
end PropCases
/-- info: PureVeirTest.Regress.prop_cases.PropCases.check = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.check
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaAnd_t = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaAnd_t
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaEq_t = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaEq_t
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaTrue_t = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaTrue_t
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaMatch_t = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaMatch_t
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaIdx_t = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaIdx_t
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaPUnit = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaPUnit
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaPoly_t0 = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaPoly_t0
/-- info: PureVeirTest.Regress.prop_cases.PropCases.viaPoly_t1 = 1 -/
#guard_msgs in
#lcnf_check_impure PropCases.viaPoly_t1
end PureVeirTest.Regress.prop_cases
namespace PureVeirTest.Regress.pure_inductive
namespace PI
end PI
namespace PI
end PI
/-- info: PureVeirTest.Regress.pure_inductive.PI.ex4 = 1 -/
#guard_msgs in
#lcnf_check_impure PI.ex4
/-- info: PureVeirTest.Regress.pure_inductive.PI.ex2 = 1 -/
#guard_msgs in
#lcnf_check_impure PI.ex2
/--
info: PureVeirTest.Regress.pure_inductive.PI.swap_t = (PureVeirTest.Regress.pure_inductive.PI.P2.mk #1=0 #0=1)
-/
#guard_msgs in
#lcnf_check_impure PI.swap_t
/-- info: PureVeirTest.Regress.pure_inductive.PI.eqT = 0 -/
#guard_msgs in
#lcnf_check_impure PI.eqT
end PureVeirTest.Regress.pure_inductive
namespace PureVeirTest.Regress.pure_unsafe_rec
namespace PUR
end PUR
/-- info: PureVeirTest.Regress.pure_unsafe_rec.spin_t = 1 -/
#guard_msgs in
#lcnf_check_impure spin_t
/-- info: PureVeirTest.Regress.pure_unsafe_rec.add_t = 5 -/
#guard_msgs in
#lcnf_check_impure add_t
/-- info: PureVeirTest.Regress.pure_unsafe_rec.beq_t = 0 -/
#guard_msgs in
#lcnf_check_impure beq_t
/-- info: PureVeirTest.Regress.pure_unsafe_rec.length_t = 3 -/
#guard_msgs in
#lcnf_check_impure length_t
end PureVeirTest.Regress.pure_unsafe_rec
namespace PureVeirTest.Regress.quotient
namespace QT
end QT
/-- info: PureVeirTest.Regress.quotient.QT.useLift = 1 -/
#guard_msgs in
#lcnf_check_impure QT.useLift
/-- info: PureVeirTest.Regress.quotient.QT.usePart = 0 -/
#guard_msgs in
#lcnf_check_impure QT.usePart
/-- info: PureVeirTest.Regress.quotient.QT.useOver = 1 -/
#guard_msgs in
#lcnf_check_impure QT.useOver
/-- info: PureVeirTest.Regress.quotient.QT.useQuotient = 0 -/
#guard_msgs in
#lcnf_check_impure QT.useQuotient
end PureVeirTest.Regress.quotient
namespace PureVeirTest.Regress.quotient_pair
namespace QP
end QP
/-- info: PureVeirTest.Regress.quotient_pair.QP.useTF = 1 -/
#guard_msgs in
#lcnf_check_impure QP.useTF
/-- info: PureVeirTest.Regress.quotient_pair.QP.useFT = 1 -/
#guard_msgs in
#lcnf_check_impure QP.useFT
/-- info: PureVeirTest.Regress.quotient_pair.QP.useFF = 0 -/
#guard_msgs in
#lcnf_check_impure QP.useFF
end PureVeirTest.Regress.quotient_pair
namespace PureVeirTest.Regress.recursor
namespace RT
end RT
/-- info: PureVeirTest.Regress.recursor.RT.useCast = 1 -/
#guard_msgs in
#lcnf_check_impure RT.useCast
end PureVeirTest.Regress.recursor
namespace PureVeirTest.Regress.structural
namespace ST
end ST
/-- info: PureVeirTest.Regress.structural.ST.useAdd = 5 -/
#guard_msgs in
#lcnf_check_impure ST.useAdd
/-- info: PureVeirTest.Regress.structural.ST.useLength = 3 -/
#guard_msgs in
#lcnf_check_impure ST.useLength
/-- info: PureVeirTest.Regress.structural.ST.useMap = 1 -/
#guard_msgs in
#lcnf_check_impure ST.useMap
/-- info: PureVeirTest.Regress.structural.ST.useEv = 0 -/
#guard_msgs in
#lcnf_check_impure ST.useEv
/-- info: PureVeirTest.Regress.structural.ST.usePairs = 2 -/
#guard_msgs in
#lcnf_check_impure ST.usePairs
/-- info: PureVeirTest.Regress.structural.ST.usePairs2 = 2 -/
#guard_msgs in
#lcnf_check_impure ST.usePairs2
/-- info: PureVeirTest.Regress.structural.ST.useGet = 1 -/
#guard_msgs in
#lcnf_check_impure ST.useGet
/-- info: PureVeirTest.Regress.structural.ST.useWf = 3 -/
#guard_msgs in
#lcnf_check_impure ST.useWf
/-- info: PureVeirTest.Regress.structural.ST.useTree = 1 -/
#guard_msgs in
#lcnf_check_impure ST.useTree
/-- info: PureVeirTest.Regress.structural.ST.useTree2 = 4 -/
#guard_msgs in
#lcnf_check_impure ST.useTree2
end PureVeirTest.Regress.structural
namespace PureVeirTest.Regress.traversal_locals
namespace Loc
end Loc
/--
info: PureVeirTest.Regress.traversal_locals.Loc.names_t = (Prod.mk (List.cons (PureVeirTest.Regress.traversal_locals.Loc.T.b 3) List.nil) 7)
-/
#guard_msgs in
#lcnf_check_impure Loc.names_t
/--
info: PureVeirTest.Regress.traversal_locals.Loc.names_t2 = (Prod.mk (List.cons (PureVeirTest.Regress.traversal_locals.Loc.T.b 3) List.nil) 6)
-/
#guard_msgs in
#lcnf_check_impure Loc.names_t2
/--
info: PureVeirTest.Regress.traversal_locals.Loc.step_t = (PureVeirTest.Regress.traversal_locals.Loc.T.c 1 1)
-/
#guard_msgs in
#lcnf_check_impure Loc.step_t
/-- info: PureVeirTest.Regress.traversal_locals.Loc.all = 11 -/
#guard_msgs in
#lcnf_check_impure Loc.all
end PureVeirTest.Regress.traversal_locals
namespace PureVeirTest.Regress.traversal_total
namespace Trav
end Trav
/-- info: PureVeirTest.Regress.traversal_total.Trav.go_t = 3 -/
#guard_msgs in
#lcnf_check_impure Trav.go_t
/-- info: PureVeirTest.Regress.traversal_total.Trav.all = 10 -/
#guard_msgs in
#lcnf_check_impure Trav.all
end PureVeirTest.Regress.traversal_total
