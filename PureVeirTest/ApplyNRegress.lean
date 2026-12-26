import PureVeirTest.Corpus.CorpusRegress
import PureVeirTest.VeirHarness

/-!
# VeIR differential tests (the first emitter development), generated from `ImpureRegress.lean`: each `#lcnf_check_impure` replaced by `#veir_check`

The checks of `Test/CorpusRegress.lean` (the programs of `tests/regress`), with `#lcnf_check` replaced by `#lcnf_check_impure`
(`PureVeirTest.Test.ImpureCheck`): each replays the compiler on the program and its dependencies up
to `toImpure`, runs the impure semantics on the result, and compares the value with native
evaluation. The programs are those of the imported module; this file repeats only its namespaces
and its checks. Values are printed in the impure representation (`Bool` and the other
enumerations as their tags, `Char` and fixed-width numbers as numbers, a structure with one
relevant field as that field).
-/

/-! The checks of `VeirRegress.lean` with `fvar` emitted as one call of `pg_apply_w<k>`
(and `pg_apply_n`); the expected messages are those of `VeirRegress.lean`. -/
set_option veirCheck.applyN true

set_option linter.unusedVariables false

namespace PureVeirTest.Regress.cases.ApplyN
/--
info: and_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.and_t
/--
info: eqN_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.eqN_t
/--
info: isRed_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.isRed_t
/--
info: pick_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.pick_t
/--
info: leftOr_t: agree: (PureVeirTest.Regress.cases.Cases.Tree.node PureVeirTest.Regress.cases.Cases.Tre …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.leftOr_t
/--
info: root_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.root_t
/--
info: second_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.second_t
/--
info: colorOf_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.colorOf_t
/--
info: code_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s (Pur …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.code_t
/--
info: redCode_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.redCode_t
/--
info: step_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.step_t
/--
info: stepN_t: agree: (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.stepN_t
/--
info: applyTo_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s (Pur …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.applyTo_t
/--
info: viaElim_t: agree: (PureVeirTest.Regress.cases.Cases.N.s (PureVeirTest.Regress.cases.Cases.N.s Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.viaElim_t
/--
info: check: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.check
/--
info: optVal_t: agree: (PureVeirTest.Regress.cases.Cases.N.s PureVeirTest.Regress.cases.Cases.N.z)
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.optVal_t
/--
info: isZero_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.isZero_t
/--
info: sub2_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.sub2_t
/--
info: predSub2_t: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.predSub2_t
/--
info: natCase_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Cases.natCase_t
/--
info: negPart_t: unsupported: unsupported: builtin Int.decLt
total 1: unsupported 1
-/
#guard_msgs in
#veir_check Cases.negPart_t
/--
info: natPart_t: unsupported: unsupported: builtin Int.decLt
total 1: unsupported 1
-/
#guard_msgs in
#veir_check Cases.natPart_t
-- `neg_t`, `rInt_t`, `rArr_t`: their `Int` and `Array` builtins are emitted since the array-and-integer development as calls of
-- runtime entry points, which the harness does not link: the run fails there
/--
info: neg_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check Cases.neg_t
/--
info: negOr_t: unsupported: unsupported: builtin Int.decLt
total 1: unsupported 1
-/
#guard_msgs in
#veir_check Cases.negOr_t
/--
info: intCase_t: unsupported: unsupported: builtin Int.decLt
total 1: unsupported 1
-/
#guard_msgs in
#veir_check Cases.intCase_t
end PureVeirTest.Regress.cases.ApplyN
namespace PureVeirTest.Regress.lcnf.ApplyN
/--
info: add_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureV …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.add_t
/--
info: eq_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check More.eq_t
/--
info: both_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check More.both_t
/--
info: even_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check More.even_t
/--
info: odd_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check More.odd_t
/--
info: joinPoint_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVe …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.joinPoint_t
/--
info: joinShared_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureV …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.joinShared_t
/--
info: swap_t: agree: (PureVeirTest.Regress.lcnf.More.Pt.mk (PureVeirTest.Regress.lcnf.More.LN.s (Pure …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.swap_t
/--
info: total_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s PureVe …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.total_t
/--
info: localFun_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureV …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.localFun_t
/--
info: partialApp_t: agree: (PureVeirTest.Regress.lcnf.More.LN.s (PureVeirTest.Regress.lcnf.More.LN.s (PureV …
total 1: agree 1
-/
#guard_msgs in
#veir_check More.partialApp_t
/--
info: allT_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check More.allT_t
/--
info: more: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check More.more
end PureVeirTest.Regress.lcnf.ApplyN
namespace PureVeirTest.Regress.lcnf_behaviour.ApplyN
/--
info: len_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.len_t
/--
info: headOr_t: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.headOr_t
/--
info: headOr_t2: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.headOr_t2
/--
info: firstOrPanic_t: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.firstOrPanic_t
/--
info: mapAdd_t: agree: (List.cons 2 (List.cons 3 (List.cons 4 List.nil)))
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.mapAdd_t
/--
info: strLen_t: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.strLen_t
/--
info: strLen_t2: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.strLen_t2
/--
info: sumTo_t: agree: 55
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.sumTo_t
/--
info: lam_t: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfBehaviour.lam_t
end PureVeirTest.Regress.lcnf_behaviour.ApplyN
namespace PureVeirTest.Regress.lcnf_pure.ApplyN
/--
info: code_t: agree: PureVeirTest.Regress.lcnf_pure.LcnfPure.N.z
total 1: agree 1
-/
#guard_msgs in
#veir_check LcnfPure.code_t
end PureVeirTest.Regress.lcnf_pure.ApplyN
namespace PureVeirTest.Regress.alt_type.ApplyN
/--
info: check: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check AltType.check
/--
info: viaAlias_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check AltType.viaAlias_t
/--
info: viaFamily_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check AltType.viaFamily_t
end PureVeirTest.Regress.alt_type.ApplyN
namespace PureVeirTest.Regress.alt_type_pure.ApplyN
/--
info: aliasT: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ATP.aliasT
/--
info: famT: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ATP.famT
/--
info: selT: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ATP.selT
end PureVeirTest.Regress.alt_type_pure.ApplyN
namespace PureVeirTest.Regress.arity_type.ApplyN
/--
info: t: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check AT.t
/--
info: usePT: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check AT.usePT
end PureVeirTest.Regress.arity_type.ApplyN
namespace PureVeirTest.Regress.auto_inline.ApplyN
/--
info: run: agree: (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (Pur …
total 1: agree 1
-/
#guard_msgs in
#veir_check run
/--
info: useAll_t: agree: (PureVeirTest.Regress.auto_inline.N.s (PureVeirTest.Regress.auto_inline.N.s (Pur …
total 1: agree 1
-/
#guard_msgs in
#veir_check useAll_t
end PureVeirTest.Regress.auto_inline.ApplyN
namespace PureVeirTest.Regress.block_names.ApplyN
/--
info: pick: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check BlockNames.pick
/--
info: useBoth: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check BlockNames.useBoth
end PureVeirTest.Regress.block_names.ApplyN
namespace PureVeirTest.Regress.cases_type.ApplyN
/--
info: useD: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check CT.useD
end PureVeirTest.Regress.cases_type.ApplyN
namespace PureVeirTest.Regress.collect_deps.ApplyN
/--
info: neg_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check neg_t
/--
info: p2_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check p2_t
/--
info: isZero_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check isZero_t
/--
info: slowNeg_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check slowNeg_t
/--
info: ixVal_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ixVal_t
/--
info: unitArg_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check unitArg_t
/--
info: unitCase_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check unitCase_t
/--
info: mz: agree: PureVeirTest.Regress.collect_deps.F.M2.z
total 1: agree 1
-/
#guard_msgs in
#veir_check F.mz
/--
info: q': agree: PureVeirTest.Regress.collect_deps.«F.Q».q
total 1: agree 1
-/
#guard_msgs in
#veir_check F.Q.q'
/--
info: useQs_t: agree: PureVeirTest.Regress.collect_deps.F.Q.q
total 1: agree 1
-/
#guard_msgs in
#veir_check useQs_t
/--
info: useBlk: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check useBlk
/--
info: y: agree: PureVeirTest.Regress.collect_deps.RB.x
total 1: agree 1
-/
#guard_msgs in
#veir_check RB.y
end PureVeirTest.Regress.collect_deps.ApplyN
namespace PureVeirTest.Regress.compiler_api.ApplyN
/--
info: ptSum_t: agree: (PureVeirTest.Regress.compiler_api.Api.N.s (PureVeirTest.Regress.compiler_api.Ap …
total 1: agree 1
-/
#guard_msgs in
#veir_check Api.ptSum_t
/--
info: names_t: agree: (PureVeirTest.Regress.compiler_api.Api.Pt.mk PureVeirTest.Regress.compiler_api.A …
total 1: agree 1
-/
#guard_msgs in
#veir_check Api.names_t
/--
info: slowIf_t: agree: PureVeirTest.Regress.compiler_api.Api.N.z
total 1: agree 1
-/
#guard_msgs in
#veir_check Api.slowIf_t
end PureVeirTest.Regress.compiler_api.ApplyN
namespace PureVeirTest.Regress.entry_route.ApplyN
/--
info: useMN: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check ER.useMN
/--
info: nvp: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ER.nvp
/--
info: nvk: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ER.nvk
end PureVeirTest.Regress.entry_route.ApplyN
namespace PureVeirTest.Regress.irreducible.ApplyN
/--
info: useFI: replay: replay: #lcnf_check_impure: PureVeirTest.Regress.irreducible.Irr.useFI: the replay of [PureVeirTest.Regress.irreducible.Irr.useFI] fails: function expected
  PureVeirTest.Regress.irreducible.Irr.negI PureVeirTest.Regress.irreducible.Irr.B.f
total 1: replay 1
-/
#guard_msgs in
#veir_check Irr.useFI
end PureVeirTest.Regress.irreducible.ApplyN
namespace PureVeirTest.Regress.meta_quot_rec.ApplyN
/--
info: useLift: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check MQR.useLift
/--
info: usePart: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check MQR.usePart
/--
info: useOver: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check MQR.useOver
/--
info: useQuotient: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check MQR.useQuotient
end PureVeirTest.Regress.meta_quot_rec.ApplyN
namespace PureVeirTest.Regress.mli.ApplyN
/--
info: rInt_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check rInt_t
/--
info: rOpt_t: agree: (Option.some 4)
total 1: agree 1
-/
#guard_msgs in
#veir_check rOpt_t
/--
info: rArr_t: fail: VeIR: interpretation fails (pg_unsupported, heap limit or other)
total 1: fail 1
-/
#guard_msgs in
#veir_check rArr_t
/--
info: rPair_t: agree: (Prod.mk 3 1)
total 1: agree 1
-/
#guard_msgs in
#veir_check rPair_t
/--
info: rNestL_t: agree: (Prod.mk (Prod.mk 1 2) 3)
total 1: agree 1
-/
#guard_msgs in
#veir_check rNestL_t
/--
info: rNestR_t: agree: (Prod.mk 1 (Prod.mk 2 3))
total 1: agree 1
-/
#guard_msgs in
#veir_check rNestR_t
/--
info: rListPair_t: agree: (List.cons (Prod.mk 1 2) (List.cons (Prod.mk 3 4) List.nil))
total 1: agree 1
-/
#guard_msgs in
#veir_check rListPair_t
/--
info: rStr_t: unsupported: unsupported: string literal
total 1: unsupported 1
-/
#guard_msgs in
#veir_check rStr_t
/--
info: idNat_t: agree: 7
total 1: agree 1
-/
#guard_msgs in
#veir_check idNat_t
end PureVeirTest.Regress.mli.ApplyN
namespace PureVeirTest.Regress.mutual_block.ApplyN
/--
info: usePf: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check MB.usePf
/--
info: useSingle: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check MB.useSingle
end PureVeirTest.Regress.mutual_block.ApplyN
namespace PureVeirTest.Regress.peano_literal.ApplyN
/--
info: small: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check PeanoLiteral.small
/--
info: huge: unsupported: unsupported: Nat literal 18446744073709551616 ≥ 2^63
total 1: unsupported 1
-/
#guard_msgs in
#veir_check PeanoLiteral.huge
/--
info: hugeIfZero_t1: unsupported: unsupported: Nat literal 18446744073709551616 ≥ 2^63
total 1: unsupported 1
-/
#guard_msgs in
#veir_check PeanoLiteral.hugeIfZero_t1
/--
info: hugeIfZero_t0: unsupported: unsupported: Nat literal 18446744073709551616 ≥ 2^63
total 1: unsupported 1
-/
#guard_msgs in
#veir_check PeanoLiteral.hugeIfZero_t0
end PureVeirTest.Regress.peano_literal.ApplyN
namespace PureVeirTest.Regress.proj_large_elim.ApplyN
/--
info: useSnd: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PLE.useSnd
end PureVeirTest.Regress.proj_large_elim.ApplyN
namespace PureVeirTest.Regress.prop_cases.ApplyN
/--
info: check: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.check
/--
info: viaAnd_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaAnd_t
/--
info: viaEq_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaEq_t
/--
info: viaTrue_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaTrue_t
/--
info: viaMatch_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaMatch_t
/--
info: viaIdx_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaIdx_t
/--
info: viaPUnit: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaPUnit
/--
info: viaPoly_t0: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaPoly_t0
/--
info: viaPoly_t1: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PropCases.viaPoly_t1
end PureVeirTest.Regress.prop_cases.ApplyN
namespace PureVeirTest.Regress.pure_inductive.ApplyN
/--
info: ex4: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PI.ex4
/--
info: ex2: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check PI.ex2
/--
info: swap_t: agree: (PureVeirTest.Regress.pure_inductive.PI.P2.mk #1=0 #0=1)
total 1: agree 1
-/
#guard_msgs in
#veir_check PI.swap_t
/--
info: eqT: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check PI.eqT
end PureVeirTest.Regress.pure_inductive.ApplyN
namespace PureVeirTest.Regress.pure_unsafe_rec.ApplyN
/--
info: spin_t: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check spin_t
/--
info: add_t: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check add_t
/--
info: beq_t: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check beq_t
/--
info: length_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check length_t
end PureVeirTest.Regress.pure_unsafe_rec.ApplyN
namespace PureVeirTest.Regress.quotient.ApplyN
/--
info: useLift: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check QT.useLift
/--
info: usePart: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check QT.usePart
/--
info: useOver: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check QT.useOver
/--
info: useQuotient: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check QT.useQuotient
end PureVeirTest.Regress.quotient.ApplyN
namespace PureVeirTest.Regress.quotient_pair.ApplyN
/--
info: useTF: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check QP.useTF
/--
info: useFT: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check QP.useFT
/--
info: useFF: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check QP.useFF
end PureVeirTest.Regress.quotient_pair.ApplyN
namespace PureVeirTest.Regress.recursor.ApplyN
/--
info: useCast: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check RT.useCast
end PureVeirTest.Regress.recursor.ApplyN
namespace PureVeirTest.Regress.structural.ApplyN
/--
info: useAdd: agree: 5
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useAdd
/--
info: useLength: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useLength
/--
info: useMap: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useMap
/--
info: useEv: agree: 0
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useEv
/--
info: usePairs: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.usePairs
/--
info: usePairs2: agree: 2
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.usePairs2
/--
info: useGet: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useGet
/--
info: useWf: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useWf
/--
info: useTree: agree: 1
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useTree
/--
info: useTree2: agree: 4
total 1: agree 1
-/
#guard_msgs in
#veir_check ST.useTree2
end PureVeirTest.Regress.structural.ApplyN
namespace PureVeirTest.Regress.traversal_locals.ApplyN
/--
info: names_t: agree: (Prod.mk (List.cons (PureVeirTest.Regress.traversal_locals.Loc.T.b 3) List.nil)  …
total 1: agree 1
-/
#guard_msgs in
#veir_check Loc.names_t
/--
info: names_t2: agree: (Prod.mk (List.cons (PureVeirTest.Regress.traversal_locals.Loc.T.b 3) List.nil)  …
total 1: agree 1
-/
#guard_msgs in
#veir_check Loc.names_t2
/--
info: step_t: agree: (PureVeirTest.Regress.traversal_locals.Loc.T.c 1 1)
total 1: agree 1
-/
#guard_msgs in
#veir_check Loc.step_t
/--
info: all: agree: 11
total 1: agree 1
-/
#guard_msgs in
#veir_check Loc.all
end PureVeirTest.Regress.traversal_locals.ApplyN
namespace PureVeirTest.Regress.traversal_total.ApplyN
/--
info: go_t: agree: 3
total 1: agree 1
-/
#guard_msgs in
#veir_check Trav.go_t
/--
info: all: agree: 10
total 1: agree 1
-/
#guard_msgs in
#veir_check Trav.all
end PureVeirTest.Regress.traversal_total.ApplyN
