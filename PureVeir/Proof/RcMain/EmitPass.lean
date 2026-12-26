module

public import PureVeir.Proof.RcMain.EmitRun
public import PureVeir.Proof.RcMain.AgreeP
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The references of code under the passes

The passes `subD` and `rcDecl` keep the references (`effC`) and the shape of the `cases`
(`distC`) of code, so a check on the declarations before the passes is a check on what the
emitter compiles:

* `effC_eraseRC`, `distC_eraseRC`, and with `eraseRC_rcCode` `rcDecl_code`: the same for the body
  after the counting pass, which has no self tail call when the fragment check holds;
* `effC_subB`, `distC_subB`: the same for the pass that binds the erased argument;
* `codeIn_effC`: code whose references are in `S` satisfies `CodeIn S`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

theorem effC_cases_eq (cs : Cases .impure) :
    effC (.cases cs) = cs.alts.toList.flatMap fun a => effC a.getCode := by
  rw [effC]
  have : cs.alts.toList = cs.alts.attach.toList.map (·.1) := by simp
  rw [this, List.flatMap_map]

theorem distC_cases_eq (cs : Cases .impure) :
    distC (.cases cs) = (decide (cs.alts.toList.map ctorTag?).Nodup &&
      cs.alts.toList.all fun a => distC a.getCode) := by
  rw [distC]
  have : cs.alts.toList = cs.alts.attach.toList.map (·.1) := by simp
  congr 1
  rw [this, List.all_map]
  rfl

theorem altWith_code (a : Alt .impure) (c : Code .impure) : (RC.altWith a c).getCode = c := by
  cases a <;> rfl

theorem altWith_tag (a : Alt .impure) (c : Code .impure) : ctorTag? (RC.altWith a c) = ctorTag? a := by
  cases a <;> rfl

/-- A `cases` with the code of the alternatives changed by `F`. -/
theorem mapAlts_toList (cs : Cases .impure) (F : Code .impure → Code .impure) :
    (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (F a.getCode))).alts.toList =
      cs.alts.toList.map fun a => RC.altWith a (F a.getCode) := by
  rw [RCPass.updateAlts_alts]
  simp

theorem effC_mapAlts (cs : Cases .impure) (F : Code .impure → Code .impure)
    (h : ∀ a ∈ cs.alts, effC (F a.getCode) = effC a.getCode) :
    effC (.cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (F a.getCode)))) =
      effC (.cases cs) := by
  rw [effC_cases_eq, effC_cases_eq, mapAlts_toList, List.flatMap_map]
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [altWith_code, h a (by simpa using ha)]

theorem distC_mapAlts (cs : Cases .impure) (F : Code .impure → Code .impure)
    (h : ∀ a ∈ cs.alts, distC (F a.getCode) = distC a.getCode) :
    distC (.cases (cs.updateAlts (cs.alts.attach.map fun ⟨a, _⟩ => RC.altWith a (F a.getCode)))) =
      distC (.cases cs) := by
  rw [distC_cases_eq, distC_cases_eq, mapAlts_toList, List.map_map, List.all_map]
  congr 1
  · congr 2
    refine List.map_congr_left fun a _ => altWith_tag a _
  · rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    refine forall_congr' fun a => forall_congr' fun ha => ?_
    show distC (RC.altWith a _).getCode = true ↔ _
    rw [altWith_code, h a (by simpa using ha)]

/-! ## The counting pass -/

theorem effC_eraseRC : ∀ c : Code .impure, effC (RC.eraseRC c) = effC c
  | .let d k => by rw [RC.eraseRC, effC, effC, effC_eraseRC k]
  | .jp d k => by
    rw [RC.eraseRC, effC, effC, RCPass.funWith_value, effC_eraseRC k, effC_eraseRC d.value]
  | .cases cs => by
    rw [RCPass.eraseRC_cases_eq]
    exact effC_mapAlts cs RC.eraseRC fun a ha => effC_eraseRC a.getCode
  | .uset x i y k h => by rw [RC.eraseRC, effC, effC, effC_eraseRC k]
  | .sset x i off y ty k h => by rw [RC.eraseRC, effC, effC, effC_eraseRC k]
  | .inc x n c p k h => by rw [RC.eraseRC, effC, effC_eraseRC k]
  | .dec x n c p o k h => by rw [RC.eraseRC, effC, effC_eraseRC k]
  | .jmp j args => by rw [RCPass.eraseRC_jmp]
  | .return x => by rw [RCPass.eraseRC_return]
  | .unreach ty => by rw [RC.eraseRC] <;> simp
  | .fun .. => by rw [RC.eraseRC] <;> simp
  | .oset .. => by rw [RC.eraseRC] <;> simp
  | .setTag .. => by rw [RC.eraseRC] <;> simp
  | .del .. => by rw [RC.eraseRC] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem distC_eraseRC : ∀ c : Code .impure, distC (RC.eraseRC c) = distC c
  | .let d k => by rw [RC.eraseRC, distC, distC, distC_eraseRC k]
  | .jp d k => by
    rw [RC.eraseRC, distC, distC, RCPass.funWith_value, distC_eraseRC k, distC_eraseRC d.value]
  | .cases cs => by
    rw [RCPass.eraseRC_cases_eq]
    exact distC_mapAlts cs RC.eraseRC fun a ha => distC_eraseRC a.getCode
  | .uset x i y k h => by rw [RC.eraseRC, distC, distC, distC_eraseRC k]
  | .sset x i off y ty k h => by rw [RC.eraseRC, distC, distC, distC_eraseRC k]
  | .inc x n c p k h => by rw [RC.eraseRC, distC, distC_eraseRC k]
  | .dec x n c p o k h => by rw [RC.eraseRC, distC, distC_eraseRC k]
  | .jmp j args => by rw [RCPass.eraseRC_jmp]
  | .return x => by rw [RCPass.eraseRC_return]
  | .unreach ty => by rw [RC.eraseRC] <;> simp
  | .fun .. => by rw [RC.eraseRC] <;> simp
  | .oset .. => by rw [RC.eraseRC] <;> simp
  | .setTag .. => by rw [RC.eraseRC] <;> simp
  | .del .. => by rw [RC.eraseRC] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem rcDecl_name (P : IProg) (d : Decl .impure) : (RC.rcDecl P d true).name = d.name := by
  unfold RC.rcDecl; split <;> rfl

/-- **The body after the counting pass** has the references and the shape of the body before it,
    and no self tail call when the fragment check holds. -/
theorem rcDecl_code {P : IProg} {Cs Bs : List Name} {d : Decl .impure} (h : declC P Cs Bs d = true) :
    ∃ b b', d.value = .code b ∧ (RC.rcDecl P d true).value = .code b' ∧
      hasSelfTail (RC.rcDecl P d true).name b' = false ∧ effC b' = effC b ∧ distC b' = distC b := by
  unfold declC at h
  split at h
  · rename_i b tys hv _ _
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true] at h
    obtain ⟨⟨⟨⟨-, -⟩, h3⟩, h4⟩, -⟩ := h
    have e := rcDecl_eq (P := P) hv h3
    have he : RC.eraseRC (altTail (RC.declCtx P d true) (declParams d) b) = RC.eraseRC b := by
      unfold altTail
      rw [RCPass.eraseRC_decs, RCPass.eraseRC_rcCode]
    refine ⟨b, _, hv, by rw [e], by rw [e]; exact h4, ?_, ?_⟩
    · rw [← effC_eraseRC, he, effC_eraseRC]
    · rw [← distC_eraseRC, he, distC_eraseRC]
  · cases h

/-! ## The pass of the erased argument -/

theorem effL_subL (e : FVarId) (v : LetValue .impure) : effL (subL e v) = effL v := by
  cases v <;> rfl

theorem effC_subK (e : FVarId) : ∀ c : Code .impure, effC (subK e c) = effC c
  | .let d k => by rw [subK, effC, effC, effC_subK e k, effL_subL]
  | .jp d k => by
    rw [subK, effC, effC, RCPass.funWith_value, effC_subK e k, effC_subK e d.value]
  | .cases cs => by
    rw [subK]
    exact effC_mapAlts cs (subK e) fun a ha => effC_subK e a.getCode
  | .jmp j args => by rw [subK, effC, effC] <;> simp
  | .uset x i y k h => by rw [subK] <;> simp
  | .sset x i off y ty k h => by rw [subK] <;> simp
  | .inc x n c p k h => by rw [subK] <;> simp
  | .dec x n c p o k h => by rw [subK] <;> simp
  | .return x => by rw [subK] <;> simp
  | .unreach ty => by rw [subK] <;> simp
  | .fun .. => by rw [subK] <;> simp
  | .oset .. => by rw [subK] <;> simp
  | .setTag .. => by rw [subK] <;> simp
  | .del .. => by rw [subK] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem distC_subK (e : FVarId) : ∀ c : Code .impure, distC (subK e c) = distC c
  | .let d k => by rw [subK, distC, distC, distC_subK e k]
  | .jp d k => by
    rw [subK, distC, distC, RCPass.funWith_value, distC_subK e k, distC_subK e d.value]
  | .cases cs => by
    rw [subK]
    exact distC_mapAlts cs (subK e) fun a ha => distC_subK e a.getCode
  | .jmp j args => by rw [subK, distC, distC] <;> simp
  | .uset x i y k h => by rw [subK] <;> simp
  | .sset x i off y ty k h => by rw [subK] <;> simp
  | .inc x n c p k h => by rw [subK] <;> simp
  | .dec x n c p o k h => by rw [subK] <;> simp
  | .return x => by rw [subK] <;> simp
  | .unreach ty => by rw [subK] <;> simp
  | .fun .. => by rw [subK] <;> simp
  | .oset .. => by rw [subK] <;> simp
  | .setTag .. => by rw [subK] <;> simp
  | .del .. => by rw [subK] <;> simp
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (have := Array.sizeOf_lt_of_mem ha; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem effC_subB (e : FVarId) (c : Code .impure) : effC (subB e c) = effC c := by
  unfold subB
  split
  · exact effC_subK e c
  · rw [effC, effC_subK]; rfl

theorem distC_subB (e : FVarId) (c : Code .impure) : distC (subB e c) = distC c := by
  unfold subB
  split
  · exact distC_subK e c
  · rw [distC, distC_subK]

end PureVeir.Proof.RcMain
