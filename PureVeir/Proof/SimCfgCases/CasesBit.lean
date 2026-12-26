module

public import PureVeir.Proof.CasesBit
public import PureVeir.Proof.SimCfgCases.Stmt
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The case on an object of the code-level simulation, for the flag `bitTag`

`sim_case_casesB` is the case on an object for `genCode env (.cases cs) bit`, both values of the
flag; `sim_case_cases` (`Cases.lean`) is its instance at the flag of the context, where `SrcOK` gives
the extra fact. With the flag on, and a `cases` that passes `bitPlan`, it needs one
fact that the tag form does not need, on the scrutinee's value `v`:

* `WellTagged cs v` (`SimCfg.lean`): an alternative of the tag of the value `v` has fields exactly when `v` is a
  constructor value with fields. True of every typed program; the λpure semantics compares tags
  only (`bitForm_false` in `PureVeirTest.EmitTagNonVacuity`).

The value relation `RObj` gives the address both ways: fields, an even address (`even_of_fields`); no
fields, an odd one (`odd_of_empty`, since the array-value development).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem ctorHasFields_false {i : CtorInfo} :
    ctorHasFields i = false ↔ i.size = 0 ∧ i.usize = 0 ∧ i.ssize = 0 := by
  simp [ctorHasFields, and_assoc]

/-- The value relation puts a constructor value with fields at an even address. -/
theorem even_of_fields {R : RtCtx} {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {a : Nat} (h : RObj R m (.ctor i os sc) a)
    (hf : ctorHasFields i = true) (hp : CtorPlain R i := by exact NoKinds.plain _) :
    a % 2 = 0 := by
  rw [RObj_ctor (hp _ _)] at h
  rcases h with ⟨h1, h2, h3, -⟩ | ⟨hh, -⟩
  · rw [ctorHasFields_false.mpr ⟨h1, h2, h3⟩] at hf; cases hf
  · exact hh.2.2.2

/-- **The converse**: the value relation puts a constructor value without fields at an
    odd address, its box. -/
theorem odd_of_empty {R : RtCtx} {m : MemoryState} {i : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {a : Nat} (h : RObj R m (.ctor i os sc) a)
    (hf : ctorHasFields i = false) (hp : CtorPlain R i := by exact NoKinds.plain _) :
    a % 2 = 1 := by
  rw [RObj_ctor (hp _ _)] at h
  rcases h with ⟨-, -, -, -, -, -, ha⟩ | ⟨-, -, -, -, -, hfd⟩
  · rw [ha]; unfold boxWord; omega
  · rw [hf] at hfd; cases hfd

theorem shapeAt_of_ctor {R : RtCtx} {m : MemoryState} {cs : Cases .impure} {i : CtorInfo}
    {os : List IVal} {sc : List (Nat × Nat)} {a : Nat} (h : RObj R m (.ctor i os sc) a)
    (hwt : WellTagged cs (.ctor i os sc)) (hp : CtorPlain R i := by exact NoKinds.plain _) :
    ShapeAt cs a i.cidx := by
  intro b hb j hj hjk
  have hwt' : ctorHasFields j = ctorHasFields i := hwt b hb j hj (by simp [tagOf, hjk])
  rw [hwt']
  constructor
  · exact fun hf => even_of_fields h hf hp
  · intro he
    cases hf : ctorHasFields i with
    | true => rfl
    | false => have := odd_of_empty h hf hp; omega

/-- A number: a box of its tag, whose alternatives have no fields. -/
theorem shapeAt_of_num {cs : Cases .impure} {n : Nat} (hwt : WellTagged cs (.num n)) :
    ShapeAt cs (boxWord n) n := by
  intro b hb j hj hjk
  rw [hwt b hb j hj (by simp [tagOf, hjk])]
  simp only [valHasFields, Bool.false_eq_true, false_iff, boxWord]
  omega

/-- No alternative has a tag of 250 or more. -/
theorem shapeAt_big {cs : Cases .impure} {q k : Nat} (hk : 250 ≤ k)
    (hw : ∀ a ∈ cs.alts.toList, ∀ k, ctorTag? a = some k → k < 250) : ShapeAt cs q k := by
  intro b hb j hj hjk
  have : ctorTag? b = some j.cidx := by
    cases b with
    | ctorAlt i c h => cases hj; rfl
    | default c => cases hj
    | alt n ps c h => cases hj
  have := hw b hb _ this
  omega

variable {rcOn : Bool} {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {R : RtCtx}
  {Pg : IProg} {sl : Option (Name × List RTy)} {rt : RTy} {K : Nat} {m₀ : MemoryState}
  {Δ : FVarId → Option (List RTy)} {Γ : Ctx}

/-- **`cases` on an object, for both values of the flag.** The premise `ih` is the simulation of the
    alternatives' code under the same flag. The precondition is `CPre`, with `WellTagged` of the
    scrutinee's value when the flag is on and the `cases` passes `bitPlan`. -/
theorem sim_case_casesB (H : CfgHyp rcOn ctx T call R Pg sl rt K m₀) {bit : Bool}
    {cs : Cases .impure} (hΓd : Γ cs.discr = some .obj) (hnS : cs.typeName ∉ scalarTypeNames)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 250)
    {env : Compiler.Env} (hobj : EnvTy Γ env) {ρ : IEnv} {w : IVal}
    (ih : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode bit)
        (CPre R Pg K ctx T call m₀ env ρ cs.alts[j].getCode w) (CodePostR R ctx.selfRet m₀ w)) :
    CTriple ctx T call (genCode env (.cases cs) bit)
      (fun bs n regs m => CPre R Pg K ctx T call m₀ env ρ (.cases cs) w bs n regs m ∧
        (bitPlanIf bit .obj cs ≠ none → ∀ v, ρ.find? cs.discr = some v → WellTagged cs v))
      (CodePostR R ctx.selfRet m₀ w) := by
  obtain ⟨sg, hT8⟩ := H.int8
  rw [genCode_casesB]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  have ht : t = .obj := by have := hobj _ p t hst; rw [hΓd] at this; exact (Option.some.inj this).symm
  subst ht
  refine CTriple.conseq (objCasesB_spec (fun c => genCode env c bit) cs p bit
    (fun j k h => by have := hw j k h; omega)
    (fun code => CPre R Pg K ctx T call m₀ env ρ code w) (CodePostR R ctx.selfRet m₀ w) ih hT8) ?_
    (fun _ _ h => h)
  rintro bs n regs m ⟨⟨hvs, hnb, hinv, hext, ⟨kf, hkf, hsrc, hdisc⟩, hjp, hlp⟩, hscr⟩
  obtain ⟨kf', v, tg, code, rfl, hv, htg, halt, hcode⟩ := evalCode_cases_inv hsrc
  simp only [SrcOK] at hdisc
  obtain ⟨-, hctor, hdalt⟩ := hdisc
  rcases hctor v hv with ⟨i, os, sc, rfl, hpl⟩ | hsc | ⟨k0, rfl⟩ | hnone
  · obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv trivial) trivial
    rw [hst] at hs; cases hs
    obtain ⟨P, rfl⟩ := rv_obj_addr hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    refine ⟨P, hr, hnb _ _ _ hst, i.cidx, tagAt_of_rv hinv hrel hpl, fun hb => ?_, code, halt,
      fun n' regs' hn' hag => ?_⟩
    · exact shapeAt_of_ctor hrel (hscr hb _ hv) hpl
    · exact ⟨hvs.mono hnb (Extends.refl m) hag, hnb.mono hn', hinv, hext,
        ⟨kf', by omega, hcode, hdalt _ _ (by simp [hv, tagOf]) halt⟩,
        hjp.mono hn' hag (Extends.refl m), hlp⟩
  · exact absurd hsc.1 hnS
  · obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs _ _ (fcEnv_find _ _ _ hv trivial) trivial
    rw [hst] at hs; cases hs
    obtain ⟨P, rfl⟩ := rv_obj_addr hrel
    simp only [tagOf, Option.some.injEq] at htg; subst htg
    have hl : ∀ a ∈ cs.alts.toList, ∀ k, ctorTag? a = some k → k < 250 := by
      intro a ha k hk
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact hw j k (by simp only [Array.getElem?_eq_getElem (by simpa using hj)]; simpa using hk)
    have htag : ∃ k1, TagAt m P.address.toNat k1 ∧ altForTag cs.alts.toList k1 = some code ∧
        (bitPlanIf bit .obj cs ≠ none → ShapeAt cs P.address.toNat k1) := by
      have hrel' : RObj R m (.num k0) P.address.toNat := hrel
      rw [RObj] at hrel'
      rcases tagAt_of_rv_num hinv hrel with h | ⟨hk, h⟩
      · refine ⟨k0, h, halt, fun hb => ?_⟩
        rcases hrel' with ⟨-, ha⟩ | ⟨hk, -⟩
        · rw [ha]; exact shapeAt_of_num (hscr hb _ hv)
        · exact shapeAt_big (by omega) hl
      · exact ⟨250, h, by rw [altForTag_big hl (Nat.le_refl _) (show 250 ≤ k0 by omega)]; exact halt,
          fun _ => shapeAt_big (Nat.le_refl _) hl⟩
    obtain ⟨k1, htag, halt1, hsh⟩ := htag
    refine ⟨P, hr, hnb _ _ _ hst, k1, htag, hsh, code, halt1,
      fun n' regs' hn' hag => ?_⟩
    exact ⟨hvs.mono hnb (Extends.refl m) hag, hnb.mono hn', hinv, hext,
      ⟨kf', by omega, hcode, hdalt _ _ (by simp [hv, tagOf]) halt⟩,
      hjp.mono hn' hag (Extends.refl m), hlp⟩
  · rw [hnone] at htg; cases htg

end PureVeir.Proof
