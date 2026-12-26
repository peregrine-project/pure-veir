import PureVeir.Proof.SimCfgCases.CasesBit
import PureVeirTest.SimCasesNonVacuity

/-!
# The conditions of the bit form are needed

* `plan_unary` … `plan_struct`: what `bitPlan` answers for the shapes of the task.
* `tagForm_ok`, `bitForm_false`: on a scrutinee that is not of the type of the alternatives (a box
  of tag 1, where the alternative of tag 1 has fields) the tag form satisfies a triple that the bit
  form does not. So `objCases_spec` with the bit form in place of the tag form is false, and
  `ShapeAt` (from `WellTagged`) is needed.

Since the array-value development the value relation `RObj` puts a constructor value without fields at a box
(`odd_of_empty`), so `WellTagged` alone gives `ShapeAt` (`shapeAt_of_ctor`). `WellTagged` is the
clause of `SrcOK` for the flag `bitTag`: `srcOK_bit_ok` (it can hold), `srcOK_bit_false` (it excludes
the scrutinee of `bitForm_false`), `srcOK_tag_ok` (with the flag off that scrutinee is allowed).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof Veir Veir.Data
open PureVeirTest.SimNonVacuity
open PureVeirTest.SimCasesNonVacuity (ctx0)

namespace PureVeirTest.EmitTagNonVacuity

def retC : Code .impure := .return (fv 0)
def badC : Code .impure := .unreach tobj

def mkI (k n : Nat) : CtorInfo := { name := `c, cidx := k, size := n, usize := 0, ssize := 0 }

def csOf (l : List (Alt .impure)) : Cases .impure := .mk `U tobj (fv 0) l.toArray

/-! ## The check on the shapes of the task -/

/-- Unary numbers, lists, `Option`: two constructors, one with fields. -/
theorem plan_unary : bitPlan (csOf [.ctorAlt (mkI 0 0) retC, .ctorAlt (mkI 1 1) badC]) =
    some (some 1) := by rfl

/-- Two constructors without fields and one with. -/
theorem plan_three : bitPlan (csOf [.ctorAlt (mkI 0 0) retC, .ctorAlt (mkI 1 0) retC,
    .ctorAlt (mkI 2 2) badC]) = some (some 2) := by rfl

/-- Alternatives without fields and a default: every object takes the default. -/
theorem plan_default : bitPlan (csOf [.ctorAlt (mkI 0 0) retC, .default badC]) = some none := by rfl

/-- Two constructors with fields: the tag is read. -/
theorem plan_two : bitPlan (csOf [.ctorAlt (mkI 0 1) retC, .ctorAlt (mkI 1 1) badC]) = none := by rfl

/-- A constructor with fields and a default, which may hide another one: the tag is read. -/
theorem plan_hidden : bitPlan (csOf [.ctorAlt (mkI 1 1) retC, .default badC]) = none := by rfl

/-- A structure: the tag is read. -/
theorem plan_struct : bitPlan (csOf [.ctorAlt (mkI 0 2) retC]) = none := by rfl

/-! ## The bit form on a scrutinee of another type -/

def csX : Cases .impure := csOf [.ctorAlt (mkI 0 0) retC, .ctorAlt (mkI 1 1) badC]

/-- The alternative of tag 0 returns; the alternative of tag 1 makes a call that fails. -/
def genX : Code .impure → GenM Unit
  | .return _ => terminate (.ret ("x0", .ptr))
  | _ => do emit (.call "r" .ptr "f" []); terminate (.ret ("x0", .ptr))

def callF : CallOracle := fun _ _ _ => .fail none

/-- The precondition of `objCases_spec` (no `ShapeAt`), for code that must be the alternative of
    tag 1. -/
def PreX (bs : List MBlock) (n : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ P, regs "x0" = some (.addr (.val P)) ∧ OldName n "x0" ∧ ∃ k, TagAt m P.address.toNat k ∧
    ∃ code, altForTag csX.alts.toList k = some code ∧
    ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' →
      (fun (c : Code .impure) (_ : List MBlock) (_ : Nat) (_ : Regs) (_ : MemoryState) =>
        ctorTag? (.ctorAlt (mkI 1 1) c : Alt .impure) = some 1 ∧ c = badC) code bs n' regs' m

/-- The tag form: from the precondition, no run returns. -/
theorem tagForm_ok : CTriple ctx0 Tm callF (objTag "x0" >>= fun tg => casesTail genX csX tg 64)
    PreX (fun _ _ => False) := by
  refine objCases_spec genX csX "x0" ?_ _ _ ?_ (sg := .signless) rfl
  · intro j k h
    match j, h with
    | 0, h => cases h; decide
    | 1, h => cases h; decide
    | j + 2, h => cases h
  · intro j h
    match j, h with
    | 0, _ =>
      intro fs ms fs' ms' hr
      cases hr
      refine ⟨Nat.le_refl _, [], .ret ("x0", .ptr), [], by simp [closeBlock], LabelsIn.nil _ _,
        fun bs _ regs m hp => ?_⟩
      have h1 : retC = badC := hp.2
      exact absurd h1 (by simp [retC, badC])
    | 1, _ =>
      intro fs ms fs' ms' hr
      cases hr
      refine ⟨Nat.le_refl _, [.call "r" .ptr "f" []], .ret ("x0", .ptr), [], by simp [closeBlock],
        LabelsIn.nil _ _, fun bs _ regs m _ f => ?_⟩
      cases f with
      | zero => exact OkOrFail.fail0
      | succ f => exact .inl ⟨none, rfl⟩
    | j + 2, h => exact absurd (show j + 2 < 2 from h) (by omega)

def regsX : Regs := Regs.set (fun _ => none) "x0" (.addr (.val ⟨3⟩))
def fsX : FnState := { next := 1, curArgs := [("x0", .ptr)] }

theorem preX (bs : List MBlock) : PreX bs 1 regsX PureVeirTest.SimCasesNonVacuity.m0 := by
  refine ⟨⟨3⟩, by simp [regsX], ⟨"x", 0, by simp [DigitFree], by decide, rfl⟩, 1,
    .inl ⟨by decide, rfl⟩, badC, rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- The blocks of the bit form of `csX`. -/
def blocksX : List MBlock :=
  [{ label := "entry", args := [("x0", .ptr)], ops := (tagOps "x0" 1).toArray,
     term := .condBr (nm "v" 4) (nm "alt" 5) [] (nm "alt" 6) [] },
   { label := nm "alt" 5, args := [], ops := #[], term := .ret ("x0", .ptr) },
   { label := nm "alt" 6, args := [], ops := #[.call "r" .ptr "f" []], term := .ret ("x0", .ptr) },
   { label := nm "dflt" 7, args := [], ops := #[], term := .unreachable }]

/-- **The bit form does not satisfy the triple of the tag form**: on the box of tag 1 it takes the
    alternative without fields, of tag 0, and returns. -/
theorem bitForm_false : ¬ CTriple ctx0 Tm callF
    (bitTest "x0" >>= fun r => casesBit genX csX r (some 1)) PreX (fun _ _ => False) := by
  intro h
  have hgen : ∃ fs', (bitTest "x0" >>= fun r => casesBit genX csX r (some 1)) ctx0 fsX {} =
      .ok (((), fs'), {}) ∧ fs'.blocks.toList = blocksX := by
    unfold casesBit
    simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.size, ← Array.forIn_toList]
    refine ⟨{ next := 8, blocks := blocksX.toArray, ops := #[], cur := "dead", curArgs := [] }, ?_, rfl⟩
    with_unfolding_all rfl
  obtain ⟨fs', hr, hbl⟩ := hgen
  obtain ⟨-, new, term, more, hb, -, hs⟩ := h _ _ _ _ hr
  have hb' := congrArg Array.toList hb
  rw [hbl] at hb'
  simp only [Array.toList_append, Array.toList_push, fsX, blocksX, closeBlock, List.nil_append,
    List.cons_append, List.cons.injEq, MBlock.mk.injEq] at hb'
  obtain ⟨⟨-, -, hops, rfl⟩, hmore⟩ := hb'
  have hnew : new = tagOps "x0" 1 := by simpa using (congrArg Array.toList hops).symm
  subst hnew
  have hmore' : more = blocksX.tail := by simpa [blocksX] using hmore.symm
  subst hmore'
  have := hs blocksX.tail (by intro b hb; revert b; decide) regsX
    PureVeirTest.SimCasesNonVacuity.m0 (preX _) 2
  rcases this with ⟨op, h⟩ | ⟨a, -, h⟩
  · have e : runFrom Tm callF blocksX.tail 2 (tagOps "x0" 1)
        (.condBr (nm "v" 4) (nm "alt" 5) [] (nm "alt" 6) []) regsX PureVeirTest.SimCasesNonVacuity.m0 =
        .ok (.addr (.val ⟨3⟩), PureVeirTest.SimCasesNonVacuity.m0) := by rfl
    rw [e] at h; cases h
  · exact h

/-! ## The clause of `SrcOK` with the flag on -/

/-- The context `R0` with the flag `bitTag` on. -/
def RB : RtCtx := { R0 with bitTag := true }

/-- Unary numbers: both alternatives return the scrutinee. -/
def csR : Cases .impure := csOf [.ctorAlt (mkI 0 0) retC, .ctorAlt (mkI 1 1) retC]

/-- With the flag on, `SrcOK` holds of a `cases` on a value of the type of its alternatives. -/
theorem srcOK_bit_ok (f : Name) :
    SrcOK RB Pg0 f 2 [(fv 0, .ctor (mkI 1 1) [.num 0] [])] (.cases csR) := by
  have hf : IEnv.find? [(fv 0, IVal.ctor (mkI 1 1) [.num 0] [])] (fv 0) =
      some (.ctor (mkI 1 1) [.num 0] []) := rfl
  rw [SrcOK]
  refine ⟨fun _ _ v hv => ?_, fun v hv => .inl ⟨_, _, _, (Option.some.inj (hf.symm.trans hv)).symm,
    fun _ _ => rfl⟩, fun t code ht hc => ?_⟩
  · obtain rfl := Option.some.inj (hf.symm.trans hv)
    intro a ha i hi ht
    have ha' : a = .ctorAlt (mkI 0 0) retC ∨ a = .ctorAlt (mkI 1 1) retC := by
      simpa [csR, csOf, Cases.alts] using ha
    rcases ha' with rfl | rfl
    · cases hi; exact absurd ht (by decide)
    · cases hi; rfl
  · obtain rfl : 1 = t := Option.some.inj ht
    obtain rfl : retC = code := Option.some.inj hc
    rw [retC, SrcOK]
    intro v hv
    obtain rfl := Option.some.inj (hf.symm.trans hv)
    trivial

/-- With the flag on, `SrcOK` fails of the same `cases` on a box of tag 1, where the alternative of
    tag 1 has a field: the clause for the flag excludes the scrutinee of `bitForm_false`. -/
theorem srcOK_bit_false (f : Name) :
    ¬ SrcOK RB Pg0 f 2 [(fv 0, .ctor (mkI 1 0) [] [])] (.cases csR) := by
  intro h
  rw [SrcOK] at h
  have := h.1 rfl (by decide) _ rfl (.ctorAlt (mkI 1 1) retC) (by simp [csR, csOf, Cases.alts]) _
    rfl rfl
  exact absurd this (by decide)

/-- With the flag off it holds there: λpure compares tags only. -/
theorem srcOK_tag_ok (f : Name) :
    SrcOK R0 Pg0 f 2 [(fv 0, .ctor (mkI 1 0) [] [])] (.cases csR) := by
  have hf : IEnv.find? [(fv 0, IVal.ctor (mkI 1 0) [] [])] (fv 0) =
      some (.ctor (mkI 1 0) [] []) := rfl
  rw [SrcOK]
  refine ⟨NoKinds.noBit, fun v hv => .inl ⟨_, _, _, (Option.some.inj (hf.symm.trans hv)).symm,
    fun _ _ => rfl⟩, fun t code ht hc => ?_⟩
  obtain rfl : 1 = t := Option.some.inj ht
  obtain rfl : retC = code := Option.some.inj hc
  rw [retC, SrcOK]
  intro v hv
  obtain rfl := Option.some.inj (hf.symm.trans hv)
  trivial

end PureVeirTest.EmitTagNonVacuity
