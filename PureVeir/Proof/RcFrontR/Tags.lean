module

public import PureVeir.Proof.RcBig.TagCheck
public import PureVeir.Proof.RcFree.Src
import all Lean.Compiler.LCNF.Basic

/-!
# The check on tags for code after the reference count pass

`RcBig.altNB` is for code before the pass: it stops at `inc` and `dec` and accepts what follows. The counted
program of the emitter with reset and reuse is code after the pass. `altRB` is the same check with the code behind
`inc` and `dec`; `tagsRB` is it for every declaration. `altNB_gap`: `altNB` is not enough: it accepts a code whose `cases` selects one alternative for the number `2 ^ 63` and another for the tag
that the emitted code reads from the number object.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcBig (tagNB altNB tagsNB)
open PureVeir.Proof.RcBig.RcMain (numTag)

/-- `tagNB` for every alternative in the code, also behind `inc` and `dec`. -/
def altRB : Code .impure → Bool
  | .let _ k => altRB k
  | .cases cs => cs.alts.toList.all tagNB && cs.alts.attach.toList.all fun ⟨a, _⟩ => altRB a.getCode
  | .jp d k => altRB d.value && altRB k
  | .inc _ _ _ _ k _ => altRB k
  | .dec _ _ _ _ _ k _ => altRB k
  | _ => true
termination_by c => sizeOf c
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (cases d; simp [FunDecl.value]; omega)
    | (rename_i hm; have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
       have := Cases.sizeOf_alts_lt cs; omega)

theorem altRB_let {d : LetDecl .impure} {k : Code .impure} (h : altRB (.let d k) = true) :
    altRB k = true := by rwa [altRB] at h

theorem altRB_inc {x : FVarId} {n : Nat} {c p : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    (hb : altRB (.inc x n c p k h) = true) : altRB k = true := by rwa [altRB] at hb

theorem altRB_dec {x : FVarId} {n : Nat} {c p : Bool} {o : Option Nat} {k : Code .impure}
    {h : Purity.impure = .impure} (hb : altRB (.dec x n c p o k h) = true) : altRB k = true := by rwa [altRB] at hb

theorem altRB_jp {d : FunDecl .impure} {k : Code .impure} (h : altRB (.jp d k) = true) :
    altRB d.value = true ∧ altRB k = true := by
  rw [altRB] at h; simpa using h

theorem altRB_cases {cs : Cases .impure} (h : altRB (.cases cs) = true) :
    cs.alts.toList.all tagNB = true ∧ ∀ a ∈ cs.alts.toList, altRB a.getCode = true := by
  rw [altRB] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, fun a ha => List.all_eq_true.1 h.2 ⟨a, by simpa using ha⟩ (by simpa using ha)⟩

/-- `altRB` for every declaration of the program. -/
def tagsRB (dr : List (Decl .impure)) : Bool :=
  dr.all fun d => match d.value with
    | .code b => altRB b
    | _ => true

theorem tagsRB_sound {dr : List (Decl .impure)} (h : tagsRB dr = true) {d : Decl .impure}
    (hd : d ∈ dr) {b : Code .impure} (hb : d.value = .code b) : altRB b = true := by
  have := List.all_eq_true.1 h d hd
  rw [hb] at this; exact this

/-- `altRB` is the stronger check. -/
theorem altNB_of_altRB (c : Code .impure) (h : altRB c = true) : altNB c = true := by
  fun_induction altNB c with
  | case1 d k ih => exact ih (altRB_let h)
  | case2 cs ih =>
    obtain ⟨h1, h2⟩ := altRB_cases h
    rw [Bool.and_eq_true]
    refine ⟨h1, List.all_eq_true.2 ?_⟩
    rintro ⟨a, ha⟩ -
    exact ih a ha (h2 a (by simpa using ha))
  | case3 d k ih1 ih2 =>
    obtain ⟨h1, h2⟩ := altRB_jp h
    rw [ih1 h1, ih2 h2]; rfl
  | case4 => rfl

/-- `tagsRB` is the stronger check. -/
theorem tagsNB_of_tagsRB {dr : List (Decl .impure)} (h : tagsRB dr = true) : tagsNB dr = true := by
  refine List.all_eq_true.2 fun d hd => ?_
  split
  · rename_i b hb; exact altNB_of_altRB b (tagsRB_sound h hd hb)
  · rfl

/-! ## `altNB` is not enough -/

/-- `inc x; cases x with | 250 => c₁ | _ => c₂`. -/
def gapCode (x : FVarId) (T : Name) (ci : CtorInfo) (c₁ c₂ : Code .impure) : Code .impure :=
  .inc x 1 true false (.cases ⟨T, .const `lcAny [], x, #[.ctorAlt ci c₁, .default c₂]⟩)

/-- **`altNB` accepts code whose `cases` goes wrong on a number object**: behind the `inc`, the alternative
    for the number `2 ^ 63` is the default one, and the alternative for the tag of the number object is the first. -/
theorem altNB_gap (x : FVarId) (T n : Name) (c₁ c₂ : Code .impure) :
    altNB (gapCode x T ⟨n, 250, 1, 0, 0⟩ c₁ c₂) = true ∧
      altForTag [.ctorAlt ⟨n, 250, 1, 0, 0⟩ c₁, .default c₂] (2 ^ 63) = some c₂ ∧
      altForTag [.ctorAlt ⟨n, 250, 1, 0, 0⟩ c₁, .default c₂] (numTag (2 ^ 63)) = some c₁ ∧
      altRB (gapCode x T ⟨n, 250, 1, 0, 0⟩ c₁ c₂) = false := by
  refine ⟨by simp [gapCode, altNB], by simp [altForTag, Alt.getCode], by simp [altForTag, numTag, Alt.getCode], ?_⟩
  rw [Bool.eq_false_iff]
  intro h
  have h2 := (altRB_cases (altRB_inc h)).1
  change ([Alt.ctorAlt ⟨n, 250, 1, 0, 0⟩ c₁, .default c₂] : List (Alt .impure)).all tagNB = true at h2
  simp [tagNB, ctorTag?] at h2

end PureVeir.Proof.RcMain.Free.Reu
