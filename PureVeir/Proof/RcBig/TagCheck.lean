module

public import PureVeir.Proof.RcMain.ProgCheckP
public import PureVeir.Proof.RcBig.NumTag
import all Lean.Compiler.LCNF.Basic

/-!
# The check on the tags of the alternatives

The emitted `cases` on a value reads the tag of a box from the pointer and the tag of an object from
the header byte. A number of `2^63` or more is an object with tag 250 (`numTag`), so the emitted code
selects the alternative of tag 250. In λpure a `cases` on the number selects the alternative of the
number itself. The two agree when no alternative has the tag 250 or a tag of `2^63` or more:
`altNB c` checks it for all the code `c`. It excludes a `cases` on a constructor with index 250.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof.RcBig.RcMain

/-- The tag of the alternative is no tag of a number object and no number of `2^63` or more. -/
def tagNB (a : Alt .impure) : Bool :=
  match ctorTag? a with
  | some k => decide (k < 2 ^ 63) && decide (k ≠ 250)
  | none => true

/-- `tagNB` for every alternative in the code. -/
def altNB : Code .impure → Bool
  | .let _ k => altNB k
  | .cases cs => cs.alts.toList.all tagNB && cs.alts.attach.toList.all fun ⟨a, _⟩ => altNB a.getCode
  | .jp d k => altNB d.value && altNB k
  | _ => true
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · simp_wf; omega

theorem altNB_let {d : LetDecl .impure} {k : Code .impure} (h : altNB (.let d k) = true) :
    altNB k = true := by rwa [altNB] at h

theorem altNB_jp {d : FunDecl .impure} {k : Code .impure} (h : altNB (.jp d k) = true) :
    altNB d.value = true ∧ altNB k = true := by
  rw [altNB] at h; simpa using h

theorem altNB_cases {cs : Cases .impure} (h : altNB (.cases cs) = true) :
    cs.alts.toList.all tagNB = true ∧ ∀ a ∈ cs.alts.toList, altNB a.getCode = true := by
  rw [altNB] at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1, fun a ha => List.all_eq_true.1 h.2 ⟨a, by simpa using ha⟩ (by simpa using ha)⟩

theorem findSome_tag_none {l : List (Alt .impure)} {t : Nat} (h : ∀ a ∈ l, ctorTag? a ≠ some t) :
    (l.findSome? fun a => if ctorTag? a = some t then some a.getCode else none) = none := by
  rw [List.findSome?_eq_none_iff]
  intro a ha
  simp [h a ha]

/-- **The emitted selection by `numTag` is the selection by the number.** -/
theorem altForTag_numTag {l : List (Alt .impure)} (h : l.all tagNB = true) (n : Nat) :
    altForTag l (numTag n) = altForTag l n := by
  unfold numTag
  split
  · rfl
  · rename_i hn
    have key : ∀ t, (t = 250 ∨ 2 ^ 63 ≤ t) → ∀ a ∈ l, ctorTag? a ≠ some t := by
      intro t ht a ha e
      have := List.all_eq_true.1 h a ha
      simp only [tagNB, e, Bool.and_eq_true, decide_eq_true_eq] at this
      omega
    rw [altForTag_eq, altForTag_eq, findSome_tag_none (key 250 (.inl rfl)),
      findSome_tag_none (key n (.inr (by omega)))]

/-- `altNB` for every declaration of the program. -/
def tagsNB (ds : List (Decl .impure)) : Bool :=
  ds.all fun d => match d.value with
    | .code b => altNB b
    | _ => true

theorem tagsNB_sound {ds : List (Decl .impure)} (h : tagsNB ds = true) {d : Decl .impure}
    (hd : d ∈ ds) {b : Code .impure} (hb : d.value = .code b) : altNB b = true := by
  have := List.all_eq_true.1 h d hd
  rw [hb] at this; exact this

end PureVeir.Proof.RcBig
