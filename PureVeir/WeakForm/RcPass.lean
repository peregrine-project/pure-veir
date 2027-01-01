module

public import PureVeir.WeakForm.Struct
public import PureVeir.Proof.RcBorrow.Unerase
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# λpure as an application structure, and the counting pass as a pass in the weak form

* `pureStr P`, `pureRun P main`: the values of λpure with `applyVal` on one argument, and the results of `main`.
  Both are deterministic (`pureStr_det`, `pureRun_det`).
* `rcMor`, `rcRun`: the pass that inserts `inc` and `dec` (`RC.rcProg`) is an applicative morphism between two λpure
  programs. `w` represents `v` when `v` is `w` without the `inc` and `dec` in its join points (`eraseVal`). Every closure
  is covered. The pass has no heap: `inc` and `dec` change no value in this semantics.
* `rcMor_reflects`: this morphism reflects application.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RCPass
open PureVeir.Proof.RcMain.Live.Bor (PrimUnerase unerase_aux)

/-- λpure as an application structure. -/
abbrev pureStr (P : IProg) : AppStr.{0} where
  V := IVal
  app f a v := ∃ n, applyVal P n f [a] = .ok v

/-- A λpure program with its main declaration. -/
abbrev pureRun (P : IProg) (main : Name) : RunStr.{0} where
  str := pureStr P
  Res v := ∃ n, evalDecl P n main = .ok v

theorem pureStr_det (P : IProg) : (pureStr P).Det := by
  rintro f a v v' ⟨n, h⟩ ⟨n', h'⟩
  have e := (applyVal_mono P h (by simp) (Nat.le_max_left n n')).symm.trans
    (applyVal_mono P h' (by simp) (Nat.le_max_right n n'))
  cases e; rfl

theorem pureRun_det (P : IProg) (main : Name) {v v' : IVal} (h : (pureRun P main).Res v)
    (h' : (pureRun P main).Res v') : v = v' := by
  obtain ⟨n, h⟩ := h
  obtain ⟨n', h'⟩ := h'
  have e := (evalDecl_mono P h (by simp) (Nat.le_max_left n n')).symm.trans
    (evalDecl_mono P h' (by simp) (Nat.le_max_right n n'))
  cases e; rfl

variable {P : IProg}

theorem erase_rcProg (hno : NoRC P) : eraseProg (RC.rcProg P true) = P := by
  rw [eraseProg_rcProg_init, eraseProg_of_noRC hno]

/-- **The counting pass is an applicative morphism**, on all values. -/
def rcMor (hno : NoRC P) (hU : PrimUnerase (RC.rcProg P true)) : AppMor (pureStr P) (pureStr (RC.rcProg P true)) where
  γ v w := eraseVal w = v
  compat := by
    rintro f f' a a' r rfl rfl ⟨n, h⟩
    obtain ⟨m, w, h1, h2⟩ := (unerase_aux _ hU n).2.2.2 f' [a'] r (by rw [erase_rcProg hno]; exact h)
    exact ⟨w, ⟨m, h1⟩, h2⟩

/-- **It reflects application.** -/
theorem rcMor_reflects (hno : NoRC P) (hU : PrimUnerase (RC.rcProg P true)) (hE : PrimErase P) :
    (rcMor hno hU).Reflects := by
  rintro f f' a a' r rfl rfl ⟨n, h⟩
  have h1 := (erase_aux (RC.rcProg P true) ⟨hE.prims⟩ n).2.2.2 f' [a'] r h
  rw [erase_rcProg hno] at h1
  exact ⟨_, ⟨n, h1⟩, rfl⟩

/-- **The counting pass in the weak form.** -/
def rcRun (hno : NoRC P) (hU : PrimUnerase (RC.rcProg P true)) (main : Name) :
    RunMor (pureRun P main) (pureRun (RC.rcProg P true) main) where
  toAppMor := rcMor hno hU
  run := by
    rintro v ⟨n, h⟩
    unfold evalDecl at h
    cases hd : P.decl? main with
    | none => simp [hd] at h
    | some d =>
      have hd' : (RC.rcProg P true).decl? main = some (RC.rcDecl P d true) := by
        show (P.decl? main).map _ = _
        rw [hd]; rfl
      have he : RCPass.eraseDecl (RC.rcDecl P d true) = d := by
        rw [eraseDecl_rcDecl_init]; exact hno main d hd
      simp only [hd] at h
      cases hv : (RC.rcDecl P d true).value with
      | extern e =>
        have : d.value = .extern e := by rw [← he]; simp [RCPass.eraseDecl, hv]
        simp [this] at h
      | code b =>
        have h1 : d.value = .code (RC.eraseRC b) := by rw [← he]; simp [RCPass.eraseDecl, hv]
        have h2 : (RC.rcDecl P d true).params = d.params := by
          conv => rhs; rw [← he]
          simp [RCPass.eraseDecl, hv]
        simp only [h1] at h
        by_cases hp : d.params.isEmpty = true
        · simp only [hp, ite_true] at h
          obtain ⟨m, w, h3, h4⟩ := (unerase_aux _ hU n).1 b [] v (by rw [erase_rcProg hno]; exact h)
          exact ⟨w, ⟨m, by simp only [evalDecl, hd', hv, h2, hp, ite_true]; exact h3⟩, h4⟩
        · simp only [hp] at h
          cases h
          exact ⟨.pap main [], ⟨0, by simp only [evalDecl, hd', hv, h2, hp]; rfl⟩, rfl⟩

end PureVeir.WeakForm
