module

public import PureVeir.Proof.RcFree.ProgKnot
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The facts of the declarations of a checked program

`evalDeclP_of_rcCheck`: the checks `rcFragB` and `compB` give the premise `EvalDeclP` of the evaluation theorems for each
declaration. `callSpecC_of_rcCheck` uses the same facts inside its proof.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain (EvalDeclP rcFragB compB compC declC tableC namesC tableC_fst fueled find_of_mem fueled_find
  nodupS nodupS_sound rcNames_sound progC arC nodupB_sound)

variable {ds : List (Decl .impure)} {Cs Bs : List Name}

theorem table_nodup (hnd : nodupS (namesC ds Cs Bs) = true) : ((tableC ds Cs Bs).map (·.1)).Nodup := by
  rw [tableC_fst]
  exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound hnd)

/-- The facts of the declarations, from the checks. -/
theorem evalDeclP_of_rcCheck (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) :
    ∀ g ∈ ds.map (·.name), EvalDeclP (progC ds) Cs Bs false (fueled 0 (tableC ds Cs Bs)) (arC ds) g := by
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, -⟩, -⟩, hnd⟩, hnm⟩ := h
  have hndt := table_nodup hnd
  intro g hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
  have h1 := hds d hd
  split at h1
  · rename_i d' hd'
    obtain ⟨hm', hn⟩ := IProg.ofDecls_decl hd'
    simp only [declC] at h1
    split at h1
    · rename_i b tys hv htys hr
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h1
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm _ (List.mem_append_left _ (List.mem_map.2 ⟨d', hm', rfl⟩))).1
      have hs := List.all_eq_true.1 hcomp d' hm'
      obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hs
      have hc : ∃ ms', Compiler.compileDecl (RC.rcProg (progC ds) true) {} (RC.rcDecl (progC ds) d' true)
          false = .ok (fn, ms') := by
        unfold compC at hfn
        split at hfn
        · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
        · cases hfn
      obtain ⟨ms', hc⟩ := hc
      have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableC ds Cs Bs :=
        List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
      rw [← hn]
      refine ⟨d', b, tys, fn, {}, ms', 0, by rw [hn]; exact hd', hv, htys, h1, hr, nodupB_sound h2, h3,
        h4, h5, hc, fueled_find 0 (find_of_mem hndt ht), n1, n2, n3, n4, ?_⟩
      have : (progC ds).decl? d'.name = some d' := by rw [hn]; exact hd'
      simp [arC, IProg.arity?, this]
    · cases h1
  · cases h1

end PureVeir.WeakForm
