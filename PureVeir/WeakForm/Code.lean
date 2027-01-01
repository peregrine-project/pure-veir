module

public import PureVeir.WeakForm.Persist
public import PureVeir.WeakForm.Counted
public import PureVeir.Proof.MainProgClo
public import PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The code is there

`Linked` speaks of the functions that are found in the list of emitted functions, so it holds for the empty list
(`Linked.nil`), and there each run of `main` fails. Here is the missing premise.

* `Called P main g`: the code of `main` refers to `g`, directly or through other declarations, by a call or by a closure.
  `Closed P main g`: some such code makes a closure of `g`.
* `LinkedCode`: `Linked`, and each called declaration has its function in the list, and each `g` with a closure has its
  companion `g._clo`.
* `linkedCode_of_checks`: this from computed checks. `reachB`: the lists of names are closed under the references of
  the code. `emitB`: the emitter returns a function for each name of the lists.
* `LinkedCode.not_nil`: the empty list does not meet it, for a program with `main`.
* `LinkedCode.run_main`: so a run of `main` is a run of the code that the emitter made from the declaration of `main`.
* `cnt_code`, `cnt_clo`: on the route with counts the checks `rcFragB` and `compB` already say this, for each
  declaration of the list.

The premise does not say that a run returns: a run also fails when the memory, the fuel or the nesting bound is used up.
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof

/-- `main` refers to `g`, in its code or in the code of a declaration that it refers to. -/
inductive Called (P : IProg) (main : Name) : Name → Prop
  | main : Called P main main
  | step {f g : Name} {d : Decl .impure} {b : Code .impure} : Called P main f → P.decl? f = some d → d.value = .code b →
      g ∈ RCB.callees b → Called P main g

/-- Code that `main` refers to makes a closure of `g`. -/
def Closed (P : IProg) (main g : Name) : Prop :=
  ∃ f d b, Called P main f ∧ P.decl? f = some d ∧ d.value = .code b ∧ g ∈ RCB.papNames b

/-- **The premises on the emitted program, with the code**: `Linked`, and the list has the function of each declaration that
    `main` refers to, and the companion of each declaration of which such code makes a closure. -/
structure LinkedCode (T : MTy → TypeAttr) (R : RtCtx) (P : IProg) (fns : List MFunc) (main : Name) : Prop
    extends Linked T R P fns where
  code : ∀ g d, Called P main g → P.decl? g = some d →
    ∃ fn, fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn
  clos : ∀ g d, Closed P main g → P.decl? g = some d → ∃ fn, fns.find? (fun fn => sym fn.name == R.cloSym g) = some fn

section
variable {T : MTy → TypeAttr} {R : RtCtx} {P : IProg} {fns : List MFunc} {main : Name}

/-- **The empty list has no code**, for a program with `main`. -/
theorem LinkedCode.not_nil {d : Decl .impure} (hd : P.decl? main = some d) : ¬ LinkedCode T R P [] main := fun h => by
  obtain ⟨_, h⟩ := h.code main d .main hd
  cases h

/-- The function of a called declaration is what the emitter makes from it. -/
theorem LinkedCode.compiled (H : LinkedCode T R P fns main) {g : Name} {d : Decl .impure} (hg : Called P main g)
    (hd : P.decl? g = some d) : ∃ fn ms ms', fns.find? (fun fn => sym fn.name == sym (mangle (nameStr g))) = some fn ∧
      Compiler.compileDecl P ms d false R.bitTag = .ok (fn, ms') := by
  obtain ⟨fn, hfn⟩ := H.code g d hg hd
  obtain ⟨-, -, ms, ms', h⟩ := H.linked.find g d fn hd hfn
  exact ⟨fn, ms, ms', hfn, h⟩

open Classical in
/-- **A run of `main` is a run of its code**: at a nesting bound above 0 it is the run of the function that the emitter made from
    the declaration of `main`, if the guard of the model holds at the start. -/
theorem LinkedCode.run_main (H : LinkedCode T R P fns main) {d : Decl .impure} (hd : P.decl? main = some d) :
    ∃ fn ms ms', Compiler.compileDecl P ms d false R.bitTag = .ok (fn, ms') ∧
      ∀ k a m, knotCall2 T R P fns (k + 1) (sym (mangle (nameStr main))) a m =
        if CallGuard T R P fn (sym (mangle (nameStr main))) a m then runFuncCFG T (knotCall2 T R P fns k) k fn a m
        else .fail none := by
  obtain ⟨fn, ms, ms', hfn, hc⟩ := H.compiled .main hd
  refine ⟨fn, ms, ms', hc, fun k a m => ?_⟩
  have h1 : sym (mangle (nameStr main)) ≠ sym "pg_alloc" := fun h => (H.linked.notAlloc main d hd).1 (sym_inj h)
  have h2 : sym (mangle (nameStr main)) ≠ sym "pg_apply_1" := fun h => (H.linked.notAlloc main d hd).2 (sym_inj h)
  simp only [knotCall2, h1, h2, ite_false, hfn]
end

/-! ## From computed checks -/

/-- The list `ns` contains `main` and each name to which the code of a member refers; `cs` contains the names of its closures. -/
def reachB (P : IProg) (ns cs : List Name) (main : Name) : Bool :=
  decide (main ∈ ns) && ns.all fun g =>
    match P.decl? g with
    | some d =>
      match d.value with
      | .code b => (RCB.callees b).all (fun f => decide (f ∈ ns)) && (RCB.papNames b).all fun f => decide (f ∈ cs)
      | .extern _ => true
    | none => true

/-- The emitter returns a function for each declaration of `ns`, and a companion for each declaration of `cs`. -/
def emitB (P : IProg) (ds : List (Decl .impure)) (ns cs : List Name) : Bool :=
  (ds.all fun d => !ns.contains d.name || (Compiler.compileDecl P {} d false false).toOption.isSome) &&
    cs.all fun g => (objSigB P g).isSome && (Compiler.compileClo P {} g).toOption.isSome

theorem called_mem {P : IProg} {ns cs : List Name} {main : Name} (h : reachB P ns cs main = true) :
    ∀ {g : Name}, Called P main g → g ∈ ns := by
  simp only [reachB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  intro g hg
  induction hg with
  | main => exact h.1
  | step _ hd hb hm ih =>
    have := h.2 _ ih
    simp only [hd, hb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    exact this.1 _ hm

theorem closed_mem {P : IProg} {ns cs : List Name} {main g : Name} (h : reachB P ns cs main = true)
    (hg : Closed P main g) : g ∈ cs := by
  obtain ⟨f, d, b, hf, hd, hb, hm⟩ := hg
  have h1 := called_mem h hf
  simp only [reachB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  have := h.2 _ h1
  simp only [hd, hb, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  exact this.2 _ hm

/-- A list with a function of the name `s` finds one. -/
theorem find_name {fns : List MFunc} {fn : MFunc} {s : ByteArray} (hm : fn ∈ fns) (hs : sym fn.name = s) :
    ∃ fn', fns.find? (fun fn => sym fn.name == s) = some fn' :=
  Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨fn, hm, by simp [hs]⟩)

/-- **The code is there, from the checks**: `Linked` for the functions `fns2` of the lists `ns` and `cs`, and the two checks. -/
theorem linkedCode_of_checks {T : MTy → TypeAttr} {ds : List (Decl .impure)} {ns cs : List Name} {R : RtCtx} {main : Name}
    (H : Linked T R (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs))
    (hrclo : ∀ f, R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (hreach : reachB (IProg.ofDecls ds) ns cs main = true) (hemit : emitB (IProg.ofDecls ds) ds ns cs = true) :
    LinkedCode T R (IProg.ofDecls ds) (fns2 (IProg.ofDecls ds) ds ns cs) main := by
  simp only [emitB, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hemit
  refine { H with code := fun g d hg hd => ?_, clos := fun g d hg _ => ?_ }
  · obtain ⟨hm, rfl⟩ := IProg.ofDecls_decl hd
    have hn : ns.contains d.name = true := by simpa using called_mem hreach hg
    rcases hemit.1 d hm with h | h
    · rw [hn] at h; cases h
    · cases hc : Compiler.compileDecl (IProg.ofDecls ds) {} d false false with
      | error e => rw [hc] at h; cases h
      | ok r =>
        obtain ⟨fn, ms'⟩ := r
        refine find_name (fn := fn) (List.mem_append_left _ ?_) (by rw [compileDecl_name hc])
        exact List.mem_filterMap.mpr ⟨d, List.mem_filter.mpr ⟨hm, hn⟩, by simp only [hc]⟩
  · obtain ⟨h1, h2⟩ := hemit.2 g (closed_mem hreach hg)
    obtain ⟨dd, hdd⟩ := Option.isSome_iff_exists.mp h1
    cases hc : Compiler.compileClo (IProg.ofDecls ds) {} g with
    | error e => rw [hc] at h2; cases h2
    | ok r =>
      obtain ⟨fn, ms'⟩ := r
      refine find_name (fn := fn) (List.mem_append_right _ ?_) (by rw [compileClo_name hc, hrclo])
      exact List.mem_filterMap.mpr ⟨g, closed_mem hreach hg, by simp only [hdd, hc]⟩

/-! ## The route with counts -/

section
open PureVeir.Proof.RcMain (rcFragB compB compC fueled progC tableC namesC arC tableC_fst)
open PureVeir.Proof.RcMain.Free (tabC_look)
variable {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- **With counts each declaration of a checked program has its code**: the table finds what the emitter made from the declaration
    after the counting pass. -/
theorem cnt_code (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (fuel : Nat) {d : Decl .impure} (hd : d ∈ ds) :
    ∃ fn, compC (progC ds) d = some fn ∧ (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == sym (mangle (nameStr d.name))) =
      some (sym (mangle (nameStr d.name)), fuel, fn) := by
  obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hcomp d hd)
  refine ⟨fn, hfn, tabC_look h (tableC_fst ds Cs Bs) fuel (List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, ?_⟩))⟩
  rw [hfn]; rfl

/-- The companion of each declaration of the list `Cs` is there. -/
theorem cnt_clo (h : rcFragB ds Cs Bs = true) (fuel : Nat) {g : Name} (hg : g ∈ Cs) :
    (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == sym (mangle (nameStr g) ++ "._clo")) =
      some (sym (mangle (nameStr g) ++ "._clo"), fuel, cloLitN (mangle (nameStr g)) (arC ds g)) :=
  tabC_look h (tableC_fst ds Cs Bs) fuel (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.mpr ⟨g, hg, rfl⟩)))
end

end PureVeir.WeakForm
