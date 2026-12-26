module

public import PureVeir.Proof.RcFront.Main
public import PureVeir.Proof.KnotPrim

/-!
# The run that a front gives, and the budget as a computation

* `callDecl_of_evalP`: a run `evalDecl (IProg.ofDeclsP ds)` of the main function (the λpure
  semantics that the never-freeing route ends in) is a run in the program with the full table of
  builtins, if the check `rcCheckB` holds.
* `runCost e root ds`: the budget of `rcFront_interp`. `runCostB`: a computation that bounds it.
-/

@[expose] public section

namespace PureVeir.Proof.RcFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.RcMain

variable {e : FVarId} {root : Name} {ds : List (Decl .impure)}

theorem natPrimsC_spec : ∀ f ∈ natPrimsC, specPrims.contains f = true := by
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> simp [specPrims]

/-- A result of `evalDecl` that is a number is a result of `callDecl`. -/
theorem callDecl_of_evalDecl {P : IProg} {n k : Nat} {f : Name}
    (h : evalDecl P n f = .ok (.num k)) : callDecl P (n + 1) f [] = .ok (.num k) := by
  unfold evalDecl at h
  simp only [callDecl]
  split at h
  · rename_i d _
    split at h
    · split at h
      · rename_i hp
        have hp' : d.params = #[] := by simpa using hp
        simp only [hp',List.length_nil, Array.size_empty, beq_self_eq_true, ite_true]
        simpa [declParams, hp', bindParams] using h
      · cases h
    · cases h
  · cases h

/-- **From the λpure run of the front to the run of the gate.** -/
theorem callDecl_of_evalP (h : rcCheckB e root ds = true) {n k : Nat}
    (hr : evalDecl (IProg.ofDeclsP ds) n root = .ok (.num k)) :
    callDecl (progFull ds) (n + 1) root [] = .ok (.num k) := by
  have G := gateR_sound h
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  have hb : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → f ∈ natPrimsC := fun f hf hn =>
    hfr.1.1.2 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)
  have hA : Agree (· ∈ reachD root ds) (progFull ds) (progC ds) :=
    agree_progC (fun _ _ => rfl) (fun f d b hf hd hv g hg => G.closed f hf g (by
      unfold refsN; rw [hd]; exact (mem_refsD hv).2 hg)) hb
  have hp : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none →
      (IProg.ofDeclsP ds).prim? f = (progFull ds).prim? f := fun f hf hn => by
    simp only [IProg.ofDeclsP, primsP, natPrimsC_spec f (hb f hf hn), ite_true, progFull]
  refine callDecl_agree (S := (· ∈ reachD root ds)) (P := IProg.ofDeclsP ds) (Q := progFull ds)
    { decl := fun _ _ => rfl, prim := hp, closed := hA.closed,
      res := fun f hf hn ar g hg vs w hw =>
        hA.res f hf hn ar g (by rw [← hp f hf hn]; exact hg) vs w hw } G.root_in
    (callDecl_of_evalDecl hr)

/-- **The budget of a run**: the bound on the references that `rcFront_interp` asks for. -/
noncomputable def runCost (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Nat :=
  costF (progC (dsOf e (reachD root ds) ds)) root []

/-- The budget at the fuel `n`, computed: the run ends within `n` and costs less than `2^32`. -/
def runCostB (n : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let P := progC (dsOf e (reachD root ds) ds)
  (match callDecl P n root [] with | .timeout => false | _ => true) &&
    decide (costCall P n root [] < 2 ^ 32)

theorem runCostB_sound {n : Nat} (h : runCostB n e root ds = true) :
    runCost e root ds < 2 ^ 32 := by
  simp only [runCostB, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold runCost
  rw [← costCall_eq_costF _ (n := n) (fun ht => by rw [ht] at h; exact absurd h.1 (by simp))]
  exact h.2

end PureVeir.Proof.RcFront
