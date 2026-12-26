module

public import PureVeir.Proof.Mpn.Guard
import all Veir.Interpreter.Memory

/-!
# Programs outside the fragment

`not_inFragment`: if the body of a declaration of `ds` uses a name `f` (`Uses`: a call or a closure)
that is not in `specPrims`, and `ds` has no declaration of that name, then `InFragment` is false.

The gcd development stated this for `Nat.gcd` and `Nat.log2` (`gcd_excluded`, `log2_excluded`). Since the full number-runtime development
both are in `specPrims`, with the fields `gcd` and `log2` of `RtModels`; those two theorems are false
now and were removed.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof Lean Lean.Compiler.LCNF

/-- The code calls `f`, or makes a closure of it. -/
inductive Uses (f : Name) : Code .impure → Prop
  | fap (d : LetDecl .impure) (k : Code .impure) (args : Array (Arg .impure)) :
      d.value = .fap f args → Uses f (.let d k)
  | pap (d : LetDecl .impure) (k : Code .impure) (args : Array (Arg .impure)) :
      d.value = .pap f args → Uses f (.let d k)
  | let (d : LetDecl .impure) (k : Code .impure) : Uses f k → Uses f (.let d k)
  | jpBody (d : FunDecl .impure) (k : Code .impure) : Uses f d.value → Uses f (.jp d k)
  | jp (d : FunDecl .impure) (k : Code .impure) : Uses f k → Uses f (.jp d k)
  | cases (cs : Cases .impure) (j : Nat) (h : j < cs.alts.size) :
      Uses f cs.alts[j].getCode → Uses f (.cases cs)
  | sset (x : FVarId) (n off : Nat) (y : FVarId) (ty : Expr) (k : Code .impure)
      (h : Purity.impure = .impure) : Uses f k → Uses f (.sset x n off y ty k h)
  | uset (x : FVarId) (j : Nat) (y : FVarId) (k : Code .impure)
      (h : Purity.impure = .impure) : Uses f k → Uses f (.uset x j y k h)

section Fragment
variable {f : Name} {R : RtCtx} {Pg : IProg}

/-- After the stores of an initialisation chain, the use is in the rest of the code. -/
theorem Uses.chain {Γ : Ctx} {x : FVarId} {i : CtorInfo} {keys : List Nat} {c k : Code .impure}
    (h : InitChain R Γ x i keys c k) : Uses f c → Uses f k := by
  induction h with
  | nil => exact id
  | sset _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih => intro hu; cases hu; exact ih (by assumption)
  | uset _ _ _ _ _ _ _ _ _ _ _ ih => intro hu; cases hu; exact ih (by assumption)

/-- **Code of the fragment uses only declarations and the builtins of `specPrims`.** -/
theorem not_uses {sl : Option (Name × List RTy)} {Δ : FVarId → Option (List RTy)} {rt : RTy}
    {Γ : Ctx} {c : Code .impure} (hd : Pg.decl? f = none) (hs : f ∉ specPrims)
    (hsl : ∀ s ps, sl = some (s, ps) → f ≠ s) (h : CodeOK R Pg sl Δ rt Γ c) : ¬ Uses f c := by
  induction h with
  | ret => intro hu; cases hu
  | «let» d k h1 _ _ _ _ ih =>
    intro hu
    cases hu with
    | fap _ _ args he =>
      obtain ⟨dd, h2, -⟩ := h1.fap_sig he
      rw [hd] at h2; cases h2
    | pap _ _ args he =>
      rw [he] at h1
      cases h1 with
      | base _ h0 => cases h0
      | pap _ _ dd h2 _ => have h3 := h2.1; rw [hd] at h3; cases h3
    | «let» _ _ hu => exact ih hu
  | cases cs _ _ _ _ ih => intro hu; cases hu with | cases _ j hj hu => exact ih j hj hu
  | jp d k ps _ _ _ _ _ ih1 ih2 =>
    intro hu
    cases hu with
    | jpBody _ _ hu => exact ih1 hu
    | jp _ _ hu => exact ih2 hu
  | jmp => intro hu; cases hu
  | unreach => intro hu; cases hu
  | casesU cs w _ _ _ _ ih => intro hu; cases hu with | cases _ j hj hu => exact ih j hj hu
  | init d c k i args h1 _ _ _ _ _ _ _ h9 _ ih =>
    intro hu
    cases hu with
    | fap _ _ _ he => rw [h1] at he; cases he
    | pap _ _ _ he => rw [h1] at he; cases he
    | «let» _ _ hu => exact ih (hu.chain h9)
  | letUproj d k i x h1 _ _ _ ih =>
    intro hu
    cases hu with
    | fap _ _ _ he => rw [h1] at he; cases he
    | pap _ _ _ he => rw [h1] at he; cases he
    | «let» _ _ hu => exact ih hu
  | letSproj d k n off x w h1 _ _ _ _ ih =>
    intro hu
    cases hu with
    | fap _ _ _ he => rw [h1] at he; cases he
    | pap _ _ _ he => rw [h1] at he; cases he
    | «let» _ _ hu => exact ih hu
  | letLit d k l kk w h1 _ _ _ _ ih =>
    intro hu
    cases hu with
    | fap _ _ _ he => rw [h1] at he; cases he
    | pap _ _ _ he => rw [h1] at he; cases he
    | «let» _ _ hu => exact ih hu
  | letFapT d k g args dd ps rt' h1 h2 _ _ _ _ _ _ ih =>
    intro hu
    cases hu with
    | fap _ _ _ he =>
      rw [h1] at he; cases he
      rcases h2 with h2 | h2
      · have h3 := h2.1; rw [hd] at h3; cases h3
      · exact hs h2.2.1
    | pap _ _ _ he => rw [h1] at he; cases he
    | «let» _ _ hu => exact ih hu
  | inc _ _ _ _ _ _ hon => cases hon
  | dec _ _ _ _ _ _ _ hon => cases hon
  | letSelf d s ps args h1 h2 _ _ =>
    intro hu
    cases hu with
    | fap _ _ _ he => rw [h2] at he; cases he; exact hsl _ _ h1 rfl
    | pap _ _ _ he => rw [h2] at he; cases he
    | «let» _ _ hu => cases hu

/-- **A program that uses a builtin outside `specPrims` is not in the fragment**, unless it declares
    a function of that name itself. -/
theorem not_inFragment {ds : List (Decl .impure)} (hs : f ∉ specPrims)
    (hf : ∀ d ∈ ds, d.name ≠ f) {d : Decl .impure} (hd : d ∈ ds) {body : Code .impure}
    (hb : d.value = .code body) (hu : Uses f body) :
    InFragment R (IProg.ofDeclsP ds) ds = false := by
  rw [← Bool.not_eq_true]
  intro h
  obtain ⟨body', tys, rt, hb', -, -, Γ, Δ, -, hc⟩ := InFragment.sound h d hd
  rw [hb] at hb'; cases hb'
  have hn : (IProg.ofDeclsP ds).decl? f = none := by
    simp only [IProg.ofDeclsP, List.find?_eq_none]
    intro d' hd' he
    exact hf d' hd' (by simpa using he)
  rcases hc with ⟨-, hc⟩ | ⟨-, hc⟩
  · exact not_uses hn hs (fun s ps he => by cases he; exact (hf d hd).symm) hc hu
  · exact not_uses hn hs (fun s ps he => by cases he) hc hu

end Fragment

end PureVeir.Proof.Mpn
