module

public import Veir.Interpreter.Interp
import all Init.Internal.Order.Basic

/-!
# Outcomes of a run

`Out α` is the flat domain of the observable outcomes of a run: `div` (no outcome, the least
element), `err` (the interpreter met an ill-formed program), `ub` (undefined behaviour) and
`ret a`. It is the target of the run of a choice tree under a handler (`runH`,
`PureVeir/Proof/CTreeLink/Run.lean`), as Vellvm interprets its trees into a monad of outcomes.

`Interp.toOut` reads VeIR's interpreter monad in it: `ok a ↦ ret a`, `fail _ ↦ err`,
`ub (some op) ↦ ub` and `ub none ↦ div`. VeIR's interpreter is a least fixpoint in the flat order
with bottom `ub none` (`Veir/Interpreter/Interp.lean`), so `ub none` is the value of a run that
does not terminate; every UB that an operation raises is blamed on it (`Interp.withBlame`), so
`ub (some op)`.
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order Veir

/-- The observable outcome of a run. -/
inductive Out (α : Type) where
  /-- No outcome: the run does not terminate (the least element). -/
  | div
  /-- The interpreter met an ill-formed program. -/
  | err
  /-- Undefined behaviour. -/
  | ub
  /-- The run returns `a`. -/
  | ret (a : α)
deriving Inhabited

instance : PartialOrder (Out α) :=
  inferInstanceAs (PartialOrder (FlatOrder (.div : Out α)))

instance : CCPO (Out α) :=
  inferInstanceAs (CCPO (FlatOrder (.div : Out α)))

/-- Sequencing of outcomes. -/
def Out.bind {α β : Type} : Out α → (α → Out β) → Out β
  | .div, _ => .div
  | .err, _ => .err
  | .ub, _ => .ub
  | .ret a, f => f a

instance : Monad Out where
  pure := .ret
  bind := Out.bind

namespace Out

variable {α β γ : Type}

@[simp] theorem pure_eq (a : α) : (pure a : Out α) = .ret a := rfl
@[simp] theorem bind_ret (a : α) (f : α → Out β) : (Out.ret a >>= f) = f a := rfl
@[simp] theorem bind_div (f : α → Out β) : ((Out.div : Out α) >>= f) = .div := rfl
@[simp] theorem bind_err (f : α → Out β) : ((Out.err : Out α) >>= f) = .err := rfl
@[simp] theorem bind_ub (f : α → Out β) : ((Out.ub : Out α) >>= f) = .ub := rfl

theorem bind_assoc (x : Out α) (f : α → Out β) (g : β → Out γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

/-- `div` is below every outcome, and the other outcomes are only below themselves. -/
theorem rel_iff {x y : Out α} : x ⊑ y ↔ x = .div ∨ x = y := by
  constructor
  · intro h
    cases h
    · exact .inl rfl
    · exact .inr rfl
  · rintro (rfl | rfl)
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl

theorem div_le (y : Out α) : (Out.div : Out α) ⊑ y := rel_iff.mpr (.inl rfl)

/-- An outcome other than `div` below `y` is `y`. -/
theorem eq_of_le {x y : Out α} (h : x ⊑ y) (hx : x ≠ .div) : x = y := by
  rcases rel_iff.mp h with h | h
  · exact absurd h hx
  · exact h

theorem le_antisymm {x y : Out α} (h₁ : x ⊑ y) (h₂ : y ⊑ x) : x = y :=
  PartialOrder.rel_antisymm h₁ h₂

instance : MonoBind Out where
  bind_mono_left h := by
    rcases rel_iff.mp h with rfl | rfl
    · exact div_le _
    · exact PartialOrder.rel_refl
  bind_mono_right {α β a f₁ f₂} h := by
    cases a
    · exact PartialOrder.rel_refl
    · exact PartialOrder.rel_refl
    · exact PartialOrder.rel_refl
    · exact h _

theorem bind_rel {x y : Out α} {f g : α → Out β} (hx : x ⊑ y) (hf : ∀ a, f a ⊑ g a) :
    (x >>= f) ⊑ (y >>= g) :=
  PartialOrder.rel_trans (MonoBind.bind_mono_left hx) (MonoBind.bind_mono_right hf)

/-- A predicate that holds of `div` is admissible: `div` is the least element of a flat order. -/
theorem admissible_of_div (P : Out α → Prop) (hdiv : P .div) : admissible P := by
  intro c hchain h
  by_cases hex : ∃ x, c x ∧ x ≠ .div
  · obtain ⟨x, hcx, hne⟩ := hex
    rcases rel_iff.mp (le_csup hchain hcx) with rfl | rfl
    · exact absurd rfl hne
    · exact h _ hcx
  · have hbelow : CCPO.csup hchain ⊑ (Out.div : Out α) := by
      apply csup_le hchain
      intro y hy
      have : y = .div := Classical.byContradiction fun hne => hex ⟨y, hy, hne⟩
      exact this ▸ PartialOrder.rel_refl
    rcases rel_iff.mp hbelow with heq | heq <;> exact heq ▸ hdiv

/-- A pointwise predicate on functions into `Out` that holds of `div` is admissible. -/
theorem admissible_pi {A : Type} {B : A → Type} (P : (a : A) → Out (B a) → Prop)
    (hdiv : ∀ a, P a .div) : admissible (fun f : (a : A) → Out (B a) => ∀ a, P a (f a)) :=
  admissible_pi_apply (β := fun a => Out (B a)) P fun a => admissible_of_div _ (hdiv a)

/-- Below a fixed function, pointwise: admissible. -/
theorem admissible_le_pi {A : Type} {B : A → Type} (u : (a : A) → Out (B a)) :
    admissible (fun f : (a : A) → Out (B a) => ∀ a, f a ⊑ u a) :=
  admissible_pi (fun a x => x ⊑ u a) fun a => div_le _

/-- A predicate on the value of a function at one point that holds of `div` is admissible. -/
theorem admissible_at {A B : Type} (a : A) (P : Out B → Prop) (hdiv : P .div) :
    admissible (fun f : A → Out B => P (f a)) :=
  admissible_apply (β := fun _ => Out B) (fun _ y => P y) a (admissible_of_div P hdiv)

end Out

end PureVeir.CTreeLink

namespace Veir

open Lean.Order PureVeir.CTreeLink

/-- VeIR's interpreter monad read as an outcome: `ub none`, the least element of VeIR's order and
the value of a run that does not terminate, is `div`. -/
def Interp.toOut {α : Type} : Interp α → Out α
  | .ok a => .ret a
  | .fail _ => .err
  | .ub (some _) => .ub
  | .ub none => .div

namespace Interp

variable {α β : Type}

@[simp] theorem toOut_ok (a : α) : (Interp.ok a).toOut = .ret a := rfl
@[simp] theorem toOut_fail (o : Option OperationPtr) : (Interp.fail o : Interp α).toOut = .err := rfl
@[simp] theorem toOut_ub_some (op : OperationPtr) : (Interp.ub (some op) : Interp α).toOut = .ub := rfl
@[simp] theorem toOut_ub_none : (Interp.ub none : Interp α).toOut = .div := rfl

theorem toOut_bind (x : Interp α) (f : α → Interp β) :
    (x >>= f).toOut = (x.toOut >>= fun a => (f a).toOut) := by
  rcases x with _ | (_ | _) | _ <;> rfl

theorem toOut_withBlame (op : OperationPtr) (x : Interp α) :
    (x.withBlame op).toOut = match x with
      | .ub none => .ub
      | x => x.toOut := by
  rcases x with (_ | _) | (_ | _) | _ <;> rfl

/-- `toOut` is monotone. -/
theorem toOut_rel {x y : Interp α} (h : x ⊑ y) : x.toOut ⊑ y.toOut := by
  rcases Interp.rel_iff.mp h with rfl | rfl
  · exact Out.div_le _
  · exact PartialOrder.rel_refl

theorem toOut_eq_div {x : Interp α} : x.toOut = .div ↔ x = .ub none := by
  rcases x with _ | (_ | _) | _ <;> simp [toOut]

end Interp

end Veir
