module

public import PureVeir.Proof.RcRet.Dec

/-!
# Budgets of references and bytes

In `RcFree` the budget of code is the number of references it may still create. For runs that return, the budget also
has the bytes the code may still allocate. `Bud` is the pair, with operations by component; a number stands for that
many references and no bytes, so that the statements of `RcFree` keep their text.

`Fits G Tk B m`: the references of the counted heap and the budget stay below `2 ^ 32`, and the memory `m` has the
bytes of the budget below the limit `LimB.lim`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- `r` references and `b` bytes. -/
structure Bud where
  r : Nat
  b : Nat

namespace Bud

instance : Add Bud := ⟨fun x y => ⟨x.r + y.r, x.b + y.b⟩⟩
instance : Sub Bud := ⟨fun x y => ⟨x.r - y.r, x.b - y.b⟩⟩
instance : LE Bud := ⟨fun x y => x.r ≤ y.r ∧ x.b ≤ y.b⟩
instance (n : Nat) : OfNat Bud n := ⟨⟨n, 0⟩⟩
instance : Coe Nat Bud := ⟨fun n => ⟨n, 0⟩⟩
instance : Inhabited Bud := ⟨⟨0, 0⟩⟩

variable (x y : Bud) (n k : Nat)

theorem add_r : (x + y).r = x.r + y.r := rfl
theorem add_b : (x + y).b = x.b + y.b := rfl
theorem sub_r : (x - y).r = x.r - y.r := rfl
theorem sub_b : (x - y).b = x.b - y.b := rfl
theorem le_iff : x ≤ y ↔ x.r ≤ y.r ∧ x.b ≤ y.b := Iff.rfl
theorem ofNat_r : (no_index (OfNat.ofNat n) : Bud).r = n := rfl
theorem ofNat_b : (no_index (OfNat.ofNat n) : Bud).b = 0 := rfl
theorem eq_iff : x = y ↔ x.r = y.r ∧ x.b = y.b := by
  cases x; cases y; simp

end Bud

/-- `omega`, also for budgets. -/
macro "bomega" : tactic => `(tactic| first
  | omega
  | (try simp only [Bud.le_iff, Bud.eq_iff, Bud.add_r, Bud.add_b, Bud.sub_r, Bud.sub_b, Bud.ofNat_r, Bud.ofNat_b, Nat.sub_zero, Nat.add_zero, and_true, true_and] at *
     omega)
  | (try simp only [Bud.le_iff, Bud.eq_iff, Bud.add_r, Bud.add_b, Bud.sub_r, Bud.sub_b, Bud.ofNat_r, Bud.ofNat_b, Nat.sub_zero, Nat.add_zero, and_true, true_and] at *
     refine ⟨?_, ?_⟩ <;> omega))

example (B : Bud) (j N : Nat) (h : j < N) (hN : (N : Bud) ≤ B) : B - (j : Bud) = (B - ((j + 1 : Nat) : Bud)) + 1 := by
  bomega

example (a b c : Bud) (h : a + b ≤ c) : b ≤ c - a := by bomega

end PureVeir.Proof.RcRet
