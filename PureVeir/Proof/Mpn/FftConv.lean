module

public import PureVeir.Proof.Mpn.FftCrt
public import PureVeir.Proof.Mpn.FftTree

/-!
# The coefficients of the product

`convN` is the convolution over the natural numbers. Its value in the base `2^64` is the product (`sumW_convN`), and in a ring it is
the product modulo `x^N - 1` when `N` is large enough (`mulS_convN`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

/-- The coefficient `k` of the product of `a`, with `n` coefficients, and `b`. -/
def convN : Nat → (Nat → Nat) → (Nat → Nat) → Nat → Nat
  | 0, _, _, _ => 0
  | n + 1, a, b, k => a 0 * b k + if k = 0 then 0 else convN n (fun j => a (j + 1)) b (k - 1)

variable {b : Nat → Nat} {m : Nat} (hb : ∀ j, m ≤ j → b j = 0)

include hb in
theorem convN_zero : ∀ {n k : Nat} {a : Nat → Nat}, n + m ≤ k + 1 → convN n a b k = 0
  | 0, _, _, _ => rfl
  | n + 1, k, a, h => by
    rw [convN, hb k (by omega)]
    split
    · rfl
    · rw [convN_zero (by omega), Nat.mul_zero]

theorem convN_le {c : Nat} (hc : ∀ j, b j ≤ c) : ∀ {n k : Nat} {a : Nat → Nat}, (∀ j, a j ≤ c) → convN n a b k ≤ n * (c * c)
  | 0, _, _, _ => by simp [convN]
  | n + 1, k, a, ha => by
    have h1 := Nat.mul_le_mul (ha 0) (hc k)
    have h2 := convN_le hc (n := n) (k := k - 1) (a := fun j => a (j + 1)) (fun j => ha _)
    rw [convN, Nat.succ_mul]
    split <;> omega

theorem sumW_lin {x y : Nat → Nat} {c : Nat} : ∀ {n : Nat}, sumW (fun k => c * x k + y k) n = c * sumW x n + sumW y n
  | 0 => rfl
  | n + 1 => by
    rw [sumW, sumW, sumW, sumW_lin (x := fun j => x (j + 1)) (y := fun j => y (j + 1))]; grind

theorem sumW_none : ∀ {n : Nat} {x : Nat → Nat}, (∀ j, x j = 0) → sumW x n = 0
  | 0, _, _ => rfl
  | n + 1, x, h => by rw [sumW, h, sumW_none (fun j => h _)]

theorem sumW_ext : ∀ {n k : Nat} {x : Nat → Nat}, (∀ j, n ≤ j → x j = 0) → n ≤ k → sumW x k = sumW x n
  | 0, _, _, h, _ => sumW_none fun j => h j (Nat.zero_le _)
  | n + 1, 0, _, _, h => absurd h (by omega)
  | n + 1, k + 1, x, h, hk => by
    rw [sumW, sumW, sumW_ext (n := n) (fun j hj => h (j + 1) (by omega)) (by omega)]

include hb in
/-- **The value of the convolution.** -/
theorem sumW_convN : ∀ {n L : Nat} {a : Nat → Nat}, n + m ≤ L + 1 → sumW (convN n a b) L = sumW a n * sumW b m
  | 0, L, a, _ => by rw [sumW, Nat.zero_mul]; exact sumW_none fun _ => rfl
  | n + 1, L, a, h => by
    have e : convN (n + 1) a b = fun k => a 0 * b k + (if k = 0 then 0 else convN n (fun j => a (j + 1)) b (k - 1)) := by
      funext k; rw [convN]
    rw [e, sumW_lin, sumW_ext hb (by omega), sumW]
    cases L with
    | zero => obtain rfl : m = 0 := by omega
              simp [sumW]
    | succ L =>
      rw [sumW.eq_2 _ L]
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_true, ite_false, Nat.add_sub_cancel]
      rw [sumW_convN (n := n) (L := L) (by omega)]
      grind

theorem lval_sumW : ∀ us : List Nat, lval us = sumW (us.getD · 0) us.length
  | [] => rfl
  | u :: us => by rw [lval_cons, lval_sumW us, List.length_cons, sumW]; simp

/-! ## In a ring -/

variable {R : Type _} [CommRing R]

attribute [local instance] Semiring.natCast

include hb in
/-- Without a carry over the top the product modulo `x^N - 1` is the convolution. -/
theorem mulS_convN {N : Nat} : ∀ {n k : Nat} {a : Nat → Nat}, n + m ≤ N + 1 → k < N →
    mulS N (1 : R) n (fun j => (a j : R)) (fun j => (b j : R)) k = ((convN n a b k : Nat) : R)
  | 0, _, _, _, _ => Semiring.natCast_zero.symm
  | n + 1, k, a, h, hk => by
    have ih := fun k (hk : k < N) => mulS_convN (n := n) (k := k) (a := fun j => a (j + 1)) (by omega) hk
    have h0 : ((0 : Nat) : R) = 0 := Semiring.natCast_zero
    rw [mulS, convN, shiftS, Semiring.natCast_add, Semiring.natCast_mul]
    split
    · rw [ih (N - 1) (by omega), convN_zero hb (by omega), h0]; grind
    · rw [ih (k - 1) (by omega)]

theorem mulS_none {N : Nat} {s : R} {b : Nat → R} : ∀ {n k : Nat} {a : Nat → R}, (∀ j, a j = 0) → mulS N s n a b k = 0
  | 0, _, _, _ => rfl
  | n + 1, k, a, h => by
    have ih := fun k => mulS_none (N := N) (s := s) (b := b) (n := n) (k := k) (a := fun j => a (j + 1)) (fun j => h _)
    rw [mulS, shiftS, ih, ih, h]; grind

/-- Coefficients 0 at the top of the first factor. -/
theorem mulS_ext {N : Nat} {s : R} {b : Nat → R} {d : Nat} : ∀ {n k : Nat} {a : Nat → R}, (∀ j, n ≤ j → a j = 0) →
    mulS N s (n + d) a b k = mulS N s n a b k
  | 0, _, _, h => mulS_none fun j => h j (Nat.zero_le _)
  | n + 1, k, a, h => by
    have ih := fun k => mulS_ext (N := N) (s := s) (b := b) (d := d) (n := n) (k := k) (a := fun j => a (j + 1))
      (fun j hj => h (j + 1) (by omega))
    rw [show n + 1 + d = (n + d) + 1 by omega, mulS, mulS, shiftS, shiftS, ih, ih]

theorem invS_scale {u : Nat → R} {r : R} : ∀ {k i j : Nat} {c : Nat → R},
    invS u k i (fun j => c j * r) j = invS u k i c j * r
  | 0, _, _, _ => rfl
  | k + 1, i, j, c => by
    rw [invS, invS]
    simp only [invS_scale (k := k)]
    split <;> grind

theorem cast_two_pow : ∀ k : Nat, ((2 ^ k : Nat) : R) = 2 ^ k
  | 0 => by rw [Nat.pow_zero, Semiring.natCast_one, Semiring.pow_zero]
  | k + 1 => by
    have h : ((2 : Nat) : R) = 2 := (Semiring.ofNat_eq_natCast 2).symm
    rw [Nat.pow_succ, Semiring.natCast_mul, cast_two_pow k, h, Semiring.pow_succ]

end PureVeir.Proof.Mpn.Fft
