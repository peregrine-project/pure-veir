module

public import Init

/-!
# The product modulo `x^m - s` by a tree of transforms

Over any commutative ring. A polynomial is the function of its coefficients. A node `i` of the tree stands for
`x^(2m) - s`, its children `2i` and `2i + 1` for `x^m - t i` and `x^m + t i`, where `t i * t i = s`. `fwd` reduces
modulo the children, `inv` goes back without the division by 2.

`inv_fwd`: the inverse of the pointwise product is `2^k` times the product modulo `x^(2^k) - s`. It uses `t i * t i = s` and
the inverse `u i` of `t i`, for each node (`Roots`): no field, no primitive root, no prime.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

variable {R : Type _} [CommRing R]

/-- `x c` modulo `x^m - s`. -/
def shiftS (m : Nat) (s : R) (c : Nat → R) (k : Nat) : R := if k = 0 then s * c (m - 1) else c (k - 1)

/-- `a b` modulo `x^m - s`, where `a` has `n` coefficients and `b` has `m`. -/
def mulS (m : Nat) (s : R) : Nat → (Nat → R) → (Nat → R) → Nat → R
  | 0, _, _, _ => 0
  | n + 1, a, b, k => a 0 * b k + shiftS m s (mulS m s n (fun j => a (j + 1)) b) k

/-- A polynomial with `2h` coefficients modulo `x^h - r`. -/
def redS (h : Nat) (r : R) (a : Nat → R) (k : Nat) : R := a k + r * a (k + h)

theorem mulS_congr {m : Nat} {s : R} : ∀ {n : Nat} {a a' b b' : Nat → R}, (∀ j, j < n → a j = a' j) →
    (∀ j, j < m → b j = b' j) → ∀ k, k < m → mulS m s n a b k = mulS m s n a' b' k
  | 0, _, _, _, _, _, _, _, _ => rfl
  | n + 1, a, a', b, b', ha, hb, k, hk => by
    have ih := mulS_congr (s := s) (n := n) (a := fun j => a (j + 1)) (a' := fun j => a' (j + 1))
      (fun j hj => ha (j + 1) (by omega)) hb
    simp only [mulS, shiftS]
    rw [ha 0 (by omega), hb k hk, ih (m - 1) (by omega), ih (k - 1) (by omega)]

theorem redS_shiftS {h : Nat} {r : R} {c : Nat → R} {k : Nat} (hk : k < h) :
    redS h r (shiftS (h + h) (r * r) c) k = shiftS h r (redS h r c) k := by
  have e : h + h - 1 = h - 1 + h := by omega
  have e' : k ≠ 0 → k + h - 1 = k - 1 + h := by omega
  simp only [redS, shiftS]
  grind

/-- Reduction of the second factor. -/
theorem redS_mulS {h : Nat} {r : R} : ∀ {n : Nat} {a b : Nat → R} {k : Nat}, k < h →
    redS h r (mulS (h + h) (r * r) n a b) k = mulS h r n a (redS h r b) k
  | 0, a, b, k, _ => by simp only [redS, mulS]; grind
  | n + 1, a, b, k, hk => by
    have h1 := redS_shiftS (r := r) (c := mulS (h + h) (r * r) n (fun j => a (j + 1)) b) hk
    have ih1 := redS_mulS (r := r) (n := n) (a := fun j => a (j + 1)) (b := b) (h := h) (k := h - 1) (by omega)
    have ih2 := redS_mulS (r := r) (n := n) (a := fun j => a (j + 1)) (b := b) (h := h) (k := k - 1) (by omega)
    simp only [mulS]
    have h2 : shiftS h r (redS h r (mulS (h + h) (r * r) n (fun j => a (j + 1)) b)) k =
        shiftS h r (mulS h r n (fun j => a (j + 1)) (redS h r b)) k := by
      simp only [shiftS, ih1, ih2]
    rw [← h2, ← h1]
    simp only [redS]
    grind

/-- The coefficients of the first factor from `j` on count `x^j` times. -/
theorem mulS_add {m n : Nat} {s : R} {b : Nat → R} : ∀ {j : Nat} {a : Nat → R} {k : Nat}, j ≤ m → k < m →
    mulS m s (j + n) a b k = mulS m s j a b k +
      (if k < j then s * mulS m s n (fun i => a (i + j)) b (k + m - j) else mulS m s n (fun i => a (i + j)) b (k - j))
  | 0, a, k, _, _ => by simp only [mulS]; grind
  | j + 1, a, k, hj, hk => by
    have ih1 := mulS_add (m := m) (n := n) (s := s) (b := b) (j := j) (a := fun i => a (i + 1)) (k := m - 1) (by omega)
      (by omega)
    have ih2 := mulS_add (m := m) (n := n) (s := s) (b := b) (j := j) (a := fun i => a (i + 1)) (k := k - 1) (by omega)
      (by omega)
    have e : (fun i => a (i + j + 1)) = fun i => a (i + (j + 1)) := rfl
    rw [show j + 1 + n = (j + n) + 1 by omega]
    simp only [mulS, shiftS]
    rw [ih1, ih2]
    simp only [e]
    generalize mulS m s n (fun i => a (i + (j + 1))) b = X
    by_cases h0 : k = 0
    · subst h0
      rw [show 0 + m - (j + 1) = m - 1 - j by omega]
      simp only [show ¬ m - 1 < j by omega, ite_true, ite_false, show 0 < j + 1 by omega]
      grind
    · rw [show k - 1 + m - j = k + m - (j + 1) by omega, show k - 1 - j = k - (j + 1) by omega]
      simp only [h0, ite_false]
      by_cases h1 : k < j + 1
      · simp only [h1, show k - 1 < j by omega, ite_true]; grind
      · simp only [h1, show ¬ k - 1 < j by omega, ite_false]; grind

theorem mulS_lin {m : Nat} {s r : R} {b : Nat → R} : ∀ {n : Nat} {a c : Nat → R} {k : Nat},
    mulS m s n (fun i => a i + r * c i) b k = mulS m s n a b k + r * mulS m s n c b k
  | 0, _, _, _ => by simp only [mulS]; grind
  | n + 1, a, c, k => by
    have ih := fun k => mulS_lin (m := m) (s := s) (r := r) (b := b) (n := n) (a := fun i => a (i + 1))
      (c := fun i => c (i + 1)) (k := k)
    simp only [mulS, shiftS, ih]
    grind

/-- Reduction of the first factor. -/
theorem mulS_redS {h : Nat} {r : R} {a b : Nat → R} {k : Nat} (hk : k < h) :
    mulS h r (h + h) a b k = mulS h r h (redS h r a) b k := by
  rw [mulS_add (Nat.le_refl h) hk, ite_eq_left hk, Nat.add_sub_cancel]
  exact mulS_lin.symm

/-- **Reduction modulo `x^h - r` is a homomorphism** on the polynomials modulo `x^(2h) - r^2`. -/
theorem redS_mul {h : Nat} {r : R} {a b : Nat → R} {k : Nat} (hk : k < h) :
    redS h r (mulS (h + h) (r * r) (h + h) a b) k = mulS h r h (redS h r a) (redS h r b) k := by
  rw [redS_mulS hk, mulS_redS hk]

/-! ## The transforms -/

/-- The transform of `2^k` coefficients at the node `i`. -/
def fwdS (t : Nat → R) : Nat → Nat → (Nat → R) → Nat → R
  | 0, _, a, j => a j
  | k + 1, i, a, j =>
    if j < 2 ^ k then fwdS t k (2 * i) (redS (2 ^ k) (t i) a) j
    else fwdS t k (2 * i + 1) (redS (2 ^ k) (- t i) a) (j - 2 ^ k)

/-- The way back, without the factor `2^-k`. -/
def invS (u : Nat → R) : Nat → Nat → (Nat → R) → Nat → R
  | 0, _, c, j => c j
  | k + 1, i, c, j =>
    if j < 2 ^ k then invS u k (2 * i) c j + invS u k (2 * i + 1) (fun j => c (j + 2 ^ k)) j
    else u i * (invS u k (2 * i) c (j - 2 ^ k) - invS u k (2 * i + 1) (fun j => c (j + 2 ^ k)) (j - 2 ^ k))

/-- What the factors of the subtree of `k` layers below the node `i` for `x^(2^k) - s` satisfy. -/
def Roots (t u : Nat → R) : Nat → Nat → R → Prop
  | 0, _, _ => True
  | k + 1, i, s => t i * t i = s ∧ t i * u i = 1 ∧ Roots t u k (2 * i) (t i) ∧ Roots t u k (2 * i + 1) (- t i)

theorem invS_congr {u : Nat → R} : ∀ {k i : Nat} {c c' : Nat → R}, (∀ j, j < 2 ^ k → c j = c' j) →
    ∀ j, j < 2 ^ k → invS u k i c j = invS u k i c' j
  | 0, _, _, _, h, j, hj => h j hj
  | k + 1, i, c, c', h, j, hj => by
    rw [Nat.pow_succ] at h hj
    have h1 := invS_congr (u := u) (k := k) (i := 2 * i) (c := c) (c' := c') (fun j hj => h j (by omega))
    have h2 := invS_congr (u := u) (k := k) (i := 2 * i + 1) (c := fun j => c (j + 2 ^ k)) (c' := fun j => c' (j + 2 ^ k))
      (fun j hj => h _ (by omega))
    simp only [invS]
    split
    · rw [h1 j ‹_›, h2 j ‹_›]
    · rw [h1 _ (by omega), h2 _ (by omega)]

/-- **The tree theorem.** -/
theorem inv_fwd {t u : Nat → R} : ∀ {k i : Nat} {s : R} {a b : Nat → R}, Roots t u k i s → ∀ j, j < 2 ^ k →
    invS u k i (fun j => fwdS t k i a j * fwdS t k i b j) j = 2 ^ k * mulS (2 ^ k) s (2 ^ k) a b j
  | 0, i, s, a, b, _, j, hj => by
    obtain rfl : j = 0 := by simpa using hj
    simp only [invS, fwdS, Nat.pow_zero, mulS, shiftS]
    grind
  | k + 1, i, s, a, b, ⟨h1, h2, h3, h4⟩, j, hj => by
    have hP := inv_fwd (a := redS (2 ^ k) (t i) a) (b := redS (2 ^ k) (t i) b) h3
    have hQ := inv_fwd (a := redS (2 ^ k) (- t i) a) (b := redS (2 ^ k) (- t i) b) h4
    have e1 := invS_congr (u := u) (k := k) (i := 2 * i)
      (c := fun j => fwdS t (k + 1) i a j * fwdS t (k + 1) i b j)
      (c' := fun j => fwdS t k (2 * i) (redS (2 ^ k) (t i) a) j * fwdS t k (2 * i) (redS (2 ^ k) (t i) b) j)
      (fun j hj => by simp only [fwdS, hj, ite_true])
    have e2 := invS_congr (u := u) (k := k) (i := 2 * i + 1)
      (c := fun j => fwdS t (k + 1) i a (j + 2 ^ k) * fwdS t (k + 1) i b (j + 2 ^ k))
      (c' := fun j => fwdS t k (2 * i + 1) (redS (2 ^ k) (- t i) a) j *
        fwdS t k (2 * i + 1) (redS (2 ^ k) (- t i) b) j)
      (fun j hj => by simp only [fwdS, show ¬ j + 2 ^ k < 2 ^ k by omega, ite_false, Nat.add_sub_cancel])
    have m1 := fun j (hj : j < 2 ^ k) => redS_mul (r := t i) (a := a) (b := b) hj
    have m2 := fun j (hj : j < 2 ^ k) => redS_mul (r := - t i) (a := a) (b := b) hj
    have hs : - t i * - t i = s := by grind
    rw [h1] at m1
    rw [hs] at m2
    have hk : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    have hR : (2 : R) ^ (k + 1) = 2 ^ k * 2 := Semiring.pow_succ _ _
    rw [hk] at hj ⊢
    simp only [invS]
    generalize mulS (2 ^ k + 2 ^ k) s (2 ^ k + 2 ^ k) a b = c at m1 m2 ⊢
    split
    · rename_i hj'
      rw [e1 j hj', e2 j hj', hP j hj', hQ j hj', ← m1 j hj', ← m2 j hj', hR]
      simp only [redS]
      grind
    · have hj' : j - 2 ^ k < 2 ^ k := by omega
      rw [e1 _ hj', e2 _ hj', hP _ hj', hQ _ hj', ← m1 _ hj', ← m2 _ hj', hR]
      simp only [redS]
      rw [show j - 2 ^ k + 2 ^ k = j by omega]
      grind

end PureVeir.Proof.Mpn.Fft
