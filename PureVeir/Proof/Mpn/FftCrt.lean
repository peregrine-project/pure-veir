module

public import PureVeir.Proof.Mpn.FftStep

/-!
# The Chinese remainder of the product by three primes

`digits_spec`: from the rests of `x < p1 p2 p3` the two digits of `x = r1 + p1 (k2 + p2 k3)`. It uses the three computed inverses, not
that the moduli are primes. `carry_spec`: a step of the sum loses nothing, for every carry. `carries_spec`: the loop gives the words of
the sum of `x j * 2^(64 j)`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

/-- An inverse as a factor. -/
structure InvOk (a p : Nat) (t : Tw) : Prop where
  tw : TwOk p t
  inv : a * t.w % p = 1

theorem I12_ok : InvOk P1.p P2.p I12 := ⟨by constructor <;> decide +kernel, by decide +kernel⟩
theorem I13_ok : InvOk P1.p P3.p I13 := ⟨by constructor <;> decide +kernel, by decide +kernel⟩
theorem I23_ok : InvOk P2.p P3.p I23 := ⟨by constructor <;> decide +kernel, by decide +kernel⟩

/-- `(b - a) / m` modulo `p`, from numbers `b < p` and `a ≤ p` with `b = a + m y` modulo `p`. -/
theorem digit_spec {p m a b y : Nat} {t : Tw} (hp : p < 2 ^ 62) (h0 : 0 < p) (ht : InvOk m p t) (ha : a ≤ p) (hb : b < p)
    (h : b % p = (a + m * y) % p) : red (mulLazy (wSub (wAdd b p) a) t p) p = y % p := by
  rw [wSub_wAdd (by omega) (by omega) (by omega)]
  obtain ⟨h1, h2⟩ := mulLazy_spec hp h0 ht.tw (x := b + p - a) (by omega)
  have h3 : red (mulLazy (b + p - a) t p) p < p := red_lt (by omega) (by omega)
  have h4 : red (mulLazy (b + p - a) t p) p % p = mulLazy (b + p - a) t p % p := by
    rcases red_spec (x := mulLazy (b + p - a) t p) (m := p) (by omega) with h | h
    · rw [h.1]
    · conv => rhs; rw [← h.1, Nat.add_mod_right]
  have h5 : (b + p - a) % p = m * y % p := by
    have e : (b + p - a + a) % p = (m * y + a) % p := by
      rw [show b + p - a + a = b + p by omega, Nat.add_mod_right, h, Nat.add_comm]
    have c1 := Nat.mod_add_div (b + p - a + a) p
    have c2 := Nat.mod_add_div (m * y + a) p
    rw [e] at c1
    rw [← Nat.add_mul_mod_self_left _ p ((m * y + a) / p), ← Nat.add_mul_mod_self_left (m * y) p ((b + p - a + a) / p)]
    congr 1; omega
  rw [← Nat.mod_eq_of_lt h3, h4]
  have h6 : mulLazy (b + p - a) t p % p = (b + p - a) * t.w % p := by rw [← h2, Nat.add_mul_mod_self_right]
  rw [h6, Nat.mul_mod, h5, ← Nat.mul_mod, show m * y * t.w = y * (m * t.w) by grind, Nat.mul_mod, ht.inv, Nat.mul_one, Nat.mod_mod]

/-- **The digits of `x`.** -/
theorem digits_spec {x : Nat} (hx : x < P1.p * (P2.p * P3.p)) :
    digits (x % P1.p) (x % P2.p) (x % P3.p) = (x / P1.p % P2.p, x / P1.p / P2.p) := by
  have p1 := P1_ok.lt; have p2 := P2_ok.lt; have p3 := P3_ok.lt
  have h12 : P1.p < P2.p := by decide
  have h23 : P2.p < P3.p := by decide
  have h01 : 0 < P1.p := by decide
  have l1 := Nat.mod_lt x h01
  have l2 := Nat.mod_lt x (y := P2.p) (by omega)
  have l3 := Nat.mod_lt x (y := P3.p) (by omega)
  have l4 := Nat.mod_lt (x / P1.p) (y := P2.p) (by omega)
  have l5 := Nat.mod_lt (x / P1.p) (y := P3.p) (by omega)
  have e1 : x % P1.p + P1.p * (x / P1.p) = x := Nat.mod_add_div _ _
  have e2 : x / P1.p % P2.p + P2.p * (x / P1.p / P2.p) = x / P1.p := Nat.mod_add_div _ _
  have d2 := digit_spec (y := x / P1.p) p2 (by omega) I12_ok (Nat.le_of_lt (Nat.lt_trans l1 h12)) l2
    (by rw [e1, Nat.mod_mod])
  have d3 := digit_spec (y := x / P1.p) p3 (by omega) I13_ok (Nat.le_of_lt (Nat.lt_trans l1 (Nat.lt_trans h12 h23))) l3
    (by rw [e1, Nat.mod_mod])
  have d4 := digit_spec (y := x / P1.p / P2.p) p3 (by omega) I23_ok (Nat.le_of_lt (Nat.lt_trans l4 h23)) l5
    (by rw [e2, Nat.mod_mod])
  have l6 : x / P1.p / P2.p < P3.p := Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hx)
  simp only [digits, d2, d3, d4, Nat.mod_eq_of_lt l6]

/-! ## The sum -/

theorem P12_eq : P12lo + 2 ^ 64 * P12hi = P1.p * P2.p := by decide +kernel

/-- **A step of the sum**: no bound on the carry is needed. -/
theorem carry_spec {c0 c1 c2 r1 k2 k3 : Nat} (h0 : c0 < 2 ^ 64) (h1 : c1 < 2 ^ 64) (h2 : c2 < 2 ^ 64) (hr : r1 < 2 ^ 62)
    (hk2 : k2 < 2 ^ 62) (hk3 : k3 < 2 ^ 62) :
    let c := carry c0 c1 c2 r1 k2 k3
    c.1 < 2 ^ 64 ∧ c.2.1 < 2 ^ 64 ∧ c.2.2.1 < 2 ^ 64 ∧ c.2.2.2 < 2 ^ 64 ∧
      c.1 + 2 ^ 64 * (c.2.1 + 2 ^ 64 * (c.2.2.1 + 2 ^ 64 * c.2.2.2)) =
        c0 + 2 ^ 64 * (c1 + 2 ^ 64 * c2) + (r1 + P1.p * (k2 + P2.p * k3)) := by
  have p1 := P1_ok.lt
  have a1 : P1.p * k2 < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul'' p1 hk2
  have a2 : P12lo * k3 < 2 ^ 64 * 2 ^ 62 := Nat.mul_lt_mul'' (by decide) hk3
  have a3 : P12hi * k3 < 2 ^ 62 * 2 ^ 62 := Nat.mul_lt_mul'' (by decide) hk3
  have a4 : P1.p * (k2 + P2.p * k3) = P1.p * k2 + (P12lo * k3 + 2 ^ 64 * (P12hi * k3)) := by
    rw [Nat.mul_add, ← Nat.mul_assoc, ← P12_eq, Nat.add_mul, Nat.mul_assoc]
  rw [a4]
  simp only [carry]
  generalize P1.p * k2 = x at *
  generalize P12lo * k3 = l at *
  generalize P12hi * k3 = h at *
  omega

/-- The value of a list of numbers in the base `2^64`. -/
def sumW (x : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => x 0 + 2 ^ 64 * sumW (fun j => x (j + 1)) n

/-- **The loop**: the words of the sum, when `n + 1` words are enough. -/
theorem carries_spec : ∀ {n : Nat} {x : Nat → Nat} {c0 c1 c2 : Nat}, (∀ j, j < n → x j < P1.p * (P2.p * P3.p)) →
    c0 < 2 ^ 64 → c1 < 2 ^ 64 → c2 < 2 ^ 64 →
    carries ((List.range n).map fun j => x j % P1.p) ((List.range n).map fun j => x j % P2.p)
      ((List.range n).map fun j => x j % P3.p) c0 c1 c2 =
      toWords (n + 1) (c0 + 2 ^ 64 * (c1 + 2 ^ 64 * c2) + sumW x n)
  | 0, x, c0, c1, c2, _, h0, _, _ => by
    simp only [List.range_zero, List.map_nil, carries, sumW, toWords, Nat.add_zero, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt h0]
  | n + 1, x, c0, c1, c2, hx, h0, h1, h2 => by
    have hx0 := hx 0 (by omega)
    have l1 : x 0 % P1.p < 2 ^ 62 := Nat.lt_trans (Nat.mod_lt _ (by decide)) P1_ok.lt
    have l2 : x 0 / P1.p % P2.p < 2 ^ 62 := Nat.lt_trans (Nat.mod_lt _ (by decide)) P2_ok.lt
    have l3 : x 0 / P1.p / P2.p < 2 ^ 62 := Nat.lt_trans (Nat.div_lt_of_lt_mul (Nat.div_lt_of_lt_mul hx0)) P3_ok.lt
    have hc := carry_spec h0 h1 h2 l1 l2 l3
    rw [Nat.mod_add_div (x 0 / P1.p), Nat.mod_add_div] at hc
    have hs : ∀ p : Nat, (List.range (n + 1)).map (fun j => x j % p) = x 0 % p :: (List.range n).map fun j => x (j + 1) % p := by
      intro p; rw [List.range_succ_eq_map, List.map_cons, List.map_map]; rfl
    rw [hs, hs, hs, carries, digits_spec hx0]
    dsimp only at hc ⊢
    generalize carry c0 c1 c2 (x 0 % P1.p) (x 0 / P1.p % P2.p) (x 0 / P1.p / P2.p) = c at hc ⊢
    obtain ⟨b0, b1, b2, b3, b4⟩ := hc
    rw [carries_spec (x := fun j => x (j + 1)) (fun j hj => hx (j + 1) (by omega)) b1 b2 b3, toWords.eq_2 _ (n + 1), sumW]
    generalize sumW (fun j => x (j + 1)) n = S
    have e : c0 + 2 ^ 64 * (c1 + 2 ^ 64 * c2) + (x 0 + 2 ^ 64 * S) =
        c.1 + 2 ^ 64 * (c.2.1 + 2 ^ 64 * (c.2.2.1 + 2 ^ 64 * c.2.2.2) + S) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b0, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt b0, Nat.zero_add]

end PureVeir.Proof.Mpn.Fft
