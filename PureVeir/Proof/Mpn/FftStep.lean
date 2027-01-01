module

public import PureVeir.Proof.Mpn.FftWord

/-!
# The steps on words of the product by three primes

Each step is an equation of natural numbers and a bound: `red_spec`, `mulLazy_spec`, `shoup_spec`, `mont_spec`. `PrimeOk` holds the
facts about a modulus that are computed; none says that it is a prime.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

/-- The facts on the constants of a modulus. All are computed (`P1_ok`, `P2_ok`, `P3_ok`). -/
structure PrimeOk (f : Prime) : Prop where
  lt : f.p < 2 ^ 62
  six : 2 ^ 64 ≤ 6 * f.p
  g : f.g < f.p
  d : 2 ^ 64 + f.d = 2 ^ 126 / f.p
  dlt : f.d < 2 ^ 64
  pinv : f.p * f.pinv % 2 ^ 64 = 1
  order : 2 ^ 32 ∣ f.p - 1
  half : f.root 1 = f.p - 1

theorem P1_ok : PrimeOk P1 := by constructor <;> decide +kernel
theorem P2_ok : PrimeOk P2 := by constructor <;> decide +kernel
theorem P3_ok : PrimeOk P3 := by constructor <;> decide +kernel

/-! ## Lists -/

section
variable {α : Type _} {a b : List α} {m i : Nat} {d : α}

theorem getD_append_lt (h : i < a.length) : (a ++ b).getD i d = a.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem getD_append_add (h : a.length = m) : (a ++ b).getD (m + i) d = b.getD i d := by
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), show m + i - a.length = i by omega]
theorem getD_take (h : i < m) : (a.take m).getD i d = a.getD i d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, h, ite_true]
theorem getD_drop : (a.drop m).getD i d = a.getD (m + i) d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
theorem getD_map_lt {β : Type _} {f : α → β} {e : β} (h : i < a.length) : (a.map f).getD i e = f (a.getD i d) := by
  simp [List.getD_eq_getElem?_getD, h]
theorem getD_map_range {f : Nat → α} {n : Nat} (h : i < n) : ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, h]
theorem getD_ge (h : a.length ≤ i) : a.getD i d = d := by
  simp [List.getD_eq_getElem?_getD, h]
end

/-! ## Sums -/

theorem wAdd_eq {x y : Nat} (h : x + y < 2 ^ 64) : wAdd x y = x + y := Nat.mod_eq_of_lt h
theorem wSub_eq {x y : Nat} (h : y ≤ x) (hx : x < 2 ^ 64) : wSub x y = x - y := by unfold wSub; omega
theorem wAdd_wSub {x y m : Nat} (hy : y ≤ x + m) (h : x + m - y < 2 ^ 64) (hy' : y < 2 ^ 64) :
    wAdd (wSub x y) m = x + m - y := by unfold wAdd wSub; omega
theorem wSub_wAdd {x y m : Nat} (hy : y ≤ x + m) (h : x + m - y < 2 ^ 64) (hy' : y < 2 ^ 64) :
    wSub (wAdd x m) y = x + m - y := by unfold wAdd wSub; omega

theorem red_spec {x m : Nat} (hx : x < 2 ^ 64) : (red x m = x ∧ x < m) ∨ (red x m + m = x ∧ m ≤ x) := by
  unfold red wSub; split <;> omega

theorem red_lt {x m : Nat} (hx : x < 2 ^ 64) (h : x < 2 * m) : red x m < m := by
  have := red_spec (m := m) hx; omega

/-! ## The product with a factor -/

/-- What a factor satisfies: `q` is `2^64 w / p` rounded down, or less by 1 when the quotient is exact. -/
structure TwOk (p : Nat) (t : Tw) : Prop where
  le : t.q * p ≤ t.w * 2 ^ 64
  ge : t.w * 2 ^ 64 ≤ t.q * p + p
  w : t.w ≤ p

/-- The result differs from `x w` by a multiple of `p`. -/
theorem mulLazy_spec {p x : Nat} {t : Tw} (hp : p < 2 ^ 62) (h0 : 0 < p) (ht : TwOk p t) (hx : x < 2 ^ 64) :
    mulLazy x t p < 2 * p ∧ mulLazy x t p + x * t.q / 2 ^ 64 * p = x * t.w := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hh : x * t.q / 2 ^ 64 * 2 ^ 64 ≤ x * t.q := Nat.div_mul_le_self _ _
  have hh' : x * t.q < x * t.q / 2 ^ 64 * 2 ^ 64 + 2 ^ 64 := by omega
  have a1 : x * t.q / 2 ^ 64 * p * 2 ^ 64 ≤ x * t.w * 2 ^ 64 :=
    calc x * t.q / 2 ^ 64 * p * 2 ^ 64 = x * t.q / 2 ^ 64 * 2 ^ 64 * p := Nat.mul_right_comm _ _ _
      _ ≤ x * t.q * p := Nat.mul_le_mul_right _ hh
      _ = x * (t.q * p) := Nat.mul_assoc _ _ _
      _ ≤ x * (t.w * 2 ^ 64) := Nat.mul_le_mul_left _ h1
      _ = x * t.w * 2 ^ 64 := (Nat.mul_assoc _ _ _).symm
  have a2 : x * t.w * 2 ^ 64 < (x * t.q / 2 ^ 64 * p + 2 * p) * 2 ^ 64 :=
    calc x * t.w * 2 ^ 64 = x * (t.w * 2 ^ 64) := Nat.mul_assoc _ _ _
      _ ≤ x * (t.q * p + p) := Nat.mul_le_mul_left _ h2
      _ = x * t.q * p + x * p := by rw [Nat.mul_add, Nat.mul_assoc]
      _ < (x * t.q / 2 ^ 64 * 2 ^ 64 + 2 ^ 64) * p + 2 ^ 64 * p :=
        Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hh' h0) (Nat.mul_le_mul_right _ (Nat.le_of_lt hx))
      _ = (x * t.q / 2 ^ 64 * p + 2 * p) * 2 ^ 64 := by grind
  have b1 := Nat.le_of_mul_le_mul_right a1 (by decide)
  have b2 := Nat.lt_of_mul_lt_mul_right a2
  have e : mulLazy x t p = x * t.w - x * t.q / 2 ^ 64 * p := by
    unfold mulLazy wSub wMul wHi
    generalize x * t.q / 2 ^ 64 * p = u at *
    generalize x * t.w = v at *
    omega
  rw [e]; omega

/-! ## The quotient of a factor -/

theorem shoup_eq {f : Prime} (hf : PrimeOk f) {w : Nat} (hw : w < f.p) : shoup f w = ⟨w, w * 2 ^ 64 / f.p⟩ := by
  obtain ⟨h1, h2, -, h3, h4, -, -, -⟩ := hf
  have hp : 0 < f.p := by omega
  have e1 : wMul w 4 = w * 4 := Nat.mod_eq_of_lt (by omega)
  have hD : (2 ^ 64 + f.d) * f.p ≤ 2 ^ 126 := by rw [h3]; exact Nat.div_mul_le_self _ _
  have hD' : 2 ^ 126 < (2 ^ 64 + f.d) * f.p + f.p := by
    rw [h3]; have := Nat.lt_div_mul_add (a := 2 ^ 126) hp; omega
  have e2 : w * 4 + w * 4 * f.d / 2 ^ 64 = w * 4 * (2 ^ 64 + f.d) / 2 ^ 64 := by
    rw [Nat.mul_add, Nat.add_comm (w * 4 * 2 ^ 64), Nat.add_mul_div_right _ _ (by decide), Nat.add_comm]
  generalize hq : w * 4 * (2 ^ 64 + f.d) / 2 ^ 64 = q at e2
  have c1 : q * 2 ^ 64 ≤ w * 4 * (2 ^ 64 + f.d) := by rw [← hq]; exact Nat.div_mul_le_self _ _
  have c2 : w * 4 * (2 ^ 64 + f.d) < q * 2 ^ 64 + 2 ^ 64 := by rw [← hq]; omega
  generalize 2 ^ 64 + f.d = D at *
  -- the quotient is at most right, and at most 2 too small
  have a1 : q * f.p ≤ w * 2 ^ 64 := by
    have : q * f.p * 2 ^ 64 ≤ w * 2 ^ 64 * 2 ^ 64 :=
      calc q * f.p * 2 ^ 64 = q * 2 ^ 64 * f.p := Nat.mul_right_comm _ _ _
        _ ≤ w * 4 * D * f.p := Nat.mul_le_mul_right _ c1
        _ = w * 4 * (D * f.p) := Nat.mul_assoc _ _ _
        _ ≤ w * 4 * 2 ^ 126 := Nat.mul_le_mul_left _ hD
        _ = w * 2 ^ 64 * 2 ^ 64 := by omega
    exact Nat.le_of_mul_le_mul_right this (by decide)
  have a2 : w * 2 ^ 64 < q * f.p + 2 * f.p := by
    have : w * 2 ^ 64 * 2 ^ 64 < (q * f.p + 2 * f.p) * 2 ^ 64 :=
      calc w * 2 ^ 64 * 2 ^ 64 = w * 4 * 2 ^ 126 := by omega
        _ ≤ w * 4 * (D * f.p + f.p) := Nat.mul_le_mul_left _ (Nat.le_of_lt hD')
        _ = w * 4 * D * f.p + w * 4 * f.p := by rw [Nat.mul_add, Nat.mul_assoc _ D]
        _ < (q * 2 ^ 64 + 2 ^ 64) * f.p + 2 ^ 64 * f.p :=
          Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_right c2 hp) (Nat.mul_le_mul_right _ (by omega))
        _ = (q * f.p + 2 * f.p) * 2 ^ 64 := by grind
    exact Nat.lt_of_mul_lt_mul_right this
  have a3 : q < 2 ^ 64 := by
    have : q * f.p < 2 ^ 64 * f.p := Nat.lt_of_le_of_lt a1 (by rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left hw (by decide))
    exact Nat.lt_of_mul_lt_mul_right this
  have e3 : wAdd (wMul w 4) (wHi (wMul w 4) f.d) = q := by
    rw [e1, wHi, wAdd, e2]; exact Nat.mod_eq_of_lt a3
  have e4 : wSub 0 (wMul q f.p) = w * 2 ^ 64 - q * f.p := by
    unfold wSub wMul
    generalize q * f.p = u at *
    omega
  simp only [shoup, e3, e4]
  split
  · rename_i h
    have h5 : (q + 1) * f.p ≤ w * 2 ^ 64 := by rw [Nat.add_mul]; omega
    have h6 : w * 2 ^ 64 < (q + 1 + 1) * f.p := by rw [Nat.add_mul, Nat.add_mul]; omega
    have h7 : w * 2 ^ 64 / f.p = q + 1 := Nat.div_eq_of_lt_le h5 h6
    have h8 : q + 1 < 2 ^ 64 := by
      rw [← h7]; refine Nat.div_lt_of_lt_mul ?_; exact Nat.mul_lt_mul_of_pos_right hw (by decide)
    rw [h7, wAdd_eq h8]
  · rename_i h
    rw [Nat.div_eq_of_lt_le a1 (by rw [Nat.add_mul]; omega)]

theorem floor_ok {p w : Nat} (hp : 0 < p) (hw : w < p) : TwOk p ⟨w, w * 2 ^ 64 / p⟩ :=
  ⟨Nat.div_mul_le_self _ _, Nat.le_of_lt (Nat.lt_div_mul_add hp), Nat.le_of_lt hw⟩

theorem floor_lt {p w : Nat} (hw : w < p) : w * 2 ^ 64 / p < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hw (by decide))

/-- Minus a factor. -/
theorem neg_ok {p : Nat} {t : Tw} (hp : p < 2 ^ 62) (ht : TwOk p t) (hq : t.q < 2 ^ 64) :
    TwOk p ⟨wSub p t.w, wSub (2 ^ 64 - 1) t.q⟩ ∧ wSub p t.w = p - t.w := by
  obtain ⟨h1, h2, h3⟩ := ht
  have e1 : wSub p t.w = p - t.w := wSub_eq h3 (by omega)
  have e2 : wSub (2 ^ 64 - 1) t.q = 2 ^ 64 - 1 - t.q := wSub_eq (by omega) (by omega)
  have e3 : (2 ^ 64 - 1 - t.q) * p + t.q * p + p = p * 2 ^ 64 := by
    rw [← Nat.add_mul, ← Nat.succ_mul, Nat.mul_comm]; congr 1; omega
  have e4 : (p - t.w) * 2 ^ 64 + t.w * 2 ^ 64 = p * 2 ^ 64 := by rw [← Nat.add_mul]; congr 1; omega
  refine ⟨⟨?_, ?_, ?_⟩, e1⟩
  · dsimp only; rw [e1, e2]; grind
  · dsimp only; rw [e1, e2]; grind
  · dsimp only; omega

/-! ## Montgomery's product -/

theorem mont_spec {f : Prime} (hf : PrimeOk f) {a b : Nat} (ha : a < 2 * f.p) (hb : b < 2 * f.p) :
    mont f a b < 2 * f.p ∧ ∃ m, mont f a b * 2 ^ 64 + m * f.p = a * b + f.p * 2 ^ 64 := by
  obtain ⟨h1, -, -, -, -, h5, -, -⟩ := hf
  have hab : a * b < 2 ^ 64 * f.p :=
    calc a * b < 2 * f.p * (2 * f.p) := Nat.mul_lt_mul'' ha hb
      _ = 4 * f.p * f.p := by grind
      _ ≤ 2 ^ 64 * f.p := Nat.mul_le_mul_right _ (by omega)
  have hu : a * b / 2 ^ 64 < f.p := Nat.div_lt_of_lt_mul hab
  generalize hm : wMul (wMul a b) f.pinv = m
  have hml : m < 2 ^ 64 := by rw [← hm]; exact Nat.mod_lt _ (by decide)
  have hv : m * f.p / 2 ^ 64 < f.p := Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_pos_right hml (by omega))
  have hlow : m * f.p % 2 ^ 64 = a * b % 2 ^ 64 := by
    rw [← hm]; unfold wMul
    rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm f.pinv, Nat.mul_mod, h5, Nat.mul_one, Nat.mod_mod, Nat.mod_mod]
  have e : mont f a b = a * b / 2 ^ 64 + f.p - m * f.p / 2 ^ 64 := by
    unfold mont; rw [hm]; unfold wHi
    exact wAdd_wSub (by omega) (by omega) (by omega)
  refine ⟨by omega, m, ?_⟩
  rw [e]
  generalize a * b = x at *
  generalize m * f.p = y at *
  omega

end PureVeir.Proof.Mpn.Fft
