module

public import PureVeir.Proof.Mpn.Glue

/-!
# Karatsuba on numbers

An array of `k` words with the value `v` is `toWords k v`, which reduces `v` modulo `2^(64k)`. The steps of the product
are then equations of natural numbers: `kAdd_words`, `kSub_words`, `kMul_words` for the kernels, `toWords_add` and
`toWords_join` for the parts of an array, `fold_words` for the sum of the two halves of an operand.

`kara_id` is the identity `BigNatKaratsuba.karatsuba_recombine` of the CatCrypt compiler over `Nat`, with the two
subtractions in the order of the schedule of `MpnKaratsubaDrive`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

/-! ## Words of a number -/

theorem toWords_zero : ∀ k : Nat, toWords k 0 = List.replicate k 0
  | 0 => rfl
  | k + 1 => by rw [toWords, List.replicate_succ, Nat.zero_div, toWords_zero k]

theorem toWords_add : ∀ j k v : Nat, toWords (j + k) v = toWords j v ++ toWords k (v / 2 ^ (64 * j))
  | 0, k, v => by simp [toWords]
  | j + 1, k, v => by
    rw [show j + 1 + k = (j + k) + 1 by omega, toWords, toWords, toWords_add j k, Nat.div_div_eq_div_mul,
      ← pow64_succ, List.cons_append]

theorem toWords_congr {k v w : Nat} (h : v % 2 ^ (64 * k) = w % 2 ^ (64 * k)) : toWords k v = toWords k w :=
  lval_inj (limbs_toWords _ _) (limbs_toWords _ _) (by simp) (by rw [lval_toWords, lval_toWords, h])

theorem toWords_mod (k v : Nat) : toWords k (v % 2 ^ (64 * k)) = toWords k v := toWords_congr (Nat.mod_mod _ _)

theorem toWords_lval {ls : List Nat} {k : Nat} (h : Limbs ls) (hl : ls.length = k) : toWords k (lval ls) = ls := by
  subst hl; exact (eq_toWords h).symm

/-- The low part `x` below `2^(64j)` and the high part `y`. -/
theorem toWords_join {j k x y : Nat} (h : x < 2 ^ (64 * j)) :
    toWords (j + k) (x + 2 ^ (64 * j) * y) = toWords j x ++ toWords k y := by
  have h1 : (x + 2 ^ (64 * j) * y) / 2 ^ (64 * j) = y := by
    rw [Nat.add_mul_div_left _ _ (pow64_pos _), Nat.div_eq_of_lt h, Nat.zero_add]
  rw [toWords_add, h1, toWords_congr (k := j) (w := x) (by rw [Nat.add_mul_mod_self_left])]

theorem mul_lt_pow {x y j k : Nat} (hx : x < 2 ^ (64 * j)) (hy : y < 2 ^ (64 * k)) : x * y < 2 ^ (64 * (j + k)) := by
  rw [Nat.mul_add, Nat.pow_add]; exact Nat.mul_lt_mul'' hx hy

/-! ## The values of the kernels -/

theorem kAdd_words {n x y : Nat} (hx : x < 2 ^ (64 * n)) (hy : y < 2 ^ (64 * n)) :
    kAdd (toWords n x) (toWords n y) = (toWords n (x + y), (x + y) / 2 ^ (64 * n)) := by
  simp only [kAdd, toWords_length, lval_toWords_of_lt hx, lval_toWords_of_lt hy]

theorem kSub_words {n x y : Nat} (hx : x < 2 ^ (64 * n)) (hy : y ≤ x) :
    (kSub (toWords n x) (toWords n y)).1 = toWords n (x - y) := by
  simp only [kSub, toWords_length, lval_toWords_of_lt hx, lval_toWords_of_lt (Nat.lt_of_le_of_lt hy hx)]
  exact toWords_congr (by rw [show x + 2 ^ (64 * n) - y = x - y + 2 ^ (64 * n) by omega, Nat.add_mod_right])

theorem kMul_words {n k x y : Nat} (hx : x < 2 ^ (64 * n)) (hy : y < 2 ^ (64 * k)) :
    kMul (toWords n x) (toWords k y) = toWords (n + k + 1) (x * y) := by
  simp only [kMul, toWords_length, lval_toWords_of_lt hx, lval_toWords_of_lt hy]

/-- Carry propagation. -/
theorem incr_words (k v : Nat) {c : Nat} (hc : c ≤ 1) : incr (toWords k v) c =
    (toWords k (v % 2 ^ (64 * k) + c), (v % 2 ^ (64 * k) + c) / 2 ^ (64 * k)) := by
  obtain ⟨h1, -, h3, h4⟩ := incr_spec (limbs_toWords k v) hc
  rw [toWords_length] at h3 h4
  rw [lval_toWords] at h4
  have h5 := lval_lt h1
  rw [h3] at h5
  rw [← h4, Nat.add_mul_div_left _ _ (pow64_pos _), Nat.div_eq_of_lt h5, Nat.zero_add]
  have e : toWords k (lval (incr (toWords k v) c).1 + 2 ^ (64 * k) * (incr (toWords k v) c).2) =
      (incr (toWords k v) c).1 :=
    (toWords_congr (Nat.add_mul_mod_self_left _ _ _)).trans (toWords_lval h1 h3)
  rw [e]

/-- **The sum of the halves of an operand**: the kernel on `l` words, the carry through the other `d` low words, and
    the last carry as a word. `x` is the low half (`l + d` words), `y` the high half (`l` words). -/
theorem fold_words {l d x y : Nat} (hx : x < 2 ^ (64 * (l + d))) (hy : y < 2 ^ (64 * l)) :
    let lo := kAdd (toWords l x) (toWords l y)
    let hi := incr (toWords d (x / 2 ^ (64 * l))) lo.2
    lo.2 ≤ 1 ∧ lo.1 ++ (hi.1 ++ [hi.2]) = toWords (l + d + 1) (x + y) := by
  have hp := pow64_pos l
  have hxl : x % 2 ^ (64 * l) < 2 ^ (64 * l) := Nat.mod_lt _ hp
  have hxd : x / 2 ^ (64 * l) < 2 ^ (64 * d) := by
    refine Nat.div_lt_of_lt_mul ?_
    rwa [← Nat.pow_add, ← Nat.mul_add]
  have hc : (x % 2 ^ (64 * l) + y) / 2 ^ (64 * l) ≤ 1 := by
    have : (x % 2 ^ (64 * l) + y) / 2 ^ (64 * l) < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hs : (x % 2 ^ (64 * l) + y) / 2 ^ (64 * l) + x / 2 ^ (64 * l) = (x + y) / 2 ^ (64 * l) := by
    conv => rhs; rw [← Nat.mod_add_div x (2 ^ (64 * l)), Nat.add_right_comm, Nat.add_mul_div_left _ _ hp]
  have hd : (x + y) / 2 ^ (64 * l) / 2 ^ (64 * d) < 2 ^ 64 := by
    have h1 : 2 ^ (64 * l) ≤ 2 ^ (64 * (l + d)) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]
    exact Nat.lt_trans (Nat.div_lt_of_lt_mul (by omega : x + y < 2 ^ (64 * (l + d)) * 2)) (by decide)
  dsimp only
  rw [← toWords_mod l x, kAdd_words hxl hy]
  refine ⟨hc, ?_⟩
  dsimp only
  rw [incr_words _ _ hc, Nat.mod_eq_of_lt hxd, Nat.add_comm (x / _), hs]
  rw [show l + d + 1 = l + (d + 1) by omega, toWords_add l, toWords_add d]
  rw [toWords_congr (Nat.mod_add_mod x (2 ^ (64 * l)) y)]
  simp only [toWords, Nat.mod_eq_of_lt hd]

/-! ## The identity -/

/-- The product from the three products, with the two subtractions in the order of the schedule. -/
theorem kara_id (b x0 x1 y0 y1 : Nat) :
    x0 * y0 + b * b * (x1 * y1) + b * ((x0 + x1) * (y0 + y1) - x0 * y0 - x1 * y1) = (x0 + b * x1) * (y0 + b * y1) := by
  have h : (x0 + x1) * (y0 + y1) - x0 * y0 - x1 * y1 = x0 * y1 + x1 * y0 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
  rw [h]; grind

/-- The subtractions do not wrap. -/
theorem kara_le (x0 x1 y0 y1 : Nat) : x0 * y0 ≤ (x0 + x1) * (y0 + y1) ∧
    x1 * y1 ≤ (x0 + x1) * (y0 + y1) - x0 * y0 := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

/-- The product of the sums has `2h + 1` words. -/
theorem kara_mid_lt {h x0 x1 y0 y1 : Nat} (h1 : x0 < 2 ^ (64 * h)) (h2 : x1 < 2 ^ (64 * h)) (h3 : y0 < 2 ^ (64 * h))
    (h4 : y1 < 2 ^ (64 * h)) : (x0 + x1) * (y0 + y1) < 2 ^ (64 * (2 * h + 1)) := by
  have h5 : (x0 + x1) * (y0 + y1) < (2 * 2 ^ (64 * h)) * (2 * 2 ^ (64 * h)) :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  have h6 : (2 * 2 ^ (64 * h)) * (2 * 2 ^ (64 * h)) = 4 * 2 ^ (64 * (2 * h)) := by
    rw [show 64 * (2 * h) = 64 * h + 64 * h by omega, Nat.pow_add]; grind
  rw [pow64_succ]
  have := pow64_pos (2 * h)
  omega

/-- An addition to the part of an array from the word with the weight `b` on. -/
theorem add_high (b r y : Nat) : r % b + b * (r / b + y) = r + b * y := by
  rw [Nat.mul_add, ← Nat.add_assoc, Nat.mod_add_div]

/-- The part of the sum fits when the sum does. -/
theorem add_high_lt {b c r y : Nat} (hb : 0 < b) (h : r + b * y < b * c) : r / b + y < c := by
  rw [← Nat.add_mul_div_left _ _ hb]; exact Nat.div_lt_of_lt_mul h

/-- **The last step of `pg_kara`**: `r` is the result array with the two outer products, `h` the size of the low
    halves; the middle term is added from the word `h` on. -/
theorem kara_final {h u v r : Nat}
    (hr : r = u % 2 ^ (64 * h) * (v % 2 ^ (64 * h)) +
      2 ^ (64 * (2 * h)) * (u / 2 ^ (64 * h) * (v / 2 ^ (64 * h)))) :
    r % 2 ^ (64 * h) + 2 ^ (64 * h) * (r / 2 ^ (64 * h) +
      ((u % 2 ^ (64 * h) + u / 2 ^ (64 * h)) * (v % 2 ^ (64 * h) + v / 2 ^ (64 * h)) -
        u % 2 ^ (64 * h) * (v % 2 ^ (64 * h)) - u / 2 ^ (64 * h) * (v / 2 ^ (64 * h)))) = u * v := by
  rw [add_high, hr, show 64 * (2 * h) = 64 * h + 64 * h by omega, Nat.pow_add, kara_id, Nat.mod_add_div,
    Nat.mod_add_div]

/-- **One piece of `pg_mul_long`**: the product of the words below `j`, and that of the next `k` words. -/
theorem long_step (j k u v : Nat) : u % 2 ^ (64 * j) * v + 2 ^ (64 * j) * (u / 2 ^ (64 * j) % 2 ^ (64 * k) * v) =
    u % 2 ^ (64 * (j + k)) * v := by
  rw [Nat.mul_add, Nat.pow_add, Nat.mod_mul, Nat.add_mul, Nat.mul_assoc]

/-- The addition of a piece has no carry out of `k + n` words. -/
theorem long_fit {j k n u v : Nat} (hv : v < 2 ^ (64 * n)) :
    u % 2 ^ (64 * j) * v / 2 ^ (64 * j) + u / 2 ^ (64 * j) % 2 ^ (64 * k) * v < 2 ^ (64 * (k + n)) := by
  refine add_high_lt (pow64_pos j) ?_
  rw [long_step, ← Nat.pow_add, ← Nat.mul_add, ← Nat.add_assoc]
  exact mul_lt_pow (Nat.mod_lt _ (pow64_pos _)) hv

/-! ## The choice of the product -/

/-- The products that `pg_limbs_mul` can use. -/
inductive MulAlg
  | base
  | kara
  | fft
  deriving DecidableEq, Repr

/-- Up to this ratio of the lengths one transform of the whole product is taken from the crossover on. -/
def fftLong : Nat := 8

/-- **One transform for the operands of `un ≥ vn` words**, `fcut` the crossover: the length is at most `2^32` coefficients, and the
    longer operand has at most `fftLong` times the words of the shorter, or the shorter has `2 fcut` words or more. Otherwise the
    product goes by pieces of `vn` words through `pg_mul_long`. -/
def FftPick (fcut un vn : Nat) : Prop := fcut ≤ vn ∧ un + vn ≤ 2 ^ 32 + 1 ∧ (un ≤ fftLong * vn ∨ 2 * fcut ≤ vn)

instance (fcut un vn : Nat) : Decidable (FftPick fcut un vn) := by unfold FftPick; infer_instance

/-- **The choice, one function of the two lengths.** `cut` is the crossover to Karatsuba's method; from `2^56` words on the size
    of its scratch would not fit in a word. `fcut` is the crossover to the transform. A further product is one more constructor
    and one more branch. -/
def mulAlg (cut fcut un vn : Nat) : MulAlg :=
  if cut ≤ min un vn ∧ min un vn < 2 ^ 56 then
    if FftPick fcut (max un vn) (min un vn) then .fft else .kara
  else .base

/-- The number of layers for the `un + vn - 1` coefficients of a product. -/
def fftK (un vn : Nat) : Nat := (un + vn - 2).log2 + 1
/-- The words of scratch of the product by three primes: 31 roots and five arrays. -/
def fftScratch (un vn : Nat) : Nat := 31 + 5 * 2 ^ fftK un vn

/-- Words of scratch of each product. -/
def MulAlg.scratch (un vn : Nat) : MulAlg → Nat
  | .base => 0
  | .kara => 10 * min un vn + 3
  | .fft => fftScratch un vn

/-! ## The scratch of `pg_kara` -/

/-- The upper half. -/
def karaH (n : Nat) : Nat := (n + 1) / 2

/-- `7n` words are enough: the two sums, the middle product, and the scratch of a call at `h + 1`. The calls are at
    smaller sizes. -/
theorem kara_scratch {n : Nat} (h : 16 ≤ n) :
    2 * (karaH n + 1) + (karaH n + 2 * (n - karaH n) + 3) + 7 * (karaH n + 1) ≤ 7 * n ∧ karaH n + 1 < n ∧
      karaH n ≤ n ∧ n - karaH n ≤ karaH n ∧ karaH n ≤ n - karaH n + 1 := by
  unfold karaH; omega

end PureVeir.Proof.Mpn
