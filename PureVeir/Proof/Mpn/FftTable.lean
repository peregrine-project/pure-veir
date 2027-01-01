module

public import PureVeir.Proof.Mpn.FftStep
public import PureVeir.Proof.Mpn.FftTree

/-!
# The factors of the nodes

`tabR w k i` is the product of the `w j` over the bits `j` of `i < 2^k`. From `w 0 * w 0 = -1` and `w (j+1) * w (j+1) = w j` follow the
premises of the tree theorem (`tabR_roots`); the inverse of a factor is minus the factor of another node (`tabR_neg`).
`table_spec`, `invAt_spec`: the table of words holds these numbers in any ring where `p` is 0.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

variable {R : Type _} [CommRing R]

attribute [local instance] Semiring.natCast

/-! ## Words in the ring -/

theorem cast_add (x y : Nat) : ((x + y : Nat) : R) = (x : R) + (y : R) := Semiring.natCast_add x y
theorem cast_mul (x y : Nat) : ((x * y : Nat) : R) = (x : R) * (y : R) := Semiring.natCast_mul x y

theorem cast_mul_p {p : Nat} (hp : (p : R) = 0) (c : Nat) : ((c * p : Nat) : R) = 0 := by
  rw [cast_mul, hp]; grind

theorem cast_mod {p : Nat} (hp : (p : R) = 0) (x : Nat) : ((x % p : Nat) : R) = (x : R) := by
  have h := congrArg (Nat.cast (R := R)) (Nat.mod_add_div' x p)
  rw [cast_add, cast_mul_p hp] at h
  grind

/-- Two numbers that differ by a multiple of `p`. -/
theorem cast_of_add {p x y c : Nat} (hp : (p : R) = 0) (h : x + c * p = y) : (x : R) = (y : R) := by
  rw [← h, cast_add, cast_mul_p hp]; grind

theorem red_cast {p x c : Nat} (hp : (p : R) = 0) (hx : x < 2 ^ 64) : ((red x (c * p) : Nat) : R) = (x : R) := by
  rcases red_spec (m := c * p) hx with h | h
  · rw [h.1]
  · exact cast_of_add hp h.1

theorem red_cast1 {p x : Nat} (hp : (p : R) = 0) (hx : x < 2 ^ 64) : ((red x p : Nat) : R) = (x : R) := by
  have := red_cast (c := 1) hp hx; rwa [Nat.one_mul] at this

theorem mulLazy_cast {p x : Nat} {t : Tw} (hp : (p : R) = 0) (hlt : p < 2 ^ 62) (h0 : 0 < p) (ht : TwOk p t)
    (hx : x < 2 ^ 64) : ((mulLazy x t p : Nat) : R) = (x : R) * (t.w : R) := by
  rw [cast_of_add hp (mulLazy_spec hlt h0 ht hx).2, cast_mul]

/-! ## The factors in the ring -/

def tabR (w : Nat → R) : Nat → Nat → R
  | 0, _ => 1
  | k + 1, i => if i < 2 ^ k then tabR w k i else tabR w k (i - 2 ^ k) * w k

def prodR (w : Nat → R) : Nat → R
  | 0 => 1
  | k + 1 => prodR w k * w k

theorem tabR_lo {w : Nat → R} {k i : Nat} (h : i < 2 ^ k) : tabR w (k + 1) i = tabR w k i := by rw [tabR, ite_eq_left h]
theorem tabR_hi {w : Nat → R} {k i : Nat} (h : ¬ i < 2 ^ k) : tabR w (k + 1) i = tabR w k (i - 2 ^ k) * w k := by
  rw [tabR, ite_eq_right h]

theorem tabR_mono {w : Nat → R} {k i : Nat} (hi : i < 2 ^ k) : ∀ d, tabR w (k + d) i = tabR w k i
  | 0 => rfl
  | d + 1 => by
    have : 2 ^ k ≤ 2 ^ (k + d) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [← Nat.add_assoc, tabR, ite_eq_left (by omega), tabR_mono hi d]

theorem tabR_le {w : Nat → R} {k L i : Nat} (hi : i < 2 ^ k) (h : k ≤ L) : tabR w L i = tabR w k i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h; exact tabR_mono hi d

variable {w : Nat → R} {L : Nat}

/-- The two children of a node. -/
theorem tabR_sq (h0 : w 0 * w 0 = -1) (hs : ∀ j, j + 1 < L → w (j + 1) * w (j + 1) = w j) : ∀ {k i : Nat}, k < L → i < 2 ^ k →
    tabR w (k + 1) (2 * i) * tabR w (k + 1) (2 * i) = tabR w k i ∧
      tabR w (k + 1) (2 * i + 1) * tabR w (k + 1) (2 * i + 1) = - tabR w k i
  | 0, i, _, hi => by
    obtain rfl : i = 0 := by simpa using hi
    simp only [tabR]
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.zero_lt_one, Nat.zero_add, Nat.lt_irrefl, ite_true, ite_false]
    grind
  | k + 1, i, hk, hi => by
    have ih := fun i => tabR_sq h0 hs (k := k) (i := i) (by omega)
    have hsk := hs k hk
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    by_cases h : i < 2 ^ k
    · rw [tabR_lo h, tabR_lo (k := k + 1) (i := 2 * i) (by omega), tabR_lo (k := k + 1) (i := 2 * i + 1) (by omega)]
      exact ih i h
    · have := ih (i - 2 ^ k) (by omega)
      rw [tabR_hi h, tabR_hi (k := k + 1) (i := 2 * i) (by omega), tabR_hi (k := k + 1) (i := 2 * i + 1) (by omega), e,
        show 2 * i - 2 * 2 ^ k = 2 * (i - 2 ^ k) by omega, show 2 * i + 1 - 2 * 2 ^ k = 2 * (i - 2 ^ k) + 1 by omega]
      grind

/-- The bits of `2^k - 1 - i` are those that `i` has not. -/
theorem tabR_compl : ∀ {k i : Nat}, i < 2 ^ k → tabR w k i * tabR w k (2 ^ k - 1 - i) = prodR w k
  | 0, _, _ => by simp only [tabR, prodR]; grind
  | k + 1, i, hi => by
    have e : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    rw [e] at hi
    simp only [tabR, prodR, e]
    by_cases h : i < 2 ^ k
    · have := tabR_compl h
      simp only [h, show ¬ 2 * 2 ^ k - 1 - i < 2 ^ k by omega, ite_true, ite_false]
      rw [show 2 * 2 ^ k - 1 - i - 2 ^ k = 2 ^ k - 1 - i by omega]
      grind
    · have := tabR_compl (k := k) (i := i - 2 ^ k) (by omega)
      simp only [h, show 2 * 2 ^ k - 1 - i < 2 ^ k by omega, ite_true, ite_false]
      rw [show 2 ^ k - 1 - (i - 2 ^ k) = 2 * 2 ^ k - 1 - i by omega] at this
      grind

theorem prodR_sq (h0 : w 0 * w 0 = -1) (hs : ∀ j, j + 1 < L → w (j + 1) * w (j + 1) = w j) : ∀ {k : Nat}, k < L →
    prodR w k * (w k * w k) = -1
  | 0, _ => by simp only [prodR]; grind
  | k + 1, hk => by
    have := prodR_sq h0 hs (k := k) (by omega)
    rw [hs k hk, prodR]; grind

/-- **The inverse of a factor is minus another one.** -/
theorem tabR_neg (h0 : w 0 * w 0 = -1) (hs : ∀ j, j + 1 < L → w (j + 1) * w (j + 1) = w j) {l i : Nat} (hl : l < L)
    (h1 : 2 ^ l ≤ i) (h2 : i < 2 ^ (l + 1)) : tabR w L i * tabR w L (3 * 2 ^ l - 1 - i) = -1 := by
  have e : 2 ^ (l + 1) = 2 * 2 ^ l := by rw [Nat.pow_succ]; omega
  rw [e] at h2
  rw [tabR_le (k := l + 1) (by omega) hl, tabR_le (k := l + 1) (by omega) hl]
  simp only [tabR, show ¬ i < 2 ^ l by omega, show ¬ 3 * 2 ^ l - 1 - i < 2 ^ l by omega, ite_false]
  have h3 := tabR_compl (w := w) (k := l) (i := i - 2 ^ l) (by omega)
  rw [show 2 ^ l - 1 - (i - 2 ^ l) = 3 * 2 ^ l - 1 - i - 2 ^ l by omega] at h3
  have := prodR_sq h0 hs hl
  grind

/-- The inverse of a factor. -/
def invR (w : Nat → R) (L i : Nat) : R := if i = 0 then 1 else - tabR w L (3 * 2 ^ i.log2 - 1 - i)

theorem tabR_zero : ∀ k : Nat, tabR w k 0 = 1
  | 0 => rfl
  | k + 1 => by rw [tabR, ite_eq_left (Nat.pow_pos (by decide)), tabR_zero k]

theorem log2_bounds {i k : Nat} (h : i ≠ 0) (hi : i < 2 ^ k) : 2 ^ i.log2 ≤ i ∧ i < 2 ^ (i.log2 + 1) ∧ i.log2 < k :=
  ⟨Nat.log2_self_le h, Nat.lt_log2_self, (Nat.log2_lt h).mpr hi⟩

theorem invR_mul (h0 : w 0 * w 0 = -1) (hs : ∀ j, j + 1 < L → w (j + 1) * w (j + 1) = w j) {i : Nat} (hi : i < 2 ^ L) :
    tabR w L i * invR w L i = 1 := by
  unfold invR
  split
  · subst i; rw [tabR_zero]; grind
  · rename_i h
    obtain ⟨a, b, c⟩ := log2_bounds h hi
    have := tabR_neg h0 hs c a b
    grind

/-- **The premises of the tree theorem**, for a node of the depth `d` with `k` layers below it. -/
theorem tabR_roots (h0 : w 0 * w 0 = -1) (hs : ∀ j, j + 1 < L → w (j + 1) * w (j + 1) = w j) : ∀ {k d i : Nat} {s : R},
    d + k = L + 1 → i < 2 ^ d → (0 < k → tabR w L i * tabR w L i = s) → Roots (tabR w L) (invR w L) k i s
  | 0, _, _, _, _, _, _ => trivial
  | k + 1, d, i, s, hd, hi, h => by
    have hi' : i < 2 ^ L := Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
    have e : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ]; omega
    have hc : 0 < k → _ := fun hk => by
      have := tabR_sq h0 hs (k := d) (i := i) (by omega) hi
      rw [← tabR_le (L := L) (k := d + 1) (by omega) (by omega), ← tabR_le (L := L) (k := d + 1) (by omega) (by omega),
        ← tabR_le (L := L) hi (by omega)] at this
      exact this
    exact ⟨h (by omega), invR_mul h0 hs hi', tabR_roots h0 hs (d := d + 1) (by omega) (by omega) fun hk => (hc hk).1,
      tabR_roots h0 hs (d := d + 1) (by omega) (by omega) fun hk => (hc hk).2⟩

/-! ## The table of words -/

/-- A factor of the program for the element `r`. -/
def TwIs (p : Nat) (t : Tw) (r : R) : Prop := TwOk p t ∧ (t.w : R) = r

theorem sqIter_lt {p g : Nat} (hg : g < p) : ∀ n, sqIter p g n < p
  | 0 => hg
  | _ + 1 => Nat.mod_lt _ (by omega)

/-- `w j` is the root of the order `2^(j+2)`. -/
def rootR (R : Type _) [CommRing R] (f : Prime) (j : Nat) : R := (f.root (j + 2) : R)

theorem root_sq {f : Prime} (hp : (f.p : R) = 0) {j : Nat} (hj : j + 1 ≤ 32) :
    ((f.root (j + 1) : Nat) : R) * (f.root (j + 1) : R) = (f.root j : R) := by
  rw [Prime.root, Prime.root, show 32 - j = 32 - (j + 1) + 1 by omega, sqIter, cast_mod hp, cast_mul]

theorem rootR_zero {f : Prime} (hf : PrimeOk f) (hp : (f.p : R) = 0) : rootR R f 0 * rootR R f 0 = -1 := by
  have h := root_sq (R := R) (f := f) hp (j := 1) (by omega)
  have h1 := hf.six
  have h2 := congrArg (Nat.cast (R := R)) (show f.p - 1 + 1 = f.p by omega)
  rw [cast_add, hp] at h2
  have h3 : ((1 : Nat) : R) = 1 := Semiring.natCast_one
  rw [hf.half] at h
  unfold rootR
  grind

theorem rootR_succ {f : Prime} (hp : (f.p : R) = 0) (hL : L ≤ 31) (j : Nat) (hj : j + 1 < L) :
    rootR R f (j + 1) * rootR R f (j + 1) = rootR R f j := root_sq hp (by omega)

theorem table_length (f : Prime) : ∀ k, (table f k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by rw [table, List.length_append, List.length_map, table_length f k, Nat.pow_succ]; omega

theorem table_spec {f : Prime} (hf : PrimeOk f) (hp : (f.p : R) = 0) : ∀ {k i : Nat}, i < 2 ^ k →
    ∃ v, v < f.p ∧ twAt (table f k) i = ⟨v, v * 2 ^ 64 / f.p⟩ ∧ (v : R) = tabR (rootR R f) k i
  | 0, i, hi => by
    obtain rfl : i = 0 := by simpa using hi
    have h1 : 1 < f.p := by have := hf.six; omega
    exact ⟨1, h1, by simp [table, twAt, shoup_eq hf h1], by simp only [tabR]; exact Semiring.natCast_one⟩
  | k + 1, i, hi => by
    have h6 := hf.six
    have hlt := hf.lt
    have hl := table_length f k
    rw [Nat.pow_succ] at hi
    by_cases h : i < 2 ^ k
    · obtain ⟨v, h1, h2, h3⟩ := table_spec hf hp h
      refine ⟨v, h1, ?_, by rw [tabR, ite_eq_left h, h3]⟩
      rw [← h2, twAt, twAt, table, getD_append_lt (by omega)]
    · obtain ⟨v, h1, h2, h3⟩ := table_spec hf hp (i := i - 2 ^ k) (k := k) (by omega)
      have hr : f.root (k + 2) < f.p := sqIter_lt hf.g _
      have ht : TwOk f.p (f.rootTw (k + 2)) := floor_ok (by omega) hr
      have hm := (mulLazy_spec hlt (by omega) ht (x := v) (by omega)).1
      have hv : red (mulLazy v (f.rootTw (k + 2)) f.p) f.p < f.p := red_lt (by omega) hm
      refine ⟨_, hv, ?_, ?_⟩
      · obtain ⟨j, rfl⟩ : ∃ j, i = 2 ^ k + j := ⟨i - 2 ^ k, by omega⟩
        rw [Nat.add_sub_cancel_left, twAt] at h2
        rw [← shoup_eq hf hv, twAt, table, getD_append_add hl, getD_map_lt (d := ⟨0, 0⟩) (by omega), h2]
      · rw [red_cast1 hp (by omega), mulLazy_cast hp hlt (by omega) ht (by omega), h3, tabR, ite_eq_right h]; rfl

theorem twAt_spec {f : Prime} (hf : PrimeOk f) (hp : (f.p : R) = 0) {i : Nat} (hi : i < 2 ^ L) :
    TwIs f.p (twAt (table f L) i) (tabR (rootR R f) L i) := by
  obtain ⟨v, h1, h2, h3⟩ := table_spec hf hp hi
  rw [h2]; exact ⟨floor_ok (by omega) h1, h3⟩

theorem invAt_spec {f : Prime} (hf : PrimeOk f) (hp : (f.p : R) = 0) {i : Nat} (hi : i < 2 ^ L) :
    TwIs f.p (invAt f.p (table f L) i) (invR (rootR R f) L i) := by
  unfold invAt invR
  split
  · have := twAt_spec hf hp (L := L) (i := 0) (Nat.pow_pos (by decide))
    rwa [tabR_zero] at this
  · rename_i h
    obtain ⟨a, b, c⟩ := log2_bounds h hi
    rw [Nat.pow_succ] at b
    have hL : 2 ^ (i.log2 + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) c
    rw [Nat.pow_succ] at hL
    obtain ⟨v, h1, h2, h3⟩ := table_spec hf hp (k := L) (i := 3 * 2 ^ i.log2 - 1 - i) (by omega)
    obtain ⟨h4, h5⟩ := neg_ok hf.lt (floor_ok (w := v) (by omega) h1) (floor_lt h1)
    simp only [h2]
    refine ⟨h4, ?_⟩
    dsimp only at h5 ⊢
    have h6 := congrArg (Nat.cast (R := R)) (show f.p - v + v = f.p by omega)
    rw [cast_add, hp] at h6
    rw [h5, ← h3]; grind

end PureVeir.Proof.Mpn.Fft
