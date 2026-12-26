module

public import Init

/-!
# Lists of 64-bit limbs

A number is a list of limbs below `2^64`, the least significant limb first. `lval` is its value
(Mathlib's `Nat.ofDigits (2^64)`, which this package does not import), `Limbs` the bound on the
limbs, `Norm` the normal form (the top limb is nonzero; zero is the empty list), `norm` the
normalisation, `toWords k n` the `k` low limbs of `n`, `toLimbs n` the normal form of `n`.

Main facts: `lval_append`, `lval_lt` and `lval_ge` (`2^(64(k-1)) ≤ n < 2^(64k)`), `lval_inj` and
`Norm.inj` (uniqueness), `lval_norm`, `norm_norm`, and the comparison by length and then by limbs
(`cmpLimbs`, `cmpLimbs_eq`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

/-- The value of a list of limbs, the least significant first. -/
def lval : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ 64 * lval xs

/-- Every limb is below `2^64`. -/
def Limbs (ls : List Nat) : Prop := ∀ x ∈ ls, x < 2 ^ 64

/-- Normal form: limbs below `2^64`, the top limb nonzero. -/
def Norm (ls : List Nat) : Prop := Limbs ls ∧ ls.getLast? ≠ some 0

/-- Removes the zero limbs at the top. -/
def norm : List Nat → List Nat
  | [] => []
  | x :: xs =>
    match norm xs with
    | [] => if x = 0 then [] else [x]
    | y :: ys => x :: y :: ys

/-- The `k` low limbs of `n`. -/
def toWords : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => n % 2 ^ 64 :: toWords k (n / 2 ^ 64)

/-- The normal form of `n`. -/
def toLimbs (n : Nat) : List Nat :=
  if h : n = 0 then [] else n % 2 ^ 64 :: toLimbs (n / 2 ^ 64)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

@[simp] theorem lval_nil : lval [] = 0 := rfl
@[simp] theorem lval_cons (x : Nat) (xs : List Nat) : lval (x :: xs) = x + 2 ^ 64 * lval xs := rfl

theorem lval_singleton (x : Nat) : lval [x] = x := by simp

theorem Limbs.nil : Limbs [] := fun _ h => by cases h

theorem limbs_cons {x : Nat} {xs : List Nat} : Limbs (x :: xs) ↔ x < 2 ^ 64 ∧ Limbs xs := by
  simp only [Limbs, List.mem_cons, forall_eq_or_imp]

theorem limbs_append {xs ys : List Nat} : Limbs (xs ++ ys) ↔ Limbs xs ∧ Limbs ys := by
  simp only [Limbs, List.mem_append, or_imp, forall_and]

theorem Limbs.take {ls : List Nat} (h : Limbs ls) (k : Nat) : Limbs (ls.take k) :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem Limbs.drop {ls : List Nat} (h : Limbs ls) (k : Nat) : Limbs (ls.drop k) :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem limbs_replicate_zero (k : Nat) : Limbs (List.replicate k 0) := fun x hx => by
  rw [(List.mem_replicate.mp hx).2]; decide

theorem pow64_succ (k : Nat) : 2 ^ (64 * (k + 1)) = 2 ^ 64 * 2 ^ (64 * k) := by
  rw [show 64 * (k + 1) = 64 + 64 * k by omega, Nat.pow_add]

theorem pow64_pos (k : Nat) : 0 < 2 ^ (64 * k) := Nat.pow_pos (by decide)

theorem lval_append : ∀ (xs ys : List Nat),
    lval (xs ++ ys) = lval xs + 2 ^ (64 * xs.length) * lval ys
  | [], ys => by simp
  | x :: xs, ys => by
    rw [List.cons_append, lval_cons, lval_append xs ys, lval_cons, List.length_cons, pow64_succ,
      Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem lval_replicate_zero : ∀ k : Nat, lval (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by rw [List.replicate_succ, lval_cons, lval_replicate_zero k]

theorem lval_take_drop (k : Nat) {ls : List Nat} (h : k ≤ ls.length) :
    lval ls = lval (ls.take k) + 2 ^ (64 * k) * lval (ls.drop k) := by
  have := lval_append (ls.take k) (ls.drop k)
  rwa [List.take_append_drop, List.length_take, Nat.min_eq_left h] at this

/-- The upper bound: `n < 2^(64k)`. -/
theorem lval_lt : ∀ {ls : List Nat}, Limbs ls → lval ls < 2 ^ (64 * ls.length)
  | [], _ => by simp
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    have ih := lval_lt hxs
    rw [lval_cons, List.length_cons, pow64_succ]
    calc x + 2 ^ 64 * lval xs < 2 ^ 64 + 2 ^ 64 * lval xs := by omega
      _ = 2 ^ 64 * (lval xs + 1) := by rw [Nat.mul_add]; omega
      _ ≤ 2 ^ 64 * 2 ^ (64 * xs.length) := Nat.mul_le_mul_left _ ih

theorem Norm.nil : Norm [] := ⟨Limbs.nil, by simp⟩

theorem Norm.tail {x y : Nat} {ys : List Nat} (h : Norm (x :: y :: ys)) : Norm (y :: ys) :=
  ⟨(limbs_cons.mp h.1).2, by simpa using h.2⟩

theorem norm_singleton_iff {x : Nat} : Norm [x] ↔ x < 2 ^ 64 ∧ x ≠ 0 := by
  simp [Norm, Limbs]

/-- The lower bound: `2^(64(k-1)) ≤ n` for a normal form of `k ≥ 1` limbs. -/
theorem lval_ge : ∀ {ls : List Nat}, Norm ls → ls ≠ [] → 2 ^ (64 * (ls.length - 1)) ≤ lval ls
  | [], _, h => absurd rfl h
  | [x], h, _ => by
    have := (norm_singleton_iff.mp h).2
    simp; omega
  | x :: y :: ys, h, _ => by
    have ih := lval_ge h.tail (by simp)
    rw [lval_cons]
    simp only [List.length_cons, Nat.add_sub_cancel] at ih ⊢
    rw [pow64_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ ih) (Nat.le_add_left _ _)

theorem Norm.lval_pos {ls : List Nat} (h : Norm ls) (hne : ls ≠ []) : 0 < lval ls :=
  Nat.lt_of_lt_of_le (pow64_pos _) (lval_ge h hne)

theorem Norm.lval_eq_zero {ls : List Nat} (h : Norm ls) : lval ls = 0 ↔ ls = [] := by
  constructor
  · intro h0
    rcases Classical.em (ls = []) with e | e
    · exact e
    · have := h.lval_pos e; omega
  · rintro rfl; rfl

/-- Two lists of the same length with the same value are equal. -/
theorem lval_inj : ∀ {xs ys : List Nat}, Limbs xs → Limbs ys → xs.length = ys.length →
    lval xs = lval ys → xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: xs, y :: ys, hx, hy, hl, hv => by
    obtain ⟨hx1, hx2⟩ := limbs_cons.mp hx
    obtain ⟨hy1, hy2⟩ := limbs_cons.mp hy
    simp only [lval_cons] at hv
    have h1 : x = y := by omega
    have h2 : lval xs = lval ys := by omega
    rw [h1, lval_inj hx2 hy2 (by simpa using hl) h2]

/-- A normal form with fewer limbs has a smaller value. -/
theorem lval_lt_of_length_lt {xs ys : List Nat} (hx : Limbs xs) (hy : Norm ys)
    (h : xs.length < ys.length) : lval xs < lval ys := by
  have hne : ys ≠ [] := by rintro rfl; simp at h
  refine Nat.lt_of_lt_of_le (lval_lt hx) (Nat.le_trans ?_ (lval_ge hy hne))
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Uniqueness of the normal form. -/
theorem Norm.inj {xs ys : List Nat} (hx : Norm xs) (hy : Norm ys) (h : lval xs = lval ys) :
    xs = ys := by
  rcases Nat.lt_trichotomy xs.length ys.length with hl | hl | hl
  · have := lval_lt_of_length_lt hx.1 hy hl; omega
  · exact lval_inj hx.1 hy.1 hl h
  · have := lval_lt_of_length_lt hy.1 hx hl; omega

/-! ## Normalisation -/

theorem lval_norm : ∀ ls : List Nat, lval (norm ls) = lval ls
  | [] => rfl
  | x :: xs => by
    have ih := lval_norm xs
    rw [lval_cons, ← ih, norm]
    split
    · rename_i h
      rw [h]
      split
      · rename_i h0; simp [h0]
      · simp
    · rename_i y ys h
      rw [h, lval_cons]

theorem norm_norm : ∀ {ls : List Nat}, Limbs ls → Norm (norm ls)
  | [], _ => Norm.nil
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    have ih := norm_norm hxs
    rw [norm]
    split
    · split
      · exact Norm.nil
      · rename_i h0; exact norm_singleton_iff.mpr ⟨hx, h0⟩
    · rename_i y ys he
      rw [he] at ih
      exact ⟨limbs_cons.mpr ⟨hx, ih.1⟩, by simpa using ih.2⟩

theorem norm_of_norm {ls : List Nat} (h : Norm ls) : norm ls = ls :=
  (norm_norm h.1).inj h (lval_norm ls)

theorem norm_length_le : ∀ ls : List Nat, (norm ls).length ≤ ls.length
  | [] => Nat.le_refl _
  | x :: xs => by
    have ih := norm_length_le xs
    rw [norm]
    split
    · split <;> simp
    · rename_i y ys he
      rw [he] at ih
      simpa using ih

/-! ## The limbs of a number -/

@[simp] theorem toWords_length : ∀ k n : Nat, (toWords k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [toWords, List.length_cons, toWords_length k]

theorem limbs_toWords : ∀ k n : Nat, Limbs (toWords k n)
  | 0, _ => Limbs.nil
  | k + 1, _ => limbs_cons.mpr ⟨Nat.mod_lt _ (by decide), limbs_toWords k _⟩

theorem lval_toWords : ∀ k n : Nat, lval (toWords k n) = n % 2 ^ (64 * k)
  | 0, n => by simp [toWords, Nat.mod_one]
  | k + 1, n => by
    rw [toWords, lval_cons, lval_toWords k, pow64_succ, Nat.mod_mul]

theorem lval_toWords_of_lt {k n : Nat} (h : n < 2 ^ (64 * k)) : lval (toWords k n) = n := by
  rw [lval_toWords, Nat.mod_eq_of_lt h]

/-- A list of `k` limbs is `toWords k` of its value. -/
theorem eq_toWords {ls : List Nat} (h : Limbs ls) : ls = toWords ls.length (lval ls) :=
  lval_inj h (limbs_toWords _ _) (by simp) (by rw [lval_toWords_of_lt (lval_lt h)])

theorem toLimbs_zero : toLimbs 0 = [] := by rw [toLimbs]; simp

theorem toLimbs_spec (n : Nat) : Norm (toLimbs n) ∧ lval (toLimbs n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [toLimbs]
    split
    · rename_i h; subst h; exact ⟨Norm.nil, rfl⟩
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (n / 2 ^ 64) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))
      refine ⟨⟨limbs_cons.mpr ⟨Nat.mod_lt _ (by decide), h1.1⟩, ?_⟩, ?_⟩
      · cases hl : toLimbs (n / 2 ^ 64) with
        | nil =>
          have : n / 2 ^ 64 = 0 := by rw [← h2, hl]; rfl
          simp only [List.getLast?_singleton, ne_eq, Option.some.injEq]
          omega
        | cons y ys =>
          have := h1.2
          rw [hl] at this
          simpa using this
      · rw [lval_cons, h2]; omega

theorem toLimbs_lval {ls : List Nat} (h : Norm ls) : toLimbs (lval ls) = ls :=
  (toLimbs_spec _).1.inj h (toLimbs_spec _).2

theorem toLimbs_ne_nil {n : Nat} (h : n ≠ 0) : toLimbs n ≠ [] := by
  intro e; have := (toLimbs_spec n).2; rw [e] at this; exact h this.symm

/-- The lowest limb is the value modulo `2^64`. -/
theorem head_eq_mod {x : Nat} {xs : List Nat} (h : Limbs (x :: xs)) :
    lval (x :: xs) % 2 ^ 64 = x := by
  have := (limbs_cons.mp h).1
  rw [lval_cons]; omega

/-- A normal form below `2^64` has at most one limb. -/
theorem Norm.length_le_one {ls : List Nat} (h : Norm ls) (hv : lval ls < 2 ^ 64) :
    ls.length ≤ 1 := by
  rcases Nat.lt_or_ge 1 ls.length with hl | hl
  · have h1 := lval_ge h (by rintro rfl; simp at hl)
    have h2 : 2 ^ (64 * 1) ≤ 2 ^ (64 * (ls.length - 1)) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · exact hl

/-! ## Comparison -/

/-- Lexicographic comparison of two lists of the same length, from the top limb. -/
def cmpSame : List Nat → List Nat → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => (cmpSame xs ys).then (compare x y)

/-- Comparison of normal forms: by length, then by limbs from the top. -/
def cmpLimbs (xs ys : List Nat) : Ordering :=
  (compare xs.length ys.length).then (cmpSame xs ys)

theorem cmpSame_eq : ∀ {xs ys : List Nat}, Limbs xs → Limbs ys → xs.length = ys.length →
    cmpSame xs ys = compare (lval xs) (lval ys)
  | [], [], _, _, _ => by simp [cmpSame]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | x :: xs, y :: ys, hx, hy, hl => by
    obtain ⟨hx1, hx2⟩ := limbs_cons.mp hx
    obtain ⟨hy1, hy2⟩ := limbs_cons.mp hy
    rw [cmpSame, cmpSame_eq hx2 hy2 (by simpa using hl), lval_cons, lval_cons]
    simp only [Nat.compare_eq_ite_lt]
    generalize lval xs = p, lval ys = q
    (repeat' split) <;> simp_all <;> omega

theorem cmpLimbs_eq {xs ys : List Nat} (hx : Norm xs) (hy : Norm ys) :
    cmpLimbs xs ys = compare (lval xs) (lval ys) := by
  unfold cmpLimbs
  rcases Nat.lt_trichotomy xs.length ys.length with hl | hl | hl
  · have := lval_lt_of_length_lt hx.1 hy hl
    rw [Nat.compare_eq_lt.mpr hl, Nat.compare_eq_lt.mpr this]; rfl
  · rw [Nat.compare_eq_eq.mpr hl, cmpSame_eq hx.1 hy.1 hl]; rfl
  · have := lval_lt_of_length_lt hy.1 hx hl
    rw [Nat.compare_eq_gt.mpr hl, Nat.compare_eq_gt.mpr this]; rfl

end PureVeir.Proof.Mpn
