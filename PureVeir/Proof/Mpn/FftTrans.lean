module

public import PureVeir.Proof.Mpn.FftRep

/-!
# The transforms on words are those of the tree theorem

The loops over blocks and the recursion by quarters both give the transforms of `FftTree.lean`: `fwd_rep`, `inv_rep`, for
every size `2^B` of the blocks.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

variable {R : Type _} [CommRing R]

attribute [local instance] Semiring.natCast

/-! ## Two layers of the tree -/

theorem fwdS_lo {T : Nat → R} {k i j : Nat} {f : Nat → R} (h : j < 2 ^ k) :
    fwdS T (k + 1) i f j = fwdS T k (2 * i) (redS (2 ^ k) (T i) f) j := by rw [fwdS, ite_eq_left h]
theorem fwdS_hi {T : Nat → R} {k i j : Nat} {f : Nat → R} :
    fwdS T (k + 1) i f (2 ^ k + j) = fwdS T k (2 * i + 1) (redS (2 ^ k) (- T i) f) j := by
  rw [fwdS, ite_eq_right (by omega), Nat.add_sub_cancel_left]

theorem invS_lo {U : Nat → R} {k i j : Nat} {f : Nat → R} (h : j < 2 ^ k) :
    invS U (k + 1) i f j = invS U k (2 * i) f j + invS U k (2 * i + 1) (fun j => f (j + 2 ^ k)) j := by
  rw [invS, ite_eq_left h]
theorem invS_hi {U : Nat → R} {k i j : Nat} {f : Nat → R} :
    invS U (k + 1) i f (2 ^ k + j) =
      U i * (invS U k (2 * i) f j - invS U k (2 * i + 1) (fun j => f (j + 2 ^ k)) j) := by
  rw [invS, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-- The polynomial of the grandchild `4i + c`. -/
def sub4 (T : Nat → R) (q i : Nat) (f : Nat → R) : Nat → Nat → R
  | 0 => redS q (T (2 * i)) (redS (2 * q) (T i) f)
  | 1 => redS q (- T (2 * i)) (redS (2 * q) (T i) f)
  | 2 => redS q (T (2 * i + 1)) (redS (2 * q) (- T i) f)
  | _ => redS q (- T (2 * i + 1)) (redS (2 * q) (- T i) f)

theorem pow_one' (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
theorem pow_two (k : Nat) : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_add, Nat.mul_comm]

theorem fwdS_sub4 {T : Nat → R} {k i : Nat} {f : Nat → R} : ∀ {c j : Nat}, c < 4 → j < 2 ^ k →
    fwdS T (k + 2) i f (c * 2 ^ k + j) = fwdS T k (4 * i + c) (sub4 T (2 ^ k) i f c) j := by
  intro c j hc hj
  have e := pow_one' k
  have e1 : 2 * (2 * i) = 4 * i := by omega
  have e2 : 2 * (2 * i + 1) = 4 * i + 2 := by omega
  match c, hc with
  | 0, _ => rw [show 0 * 2 ^ k + j = j by omega, fwdS_lo (by omega), fwdS_lo hj, e1, e]; rfl
  | 1, _ => rw [show 1 * 2 ^ k + j = 2 ^ k + j by omega, fwdS_lo (by omega), fwdS_hi, e1, e]; rfl
  | 2, _ => rw [show 2 * 2 ^ k + j = 2 ^ (k + 1) + j by omega, fwdS_hi, fwdS_lo hj, e2, e]; rfl
  | 3, _ => rw [show 3 * 2 ^ k + j = 2 ^ (k + 1) + (2 ^ k + j) by omega, fwdS_hi, fwdS_hi, e2, e]; rfl

/-- The four ways back from the grandchildren. -/
def join4 (U : Nat → R) (i : Nat) (P : Nat → Nat → R) : Nat → Nat → R
  | 0, j => P 0 j + P 1 j + (P 2 j + P 3 j)
  | 1, j => (P 0 j - P 1 j) * U (2 * i) + (P 2 j - P 3 j) * U (2 * i + 1)
  | 2, j => (P 0 j + P 1 j - (P 2 j + P 3 j)) * U i
  | _, j => ((P 0 j - P 1 j) * U (2 * i) - (P 2 j - P 3 j) * U (2 * i + 1)) * U i

theorem invS_join4 {U : Nat → R} {k i : Nat} {f : Nat → R} {c j : Nat} (hc : c < 4) (hj : j < 2 ^ k) :
    invS U (k + 2) i f (c * 2 ^ k + j) = join4 U i (fun c => invS U k (4 * i + c) (fun j => f (c * 2 ^ k + j))) c j := by
  have e := pow_one' k
  generalize hP : (fun c => invS U k (4 * i + c) (fun j => f (c * 2 ^ k + j))) = P
  have p0 : invS U k (2 * (2 * i)) f j = P 0 j := by
    rw [← hP, show 2 * (2 * i) = 4 * i + 0 by omega]
    exact invS_congr (fun j _ => congrArg f (by omega)) j hj
  have p1 : invS U k (2 * (2 * i) + 1) (fun j => f (j + 2 ^ k)) j = P 1 j := by
    rw [← hP, show 2 * (2 * i) + 1 = 4 * i + 1 by omega]
    exact invS_congr (fun j _ => congrArg f (by omega)) j hj
  have p2 : invS U k (2 * (2 * i + 1)) (fun j => f (j + 2 ^ (k + 1))) j = P 2 j := by
    rw [← hP, show 2 * (2 * i + 1) = 4 * i + 2 by omega]
    exact invS_congr (fun j _ => congrArg f (by omega)) j hj
  have p3 : invS U k (2 * (2 * i + 1) + 1) (fun j => f (j + 2 ^ k + 2 ^ (k + 1))) j = P 3 j := by
    rw [← hP, show 2 * (2 * i + 1) + 1 = 4 * i + 3 by omega]
    exact invS_congr (fun j _ => congrArg f (by omega)) j hj
  match c, hc with
  | 0, _ =>
    rw [show 0 * 2 ^ k + j = j by omega, invS_lo (by omega), invS_lo hj, invS_lo hj, p0, p1, p2, p3]; rfl
  | 1, _ =>
    rw [show 1 * 2 ^ k + j = 2 ^ k + j by omega, invS_lo (by omega), invS_hi, invS_hi, p0, p1, p2, p3, join4]; grind
  | 2, _ =>
    rw [show 2 * 2 ^ k + j = 2 ^ (k + 1) + j by omega, invS_hi, invS_lo hj, invS_lo hj, p0, p1, p2, p3, join4]; grind
  | 3, _ =>
    rw [show 3 * 2 ^ k + j = 2 ^ (k + 1) + (2 ^ k + j) by omega, invS_hi, invS_hi, invS_hi, p0, p1, p2, p3, join4] <;> grind

section
variable {p : Nat} (hp : (p : R) = 0) (hlt : p < 2 ^ 62) (h0 : 0 < p)
include hp hlt h0

/-! ## The transforms -/

variable {t : List Tw} {T U : Nat → R} {M : Nat} (hT : ∀ i, i < M → TwIs p (twAt t i) (T i))
  (hU : ∀ i, i < M → TwIs p (invAt p t i) (U i))

include hT in
theorem fwd4_rep {q i : Nat} {f : Nat → R} {a : List Nat} (hi : 2 * i + 1 < M) (h : Rep p 4 (4 * q) f a) :
    RepB p 4 q 4 (sub4 T q i f) (fwd4 p t q i a) := by
  refine quad_rep ?_ (rep_quarters.mp h)
  intro j x0 x1 x2 x3 hj h0' h1 h2 h3
  obtain ⟨a0, a1, a2, a3⟩ := bf4_is hp hlt h0 (hT i (by omega)) (hT (2 * i) (by omega)) (hT _ hi) h0' h1 h2 h3
  have e0 : 0 * q + j = j := by omega
  have e1 : 1 * q + j = j + q := by omega
  have e2 : 2 * q + j = j + 2 * q := by omega
  have e3 : 3 * q + j = j + q + 2 * q := by omega
  rw [e0, e1, e2, e3] at a0 a1 a2 a3
  refine ⟨⟨a0.1, a0.2.trans ?_⟩, ⟨a1.1, a1.2.trans ?_⟩, ⟨a2.1, a2.2.trans ?_⟩, ⟨a3.1, a3.2.trans ?_⟩⟩ <;>
    simp only [sub4, redS] <;> grind

include hU in
theorem inv4_rep {q i : Nat} {P : Nat → Nat → R} {a : List Nat} (hi : 2 * i + 1 < M) (h : RepB p 2 q 4 P a) :
    RepB p 2 q 4 (join4 U i P) (inv4 p t q i a) := by
  refine quad_rep ?_ h
  intro j x0 x1 x2 x3 hj h0' h1 h2 h3
  exact bi4_is hp hlt h0 (hU i (by omega)) (hU (2 * i) (by omega)) (hU _ hi) h0' h1 h2 h3

include hT in
theorem fwd2_rep {i : Nat} {f : Nat → R} {a : List Nat} (hi : i < M) (h : Rep p 4 2 f a) :
    Rep p 4 2 (fwdS T 1 i f) (fwd2 p t i a) := by
  obtain ⟨b0, b1⟩ := bf2_is hp hlt h0 (hT i hi) (h.2 0 (by decide)) (h.2 1 (by decide))
  unfold fwd2
  generalize bf2 p (twAt t i) (a.getD 0 0) (a.getD 1 0) = r at b0 b1
  refine rep_pair (b0.trans ?_) (b1.trans ?_) <;> simp [fwdS, redS] <;> grind

include hU in
theorem inv2_rep {i : Nat} {f : Nat → R} {a : List Nat} (hi : i < M) (h : Rep p 2 2 f a) :
    Rep p 2 2 (invS U 1 i f) (inv2 p t i a) := by
  obtain ⟨b0, b1⟩ := bi2_is hp hlt h0 (hU i hi) (h.2 0 (by decide)) (h.2 1 (by decide))
  unfold inv2
  generalize bi2 p (invAt p t i) (a.getD 0 0) (a.getD 1 0) = r at b0 b1
  refine rep_pair (b0.trans ?_) (b1.trans ?_)
  · simp [invS]
  · simp only [invS]; simp; grind

omit hp hlt h0 in
/-- The nodes of two layers are in the table. -/
theorem node_lt {k n first b : Nat} (hM : 0 < k + 2 → (first + n) * 2 ^ (k + 1) ≤ M) (hb : b < n) : 2 * (first + b) + 1 < M := by
  have h1 := hM (by omega)
  have h2 : (first + n) * 2 ≤ (first + n) * 2 ^ (k + 1) :=
    Nat.mul_le_mul_left _ (by rw [Nat.pow_succ]; have := Nat.pow_pos (n := k) (show 0 < 2 by decide); omega)
  omega

omit hp hlt h0 in
theorem node_next {k n first : Nat} (hM : 0 < k + 2 → (first + n) * 2 ^ (k + 1) ≤ M) (hk : 0 < k) :
    (4 * first + 4 * n) * 2 ^ (k - 1) ≤ M := by
  have h1 := hM (by omega)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [pow_two] at h1
  rw [Nat.add_sub_cancel]; grind

include hT in
theorem fwdIter_rep : ∀ {k n first : Nat} {F : Nat → Nat → R} {a : List Nat}, (0 < k → (first + n) * 2 ^ (k - 1) ≤ M) →
    RepB p 4 (2 ^ k) n F a → RepB p 4 (2 ^ k) n (fun b => fwdS T k (first + b) (F b)) (fwdIter p t k n first a)
  | 0, _, _, _, _, _, h => h
  | 1, n, first, F, a, hM, h => by
    have := hM (by decide)
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
    exact blocks_rep (fun b x hb hx => fwd2_rep hp hlt h0 hT (by omega) hx) h
  | k + 2, n, first, F, a, hM, h => by
    have h1 := blocks_rep (m := 2 ^ (k + 2)) (op := fwd4 p t (2 ^ k)) (first := first)
      (G := fun b j => sub4 T (2 ^ k) (first + b) (F b) (j / 2 ^ k) (j % 2 ^ k)) (fun b x hb hx => by
        rw [pow_two] at hx ⊢
        refine rep_quarters.mpr ((fwd4_rep hp hlt h0 hT (node_lt hM hb) hx).congr fun c j hc hj => ?_)
        rw [quot_eq hj, rem_eq hj]) h
    rw [pow_two] at h1
    have h2 : RepB p 4 (2 ^ k) (4 * n) (fun b => sub4 T (2 ^ k) (first + b / 4) (F (b / 4)) (b % 4)) _ :=
      (repB_split.mp h1).congr fun b j hb hj => by rw [quot_eq hj, rem_eq hj]
    have h3 := fwdIter_rep (first := 4 * first) (node_next hM) h2
    rw [fwdIter, pow_two]
    refine repB_split.mpr (h3.congr fun b j hb hj => ?_)
    rw [fwdS_sub4 (Nat.mod_lt _ (by decide)) hj, show 4 * (first + b / 4) + b % 4 = 4 * first + b by omega]

include hU in
theorem invIter_rep : ∀ {k n first : Nat} {F : Nat → Nat → R} {a : List Nat}, (0 < k → (first + n) * 2 ^ (k - 1) ≤ M) →
    RepB p 2 (2 ^ k) n F a → RepB p 2 (2 ^ k) n (fun b => invS U k (first + b) (F b)) (invIter p t k n first a)
  | 0, _, _, _, _, _, h => h
  | 1, n, first, F, a, hM, h => by
    have := hM (by decide)
    simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at this
    exact blocks_rep (fun b x hb hx => inv2_rep hp hlt h0 hU (by omega) hx) h
  | k + 2, n, first, F, a, hM, h => by
    rw [pow_two] at h
    have h1 := invIter_rep (first := 4 * first) (node_next hM) (repB_split.mp h)
    have h2 : RepB p 2 (4 * 2 ^ k) n (fun b j => invS U k (4 * (first + b) + j / 2 ^ k)
        (fun j' => F b (j / 2 ^ k * 2 ^ k + j')) (j % 2 ^ k)) _ :=
      repB_split.mpr (h1.congr fun b j hb hj => by
        rw [quot_eq hj, rem_eq hj, show 4 * (first + b / 4) + b % 4 = 4 * first + b by omega])
    rw [invIter, pow_two]
    refine blocks_rep (fun b x hb hx => rep_quarters.mpr ?_) h2
    refine (inv4_rep hp hlt h0 hU (node_lt hM hb) ((rep_quarters.mp hx).congr
      (G := fun c => invS U k (4 * (first + b) + c) (fun j => F b (c * 2 ^ k + j))) fun c j hc hj => ?_)).congr
      fun c j hc hj => (invS_join4 hc hj).symm
    rw [quot_eq hj, rem_eq hj]

/-- **The transform of words is that of the tree theorem**, for every size of the blocks. -/
theorem fwd_rep (hT : ∀ i, i < M → TwIs p (twAt t i) (T i)) {B : Nat} : ∀ {k i : Nat} {f : Nat → R} {a : List Nat},
    (0 < k → (i + 1) * 2 ^ (k - 1) ≤ M) → Rep p 4 (2 ^ k) f a → Rep p 4 (2 ^ k) (fwdS T k i f) (fwd p t B k i a)
  | 0, i, f, a, _, h => h
  | 1, i, f, a, hM, h => repB_one.mp (fwdIter_rep hp hlt h0 hT (n := 1) (F := fun _ => f) hM (repB_one.mpr h))
  | k + 2, i, f, a, hM, h => by
    rw [fwd]
    split
    · exact repB_one.mp (fwdIter_rep hp hlt h0 hT (n := 1) (F := fun _ => f) hM (repB_one.mpr h))
    · rw [pow_two] at h ⊢
      have h1 := blocks_rep (first := 4 * i) (op := fwd p t B k) (G := fun b => fwdS T k (4 * i + b) (sub4 T (2 ^ k) i f b))
        (fun b x hb hx => fwd_rep hT (fun hk => Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (node_next hM hk)) hx)
        (fwd4_rep hp hlt h0 hT (node_lt (b := 0) hM (by decide)) h)
      exact rep_quarters.mpr (h1.congr fun c j hc hj => (fwdS_sub4 hc hj).symm)

theorem inv_rep (hU : ∀ i, i < M → TwIs p (invAt p t i) (U i)) {B : Nat} : ∀ {k i : Nat} {f : Nat → R} {a : List Nat},
    (0 < k → (i + 1) * 2 ^ (k - 1) ≤ M) → Rep p 2 (2 ^ k) f a → Rep p 2 (2 ^ k) (invS U k i f) (inv p t B k i a)
  | 0, i, f, a, _, h => h
  | 1, i, f, a, hM, h => repB_one.mp (invIter_rep hp hlt h0 hU (n := 1) (F := fun _ => f) hM (repB_one.mpr h))
  | k + 2, i, f, a, hM, h => by
    rw [inv]
    split
    · exact repB_one.mp (invIter_rep hp hlt h0 hU (n := 1) (F := fun _ => f) hM (repB_one.mpr h))
    · rw [pow_two] at h ⊢
      have h1 := blocks_rep (first := 4 * i) (op := inv p t B k)
        (G := fun b => invS U k (4 * i + b) (fun j => f (b * 2 ^ k + j)))
        (fun b x hb hx => inv_rep hU (fun hk => Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (node_next hM hk)) hx)
        (rep_quarters.mp h)
      exact rep_quarters.mpr ((inv4_rep hp hlt h0 hU (node_lt (b := 0) hM (by decide)) h1).congr
        fun c j hc hj => (invS_join4 hc hj).symm)

end

end PureVeir.Proof.Mpn.Fft
