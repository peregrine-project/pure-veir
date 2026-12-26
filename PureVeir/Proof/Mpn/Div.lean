module

public import PureVeir.Proof.Mpn.Glue

/-!
# Division on limb lists

`divGlue` and `modGlue`, the algorithms of `lean_nat_big_div` and `lean_nat_big_mod` on limb lists:
one-limb divisors by `divShort`, others by Knuth's Algorithm D (`divKnuth`: shift, the digit loop
`divLoop` with the estimate `qhat`, a division of 128 by 64 bits, and the add-back `addBack`), with
the statements `div_statement`, `mod_statement` and their proofs.

`divStep_spec` needs only that the estimate is not too small (`qhat_ge`); `qhat_le` is the bound
on the number of add-backs (at most two) when the top limb of the divisor is at least `2^63`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

/-! ## Division -/

/-- Division by one limb: quotient limbs and remainder, from the top limb down; one division of
    128 by 64 bits per limb. -/
def divShort (v : Nat) : List Nat → List Nat × Nat
  | [] => ([], 0)
  | x :: xs =>
    ((x + 2 ^ 64 * (divShort v xs).2) / v :: (divShort v xs).1,
      (x + 2 ^ 64 * (divShort v xs).2) % v)

/-- The estimate of a quotient digit from the two top limbs of the window and the top limb of the
    divisor, at most `2^64 - 1`. -/
def qhat (u v : List Nat) : Nat :=
  min (lval (u.drop (v.length - 1)) / lval (v.drop (v.length - 1))) (2 ^ 64 - 1)

/-- Adds the divisor back until the difference is not negative; `v` has the length of `d`. -/
def addBack (v : List Nat) : Nat → List Nat → List Nat × Nat
  | 0, d => (d, 0)
  | q + 1, d => if (kAdd d v).2 = 1 then ((kAdd d v).1, q) else addBack v q (kAdd d v).1

/-- One digit: the window `u` has one limb more than `v`; the new window and the digit. -/
def divStep (v u : List Nat) : List Nat × Nat :=
  let q := qhat u v
  let d := kSub u ((kMul v [q]).take u.length)
  if d.2 = 0 then (d.1, q) else addBack (v ++ [0]) q d.1

/-- The digits for the limbs `xs` from the top down, from the remainder `r` of the limbs above. -/
def divLoop (v r : List Nat) : List Nat → List Nat × List Nat
  | [] => (r, [])
  | x :: xs =>
    let p := divLoop v r xs
    let s := divStep v (x :: p.1)
    (s.1.take v.length, s.2 :: p.2)

/-- The shift that puts the top bit of the top limb of `v` at bit 63. -/
def normShift (v : List Nat) : Nat := 63 - (lval (v.drop (v.length - 1))).log2

/-- A shift by `0 ≤ sh < 64` into one more limb. -/
def shl1 (a : List Nat) (sh : Nat) : List Nat := if sh = 0 then a ++ [0] else kShl a sh 0

/-- Knuth's Algorithm D: shift, digits, and the remainder shifted back. -/
def divKnuth (a b : List Nat) : List Nat × List Nat :=
  let sh := normShift b
  let v := (shl1 b sh).take b.length
  let u := shl1 a sh
  let k := u.length - (b.length - 1)
  let p := divLoop v (u.drop k ++ [0]) (u.take k)
  (p.2, if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1)

/-- Quotient and remainder (`a / 0 = 0`, `a % 0 = a`). -/
def divModGlue (a b : List Nat) : List Nat × List Nat :=
  match b with
  | [] => ([], a)
  | [v] => (norm (divShort v a).1, norm [(divShort v a).2])
  | v :: w :: vs =>
    if cmpGlue a (v :: w :: vs) = .lt then ([], a)
    else (norm (divKnuth a (v :: w :: vs)).1, norm (divKnuth a (v :: w :: vs)).2)

def divGlue (a b : List Nat) : List Nat := (divModGlue a b).1
def modGlue (a b : List Nat) : List Nat := (divModGlue a b).2

def div_statement : Prop := GlueFn2 divGlue (· / ·)
def mod_statement : Prop := GlueFn2 modGlue (· % ·)

theorem divShort_spec {v : Nat} (hv : v < 2 ^ 64) (h0 : 0 < v) : ∀ {a : List Nat}, Limbs a →
    Limbs (divShort v a).1 ∧ (divShort v a).2 < v ∧
      lval (divShort v a).1 * v + (divShort v a).2 = lval a
  | [], _ => ⟨Limbs.nil, h0, by simp [divShort]⟩
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    obtain ⟨h1, h2, h3⟩ := divShort_spec hv h0 hxs
    simp only [divShort]
    generalize (divShort v xs).2 = r at *
    generalize (divShort v xs).1 = q at *
    refine ⟨limbs_cons.mpr ⟨Nat.div_lt_of_lt_mul ?_, h1⟩, Nat.mod_lt _ h0, ?_⟩
    · have : 2 ^ 64 * (r + 1) ≤ 2 ^ 64 * v := Nat.mul_le_mul_left _ h2
      rw [Nat.mul_comm v]; omega
    · have h4 := Nat.div_add_mod (x + 2 ^ 64 * r) v
      rw [lval_cons, lval_cons, ← h3, Nat.add_mul, Nat.mul_add, Nat.mul_assoc,
        Nat.mul_comm _ v]
      omega

/-! ### The quotient estimate -/

/-- The estimate from the leading parts is not too small. `W` is the weight of the low parts. -/
theorem est_ge {T vt W L Lv q B : Nat} (hL : L < W) (hvt : 0 < vt)
    (hq : q * (vt * W + Lv) ≤ T * W + L) (hU : T * W + L < B * (vt * W + Lv)) :
    q ≤ min (T / vt) (B - 1) := by
  have h1 : q * vt ≤ T := by
    have h2 : (q * vt) * W < (T + 1) * W := by
      calc (q * vt) * W = q * (vt * W) := Nat.mul_assoc _ _ _
        _ ≤ q * (vt * W + Lv) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
        _ ≤ T * W + L := hq
        _ < (T + 1) * W := by rw [Nat.add_mul, Nat.one_mul]; omega
    exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right h2)
  have h3 : q < B := Nat.lt_of_mul_lt_mul_right (Nat.lt_of_le_of_lt hq hU)
  exact Nat.le_min.mpr ⟨(Nat.le_div_iff_mul_le hvt).mpr h1, by omega⟩

/-- The estimate is at most two too large when the leading part of the divisor is at least half
    of the base. -/
theorem est_le {T vt W L Lv B : Nat} (hLv : Lv < W) (hB : B ≤ 2 * vt) :
    (min (T / vt) (B - 1) - 2) * (vt * W + Lv) ≤ T * W + L := by
  generalize hqh : min (T / vt) (B - 1) = qh
  have h1 : qh * vt ≤ T := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ ?_) (Nat.div_mul_le_self T vt)
    rw [← hqh]; exact Nat.min_le_left _ _
  have h2 : qh ≤ B - 1 := by rw [← hqh]; exact Nat.min_le_right _ _
  rcases Nat.lt_or_ge qh 2 with h | h
  · rw [show qh - 2 = 0 by omega, Nat.zero_mul]; exact Nat.zero_le _
  · obtain ⟨p, rfl⟩ : ∃ p, qh = p + 2 := ⟨qh - 2, by omega⟩
    have h3 : p * (vt + 1) ≤ T := by
      rw [Nat.add_mul] at h1; rw [Nat.mul_add, Nat.mul_one]; omega
    calc (p + 2 - 2) * (vt * W + Lv) ≤ p * ((vt + 1) * W) :=
          Nat.mul_le_mul_left _ (by rw [Nat.add_mul, Nat.one_mul]; omega)
      _ = p * (vt + 1) * W := (Nat.mul_assoc _ _ _).symm
      _ ≤ T * W := Nat.mul_le_mul_right _ h3
      _ ≤ T * W + L := Nat.le_add_right _ _

/-- The hypotheses of one digit: `v` has `n ≥ 1` limbs, the top one nonzero, the window has
    `n + 1` limbs and is below `2^64 · v`. -/
structure StepPre (v u : List Nat) : Prop where
  lv : Limbs v
  lu : Limbs u
  ne : 0 < v.length
  top : 0 < lval (v.drop (v.length - 1))
  len : u.length = v.length + 1
  lt : lval u < 2 ^ 64 * lval v

theorem StepPre.parts {v u : List Nat} (h : StepPre v u) :
    lval u = lval (u.drop (v.length - 1)) * 2 ^ (64 * (v.length - 1)) +
        lval (u.take (v.length - 1)) ∧
      lval v = lval (v.drop (v.length - 1)) * 2 ^ (64 * (v.length - 1)) +
        lval (v.take (v.length - 1)) ∧
      lval (u.take (v.length - 1)) < 2 ^ (64 * (v.length - 1)) ∧
      lval (v.take (v.length - 1)) < 2 ^ (64 * (v.length - 1)) := by
  have hl := h.len
  have hn := h.ne
  have l1 := lval_lt (h.lu.take (v.length - 1))
  have l2 := lval_lt (h.lv.take (v.length - 1))
  rw [List.length_take, Nat.min_eq_left (by omega)] at l1 l2
  refine ⟨?_, ?_, l1, l2⟩
  · rw [Nat.mul_comm, Nat.add_comm]; exact lval_take_drop _ (by omega)
  · rw [Nat.mul_comm, Nat.add_comm]; exact lval_take_drop _ (by omega)

/-- The estimate is not below the digit. -/
theorem qhat_ge {v u : List Nat} (h : StepPre v u) {q : Nat} (hq : q * lval v ≤ lval u) :
    q ≤ qhat u v := by
  obtain ⟨e1, e2, l1, -⟩ := h.parts
  have hlt := h.lt
  rw [e1, e2] at hq hlt
  exact est_ge l1 h.top hq hlt

/-- At most two add-backs: the estimate less two is not above the digit, when the top bit of the
    divisor is set. -/
theorem qhat_le {v u : List Nat} (h : StepPre v u)
    (hn : 2 ^ 63 ≤ lval (v.drop (v.length - 1))) : (qhat u v - 2) * lval v ≤ lval u := by
  obtain ⟨e1, e2, -, l2⟩ := h.parts
  have := est_le (T := lval (u.drop (v.length - 1))) (L := lval (u.take (v.length - 1)))
    (vt := lval (v.drop (v.length - 1))) (B := 2 ^ 64) l2 (by omega)
  rw [← e1, ← e2] at this
  exact this

/-! ### One digit, and the loop -/

theorem addBack_spec {v : List Nat} (hv : Limbs v) {U : Nat} : ∀ {q : Nat} {d : List Nat},
    Limbs d → d.length = v.length → U < q * lval v →
    lval d + q * lval v = U + 2 ^ (64 * v.length) →
    Limbs (addBack v q d).1 ∧ (addBack v q d).1.length = v.length ∧ (addBack v q d).2 ≤ q ∧
      lval (addBack v q d).1 + (addBack v q d).2 * lval v = U ∧
      lval (addBack v q d).1 < lval v
  | 0, d, _, _, h, _ => by simp at h
  | q + 1, d, hd, hl, hlt, he => by
    obtain ⟨h1, h2, h3, h4⟩ := kAdd_spec hd hv hl
    have hdl := lval_lt hd
    have hsl := lval_lt h2
    rw [hl] at h1 h4 hdl
    rw [h1] at hsl
    rw [Nat.add_mul, Nat.one_mul] at hlt he
    rw [addBack]
    split
    · rename_i hc
      rw [hc, Nat.mul_one] at h4
      exact ⟨h2, h1, Nat.le_succ _, by dsimp only; omega, by dsimp only; omega⟩
    · rename_i hc
      have hc0 : (kAdd d v).2 = 0 := by omega
      rw [hc0, Nat.mul_zero, Nat.add_zero] at h4
      obtain ⟨g1, g2, g3, g4, g5⟩ := addBack_spec hv (U := U) (q := q) h2 h1 (by omega) (by omega)
      exact ⟨g1, g2, by omega, g4, g5⟩

theorem divStep_spec {v u : List Nat} (h : StepPre v u) :
    Limbs (divStep v u).1 ∧ (divStep v u).1.length = u.length ∧ (divStep v u).2 < 2 ^ 64 ∧
      lval (divStep v u).1 + (divStep v u).2 * lval v = lval u ∧
      lval (divStep v u).1 < lval v := by
  have hq : qhat u v < 2 ^ 64 := by
    have : qhat u v ≤ 2 ^ 64 - 1 := Nat.min_le_right _ _
    omega
  have hge : ∀ {q : Nat}, q * lval v ≤ lval u → q ≤ qhat u v := fun hq => qhat_ge h hq
  have hlen := h.len
  have hlq : Limbs [qhat u v] := limbs_cons.mpr ⟨hq, Limbs.nil⟩
  have hvl := lval_lt h.lv
  -- the product fits in the window
  have hpl : ((kMul v [qhat u v]).take u.length).length = u.length := by
    rw [List.length_take, kMul, toWords_length, List.length_singleton]; omega
  have hp : lval ((kMul v [qhat u v]).take u.length) = qhat u v * lval v := by
    have h1 := lval_kMul h.lv hlq
    rw [lval_singleton] at h1
    have h2 := mul_lval_lt h.lv hlq
    rw [lval_singleton, List.length_singleton, ← hlen] at h2
    have h3 := lval_take_drop u.length (ls := kMul v [qhat u v])
      (by rw [kMul, toWords_length, List.length_singleton]; omega)
    rw [h1] at h3
    rcases Nat.eq_zero_or_pos (lval ((kMul v [qhat u v]).drop u.length)) with h4 | h4
    · rw [h4, Nat.mul_zero, Nat.add_zero] at h3
      rw [← h3, Nat.mul_comm]
    · have := Nat.le_mul_of_pos_right (2 ^ (64 * u.length)) h4
      omega
  have hkl : Limbs ((kMul v [qhat u v]).take u.length) := (limbs_toWords _ _).take _
  obtain ⟨h1, h2, h3, h4⟩ := kSub_spec h.lu hkl hpl.symm
  unfold divStep
  dsimp only
  generalize kSub u ((kMul v [qhat u v]).take u.length) = d at *
  rw [hp] at h3 h4
  generalize qhat u v = q at *
  split
  · rename_i h0
    rw [h0, Nat.mul_zero, Nat.add_zero] at h4
    refine ⟨h2, h1, hq, h4, ?_⟩
    show lval d.1 < lval v
    rcases Nat.lt_or_ge (lval d.1) (lval v) with h5 | h5
    · exact h5
    · have := hge (q := q + 1) (by rw [Nat.add_mul, Nat.one_mul]; omega)
      omega
  · rename_i h0
    have hlt : lval u < q * lval v := by
      rcases Nat.lt_or_ge (lval u) (q * lval v) with h5 | h5
      · exact h5
      · rw [ite_eq_right (by omega)] at h3; exact absurd h3 h0
    rw [ite_eq_left hlt] at h3
    rw [h3, Nat.mul_one] at h4
    have hv0 : lval (v ++ [0]) = lval v := by rw [lval_append]; simp
    have hvl0 : (v ++ [0]).length = u.length := by simp [hlen]
    obtain ⟨g1, g2, g3, g4, g5⟩ := addBack_spec (v := v ++ [0]) (U := lval u) (q := q) (d := d.1)
      (limbs_append.mpr ⟨h.lv, limbs_replicate_zero 1⟩) h2 (by rw [h1, hvl0]) (by rw [hv0]; exact hlt)
      (by rw [hv0, hvl0]; exact h4)
    rw [hv0] at g4 g5
    exact ⟨g1, by rw [g2, hvl0], by omega, g4, g5⟩

/-- A list whose value is below that of a list of `n` limbs fits in `n` limbs. -/
theorem lval_take_of_lt {ls : List Nat} {n : Nat} (hn : n ≤ ls.length)
    (h : lval ls < 2 ^ (64 * n)) : lval (ls.take n) = lval ls := by
  have h3 := lval_take_drop n hn
  rcases Nat.eq_zero_or_pos (lval (ls.drop n)) with h4 | h4
  · rw [h4, Nat.mul_zero, Nat.add_zero] at h3; exact h3.symm
  · have := Nat.le_mul_of_pos_right (2 ^ (64 * n)) h4
    omega

theorem divLoop_spec {v r : List Nat} (hv : Limbs v) (hne : 0 < v.length)
    (htop : 0 < lval (v.drop (v.length - 1))) (hr : Limbs r) (hrl : r.length = v.length)
    (hrv : lval r < lval v) : ∀ {xs : List Nat}, Limbs xs →
    Limbs (divLoop v r xs).1 ∧ (divLoop v r xs).1.length = v.length ∧
      lval (divLoop v r xs).1 < lval v ∧ Limbs (divLoop v r xs).2 ∧
      lval (divLoop v r xs).2 * lval v + lval (divLoop v r xs).1 =
        lval xs + 2 ^ (64 * xs.length) * lval r
  | [], _ => ⟨hr, hrl, hrv, Limbs.nil, by simp [divLoop]⟩
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    obtain ⟨h1, h2, h3, h4, h5⟩ := divLoop_spec hv hne htop hr hrl hrv hxs
    simp only [divLoop]
    generalize divLoop v r xs = p at *
    have hpre : StepPre v (x :: p.1) := ⟨hv, limbs_cons.mpr ⟨hx, h1⟩, hne, htop, by
      rw [List.length_cons, h2], by
      have : 2 ^ 64 * (lval p.1 + 1) ≤ 2 ^ 64 * lval v := Nat.mul_le_mul_left _ h3
      rw [lval_cons]; omega⟩
    obtain ⟨g1, g2, g3, g4, g5⟩ := divStep_spec hpre
    generalize divStep v (x :: p.1) = s at *
    rw [List.length_cons, h2] at g2
    have ht : lval (s.1.take v.length) = lval s.1 :=
      lval_take_of_lt (by omega) (Nat.lt_trans g5 (lval_lt hv))
    refine ⟨g1.take _, by rw [List.length_take]; omega, by rw [ht]; exact g5,
      limbs_cons.mpr ⟨g3, h4⟩, ?_⟩
    rw [ht, lval_cons, lval_cons, List.length_cons, pow64_succ, Nat.add_mul, Nat.mul_assoc,
      Nat.mul_assoc]
    rw [lval_cons] at g4
    have := congrArg (2 ^ 64 * ·) h5
    simp only [Nat.mul_add] at this
    omega

/-! ### Normalisation of the divisor, and the entry points -/

theorem shl1_spec {a : List Nat} (ha : Limbs a) {sh : Nat} (hs : sh < 64) :
    Limbs (shl1 a sh) ∧ (shl1 a sh).length = a.length + 1 ∧ lval (shl1 a sh) = lval a * 2 ^ sh := by
  unfold shl1
  split
  · rename_i h; subst h
    exact ⟨limbs_append.mpr ⟨ha, limbs_replicate_zero 1⟩, by simp, by rw [lval_append]; simp⟩
  · exact ⟨limbs_toWords _ _, toWords_length _ _, by
      rw [lval_kShl ha (by omega) (Nat.pow_pos (by decide)), Nat.add_zero]⟩

/-- The top limb of a normal form is nonzero. -/
theorem Norm.top_pos {ls : List Nat} (h : Norm ls) (hne : ls ≠ []) :
    0 < lval (ls.drop (ls.length - 1)) := by
  have hl : 0 < ls.length := List.length_pos_iff.mpr hne
  rw [lval_drop _ h.1 (by omega)]
  exact Nat.div_pos (lval_ge h hne) (pow64_pos _)

/-- The shift of the divisor: it fits in the same number of limbs, and its top bit is set. -/
theorem normShift_spec {b : List Nat} (hb : Norm b) (hne : b ≠ []) :
    normShift b < 64 ∧ lval b * 2 ^ normShift b < 2 ^ (64 * b.length) ∧
      2 ^ 63 * 2 ^ (64 * (b.length - 1)) ≤ lval b * 2 ^ normShift b := by
  have hl : 0 < b.length := List.length_pos_iff.mpr hne
  have ht := hb.top_pos hne
  have hdl := lval_lt (hb.1.drop (b.length - 1))
  rw [List.length_drop, show b.length - (b.length - 1) = 1 by omega] at hdl
  have hd := lval_drop (b.length - 1) hb.1 (by omega)
  unfold normShift
  generalize lval (b.drop (b.length - 1)) = t at *
  have h1 : 2 ^ t.log2 ≤ t := Nat.log2_self_le (by omega)
  have h2 : t < 2 ^ (t.log2 + 1) := Nat.lt_log2_self
  have h3 : t.log2 < 64 := (Nat.log2_lt (by omega)).mpr hdl
  have e1 : 2 ^ 63 = 2 ^ t.log2 * 2 ^ (63 - t.log2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (64 * b.length) =
      2 ^ (64 * (b.length - 1)) * (2 ^ (t.log2 + 1) * 2 ^ (63 - t.log2)) := by
    rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [e2, ← Nat.mul_assoc]
    refine Nat.mul_lt_mul_of_pos_right ?_ (Nat.pow_pos (by decide))
    have : lval b / 2 ^ (64 * (b.length - 1)) < 2 ^ (t.log2 + 1) := by rw [← hd]; exact h2
    rw [Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul (pow64_pos _)).mp this
  · rw [e1, Nat.mul_right_comm]
    refine Nat.mul_le_mul_right _ ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _ h1) ?_
    rw [hd]; exact Nat.div_mul_le_self _ _

theorem divKnuth_spec {a b : List Nat} (ha : Norm a) (hb : Norm b) (hne : b ≠ [])
    (hl : b.length ≤ a.length) :
    Limbs (divKnuth a b).1 ∧ Limbs (divKnuth a b).2 ∧
      lval (divKnuth a b).1 = lval a / lval b ∧ lval (divKnuth a b).2 = lval a % lval b := by
  have hbl : 0 < b.length := List.length_pos_iff.mpr hne
  obtain ⟨hs, hfit, htop⟩ := normShift_spec hb hne
  have hbpos := hb.lval_pos hne
  unfold divKnuth
  dsimp only
  generalize normShift b = sh at *
  obtain ⟨v1, v2, v3⟩ := shl1_spec hb.1 hs
  obtain ⟨u1, u2, u3⟩ := shl1_spec ha.1 hs
  have hvt : lval ((shl1 b sh).take b.length) = lval b * 2 ^ sh := by
    rw [lval_take_of_lt (by omega) (by rw [v3]; exact hfit), v3]
  have hvl : ((shl1 b sh).take b.length).length = b.length := by rw [List.length_take]; omega
  have hvL := v1.take b.length
  generalize (shl1 b sh).take b.length = v at *
  generalize shl1 a sh = u at *
  -- the first remainder: the `n - 1` top limbs of `u`
  have hdl : (u.drop (u.length - (b.length - 1))).length = b.length - 1 := by
    rw [List.length_drop]; omega
  have hrl : (u.drop (u.length - (b.length - 1)) ++ [0]).length = v.length := by
    rw [List.length_append, hdl, List.length_singleton]; omega
  have hrval : lval (u.drop (u.length - (b.length - 1)) ++ [0]) =
      lval (u.drop (u.length - (b.length - 1))) := by rw [lval_append]; simp
  have hrlt : lval (u.drop (u.length - (b.length - 1)) ++ [0]) < lval v := by
    have := lval_lt (u1.drop (u.length - (b.length - 1)))
    rw [hdl] at this
    rw [hrval, hvt]
    have h63 := Nat.le_mul_of_pos_left (2 ^ (64 * (b.length - 1))) (show 0 < 2 ^ 63 by decide)
    omega
  have htv : 0 < lval (v.drop (v.length - 1)) := by
    rw [lval_drop _ hvL (by omega), hvt, hvl]
    refine Nat.div_pos (Nat.le_trans ?_ htop) (pow64_pos _)
    exact Nat.le_mul_of_pos_left _ (by decide)
  have hz : Limbs [0] := limbs_replicate_zero 1
  obtain ⟨h1, h2, h3, h4, h5⟩ := divLoop_spec hvL (by omega) htv
    (limbs_append.mpr ⟨u1.drop _, hz⟩) hrl hrlt
    (u1.take (u.length - (b.length - 1)))
  have hut := lval_take_drop (u.length - (b.length - 1)) (ls := u) (by omega)
  rw [hrval, List.length_take, Nat.min_eq_left (by omega), ← hut, u3, hvt] at h5
  rw [hvt] at h3
  generalize divLoop v (u.drop (u.length - (b.length - 1)) ++ [0])
    (u.take (u.length - (b.length - 1))) = p at *
  have h2s : 0 < 2 ^ sh := Nat.pow_pos (by decide)
  -- divide the equation by `2^sh`
  have hd : lval a = lval b * lval p.2 + lval p.1 / 2 ^ sh := by
    have e : lval a * 2 ^ sh = 2 ^ sh * (lval b * lval p.2) + lval p.1 := by
      rw [← h5]; congr 1
      rw [Nat.mul_comm (2 ^ sh), Nat.mul_comm (lval b) (lval p.2), Nat.mul_assoc]
    have := congrArg (· / 2 ^ sh) e
    simp only [Nat.mul_div_cancel _ h2s, Nat.mul_add_div h2s] at this
    exact this
  have hrb : lval p.1 / 2 ^ sh < lval b := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h3)
  have hrem : Limbs (if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1) ∧
      lval (if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1) = lval p.1 / 2 ^ sh := by
    split
    · rename_i h; subst h; exact ⟨h1, by simp⟩
    · exact ⟨(limbs_toWords _ _).drop 1, lval_shr h1 (by omega) hs⟩
  refine ⟨h4, hrem.1, ?_, ?_⟩
  · rw [hd, Nat.mul_add_div hbpos, Nat.div_eq_of_lt hrb, Nat.add_zero]
  · rw [hrem.2, hd, Nat.mul_add_mod, Nat.mod_eq_of_lt hrb]

theorem divMod_correct {a b : List Nat} (ha : Norm a) (hb : Norm b) :
    Norm (divModGlue a b).1 ∧ Norm (divModGlue a b).2 ∧
      lval (divModGlue a b).1 = lval a / lval b ∧ lval (divModGlue a b).2 = lval a % lval b := by
  match b, hb with
  | [], _ => exact ⟨Norm.nil, ha, by simp [divModGlue], by simp [divModGlue]⟩
  | [v], hb =>
    obtain ⟨hv, h0⟩ := norm_singleton_iff.mp hb
    obtain ⟨h1, h2, h3⟩ := divShort_spec hv (Nat.pos_of_ne_zero h0) ha.1
    have h2' := Nat.lt_trans h2 hv
    refine ⟨norm_norm h1, norm_norm (limbs_cons.mpr ⟨h2', Limbs.nil⟩), ?_, ?_⟩
    · show lval (norm _) = _
      rw [lval_norm, lval_singleton, ← h3, Nat.mul_comm, Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt h2, Nat.add_zero]
    · show lval (norm _) = _
      rw [lval_norm, lval_singleton, lval_singleton, ← h3, Nat.mul_comm, Nat.mul_add_mod,
        Nat.mod_eq_of_lt h2]
  | v :: w :: vs, hb =>
    rw [divModGlue, cmpGlue_eq ha hb]
    split
    · rename_i h
      have h := Nat.compare_eq_lt.mp h
      exact ⟨Norm.nil, ha, (Nat.div_eq_of_lt h).symm, (Nat.mod_eq_of_lt h).symm⟩
    · rename_i h
      have hle : lval (v :: w :: vs) ≤ lval a := by
        rcases Nat.lt_or_ge (lval a) (lval (v :: w :: vs)) with h' | h'
        · exact absurd (Nat.compare_eq_lt.mpr h') h
        · exact h'
      obtain ⟨h1, h2, h3, h4⟩ := divKnuth_spec ha hb (by simp) (length_le_of_lval_le ha.1 hb hle)
      exact ⟨norm_norm h1, norm_norm h2, by rw [lval_norm, h3], by rw [lval_norm, h4]⟩

theorem div_correct : div_statement := fun _ _ ha hb =>
  ⟨(divMod_correct ha hb).1, (divMod_correct ha hb).2.2.1⟩
theorem mod_correct : mod_statement := fun _ _ ha hb =>
  ⟨(divMod_correct ha hb).2.1, (divMod_correct ha hb).2.2.2⟩

end PureVeir.Proof.Mpn
