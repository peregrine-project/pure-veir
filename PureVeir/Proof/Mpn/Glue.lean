module

public import PureVeir.Proof.Mpn.Limbs

/-!
# The glue on limb lists

For each of the 22 entry points of `RtModels`, the intended algorithm on limb lists in normal form
(`addGlue`, …) and its correctness statement against the `Nat` operation (`add_statement`, …: a
`Prop`), with the proofs (`add_correct`, …). A box is a list of at most one limb below `2^63`
(`isBox`).

The calls of the kernels appear as `kAdd`, `kSub`, `kMul`, `kCmp`, `kShl` and `List.zipWith`: the
functions on limb lists that the models of `Kernels.lean` determine (`kAdd_unique`, …). The other
operations are loops of the glue: carry propagation (`incr`, `decr`) and copies. Division is in
`Div.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

/-! ## The kernels on limb lists -/

/-- `mpn_add_n`: sum words and carry of two lists of the same length. -/
def kAdd (as bs : List Nat) : List Nat × Nat :=
  (toWords as.length (lval as + lval bs), (lval as + lval bs) / 2 ^ (64 * as.length))

/-- `mpn_sub_n`: difference words and borrow of two lists of the same length. -/
def kSub (as bs : List Nat) : List Nat × Nat :=
  (toWords as.length (lval as + 2 ^ (64 * as.length) - lval bs), if lval as < lval bs then 1 else 0)

/-- `mpn_mul_basecase_rt`: `un + vn + 1` words. -/
def kMul (us vs : List Nat) : List Nat := toWords (us.length + vs.length + 1) (lval us * lval vs)

/-- `mpn_cmp_ct` on two lists of the same length. -/
def kCmp (as bs : List Nat) : Ordering := compare (lval as) (lval bs)

/-- `mpn_shift_rt`: `n + 1` words. -/
def kShl (us : List Nat) (sh lo : Nat) : List Nat := toWords (us.length + 1) (lval us * 2 ^ sh + lo)

theorem kAdd_spec {as bs : List Nat} (ha : Limbs as) (hb : Limbs bs) (hl : as.length = bs.length) :
    (kAdd as bs).1.length = as.length ∧ Limbs (kAdd as bs).1 ∧ (kAdd as bs).2 ≤ 1 ∧
      lval (kAdd as bs).1 + 2 ^ (64 * as.length) * (kAdd as bs).2 = lval as + lval bs := by
  have h1 := lval_lt ha
  have h2 := lval_lt hb
  rw [← hl] at h2
  refine ⟨toWords_length _ _, limbs_toWords _ _,
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega)), ?_⟩
  simp only [kAdd, lval_toWords]; exact Nat.mod_add_div _ _

theorem kSub_spec {as bs : List Nat} (ha : Limbs as) (hb : Limbs bs) (hl : as.length = bs.length) :
    (kSub as bs).1.length = as.length ∧ Limbs (kSub as bs).1 ∧
      (kSub as bs).2 = (if lval as < lval bs then 1 else 0) ∧
      lval (kSub as bs).1 + lval bs = lval as + 2 ^ (64 * as.length) * (kSub as bs).2 := by
  have h1 := lval_lt ha
  have h2 := lval_lt hb
  rw [← hl] at h2
  refine ⟨toWords_length _ _, limbs_toWords _ _, rfl, ?_⟩
  simp only [kSub, lval_toWords]
  split
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [show lval as + 2 ^ (64 * as.length) - lval bs =
        lval as - lval bs + 2 ^ (64 * as.length) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

/-- The conclusion of `AddModel` determines the words and the carry. -/
theorem kAdd_unique {as bs rs : List Nat} {cy : Nat} (hr : Limbs rs) (hl : rs.length = as.length)
    (h : lval rs + cy * 2 ^ (64 * as.length) = lval as + lval bs) : (rs, cy) = kAdd as bs := by
  have h1 := lval_lt hr
  rw [hl] at h1
  have hq : (lval as + lval bs) / 2 ^ (64 * as.length) = cy := by
    rw [← h, Nat.add_mul_div_right _ _ (pow64_pos _), Nat.div_eq_of_lt h1, Nat.zero_add]
  have hm : (lval as + lval bs) % 2 ^ (64 * as.length) = lval rs := by
    rw [← h, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1]
  have hw : rs = toWords as.length (lval as + lval bs) :=
    lval_inj hr (limbs_toWords _ _) (by rw [hl, toWords_length]) (by rw [lval_toWords, hm])
  rw [kAdd, hq, ← hw]

/-- The conclusion of `SubModel` determines the words and the borrow. -/
theorem kSub_unique {as bs rs : List Nat} {bw : Nat} (ha : Limbs as) (hb : Limbs bs)
    (hr : Limbs rs) (hl : rs.length = as.length) (hlb : as.length = bs.length) (hw : bw ≤ 1)
    (h : lval rs + lval bs = lval as + bw * 2 ^ (64 * as.length)) : (rs, bw) = kSub as bs := by
  obtain ⟨h1, h2, h3, h4⟩ := kSub_spec ha hb hlb
  have l1 := lval_lt hr
  have l2 := lval_lt ha
  have l3 := lval_lt hb
  rw [hl] at l1
  rw [← hlb] at l3
  have hbw : bw = (kSub as bs).2 := by
    rw [h3]
    rcases (by omega : bw = 0 ∨ bw = 1) with rfl | rfl <;> split <;> omega
  have hv : lval rs = lval (kSub as bs).1 := by
    rw [← hbw, Nat.mul_comm] at h4; omega
  rw [lval_inj hr h2 (hl.trans h1.symm) hv, hbw]

theorem mul_lval_lt {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) :
    lval us * lval vs < 2 ^ (64 * (us.length + vs.length)) := by
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' (lval_lt hu) (lval_lt hv)

theorem lval_kMul {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) :
    lval (kMul us vs) = lval us * lval vs :=
  lval_toWords_of_lt (Nat.lt_of_lt_of_le (mul_lval_lt hu hv)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem lval_kShl {us : List Nat} {sh lo : Nat} (hu : Limbs us) (hs : sh ≤ 64)
    (hlo : lo < 2 ^ sh) : lval (kShl us sh lo) = lval us * 2 ^ sh + lo := by
  refine lval_toWords_of_lt ?_
  have h1 := lval_lt hu
  calc lval us * 2 ^ sh + lo < lval us * 2 ^ sh + 2 ^ sh := by omega
    _ = (lval us + 1) * 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ (64 * us.length) * 2 ^ 64 :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) hs)
    _ = 2 ^ (64 * (us.length + 1)) := by rw [pow64_succ, Nat.mul_comm]

/-! ## Boxes -/

/-- The number is returned as a box: at most one limb, below `2^63`. -/
def isBox : List Nat → Bool
  | [] => true
  | [x] => decide (x < 2 ^ 63)
  | _ :: _ :: _ => false

theorem isBox_iff {ls : List Nat} (h : Norm ls) : isBox ls = true ↔ lval ls < 2 ^ 63 := by
  match ls, h with
  | [], _ => simp [isBox]
  | [x], _ => simp [isBox]
  | x :: y :: ys, h =>
    have := h.tail.lval_pos (by simp)
    simp only [isBox, Bool.false_eq_true, false_iff]
    rw [lval_cons]; omega

/-! ## The shape of the statements -/

/-- `g` computes `op` on normal forms. -/
def GlueFn2 (g : List Nat → List Nat → List Nat) (op : Nat → Nat → Nat) : Prop :=
  ∀ a b, Norm a → Norm b → Norm (g a b) ∧ lval (g a b) = op (lval a) (lval b)

/-- `g` decides `rel` on normal forms. -/
def GlueCmp2 (g : List Nat → List Nat → Bool) (rel : Nat → Nat → Bool) : Prop :=
  ∀ a b, Norm a → Norm b → g a b = rel (lval a) (lval b)

/-- `g` gives the normal form of a word. -/
def GlueOfWord (g : Nat → List Nat) : Prop :=
  ∀ x, x < 2 ^ 64 → Norm (g x) ∧ lval (g x) = x

/-- `g` gives the number modulo `2^w`. -/
def GlueToWord (w : Nat) (g : List Nat → Nat) : Prop := ∀ a, Norm a → g a = lval a % 2 ^ w

/-! ## Conversions -/

/-- A word as a number. -/
def ofWordGlue (x : Nat) : List Nat := if x = 0 then [] else [x]

/-- The low `w` bits of a number, `w ≤ 64`: those of the lowest limb. -/
def toWordGlue (w : Nat) (a : List Nat) : Nat := a.headD 0 % 2 ^ w

def usizeToNat_statement : Prop := GlueOfWord ofWordGlue
def uint64ToNat_statement : Prop := GlueOfWord ofWordGlue
def uint8OfNat_statement : Prop := GlueToWord 8 (toWordGlue 8)
def uint16OfNat_statement : Prop := GlueToWord 16 (toWordGlue 16)
def uint32OfNat_statement : Prop := GlueToWord 32 (toWordGlue 32)
def uint64OfNat_statement : Prop := GlueToWord 64 (toWordGlue 64)
def usizeOfNat_statement : Prop := GlueToWord 64 (toWordGlue 64)

theorem ofWord_correct : GlueOfWord ofWordGlue := by
  intro x hx
  unfold ofWordGlue
  split
  · rename_i h; subst h; exact ⟨Norm.nil, rfl⟩
  · rename_i h; exact ⟨norm_singleton_iff.mpr ⟨hx, h⟩, lval_singleton x⟩

theorem toWord_correct {w : Nat} (hw : w ≤ 64) : GlueToWord w (toWordGlue w) := by
  intro a _
  cases a with
  | nil => rfl
  | cons x xs =>
    show x % 2 ^ w = _
    obtain ⟨k, hk⟩ : 2 ^ w ∣ 2 ^ 64 := Nat.pow_dvd_pow 2 hw
    rw [lval_cons, hk, Nat.mul_assoc, Nat.add_mul_mod_self_left]

theorem usizeToNat_correct : usizeToNat_statement := ofWord_correct
theorem uint64ToNat_correct : uint64ToNat_statement := ofWord_correct
theorem uint8OfNat_correct : uint8OfNat_statement := toWord_correct (by decide)
theorem uint16OfNat_correct : uint16OfNat_statement := toWord_correct (by decide)
theorem uint32OfNat_correct : uint32OfNat_statement := toWord_correct (by decide)
theorem uint64OfNat_correct : uint64OfNat_statement := toWord_correct (by decide)
theorem usizeOfNat_correct : usizeOfNat_statement := toWord_correct (by decide)

/-! ## Comparison -/

/-- By length, then by the kernel. -/
def cmpGlue (a b : List Nat) : Ordering := (compare a.length b.length).then (kCmp a b)

def eqGlue (a b : List Nat) : Bool := cmpGlue a b == .eq
def ltGlue (a b : List Nat) : Bool := cmpGlue a b == .lt
def leGlue (a b : List Nat) : Bool := cmpGlue a b != .gt

def eq_statement : Prop := GlueCmp2 eqGlue fun a b => decide (a = b)
def lt_statement : Prop := GlueCmp2 ltGlue fun a b => decide (a < b)
def le_statement : Prop := GlueCmp2 leGlue fun a b => decide (a ≤ b)

theorem cmpGlue_eq {a b : List Nat} (ha : Norm a) (hb : Norm b) :
    cmpGlue a b = compare (lval a) (lval b) := by
  rw [← cmpLimbs_eq ha hb]
  unfold cmpGlue cmpLimbs
  rcases Nat.lt_trichotomy a.length b.length with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]; rfl
  · rw [Nat.compare_eq_eq.mpr h, cmpSame_eq ha.1 hb.1 h]; rfl
  · rw [Nat.compare_eq_gt.mpr h]; rfl

theorem eq_correct : eq_statement := by
  intro a b ha hb
  rw [eqGlue, cmpGlue_eq ha hb, Nat.compare_eq_ite_lt]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem lt_correct : lt_statement := by
  intro a b ha hb
  rw [ltGlue, cmpGlue_eq ha hb, Nat.compare_eq_ite_lt]
  split
  · simp; omega
  · split <;> simp <;> omega

theorem le_correct : le_statement := by
  intro a b ha hb
  rw [leGlue, cmpGlue_eq ha hb, Nat.compare_eq_ite_lt]
  split
  · rw [show (Ordering.lt != .gt) = true from rfl]; simp; omega
  · split
    · rw [show (Ordering.gt != .gt) = false from rfl]; simp; omega
    · rw [show (Ordering.eq != .gt) = true from rfl]; simp; omega

/-! ## Addition and subtraction -/

/-- Adds the carry `c` to a list. -/
def incr : List Nat → Nat → List Nat × Nat
  | [], c => ([], c)
  | x :: xs, c =>
    ((x + c) % 2 ^ 64 :: (incr xs ((x + c) / 2 ^ 64)).1, (incr xs ((x + c) / 2 ^ 64)).2)

/-- Subtracts the borrow `b ≤ 1` from a list. -/
def decr : List Nat → Nat → List Nat × Nat
  | [], b => ([], b)
  | x :: xs, b =>
    ((x + 2 ^ 64 - b) % 2 ^ 64 :: (decr xs (if x < b then 1 else 0)).1,
      (decr xs (if x < b then 1 else 0)).2)

theorem incr_spec : ∀ {xs : List Nat} {c : Nat}, Limbs xs → c ≤ 1 →
    Limbs (incr xs c).1 ∧ (incr xs c).2 ≤ 1 ∧ (incr xs c).1.length = xs.length ∧
      lval (incr xs c).1 + 2 ^ (64 * xs.length) * (incr xs c).2 = lval xs + c
  | [], c, _, hc => ⟨Limbs.nil, hc, rfl, by simp [incr]⟩
  | x :: xs, c, h, hc => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    obtain ⟨h1, h2, h3, h4⟩ := incr_spec (c := (x + c) / 2 ^ 64) hxs (by omega)
    refine ⟨limbs_cons.mpr ⟨Nat.mod_lt _ (by decide), h1⟩, h2, by simp [incr, h3], ?_⟩
    simp only [incr, lval_cons, List.length_cons, pow64_succ, Nat.mul_assoc]
    omega

theorem decr_spec : ∀ {xs : List Nat} {b : Nat}, Limbs xs → b ≤ 1 →
    Limbs (decr xs b).1 ∧ (decr xs b).1.length = xs.length ∧
      lval (decr xs b).1 + b = lval xs + 2 ^ (64 * xs.length) * (decr xs b).2
  | [], b, _, _ => ⟨Limbs.nil, rfl, by simp [decr]⟩
  | x :: xs, b, h, hb => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    obtain ⟨h1, h3, h4⟩ := decr_spec (b := if x < b then 1 else 0) hxs (by split <;> omega)
    refine ⟨limbs_cons.mpr ⟨Nat.mod_lt _ (by decide), h1⟩, by simp [decr, h3], ?_⟩
    simp only [decr, lval_cons, List.length_cons, pow64_succ, Nat.mul_assoc]
    split at h4 <;> rename_i hlt <;> simp only [hlt, ite_true, ite_false] at h4 ⊢ <;> omega

/-- The sum, the second list not longer than the first: the kernel on the common length, the carry
    through the rest, the last carry as a limb. -/
def addLong (a b : List Nat) : List Nat :=
  let lo := kAdd (a.take b.length) b
  let hi := incr (a.drop b.length) lo.2
  norm (lo.1 ++ (hi.1 ++ [hi.2]))

def addGlue (a b : List Nat) : List Nat :=
  if a.length < b.length then addLong b a else addLong a b

/-- Truncated subtraction: zero unless `a > b`; else the kernel on the length of `b` and the
    borrow through the rest. -/
def subGlue (a b : List Nat) : List Nat :=
  if cmpGlue a b = .gt then
    let lo := kSub (a.take b.length) b
    let hi := decr (a.drop b.length) lo.2
    norm (lo.1 ++ hi.1)
  else []

def add_statement : Prop := GlueFn2 addGlue (· + ·)
def sub_statement : Prop := GlueFn2 subGlue (· - ·)

theorem addLong_spec {a b : List Nat} (ha : Limbs a) (hb : Limbs b) (hl : b.length ≤ a.length) :
    Norm (addLong a b) ∧ lval (addLong a b) = lval a + lval b := by
  have hlt : (a.take b.length).length = b.length := by rw [List.length_take]; omega
  obtain ⟨h1, h2, h3, h4⟩ := kAdd_spec (ha.take b.length) hb hlt
  obtain ⟨h5, h6, h7, h8⟩ := incr_spec (ha.drop b.length) h3
  rw [hlt] at h1 h4
  have htd := lval_take_drop b.length hl
  unfold addLong
  dsimp only
  refine ⟨norm_norm (limbs_append.mpr ⟨h2, limbs_append.mpr ⟨h5,
    limbs_cons.mpr ⟨by omega, Limbs.nil⟩⟩⟩), ?_⟩
  rw [lval_norm, lval_append, lval_append, lval_singleton, h1, h7, h8, htd, Nat.mul_add]
  omega

theorem add_correct : add_statement := by
  intro a b ha hb
  unfold addGlue
  split
  · have := addLong_spec hb.1 ha.1 (by omega)
    exact ⟨this.1, by rw [this.2, Nat.add_comm]⟩
  · exact addLong_spec ha.1 hb.1 (by omega)

theorem length_le_of_lval_le {a b : List Nat} (ha : Limbs a) (hb : Norm b)
    (h : lval b ≤ lval a) : b.length ≤ a.length := by
  rcases Nat.lt_or_ge a.length b.length with hl | hl
  · have := lval_lt_of_length_lt ha hb hl; omega
  · exact hl

theorem sub_correct : sub_statement := by
  intro a b ha hb
  unfold subGlue
  rw [cmpGlue_eq ha hb]
  split
  · rename_i hgt
    have hgt := Nat.compare_eq_gt.mp hgt
    have hl := length_le_of_lval_le ha.1 hb (Nat.le_of_lt hgt)
    have hlt : (a.take b.length).length = b.length := by rw [List.length_take]; omega
    obtain ⟨h1, h2, h3, h4⟩ := kSub_spec (ha.1.take b.length) hb.1 hlt
    obtain ⟨h5, h7, h8⟩ := decr_spec (b := (kSub (a.take b.length) b).2) (ha.1.drop b.length)
      (by rw [h3]; split <;> omega)
    rw [hlt] at h1 h4
    have htd := lval_take_drop b.length hl
    dsimp only
    refine ⟨norm_norm (limbs_append.mpr ⟨h2, h5⟩), ?_⟩
    rw [lval_norm, lval_append, h1]
    show _ = lval a - lval b
    have hlow := lval_lt h2
    rw [h1] at hlow
    -- the last borrow is 0, since `a > b`
    generalize (kSub (a.take b.length) b).2 = bw at *
    generalize lval (kSub (a.take b.length) b).1 = L at *
    generalize hbo : (decr (a.drop b.length) bw).2 = bo at *
    have hH := lval_lt h5
    rw [h7] at hH
    generalize lval (decr (a.drop b.length) bw).1 = H at *
    have e : L + 2 ^ (64 * b.length) * H + lval b =
        lval a + 2 ^ (64 * b.length) * (2 ^ (64 * (a.drop b.length).length) * bo) := by
      have := congrArg (2 ^ (64 * b.length) * ·) h8
      simp only [Nat.mul_add] at this
      omega
    have hb0 : bo = 0 := by
      rcases Nat.eq_zero_or_pos bo with h | h
      · exact h
      · exfalso
        have h9 : 2 ^ (64 * b.length) * H + 2 ^ (64 * b.length) ≤
            2 ^ (64 * b.length) * (2 ^ (64 * (a.drop b.length).length) * bo) := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ (Nat.le_trans hH (Nat.le_mul_of_pos_right _ h))
        omega
    rw [hb0, Nat.mul_zero, Nat.mul_zero] at e
    omega
  · rename_i hgt
    have : lval a ≤ lval b := by
      rcases Nat.lt_or_ge (lval b) (lval a) with h | h
      · exact absurd (Nat.compare_eq_gt.mpr h) hgt
      · exact h
    exact ⟨Norm.nil, by show 0 = lval a - lval b; omega⟩

/-! ## Multiplication and power -/

def mulGlue (a b : List Nat) : List Nat :=
  match a, b with
  | [], _ => []
  | _ :: _, [] => []
  | x :: xs, y :: ys => norm (kMul (x :: xs) (y :: ys))

/-- The product of two words. -/
def overflowMulGlue (x y : Nat) : List Nat := norm (kMul [x] [y])

/-- Repeated squaring on the bits of the exponent. -/
def powGlue (a : List Nat) (e : Nat) : List Nat :=
  if h : e = 0 then [1] else
    let r := powGlue a (e / 2)
    let s := mulGlue r r
    if e % 2 = 1 then mulGlue s a else s
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def mul_statement : Prop := GlueFn2 mulGlue (· * ·)
def overflowMul_statement : Prop :=
  ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 →
    Norm (overflowMulGlue x y) ∧ lval (overflowMulGlue x y) = x * y
/-- The exponent is a number: the runtime fails for an exponent that is not a box. -/
def pow_statement : Prop := GlueFn2 (fun a b => powGlue a (lval b)) (· ^ ·)

theorem mul_correct : mul_statement := by
  intro a b ha hb
  match a, b, ha, hb with
  | [], _, _, _ => exact ⟨Norm.nil, by simp [mulGlue]⟩
  | _ :: _, [], _, _ => exact ⟨Norm.nil, by simp [mulGlue]⟩
  | x :: xs, y :: ys, ha, hb =>
    exact ⟨norm_norm (limbs_toWords _ _), by rw [mulGlue, lval_norm, lval_kMul ha.1 hb.1]⟩

theorem overflowMul_correct : overflowMul_statement := by
  intro x y hx hy
  refine ⟨norm_norm (limbs_toWords _ _), ?_⟩
  rw [overflowMulGlue, lval_norm, lval_kMul (limbs_cons.mpr ⟨hx, Limbs.nil⟩)
    (limbs_cons.mpr ⟨hy, Limbs.nil⟩), lval_singleton, lval_singleton]

theorem powGlue_spec {a : List Nat} (ha : Norm a) (e : Nat) :
    Norm (powGlue a e) ∧ lval (powGlue a e) = lval a ^ e := by
  induction e using Nat.strongRecOn with
  | _ e ih =>
    rw [powGlue]
    split
    · rename_i h; subst h
      exact ⟨norm_singleton_iff.mpr ⟨by decide, by decide⟩, by simp⟩
    · rename_i h
      obtain ⟨h1, h2⟩ := ih (e / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide))
      obtain ⟨h3, h4⟩ := mul_correct _ _ h1 h1
      have h4 : lval (mulGlue (powGlue a (e / 2)) (powGlue a (e / 2))) = lval a ^ (e / 2 * 2) := by
        rw [h4, h2, Nat.pow_mul, Nat.pow_two]
      dsimp only
      split
      · rename_i hodd
        obtain ⟨h5, h6⟩ := mul_correct _ _ h3 ha
        refine ⟨h5, ?_⟩
        rw [h6, h4]
        show lval a ^ (e / 2 * 2) * lval a = _
        rw [← Nat.pow_succ]; congr 1; omega
      · refine ⟨h3, ?_⟩
        rw [h4]; congr 1; omega

theorem pow_correct : pow_statement := fun _ b ha _ => powGlue_spec ha (lval b)

/-! ## Bitwise operations -/

/-- The kernel on the common length. -/
def landGlue (a b : List Nat) : List Nat :=
  let n := min a.length b.length
  norm (List.zipWith (· &&& ·) (a.take n) (b.take n))

/-- The kernel on the common length, then the rest of the longer list. -/
def lorGlue (a b : List Nat) : List Nat :=
  let n := min a.length b.length
  norm (List.zipWith (· ||| ·) (a.take n) (b.take n) ++ (a.drop n ++ b.drop n))

/-- The kernel on the common length, then the rest of the longer list. -/
def xorGlue (a b : List Nat) : List Nat :=
  let n := min a.length b.length
  norm (List.zipWith (· ^^^ ·) (a.take n) (b.take n) ++ (a.drop n ++ b.drop n))

def land_statement : Prop := GlueFn2 landGlue (· &&& ·)
def lor_statement : Prop := GlueFn2 lorGlue (· ||| ·)
def xor_statement : Prop := GlueFn2 xorGlue (· ^^^ ·)

/-- `f` acts bit by bit, by `g`. -/
structure Bitwise (f : Nat → Nat → Nat) (g : Bool → Bool → Bool) : Prop where
  bit : ∀ x y i, (f x y).testBit i = g (x.testBit i) (y.testBit i)
  lt : ∀ {x y k : Nat}, x < 2 ^ k → y < 2 ^ k → f x y < 2 ^ k

theorem bitwise_and : Bitwise (· &&& ·) (· && ·) :=
  ⟨fun x y i => Nat.testBit_and x y i, fun hx _ => Nat.lt_of_le_of_lt Nat.and_le_left hx⟩
theorem bitwise_or : Bitwise (· ||| ·) (· || ·) :=
  ⟨fun x y i => Nat.testBit_or x y i, fun hx hy => Nat.or_lt_two_pow hx hy⟩
theorem bitwise_xor : Bitwise (· ^^^ ·) (· ^^ ·) :=
  ⟨fun x y i => Nat.testBit_xor x y i, fun hx hy => Nat.xor_lt_two_pow hx hy⟩

/-- A bitwise operation splits at bit `k`. -/
theorem Bitwise.split {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} (h : Bitwise f g)
    {x y k : Nat} (hx : x < 2 ^ k) (hy : y < 2 ^ k) (p q : Nat) :
    f (x + 2 ^ k * p) (y + 2 ^ k * q) = f x y + 2 ^ k * f p q := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [h.bit, Nat.add_comm x, Nat.add_comm y, Nat.add_comm (f x y),
    Nat.testBit_two_pow_mul_add _ hx, Nat.testBit_two_pow_mul_add _ hy,
    Nat.testBit_two_pow_mul_add _ (h.lt hx hy)]
  split
  · rw [h.bit]
  · rw [h.bit]

theorem Bitwise.zero {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} (h : Bitwise f g) :
    f 0 0 = 0 := by
  have := h.lt (x := 0) (y := 0) (k := 0) (by decide) (by decide)
  omega

theorem Bitwise.zipWith {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} (h : Bitwise f g) :
    ∀ {as bs : List Nat}, Limbs as → Limbs bs → as.length = bs.length →
      Limbs (List.zipWith f as bs) ∧ lval (List.zipWith f as bs) = f (lval as) (lval bs)
  | [], [], _, _, _ => ⟨Limbs.nil, by simp [h.zero]⟩
  | [], _ :: _, _, _, hl => by simp at hl
  | _ :: _, [], _, _, hl => by simp at hl
  | x :: xs, y :: ys, ha, hb, hl => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp ha
    obtain ⟨hy, hys⟩ := limbs_cons.mp hb
    obtain ⟨h1, h2⟩ := h.zipWith hxs hys (by simpa using hl)
    rw [List.zipWith_cons_cons]
    exact ⟨limbs_cons.mpr ⟨h.lt hx hy, h1⟩, by
      rw [lval_cons, lval_cons, lval_cons, h2, h.split hx hy]⟩

/-- A bitwise operation on two lists, split at the shorter length. -/
theorem Bitwise.lists {f : Nat → Nat → Nat} {g : Bool → Bool → Bool} (h : Bitwise f g)
    {a b : List Nat} (ha : Limbs a) (hb : Limbs b) {n : Nat} (hn : n = min a.length b.length) :
    Limbs (List.zipWith f (a.take n) (b.take n)) ∧
      (List.zipWith f (a.take n) (b.take n)).length = n ∧
      f (lval a) (lval b) = lval (List.zipWith f (a.take n) (b.take n)) +
        2 ^ (64 * n) * f (lval (a.drop n)) (lval (b.drop n)) := by
  have la : (a.take n).length = n := by rw [List.length_take]; omega
  have lb : (b.take n).length = n := by rw [List.length_take]; omega
  obtain ⟨h1, h2⟩ := h.zipWith (ha.take n) (hb.take n) (la.trans lb.symm)
  have l1 := lval_lt (ha.take n)
  have l2 := lval_lt (hb.take n)
  rw [la] at l1; rw [lb] at l2
  refine ⟨h1, by rw [List.length_zipWith, la, lb, Nat.min_self], ?_⟩
  rw [h2, lval_take_drop n (ls := a) (by omega), lval_take_drop n (ls := b) (by omega),
    h.split l1 l2]

/-- One of the two rests is empty. -/
theorem drop_min (a b : List Nat) :
    a.drop (min a.length b.length) = [] ∨ b.drop (min a.length b.length) = [] := by
  rw [List.drop_eq_nil_iff, List.drop_eq_nil_iff]; omega

theorem land_correct : land_statement := by
  intro a b ha hb
  obtain ⟨h1, -, h3⟩ := bitwise_and.lists ha.1 hb.1 rfl
  refine ⟨norm_norm h1, ?_⟩
  show lval (norm _) = lval a &&& lval b
  rw [lval_norm, h3]
  rcases drop_min a b with h | h <;> simp [h]

theorem lor_correct : lor_statement := by
  intro a b ha hb
  obtain ⟨h1, h2, h3⟩ := bitwise_or.lists ha.1 hb.1 rfl
  refine ⟨norm_norm (limbs_append.mpr ⟨h1, limbs_append.mpr ⟨ha.1.drop _, hb.1.drop _⟩⟩), ?_⟩
  show lval (norm _) = lval a ||| lval b
  rw [lval_norm, lval_append, h2, h3]
  rcases drop_min a b with h | h <;> simp [h]

theorem xor_correct : xor_statement := by
  intro a b ha hb
  obtain ⟨h1, h2, h3⟩ := bitwise_xor.lists ha.1 hb.1 rfl
  refine ⟨norm_norm (limbs_append.mpr ⟨h1, limbs_append.mpr ⟨ha.1.drop _, hb.1.drop _⟩⟩), ?_⟩
  show lval (norm _) = lval a ^^^ lval b
  rw [lval_norm, lval_append, h2, h3]
  rcases drop_min a b with h | h <;> simp [h]

/-! ## Shifts -/

/-- Right shift: the whole limbs dropped, then a left shift by `64 - s % 64` whose lowest word is
    dropped (the kernel with the result one word below the source). -/
def shiftrGlue (a : List Nat) (s : Nat) : List Nat :=
  if a.length ≤ s / 64 then []
  else if s % 64 = 0 then norm (a.drop (s / 64))
  else norm ((kShl (a.drop (s / 64)) (64 - s % 64) 0).drop 1)

/-- Left shift: the kernel by `s % 64`, above `s / 64` zero limbs. -/
def shiftlGlue (a : List Nat) (s : Nat) : List Nat :=
  if a = [] then []
  else norm (List.replicate (s / 64) 0 ++ if s % 64 = 0 then a else kShl a (s % 64) 0)

def shiftr_statement : Prop := GlueFn2 (fun a b => shiftrGlue a (lval b)) (· >>> ·)
def shiftl_statement : Prop := GlueFn2 (fun a b => shiftlGlue a (lval b)) (· <<< ·)

theorem lval_drop (k : Nat) {ls : List Nat} (h : Limbs ls) (hk : k ≤ ls.length) :
    lval (ls.drop k) = lval ls / 2 ^ (64 * k) := by
  have h1 := lval_lt (h.take k)
  rw [List.length_take, Nat.min_eq_left hk] at h1
  rw [lval_take_drop k hk, Nat.add_mul_div_left _ _ (pow64_pos k), Nat.div_eq_of_lt h1,
    Nat.zero_add]

/-- The right shift by less than a limb, by the left-shift kernel. -/
theorem lval_shr {ls : List Nat} (h : Limbs ls) {r : Nat} (h0 : 0 < r) (h64 : r < 64) :
    lval ((kShl ls (64 - r) 0).drop 1) = lval ls / 2 ^ r := by
  have hk : Limbs (kShl ls (64 - r) 0) := limbs_toWords _ _
  rw [lval_drop 1 hk (by simp [kShl]), lval_kShl h (by omega)
    (Nat.pow_pos (by decide)), Nat.add_zero]
  have e : 2 ^ (64 * 1) = 2 ^ (64 - r) * 2 ^ r := by
    rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mul_comm (lval ls), Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]

theorem shiftr_spec {a : List Nat} (ha : Norm a) (s : Nat) :
    Norm (shiftrGlue a s) ∧ lval (shiftrGlue a s) = lval a / 2 ^ s := by
  have es : 2 ^ s = 2 ^ (64 * (s / 64)) * 2 ^ (s % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  unfold shiftrGlue
  split
  · rename_i h
    refine ⟨Norm.nil, ?_⟩
    have h1 := lval_lt ha.1
    rw [Nat.div_eq_of_lt]; rfl
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
  · rename_i h
    have hd := lval_drop (s / 64) ha.1 (by omega)
    split
    · rename_i h0
      refine ⟨norm_norm (ha.1.drop _), ?_⟩
      rw [lval_norm, hd, es, h0, Nat.pow_zero, Nat.mul_one]
    · refine ⟨norm_norm ((limbs_toWords _ _).drop _), ?_⟩
      rw [lval_norm, lval_shr (ha.1.drop _) (by omega) (by omega), hd, es, Nat.div_div_eq_div_mul]

theorem shiftr_correct : shiftr_statement := fun a b ha _ => by
  obtain ⟨h1, h2⟩ := shiftr_spec ha (lval b)
  exact ⟨h1, by rw [h2]; exact (Nat.shiftRight_eq_div_pow _ _).symm⟩

theorem shiftl_spec {a : List Nat} (ha : Norm a) (s : Nat) :
    Norm (shiftlGlue a s) ∧ lval (shiftlGlue a s) = lval a * 2 ^ s := by
  have es : 2 ^ s = 2 ^ (64 * (s / 64)) * 2 ^ (s % 64) := by
    rw [← Nat.pow_add]; congr 1; omega
  unfold shiftlGlue
  split
  · rename_i h; subst h; exact ⟨Norm.nil, by simp⟩
  · have h1 : Limbs (if s % 64 = 0 then a else kShl a (s % 64) 0) ∧
        lval (if s % 64 = 0 then a else kShl a (s % 64) 0) = lval a * 2 ^ (s % 64) := by
      split
      · rename_i h0; rw [h0]; exact ⟨ha.1, by simp⟩
      · exact ⟨limbs_toWords _ _, by
          rw [lval_kShl ha.1 (by omega) (Nat.pow_pos (by decide)), Nat.add_zero]⟩
    refine ⟨norm_norm (limbs_append.mpr ⟨limbs_replicate_zero _, h1.1⟩), ?_⟩
    rw [lval_norm, lval_append, lval_replicate_zero, List.length_replicate, h1.2, es, Nat.zero_add]
    exact Nat.mul_left_comm _ _ _

theorem shiftl_correct : shiftl_statement := fun a b ha _ => by
  obtain ⟨h1, h2⟩ := shiftl_spec ha (lval b)
  exact ⟨h1, by rw [h2]; exact (Nat.shiftLeft_eq _ _).symm⟩

end PureVeir.Proof.Mpn
