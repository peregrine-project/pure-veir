module

public import PureVeir.Proof.Mpn.FftTrans
public import PureVeir.Proof.Mpn.FftConv

/-!
# The value of the product by three primes

`convP_spec`: the coefficients of the product modulo one prime. `fftMul_spec` proves `FftMulSpec`: the words of the product, for
operands of together at most `2^32 + 1` words.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

attribute [local instance] Semiring.natCast

/-! ## The steps of `convP` -/

section
variable {R : Type _} [CommRing R] {f : Prime} (hf : PrimeOk f) (hp : (f.p : R) = 0)
include hf hp

/-- `2^64` has an inverse. -/
theorem word_inv : ∃ v : R, ((2 ^ 64 : Nat) : R) * v = 1 := by
  refine ⟨- ((f.p * f.pinv / 2 ^ 64 : Nat) : R), ?_⟩
  have h := Nat.mod_add_div (f.p * f.pinv) (2 ^ 64)
  rw [hf.pinv] at h
  generalize f.p * f.pinv / 2 ^ 64 = v at h ⊢
  have h1 := congrArg (Nat.cast (R := R)) h
  rw [cast_add, cast_mul (2 ^ 64), cast_mul f.p, hp, Semiring.natCast_one] at h1
  generalize ((2 ^ 64 : Nat) : R) = W at h1 ⊢
  grind

theorem mont_is {a b : Nat} {r s v : R} (hv : ((2 ^ 64 : Nat) : R) * v = 1) (ha : Is f.p 2 a r) (hb : Is f.p 2 b s) :
    Is f.p 2 (mont f a b) (r * s * v) := by
  obtain ⟨h1, m, h2⟩ := mont_spec hf ha.1 hb.1
  refine ⟨h1, ?_⟩
  have h3 := congrArg (Nat.cast (R := R)) h2
  rw [cast_add, cast_add, cast_mul_p hp, cast_mul, cast_mul, cast_mul f.p, hp, ha.2, hb.2] at h3
  generalize ((2 ^ 64 : Nat) : R) = W at h3 hv
  grind

theorem scale_spec {k : Nat} (hk : k ≤ 32) :
    ∃ s : R, TwIs f.p (scale f k) s ∧ s * ((2 ^ k : Nat) : R) = ((2 ^ 64 : Nat) : R) := by
  have h6 := hf.six; have hlt := hf.lt
  have h1 : 2 ^ k ∣ f.p - 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) hf.order
  have h2 := Nat.div_mul_cancel h1
  have h3 : 0 < (f.p - 1) / 2 ^ k := Nat.div_pos (Nat.le_of_dvd (by omega) h1) (Nat.pow_pos (by decide))
  have h4 : (f.p - 1) / 2 ^ k ≤ f.p - 1 := Nat.div_le_self _ _
  unfold scale
  generalize hy : (f.p - 1) / 2 ^ k = y at h2 h3 h4 ⊢
  have hn : f.p - y < f.p := by omega
  rw [shoup_eq hf hn]
  dsimp only
  have h5 := Nat.mod_add_div' ((f.p - y) * 2 ^ 64) f.p
  have h7 := Nat.mod_lt ((f.p - y) * 2 ^ 64) (show 0 < f.p by omega)
  have e : wSub 0 (wMul ((f.p - y) * 2 ^ 64 / f.p) f.p) = (f.p - y) * 2 ^ 64 % f.p := by
    unfold wSub wMul
    generalize (f.p - y) * 2 ^ 64 / f.p * f.p = u at h5
    generalize (f.p - y) * 2 ^ 64 % f.p = v at h5 h7
    omega
  rw [e, shoup_eq hf h7]
  refine ⟨_, ⟨floor_ok (by omega) h7, rfl⟩, ?_⟩
  dsimp only
  rw [cast_mod hp, cast_mul]
  have e1 := congrArg (Nat.cast (R := R)) h2
  have e2 := congrArg (Nat.cast (R := R)) (show f.p - y + y = f.p by omega)
  have e3 := congrArg (Nat.cast (R := R)) (show f.p - 1 + 1 = f.p by omega)
  rw [cast_mul] at e1
  rw [cast_add, hp] at e2 e3
  rw [Semiring.natCast_one] at e3
  generalize ((2 ^ 64 : Nat) : R) = W
  generalize ((2 ^ k : Nat) : R) = N at e1 ⊢
  generalize ((f.p - 1 : Nat) : R) = q at e1 e3
  grind

theorem load_rep {k : Nat} {us : List Nat} (hu : Limbs us) (hl : us.length ≤ 2 ^ k) :
    Rep f.p 4 (2 ^ k) (fun j => ((us.getD j 0 : Nat) : R)) (load f.p k us) := by
  have h6 := hf.six
  refine ⟨by simp only [load, List.length_append, List.length_map, List.length_replicate]; omega, fun j hj => ?_⟩
  unfold load
  by_cases h : j < us.length
  · have hx : us.getD j 0 < 2 ^ 64 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact hu _ (List.getElem_mem h)
    rw [getD_append_lt (by simpa using h), getD_map_lt (d := 0) h]
    refine ⟨?_, red_cast hp hx⟩
    rcases red_spec (m := 2 * f.p) hx with h1 | h1 <;> omega
  · obtain ⟨d, rfl⟩ : ∃ d, j = us.length + d := ⟨j - us.length, by omega⟩
    dsimp only
    rw [getD_append_add (by simp), getD_ge (Nat.le_add_right _ _)]
    have e : (List.replicate (2 ^ k - us.length) 0).getD d 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [e]; exact ⟨by omega, rfl⟩

/-- **From the way back to a coefficient**: `x` is any word for the way back from the pointwise products, however it was computed.
    `v` is the inverse of `2^64`. -/
theorem coef_of_rep {k j x : Nat} {us vs : List Nat} {v : R} (hv : ((2 ^ 64 : Nat) : R) * v = 1) (h2 : 2 ≤ k) (h32 : k ≤ 32)
    (hl : us.length + vs.length ≤ 2 ^ k + 1) (hu1 : us.length ≤ 2 ^ k) (hj : j < 2 ^ k)
    (hx : Is f.p 2 x (invS (invR (rootR R f) (k - 1)) k 0 (fun j =>
      fwdS (tabR (rootR R f) (k - 1)) k 0 (fun j => ((us.getD j 0 : Nat) : R)) j *
        fwdS (tabR (rootR R f) (k - 1)) k 0 (fun j => ((vs.getD j 0 : Nat) : R)) j * v) j)) :
    red (mulLazy x (scale f k) f.p) f.p < f.p ∧ ((red (mulLazy x (scale f k) f.p) f.p : Nat) : R) =
      ((convN us.length (us.getD · 0) (vs.getD · 0) j : Nat) : R) := by
  have h6 := hf.six; have hlt := hf.lt; have h0 : 0 < f.p := by omega
  obtain ⟨s, hs, hs'⟩ := scale_spec hf hp h32
  have hroots := tabR_roots (rootR_zero hf hp) (rootR_succ (L := k - 1) hp (by omega)) (k := k) (d := 0) (i := 0) (s := 1)
    (by omega) (by decide) (fun _ => by rw [tabR_zero]; grind)
  rw [invS_scale, inv_fwd hroots j hj] at hx
  have hm : mulS (2 ^ k) (1 : R) (2 ^ k) (fun j => ((us.getD j 0 : Nat) : R)) (fun j => ((vs.getD j 0 : Nat) : R)) j =
      ((convN us.length (us.getD · 0) (vs.getD · 0) j : Nat) : R) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hu1
    rw [← mulS_convN (m := vs.length) (fun j hj => getD_ge hj) hl hj]
    conv => lhs; arg 3; rw [hd]
    exact mulS_ext fun j hj => by rw [getD_ge hj]; exact Semiring.natCast_zero
  rw [hm, ← cast_two_pow] at hx
  have hY := is_mul hp hlt h0 (by have := hx.1; omega) hx.2 hs
  refine ⟨red_lt (by have := hY.1; omega) hY.1, ?_⟩
  rw [red_cast1 hp (by have := hY.1; omega), hY.2]
  generalize ((2 ^ 64 : Nat) : R) = W at hs' hv
  generalize ((2 ^ k : Nat) : R) = N at hs'
  grind

/-- **The coefficients modulo `p`**, in the ring. -/
theorem convP_ring {B k len : Nat} {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) (h2 : 2 ≤ k) (h32 : k ≤ 32)
    (hl : us.length + vs.length ≤ 2 ^ k + 1) (hu1 : us.length ≤ 2 ^ k) (hv1 : vs.length ≤ 2 ^ k) (hlen : len ≤ 2 ^ k) :
    ∃ z : Nat → Nat, convP f B k len us vs = (List.range len).map z ∧
      ∀ j, j < len → z j < f.p ∧ (z j : R) = ((convN us.length (us.getD · 0) (vs.getD · 0) j : Nat) : R) := by
  have h6 := hf.six; have hlt := hf.lt; have h0 : 0 < f.p := by omega
  have hM: 0 < k → (0 + 1) * 2 ^ (k - 1) ≤ 2 ^ (k - 1) := fun _ => by omega
  have hA := fwd_rep hp hlt h0 (B := B) (fun i hi => twAt_spec (R := R) (L := k - 1) hf hp hi) hM (load_rep hf hp hu hu1)
  have hB := fwd_rep hp hlt h0 (B := B) (fun i hi => twAt_spec (R := R) (L := k - 1) hf hp hi) hM (load_rep hf hp hv hv1)
  obtain ⟨v, hv'⟩ := word_inv hf hp
  refine ⟨_, rfl, fun j hj => ?_⟩
  have hj' : j < 2 ^ k := by omega
  have hC : Rep f.p 2 (2 ^ k) (fun j => fwdS (tabR (rootR R f) (k - 1)) k 0 (fun j => ((us.getD j 0 : Nat) : R)) j *
      fwdS (tabR (rootR R f) (k - 1)) k 0 (fun j => ((vs.getD j 0 : Nat) : R)) j * v)
      ((List.range (2 ^ k)).map fun j => mont f (red ((fwd f.p (table f (k - 1)) B k 0 (load f.p k us)).getD j 0) (2 * f.p))
        (red ((fwd f.p (table f (k - 1)) B k 0 (load f.p k vs)).getD j 0) (2 * f.p))) := ⟨by rw [List.length_map, List.length_range], fun j hj => by
    rw [getD_map_range hj]
    exact mont_is hf hp hv' (is_red hp hlt h0 (hA.2 j hj)) (is_red hp hlt h0 (hB.2 j hj))⟩
  exact coef_of_rep hf hp hv' h2 h32 hl hu1 hj'
    ((inv_rep hp hlt h0 (B := B) (fun i hi => invAt_spec (R := R) (L := k - 1) hf hp hi) hM hC).2 j hj')
end

/-- **The coefficients modulo `p`.** -/
theorem convP_spec {f : Prime} (hf : PrimeOk f) {B k len : Nat} {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) (h2 : 2 ≤ k)
    (h32 : k ≤ 32) (hl : us.length + vs.length ≤ 2 ^ k + 1) (hu1 : us.length ≤ 2 ^ k) (hv1 : vs.length ≤ 2 ^ k)
    (hlen : len ≤ 2 ^ k) : convP f B k len us vs =
      (List.range len).map fun j => convN us.length (us.getD · 0) (vs.getD · 0) j % f.p := by
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  have hp : ((f.p : Nat) : Fin f.p) = 0 := Fin.ext (Nat.mod_self _)
  obtain ⟨z, h, hz⟩ := convP_ring (R := Fin f.p) hf hp (B := B) hu hv h2 h32 hl hu1 hv1 hlen
  rw [h]
  refine List.map_congr_left fun j hj => ?_
  obtain ⟨h1, h2⟩ := hz j (List.mem_range.mp hj)
  have h3 : z j % f.p = _ % f.p := congrArg Fin.val h2
  rwa [Nat.mod_eq_of_lt h1] at h3

/-! ## The product -/

theorem layers_spec {len : Nat} (h : len ≤ 2 ^ 32) : 2 ≤ layers len ∧ layers len ≤ 32 ∧ len ≤ 2 ^ layers len := by
  unfold layers
  split
  · exact ⟨by omega, by omega, by omega⟩
  · rename_i h4
    have h1 : (len - 1).log2 < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
    have h2 : len - 1 < 2 ^ ((len - 1).log2 + 1) := Nat.lt_log2_self
    have h3 : 2 ≤ (len - 1).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
    exact ⟨by omega, by omega, by omega⟩

theorem primes_large : 2 ^ 32 * (2 ^ 64 * 2 ^ 64) < P1.p * (P2.p * P3.p) := by decide +kernel

theorem getD_limb {us : List Nat} (hu : Limbs us) (j : Nat) : us.getD j 0 ≤ 2 ^ 64 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : us[j]? with
  | none => exact Nat.zero_le _
  | some x => exact Nat.le_of_lt (hu x (List.mem_of_getElem? h))

/-- **The product by three primes gives the words of the product.** -/
theorem fftMul_spec : FftMulSpec := by
  intro B us vs hu hv hu0 hv0 hl
  have l1 := List.length_pos_iff.mpr hu0
  have l2 := List.length_pos_iff.mpr hv0
  obtain ⟨k1, k2, k3⟩ := layers_spec (len := us.length + vs.length - 1) (by omega)
  have hP : ∀ {f : Prime}, PrimeOk f → _ := fun hf => convP_spec hf (B := B) (len := us.length + vs.length - 1) hu hv k1 k2
    (by omega) (by omega) (by omega) k3
  unfold fftMul
  dsimp only
  rw [hP P1_ok, hP P2_ok, hP P3_ok]
  have hx : ∀ j, j < us.length + vs.length - 1 →
      convN us.length (us.getD · 0) (vs.getD · 0) j < P1.p * (P2.p * P3.p) := fun j _ =>
    Nat.lt_of_le_of_lt (Nat.le_trans (convN_le (getD_limb hv) (getD_limb hu)) (Nat.mul_le_mul_right _ (by omega))) primes_large
  rw [carries_spec hx (by decide) (by decide) (by decide),
    sumW_convN (m := vs.length) (fun j hj => getD_ge hj) (by omega), ← lval_sumW, ← lval_sumW,
    show us.length + vs.length - 1 + 1 = us.length + vs.length by omega]
  congr 1
  omega

/-- The same for arrays with a value, as in the contracts of `KaraVal.lean`. The operands may have zero words at the top, so it
    serves for a padded piece of `pg_mul_long`; `long_step` adds the pieces. -/
theorem fftMul_words {B n k u v : Nat} (hu : u < 2 ^ (64 * n)) (hv : v < 2 ^ (64 * k)) (hn : 0 < n) (hk : 0 < k)
    (hl : n + k ≤ 2 ^ 32 + 1) : fftMul B (toWords n u) (toWords k v) = toWords (n + k) (u * v) := by
  have h := fftMul_spec B (toWords n u) (toWords k v) (limbs_toWords _ _) (limbs_toWords _ _)
    (List.ne_nil_of_length_pos (by rwa [toWords_length])) (List.ne_nil_of_length_pos (by rwa [toWords_length]))
    (by rwa [toWords_length, toWords_length])
  rwa [toWords_length, toWords_length, lval_toWords_of_lt hu, lval_toWords_of_lt hv] at h

/-- The value, as the contracts of the products use it. -/
theorem lval_fftMul {B : Nat} {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) (hu0 : us ≠ []) (hv0 : vs ≠ [])
    (hl : us.length + vs.length ≤ 2 ^ 32 + 1) : lval (fftMul B us vs) = lval us * lval vs := by
  rw [fftMul_spec B us vs hu hv hu0 hv0 hl]
  refine lval_toWords_of_lt ?_
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' (lval_lt hu) (lval_lt hv)

end PureVeir.Proof.Mpn.Fft
