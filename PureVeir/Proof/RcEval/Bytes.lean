module

public import PureVeir.Proof.RcEval.Eval
import all Veir.Interpreter.Memory

/-!
# The bytes of the evaluator's memory

`BR base M f`: every word that the number `M` knows is in the bytes `f`. A load reads bytes of `f`; a store of the
evaluator is matched by every `f'` that has the new bytes and agrees with `f` elsewhere (`store_br`, `putWords_br`), so
the lemmas serve one store of the interpreter and a kernel that writes a whole array.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn

theorem force_eq {α : Type} (n : Nat) (c : Nat → α) : force n c = c n := by cases n <;> rfl

/-! ## Digits -/

theorem dig_setDig (M i d j : Nat) (hd : d < 2 ^ 65) : dig (setDig M i d) j = if j = i then d else dig M j := by
  apply Nat.eq_of_testBit_eq
  intro k
  have hdk : ∀ q, 65 ≤ q → d.testBit q = false := fun q hq =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hd (Nat.pow_le_pow_right (by decide) hq))
  have key : ∀ q, (setDig M i d).testBit q =
      if q < 65 * i then M.testBit q else if q < 65 * (i + 1) then d.testBit (q - 65 * i) else M.testBit q := by
    intro q
    simp only [setDig, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
    split
    · rename_i h
      simp [h, show ¬ 65 * i ≤ q by omega, show ¬ 65 * (i + 1) ≤ q by omega]
    · rename_i h
      split
      · rename_i h2
        simp [h, show 65 * i ≤ q by omega, show ¬ 65 * (i + 1) ≤ q by omega]
      · rename_i h2
        rw [hdk (q - 65 * i) (by omega)]
        simp [h, show 65 * (i + 1) ≤ q by omega, show 65 * (i + 1) + (q - 65 * (i + 1)) = q by omega]
  simp only [dig, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, key]
  by_cases hk : k < 65
  · by_cases hj : j = i
    · subst hj
      simp [hk, show ¬ 65 * j + k < 65 * j by omega, show 65 * j + k < 65 * (j + 1) by omega]
    · rw [ite_eq_right hj]
      simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
      congr 1
      by_cases h1 : 65 * j + k < 65 * i
      · rw [ite_eq_left h1]
      · rw [ite_eq_right h1, ite_eq_right (by omega)]
  · have hL : decide (k < 65) = false := decide_eq_false hk
    rw [hL, Bool.false_and]
    by_cases hj : j = i
    · rw [ite_eq_left hj, hdk k (by omega)]
    · rw [ite_eq_right hj, Nat.testBit_mod_two_pow, hL, Bool.false_and]

theorem dig_zero (i : Nat) : dig 0 i = 0 := by simp [dig]

theorem dig_lt (M i : Nat) : dig M i < 2 ^ 65 := Nat.mod_lt _ (by decide)

/-! ## Bytes of a number -/

/-- Byte `j` of `v`, without poison. -/
def byteOf (v j : Nat) : MemoryByte := ⟨UInt8.ofNat (v / 2 ^ (8 * j)), 0⟩

theorem byteOf_congr {v w j i : Nat} (h : v / 2 ^ (8 * j) % 256 = w / 2 ^ (8 * i) % 256) :
    byteOf v j = byteOf w i := by
  unfold byteOf
  congr 1
  apply UInt8.toNat_inj.mp
  rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
  exact h

theorem byte_low {x r j : Nat} (h : j < r) :
    x % 2 ^ (8 * r) / 2 ^ (8 * j) % 256 = x / 2 ^ (8 * j) % 256 := by
  have e : 2 ^ (8 * r) = 2 ^ (8 * j) * 2 ^ (8 * (r - j)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have e2 : 2 ^ (8 * (r - j)) = 256 * 2 ^ (8 * (r - j - 1)) := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ ⟨_, e2⟩]

theorem div_byte (x r i : Nat) : x / 2 ^ (8 * r) / 2 ^ (8 * i) = x / 2 ^ (8 * (r + i)) := by
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add]

/-! ## The relation -/

/-- The words that `M` knows are in the bytes `f`, below `2^64`. -/
def BR (base M : Nat) (f : Nat → MemoryByte) : Prop :=
  ∀ i v, dig M i = v + 1 → v < 2 ^ 64 ∧ base + 8 * i + 8 ≤ 2 ^ 64 ∧ ∀ j, j < 8 → f (base + 8 * i + j) = byteOf v j

theorem br_zero (base : Nat) (f : Nat → MemoryByte) : BR base 0 f := fun i v h => by rw [dig_zero] at h; cases h

/-- What a load returns. -/
theorem load_br {k : KM} {a s n : Nat} {f : Nat → MemoryByte} (h : BR k.base k.mem f)
    (hl : k.load a s = some n) :
    k.ok a s = true ∧ n < 2 ^ (8 * s) ∧ ∀ j, j < s → f (a + j) = byteOf n j := by
  unfold KM.load at hl
  simp only at hl
  split at hl
  · rename_i hc
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    split at hl
    · cases hl
    · rename_i v hv
      cases hl
      obtain ⟨h4, h5, h6⟩ := h _ _ hv
      refine ⟨h3, Nat.mod_lt _ (Nat.two_pow_pos _), fun j hj => ?_⟩
      have := h6 ((a - k.base) % 8 + j) (by omega)
      rw [show k.base + 8 * ((a - k.base) / 8) + ((a - k.base) % 8 + j) = a + j by omega] at this
      rw [this]
      refine byteOf_congr ?_
      rw [byte_low hj, Nat.shiftRight_eq_div_pow, div_byte]
  · cases hl

/-- A store keeps the relation. -/
theorem store_br {k k' : KM} {a s v : Nat} {f g : Nat → MemoryByte} (h : BR k.base k.mem f)
    (hs : k.store a s v = some k') (hv : v < 2 ^ (8 * s)) (ha : a + s ≤ 2 ^ 64)
    (hout : ∀ b, b < 2 ^ 64 → (b < a ∨ a + s ≤ b) → g b = f b) (hin : ∀ j, j < s → g (a + j) = byteOf v j) :
    k.ok a s = true ∧ (∃ M, k' = { k with mem := M }) ∧ BR k'.base k'.mem g := by
  unfold KM.store at hs
  simp only at hs
  split at hs
  · rename_i hc
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    obtain ⟨⟨h1, h2⟩, h3⟩ := hc
    refine ⟨h3, ?_⟩
    split at hs
    · rename_i h8
      obtain rfl := Nat.eq_of_beq_eq_true h8
      rw [force_eq] at hs
      cases hs
      refine ⟨⟨_, rfl⟩, fun i w hw => ?_⟩
      have hv' : v < 2 ^ 64 := hv
      rw [dig_setDig _ _ _ _ (by omega)] at hw
      split at hw
      · rename_i hi; subst hi
        cases hw
        refine ⟨hv', by simp only; omega, fun j hj => ?_⟩
        simp only
        rw [show k.base + 8 * ((a - k.base) / 8) + j = a + j by omega]
        exact hin j hj
      · rename_i hi
        obtain ⟨h4, h5, h6⟩ := h _ _ hw
        refine ⟨h4, h5, fun j hj => ?_⟩
        simp only
        rw [hout _ (by omega) (by omega)]
        exact h6 j hj
    · split at hs
      · cases hs
      · rename_i w hw
        rw [force_eq] at hs
        cases hs
        obtain ⟨h4, h5, h6⟩ := h _ _ hw
        generalize hr : (a - k.base) % 8 = r at *
        generalize hq : (a - k.base) / 8 = q at *
        have haq : a = k.base + 8 * q + r := by omega
        -- the three parts of the new word
        have hA : 0 < 2 ^ (8 * r) := Nat.two_pow_pos _
        have hS : 0 < 2 ^ (8 * s) := Nat.two_pow_pos _
        have hAS : 2 ^ (8 * (r + s)) = 2 ^ (8 * r) * 2 ^ (8 * s) := by rw [Nat.mul_add, Nat.pow_add]
        have hlow : w % 2 ^ (8 * r) + v * 2 ^ (8 * r) < 2 ^ (8 * (r + s)) := by
          have h7 := Nat.mod_lt w hA
          rw [hAS]
          calc w % 2 ^ (8 * r) + v * 2 ^ (8 * r) < 2 ^ (8 * r) + v * 2 ^ (8 * r) := by omega
            _ = 2 ^ (8 * r) * (v + 1) := by rw [Nat.mul_add, Nat.mul_comm v]; omega
            _ ≤ _ := Nat.mul_le_mul_left _ hv
        generalize hx : w % 2 ^ (8 * r) + v * 2 ^ (8 * r) + w / 2 ^ (8 * (r + s)) * 2 ^ (8 * (r + s)) = x
        have hx1 : x % 2 ^ (8 * (r + s)) = w % 2 ^ (8 * r) + v * 2 ^ (8 * r) := by
          rw [← hx, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlow]
        have hx2 : x / 2 ^ (8 * (r + s)) = w / 2 ^ (8 * (r + s)) := by
          rw [← hx, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hlow, Nat.zero_add]
        have hx3 : x < 2 ^ 64 := by
          have h64 : 2 ^ 64 = 2 ^ (8 * (r + s)) * 2 ^ (8 * (8 - (r + s))) := by
            rw [← Nat.pow_add]; congr 1; omega
          rw [h64] at h4 ⊢
          have := Nat.div_lt_of_lt_mul h4
          rw [← hx2] at this
          exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mp this |> fun h => by rwa [Nat.mul_comm] at h
        refine ⟨⟨_, rfl⟩, fun i z hz => ?_⟩
        simp only at hz ⊢
        rw [dig_setDig _ _ _ _ (by omega)] at hz
        split at hz
        · rename_i hi; subst hi
          obtain rfl : x = z := by omega
          refine ⟨hx3, h5, fun j hj => ?_⟩
          rcases Nat.lt_or_ge j r with hjr | hjr
          · rw [hout _ (by omega) (by omega), h6 j hj]
            refine byteOf_congr ?_
            rw [← byte_low (x := x) (show j < r + s by omega), hx1, ← byte_low (x := w) hjr,
              ← byte_low (x := w % 2 ^ (8 * r) + v * 2 ^ (8 * r)) hjr, Nat.add_mul_mod_self_right, Nat.mod_mod]
          · rcases Nat.lt_or_ge j (r + s) with hjs | hjs
            · have := hin (j - r) (by omega)
              rw [show a + (j - r) = k.base + 8 * i + j by omega] at this
              rw [this]
              refine byteOf_congr ?_
              rw [← byte_low (x := x) hjs, hx1, show j = r + (j - r) by omega, ← div_byte,
                Nat.add_mul_div_right _ _ hA, Nat.div_eq_of_lt (Nat.mod_lt w hA), Nat.zero_add]
              congr 3; omega
            · rw [hout _ (by omega) (by omega), h6 j hj]
              refine byteOf_congr ?_
              rw [show j = r + s + (j - (r + s)) by omega, ← div_byte w (r + s), ← div_byte x (r + s), hx2]
        · rename_i hi
          obtain ⟨h7, h8, h9⟩ := h _ _ hz
          refine ⟨h7, h8, fun j hj => ?_⟩
          rw [hout _ (by omega) (by omega)]
          exact h9 j hj
  · cases hs

/-- The words read by `KM.words`. -/
theorem words_br {k : KM} {f : Nat → MemoryByte} (h : BR k.base k.mem f) : ∀ {n a : Nat} {ws : List Nat},
    k.words a n = some ws → ws.length = n ∧ Limbs ws ∧
      ∀ i (hi : i < ws.length) j, j < 8 → f (a + 8 * i + j) = byteOf ws[i] j
  | 0, a, ws, hw => by cases hw; exact ⟨rfl, Limbs.nil, fun i hi => absurd hi (by simp)⟩
  | n + 1, a, ws, hw => by
    simp only [KM.words] at hw
    split at hw
    · rename_i w hl
      split at hw
      · rename_i ws' hw'
        cases hw
        obtain ⟨h1, h2, h3⟩ := words_br h hw'
        obtain ⟨-, h5, h6⟩ := load_br h hl
        refine ⟨by simp [h1], limbs_cons.mpr ⟨h5, h2⟩, fun i hi j hj => ?_⟩
        cases i with
        | zero => simpa using h6 j hj
        | succ i =>
          have := h3 i (by simpa using hi) j hj
          rw [show a + 8 * (i + 1) + j = a + 8 + 8 * i + j by omega]
          simpa using this
      · cases hw
    · cases hw

/-- The words stored by `KM.putWords`. -/
theorem putWords_br : ∀ {ws : List Nat} {k k' : KM} {a : Nat} {f g : Nat → MemoryByte}, BR k.base k.mem f →
    k.putWords a ws = some k' → Limbs ws → a + 8 * ws.length ≤ 2 ^ 64 →
    (∀ b, b < 2 ^ 64 → (b < a ∨ a + 8 * ws.length ≤ b) → g b = f b) →
    (∀ i (hi : i < ws.length) j, j < 8 → g (a + 8 * i + j) = byteOf ws[i] j) →
    (∃ M, k' = { k with mem := M }) ∧ BR k'.base k'.mem g
  | [], k, k', a, f, g, h, hp, _, _, hout, _ => by
    cases hp
    refine ⟨⟨_, rfl⟩, fun i v hv => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h i v hv
    exact ⟨h1, h2, fun j hj => by rw [hout _ (by omega) (by simp; omega)]; exact h3 j hj⟩
  | w :: ws, k, k', a, f, g, h, hp, hl, ha, hout, hin => by
    simp only [KM.putWords] at hp
    simp only [List.length_cons] at ha hout hin
    split at hp
    · rename_i k1 hk1
      obtain ⟨hw, hl'⟩ := limbs_cons.mp hl
      obtain ⟨-, ⟨M, rfl⟩, h2⟩ := store_br (g := fun b => if a ≤ b ∧ b < a + 8 then byteOf w (b - a) else f b)
        h hk1 hw (by omega) (fun b _ hb => ite_eq_right (by omega))
        (fun j hj => by
          show (if _ then _ else _) = _
          rw [ite_eq_left (by omega), show a + j - a = j by omega])
      suffices hs : _ ∧ _ from by
        obtain ⟨⟨M', rfl⟩, h3⟩ := putWords_br (g := g) h2 hp hl' (by omega) hs.1 hs.2
        exact ⟨⟨M', rfl⟩, h3⟩
      refine ⟨fun b hb hd => ?_, fun i hi j hj => ?_⟩
      · show _ = (if _ then _ else _)
        split
        · rename_i hc
          have := hin 0 (by omega) (b - a) (by omega)
          rwa [show a + 8 * 0 + (b - a) = b by omega] at this
        · exact hout b hb (by omega)
      · have := hin (i + 1) (by omega) j hj
        rw [show a + 8 * (i + 1) + j = a + 8 + 8 * i + j by omega] at this
        simpa using this
    · cases hp

end PureVeir.Proof.RcEval
