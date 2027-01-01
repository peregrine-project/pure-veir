module

public import PureVeir.Proof.RcRet.PrimRun
public import PureVeir.Proof.Arena.NumRt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Bytes of the numbers of the model runtime

The model puts every object of a number 8 bytes behind the next free address, so it takes more addresses than the runtime
of the module: a number of one word takes 80 bytes, and `primB` counts 64 for it (`word_bytes`). `upB x` is `x + 32` for a
bound `x` that is not zero. Under the bounds `upB` of the bounds of `RcRet/Bound.lean` a result of the model runtime
exists (`mRes_room`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Arena
open PureVeir.Proof.Mpn (argPtr toLimbs toLimbs_spec lval lval_lt lval_ge Norm)

/-- A bound of the module's runtime as a bound of the model. -/
def upB (x : Nat) : Nat := if x = 0 then 0 else x + 32

/-- The bytes of a new number of the model. -/
def newB (n : Nat) : Nat := cell (8 * wl n + 8) + 48

/-- One word takes 80 bytes in the model; `primB` has 64. -/
example : newB (2 ^ 63) = 80 ∧ primB ``Nat.add [.num (2 ^ 62), .num (2 ^ 62)] = 64 := by decide +kernel

theorem toLimbs_wl {n : Nat} (h : n ≠ 0) : (toLimbs n).length = wl n := by
  obtain ⟨h1, h2⟩ := toLimbs_spec n
  have h3 := PureVeir.Proof.Mpn.toLimbs_ne_nil h
  have := wl_norm h1 h3
  rw [h2] at this; exact this.symm

/-! ## Allocation -/

section
variable {m : MemoryState} {lim c n : Nat}

theorem putObj_room {f : Nat → MemoryByte} (h8 : n % 8 = 0) (h : Room lim (cell (n + 8) + c) m) :
    Arena.Fits m n ∧ Room lim c (putObj none m n f) := by
  have h1 := h.le
  have h2 := h.top
  have h3 := h.heap
  unfold cell at h1
  have hmod := MemoryState.nextBase_mod m
  refine ⟨⟨by unfold nAddr; omega, by unfold nAddr; omega⟩, ?_, h2, by simp only [putObj, putB_limit]; exact h3⟩
  have e : (putObj none m n f).nextBase = ({ m with objects := m.objects.push (nextObjD m n none 8) } : MemoryState).nextBase :=
    nextBase_congr (by simp only [putObj, putB_objects, pushO])
  rw [e, nextBase_push_eq]
  have hb : (nextObjD m n none 8).base.toNat = m.nextBase + 8 :=
    UInt64.toNat_ofNat_of_lt' (show m.nextBase + 8 < 2 ^ 64 by omega)
  rw [hb]
  show max m.nextBase ((m.nextBase + 8 + n + 1 + 16 - 1) / 16 * 16) + c ≤ lim
  omega

theorem putObj_frames {f : Nat → MemoryByte} : NoFrame m (putObj none m n f) := by
  refine ⟨putB_depth _ _ _ _, fun i o h => ?_, fun i o h hle => ?_⟩
  · have hi := (Array.getElem?_eq_some_iff.mp h).1
    simp only [putObj, putB_objects, pushO, Array.getElem?_push]
    rw [ite_eq_right (by omega)]; exact h
  · simp only [putObj, putB_objects, pushO, Array.getElem?_push] at h
    split at h
    · cases h; rfl
    · have := (Array.getElem?_eq_some_iff.mp h).1; omega

theorem noFrame_trans {m₁ m₂ m₃ : MemoryState} (h : NoFrame m₁ m₂) (h' : NoFrame m₂ m₃) : NoFrame m₁ m₃ := by
  refine ⟨h'.depth.trans h.depth, fun i o ho => h'.objs i o (h.objs i o ho), fun i o ho hle => ?_⟩
  by_cases hi : i < m₂.objects.size
  · have h1 := h'.objs i _ (Array.getElem?_eq_getElem hi)
    rw [ho] at h1; cases h1
    exact h.new i _ (Array.getElem?_eq_getElem hi) hle
  · exact h'.new i o ho (by omega)

/-- **A result of the model runtime exists** when the memory has the bytes of a new number, and it leaves the credit `c`. -/
theorem mRes_room {v bd : Nat} (hB : v < 2 ^ 63 ∨ newB v ≤ bd ∨ 2 ^ 64 ≤ bd) (h : Room lim (bd + c) m) :
    OkOrFail (mRes none v m) fun r => Room lim c r.1 ∧ NoFrame m r.1 := by
  unfold mRes
  by_cases hn : v < 2 ^ 63
  · rw [ite_eq_left hn]
    exact .ok ⟨h.sub (by omega), .congr rfl rfl⟩
  · rw [ite_eq_right hn]
    have hB : newB v ≤ bd := by
      rcases hB with h1 | h1 | h1
      · exact absurd h1 hn
      · exact h1
      · exact (h.absurd (by omega)).elim
    have hl : (toLimbs v).length = wl v := toLimbs_wl (by omega)
    have h1 : Room lim (cell (8 * (toLimbs v).length + 8) + (48 + c)) m := h.sub (by rw [hl]; unfold newB at hB; omega)
    obtain ⟨f1, r1⟩ := putObj_room (f := digB (toLimbs v)) (by omega) h1
    obtain ⟨f2, r2⟩ := putObj_room (n := 32) (f := hdrB (nAddr m) (toLimbs v).length) (by decide) r1
    have hF : Arena.Fits (padO none m) (8 * (toLimbs v).length) ∧ Arena.Fits (padO none (digM none v m)) 32 := ⟨f1, f2⟩
    unfold mNum
    rw [ite_eq_left hF]
    exact .ok ⟨r2, noFrame_trans putObj_frames putObj_frames⟩

end

/-! ## The bounds suffice for the results -/

theorem cell_mono {a b : Nat} (h : a ≤ b) : cell a ≤ cell b := by unfold cell; omega

/-- A number of at most `k` words. -/
theorem newB_le {v k : Nat} (h : v < 2 ^ (64 * k)) (hk : 1 ≤ k) : newB v ≤ cell (8 * k + 8) + 48 := by
  have := wl_le hk h
  have := cell_mono (show 8 * wl v + 8 ≤ 8 * k + 8 by omega)
  unfold newB; omega

/-- What a bound has to give for the result `v`. -/
def Enough (v bd : Nat) : Prop := v < 2 ^ 63 ∨ newB v ≤ bd ∨ 2 ^ 64 ≤ bd

theorem pow_words (a b : Nat) : 2 ^ (64 * a) * 2 ^ (64 * b) = 2 ^ (64 * (a + b)) := by
  rw [← Nat.pow_add]; congr 1; omega

theorem mul_words (a b : Nat) : a * b < 2 ^ (64 * (wl a + wl b)) := by
  rw [← pow_words]
  exact Nat.mul_lt_mul_of_lt_of_le (lt_wl a) (Nat.le_of_lt (lt_wl b)) (Nat.two_pow_pos _)

theorem enough_add (a b : Nat) : Enough (a + b) (upB (addB a b)) := by
  refine .inr (.inl ?_)
  have h1 := lt_wl a
  have h2 := lt_wl b
  have hs : a + b < 2 ^ (64 * (max (wl a) (wl b) + 1)) := by
    have h3 : 2 ^ (64 * wl a) ≤ 2 ^ (64 * max (wl a) (wl b)) := Nat.pow_le_pow_right (by decide) (by omega)
    have h4 : 2 ^ (64 * wl b) ≤ 2 ^ (64 * max (wl a) (wl b)) := Nat.pow_le_pow_right (by decide) (by omega)
    have h5 : 2 ^ (64 * (max (wl a) (wl b) + 1)) = 2 ^ (64 * max (wl a) (wl b)) * 2 ^ 64 := by
      rw [← Nat.pow_add]; congr 1
    omega
  have := newB_le hs (by omega)
  have h : addB a b ≠ 0 := by unfold addB; omega
  unfold upB; rw [ite_eq_right h]
  unfold addB cell at *; omega

theorem enough_sub (a b : Nat) : Enough (a - b) (upB (subB a b)) := by
  by_cases h : wl a < wl b
  · refine .inl ?_
    have : a < b := by
      refine Classical.byContradiction fun h' => ?_
      have := wl_mono (show b ≤ a by omega); omega
    omega
  · refine .inr (.inl ?_)
    have h1 := lt_wl a
    have := newB_le (show a - b < 2 ^ (64 * wl a) by omega) (wl_pos a)
    unfold upB subB; rw [ite_eq_right h]
    rw [ite_eq_right (by omega)]
    unfold cell at *; omega

theorem enough_limbs {v n k : Nat} (h : v < 2 ^ (64 * (n + k))) (hn : 1 ≤ n) : Enough v (32 + limbsB n k) := by
  unfold limbsB
  split
  · refine .inr (.inl ?_)
    have := newB_le h (by omega)
    rw [show 8 * (n + k) + 8 = 8 * (n + k + 1) by omega] at this
    omega
  · exact .inr (.inr (by omega))

theorem Enough.mono {v a b : Nat} (h : Enough v a) (hab : a ≤ b) : Enough v b := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl (by omega))
  · exact .inr (.inr (by omega))

theorem le_upB (x : Nat) : x ≤ upB x := by unfold upB; split <;> omega

theorem enough_mul0 (a b : Nat) : Enough (a * b) (mulB a b) := enough_limbs (mul_words a b) (wl_pos a)

theorem enough_mul (a b : Nat) : Enough (a * b) (upB (mulB a b)) := (enough_mul0 a b).mono (le_upB _)

theorem enough_ovf {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : Enough (a * b) (upB ovfB) := by
  refine (enough_limbs (n := 1) (k := 1) ?_ (by decide)).mono (le_upB _)
  have := Nat.mul_lt_mul_of_lt_of_le ha (Nat.le_of_lt hb) (by decide)
  exact Nat.lt_of_lt_of_eq this (by decide)

theorem enough_word {a : Nat} (ha : a < 2 ^ 64) : Enough a (upB 64) := by
  refine .inr (.inl ?_)
  have := newB_le (k := 1) (v := a) ha (by decide)
  have e : cell (8 * 1 + 8) = 32 := by decide
  rw [e] at this
  show _ ≤ 96
  omega

/-- The loop of powers: the bound has the bytes of the last product. -/
theorem enough_pow_step : ∀ (k r b e : Nat), e < 2 ^ k → 1 ≤ e → Enough (r * b ^ e) (powStepB k r b e)
  | 0, _, _, e, h, h' => by simp at h; omega
  | k + 1, r, b, e, h, h' => by
    unfold powStepB
    rw [ite_eq_right (show ¬ e = 0 by omega)]
    by_cases h2 : e / 2 = 0
    · obtain rfl : e = 1 := by omega
      simp only [Nat.pow_one]
      exact (enough_mul0 r b).mono (by simp)
    · rw [ite_eq_right h2]
      have ih := enough_pow_step k (if e % 2 = 0 then r else r * b) (b * b) (e / 2)
        (by rw [Nat.pow_succ] at h; omega) (by omega)
      have e1 : (if e % 2 = 0 then r else r * b) * (b * b) ^ (e / 2) = r * b ^ e := by
        have h3 : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [Nat.pow_mul, Nat.pow_two]
        rw [h3]
        by_cases h4 : e % 2 = 0
        · rw [ite_eq_left h4]; congr 2; omega
        · rw [ite_eq_right h4, Nat.mul_assoc, ← Nat.pow_succ']
          congr 2; omega
      rw [e1] at ih
      exact ih.mono (by omega)

theorem enough_pow (a e : Nat) : Enough (a ^ e) (upB (powB a e)) := by
  by_cases h0 : e = 0
  · subst h0; exact .inl (by simp)
  · refine Enough.mono ?_ (le_upB _)
    unfold powB
    split
    · have := enough_pow_step 64 1 a e (by omega) (by omega)
      rwa [Nat.one_mul] at this
    · split
      · refine .inl ?_
        have h1 : a ^ e ≤ 1 := by
          have := Nat.pow_le_pow_left (show a ≤ 1 by omega) e
          rwa [Nat.one_pow] at this
        omega
      · exact .inr (.inr (Nat.le_refl _))

theorem enough_shift (a s : Nat) : Enough (a <<< s) (upB (shiftB a s)) := by
  unfold shiftB
  by_cases h0 : a = 0
  · subst h0; exact .inl (by simp)
  rw [ite_eq_right h0]
  split
  · refine .inr (.inl ?_)
    have h1 : a <<< s < 2 ^ (64 * (s / 64 + wl a + 1)) := by
      rw [Nat.shiftLeft_eq]
      have h2 : a * 2 ^ s < 2 ^ (64 * wl a) * 2 ^ s := Nat.mul_lt_mul_of_pos_right (lt_wl a) (Nat.two_pow_pos _)
      refine Nat.lt_of_lt_of_le h2 ?_
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have := newB_le h1 (by omega)
    unfold upB; rw [ite_eq_right (by omega)]
    unfold cell at *; omega
  · exact .inr (.inr (le_upB _))

theorem lt_of_wl {a b : Nat} (h : wl a < wl b) : a < b := by
  refine Classical.byContradiction fun h' => ?_
  have := wl_mono (show b ≤ a by omega); omega

theorem enough_div (a b : Nat) : Enough (a / b) (upB (dmB true a b)) := by
  unfold dmB
  by_cases h0 : b = 0
  · subst h0; exact .inl (by simp)
  rw [ite_eq_right h0]
  by_cases h1 : wl b = 1
  · rw [ite_eq_left h1]
    refine .inr (.inl (Nat.le_trans ?_ (le_upB _)))
    exact newB_le (Nat.lt_of_le_of_lt (Nat.div_le_self a b) (lt_wl a)) (wl_pos a)
  rw [ite_eq_right h1]
  by_cases h2 : wl a < wl b
  · refine .inl ?_
    rw [Nat.div_eq_of_lt (lt_of_wl h2)]; decide
  rw [ite_eq_right h2]
  by_cases h3 : wl a < 2 ^ 58
  · rw [ite_eq_left h3]
    refine .inr (.inl (Nat.le_trans ?_ (le_upB _)))
    have := newB_le (Nat.lt_of_le_of_lt (Nat.div_le_self a b) (lt_wl a)) (wl_pos a)
    have := cell_mono (show 8 * wl a + 8 ≤ 8 * (wl b + 1 + (wl b + 3) + (wl a + 2) + (wl a + 2 - wl b)) by omega)
    omega
  · rw [ite_eq_right h3]; exact .inr (.inr (le_upB _))

/-- The remainder, unless the model returns the dividend itself (`ModArg`). -/
theorem enough_mod {a b : Nat} (h : ¬ ModArg a b) : Enough (a % b) (upB (dmB false a b)) := by
  by_cases ha : a < 2 ^ 63
  · exact .inl (Nat.lt_of_le_of_lt (Nat.mod_le a b) ha)
  have h0 : b ≠ 0 := fun h0 => h ⟨by omega, .inl h0⟩
  have h2 : ¬ wl a < wl b := fun h2 => h ⟨by omega, .inr (by
    rw [toLimbs_wl (by omega), toLimbs_wl h0]; exact h2)⟩
  have hlt := newB_le (Nat.lt_of_le_of_lt (Nat.mod_le a b) (lt_wl a)) (wl_pos a)
  unfold dmB
  rw [ite_eq_right h0]
  by_cases h1 : wl b = 1
  · rw [ite_eq_left h1]
    exact .inr (.inl (Nat.le_trans hlt (le_upB _)))
  rw [ite_eq_right h1, ite_eq_right h2]
  by_cases h3 : wl a < 2 ^ 58
  · rw [ite_eq_left h3]
    refine .inr (.inl (Nat.le_trans ?_ (le_upB _)))
    have := cell_mono (show 8 * wl a + 8 ≤ 8 * (wl b + 1 + (wl b + 3) + (wl a + 2) + (wl a + 2 - wl b)) by omega)
    omega
  · rw [ite_eq_right h3]; exact .inr (.inr (le_upB _))

theorem newB_mono {a b : Nat} (h : a ≤ b) : newB a ≤ newB b := by
  have := cell_mono (show 8 * wl a + 8 ≤ 8 * wl b + 8 by have := wl_mono h; omega)
  unfold newB; omega

/-- A bound for a number is a bound for a smaller one. -/
theorem Enough.le {v v' bd : Nat} (h : Enough v bd) (hv : v' ≤ v) : Enough v' bd := by
  rcases h with h | h | h
  · exact .inl (by omega)
  · exact .inr (.inl (Nat.le_trans (newB_mono hv) h))
  · exact .inr (.inr h)

theorem enough_shiftr (a s : Nat) : Enough (a >>> s) (upB (shrB a s)) := by
  unfold shrB
  rw [Nat.shiftRight_eq_div_pow]
  have ha := lt_wl a
  by_cases hs : s < 2 ^ 64
  · rw [ite_eq_left hs]
    by_cases hw : s / 64 < wl a
    · rw [ite_eq_left hw]
      refine .inr (.inl ?_)
      have h1 : a / 2 ^ s < 2 ^ (64 * (wl a - s / 64)) := by
        rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), ← Nat.pow_add]
        exact Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega))
      have := newB_le h1 (by omega)
      unfold upB; rw [ite_eq_right (by omega)]
      unfold cell at *; omega
    · rw [ite_eq_right hw]
      refine .inl ?_
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]; decide
  · rw [ite_eq_right hs]
    split
    · refine .inl ?_
      rw [Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by omega)))]; decide
    · exact .inr (.inr (le_upB _))

theorem enough_bit (o : BitOp) (a b : Nat) : Enough (o.sem a b) (upB (bitB a b)) := by
  refine .inr (.inl ?_)
  have h1 : a < 2 ^ (64 * max (wl a) (wl b)) :=
    Nat.lt_of_lt_of_le (lt_wl a) (Nat.pow_le_pow_right (by decide) (by omega))
  have h2 : b < 2 ^ (64 * max (wl a) (wl b)) :=
    Nat.lt_of_lt_of_le (lt_wl b) (Nat.pow_le_pow_right (by decide) (by omega))
  have := newB_le (o.sem_lt h1 h2) (by have := wl_pos a; omega)
  unfold upB bitB; rw [ite_eq_right (by omega)]
  unfold cell at *; omega

theorem gcd_le_add (a b : Nat) : Nat.gcd a b ≤ a + b := by
  by_cases h : a = 0
  · subst h; simp
  · have := Nat.gcd_le_left b (show 0 < a by omega); omega

theorem enough_gcd (a b : Nat) : Enough (Nat.gcd a b) (upB (gcdB a b)) := by
  unfold gcdB
  split
  · refine .inl ?_
    by_cases h : a = 0
    · subst h; simp; omega
    · have := Nat.gcd_le_left b (show 0 < a by omega); omega
  · refine ((enough_add a b).le (gcd_le_add a b)).mono ?_
    unfold upB; split <;> split <;> omega

theorem enough_log2 (a : Nat) : Enough a.log2 (upB (log2B a)) := by
  unfold log2B
  split
  · refine .inl ?_
    unfold wl at *; omega
  · exact .inr (.inr (le_upB _))

/-! ## The bounds of the model

They have the names of the bounds of the module's runtime, so that the texts of `RcRet` apply to them. -/

/-- The bytes of a sum in the model. -/
def addB (a b : Nat) : Nat := upB (RcRet.addB a b)
/-- The bytes of a difference in the model. -/
def subB (a b : Nat) : Nat := upB (RcRet.subB a b)
/-- The bytes of a product in the model. -/
def mulB (a b : Nat) : Nat := upB (RcRet.mulB a b)
/-- The bytes of a product of two words in the model. -/
def ovfB : Nat := upB RcRet.ovfB
/-- The bytes of a quotient or a remainder in the model. -/
def dmB (w : Bool) (a b : Nat) : Nat := upB (RcRet.dmB w a b)
/-- The bytes of a power in the model. -/
def powB (a b : Nat) : Nat := upB (RcRet.powB a b)
/-- The bytes of a shift in the model. -/
def shiftB (a b : Nat) : Nat := upB (RcRet.shiftB a b)
/-- The bytes of a right shift in the model. -/
def shrB (a b : Nat) : Nat := upB (RcRet.shrB a b)
/-- The bytes of a bit operation in the model. -/
def bitB (a b : Nat) : Nat := upB (RcRet.bitB a b)
/-- The bytes of a greatest common divisor in the model. -/
def gcdB (a b : Nat) : Nat := upB (RcRet.gcdB a b)
/-- The bytes of a logarithm in the model. -/
def log2B (a : Nat) : Nat := upB (RcRet.log2B a)

end PureVeir.Proof.RcRet.Bor
