module

public import PureVeir.Proof.RcRet.Nat

/-!
# Bytes that an operation on numbers allocates

`wl n` is the number of 64-bit words of `n`, and 1 for `n = 0`. It is the length of the array of limbs that the
runtime reads (`ViewC.wl`). `FnC2 lim f P bd op`: on `a` and `b` with `P a b`, `f` returns `op a b` and takes at most
`bd a b` bytes of the credit. All the bounds `addB` … `dmB` are upper bounds: a run can take less.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.RcMain.Free (CntObj cntRep)

/-- The number of 64-bit words of `n`; 1 for 0. -/
def wl (n : Nat) : Nat := n.log2 / 64 + 1

theorem wl_pos (n : Nat) : 1 ≤ wl n := by unfold wl; omega

theorem wl_le {n k : Nat} (hk : 1 ≤ k) (h : n < 2 ^ (64 * k)) : wl n ≤ k := by
  unfold wl
  by_cases h0 : n = 0
  · subst h0; simp; omega
  · have := (Nat.log2_lt h0).mpr h; omega

theorem wl_ge {n k : Nat} (h : 2 ^ (64 * k) ≤ n) : k + 1 ≤ wl n := by
  unfold wl
  have h0 : n ≠ 0 := by have := Nat.two_pow_pos (64 * k); omega
  have := (Nat.le_log2 h0).mpr h
  omega

theorem lt_wl (n : Nat) : n < 2 ^ (64 * wl n) := by
  unfold wl
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))

theorem wl_mono {a b : Nat} (h : a ≤ b) : wl a ≤ wl b :=
  wl_le (wl_pos b) (Nat.lt_of_le_of_lt h (lt_wl b))

theorem wl_norm {ls : List Nat} (h : Norm ls) (h0 : ls ≠ []) : wl (lval ls) = ls.length := by
  have hp : 0 < ls.length := List.length_pos_iff.mpr h0
  have h1 := wl_le hp (lval_lt h.1)
  have h2 := wl_ge (lval_ge h h0)
  omega

theorem viewC_wl {m : MemoryState} {a : Nat} {ls : List Nat} (h : ViewC m a ls) : ls.length = wl (lval ls) := by
  have hp := h.length_pos
  rcases h with ⟨n, h1, -, rfl⟩ | ⟨d, -, h, -⟩
  · rw [lval_singleton]
    have := wl_le (n := n) (k := 1) (by decide) (by omega)
    have := wl_pos n
    simp only [List.length_cons, List.length_nil]; omega
  · exact (wl_norm h (List.length_pos_iff.mp hp)).symm

theorem viewC_big {m : MemoryState} {a : Nat} {ls : List Nat} (h : ViewC m a ls) (h1 : ls.length ≠ 1) :
    ¬ lval ls < 2 ^ 64 := fun h2 => by
  have := wl_le (n := lval ls) (k := 1) (by decide) h2
  have := viewC_wl h
  have := h.length_pos
  omega

/-- A function of two numbers whose result is a new number, under `P`. It takes at most `bd` bytes. -/
def FnC2 (lim : Nat) (f : Ext) (P : Nat → Nat → Prop) (bd op : Nat → Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → Room lim (bd a b + c) m → x < 2 ^ 64 →
    y < 2 ^ 64 → NatObj cntRep m x a → NatObj cntRep m y b → P a b →
    OkOrFail (f #[argPtr x, argPtr y] m) (RetN lim c m (op a b))

theorem fnC2_of_views {lim : Nat} {f : Ext} {bd op : Nat → Nat → Nat}
    (h : ∀ (c : Nat) (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m →
      Room lim (bd (lval as) (lval bs) + c) m → x < 2 ^ 64 →
      y < 2 ^ 64 → ViewC m x as → ViewC m y bs → (x % 2 = 0 ∨ y % 2 = 0) →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetN lim c m (op (lval as) (lval bs)))) : FnC2 lim f Big2 bd op := by
  intro c m x y a b hinv hnla hroom hx hy ha hb hab
  have ex := natObj_parity ha
  have ey := natObj_parity hb
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  exact h c m _ _ as bs hinv hnla hroom hx hy va vb (by omega)

/-- The bytes that `lean_nat_big_add` allocates. -/
def addB (a b : Nat) : Nat := cell (8 * (max (wl a) (wl b) + 1)) + 48

/-- The bytes that `lean_nat_big_sub` allocates. -/
def subB (a b : Nat) : Nat := if wl a < wl b then 0 else cell (8 * wl a) + 48

/-- The bytes of the scratch array of the product that `mulAlg cut fcut` chooses. -/
def scrB (cut fcut n k : Nat) : Nat :=
  match mulAlg cut fcut n k with
  | .base => 0
  | .kara => cell (8 * MulAlg.scratch n k .kara)
  | .fft => cell (8 * MulAlg.scratch n k .fft)

/-- The bytes that `pg_limbs_mul` allocates for arrays of `n` and `k` words, with the scratch, which is freed. The
    function stops when the product array has `2^60` words or more. No run has the memory `2^64` (`Room.absurd`). -/
def limbsB (n k : Nat) : Nat :=
  if n + k + 1 < 2 ^ 60 then cell (8 * (n + k + 1)) + 48 + scrB karaCut fftCut n k else 2 ^ 64

/-- The bytes that `lean_nat_big_mul` allocates. -/
def mulB (a b : Nat) : Nat := 32 + limbsB (wl a) (wl b)

/-- The bytes that `lean_nat_overflow_mul` allocates. -/
def ovfB : Nat := 32 + limbsB 1 1

/-- The bytes that `lean_nat_shiftl` allocates. The function stops for a shift of `2^64` or more, and for a result of
    `2^60` words or more. -/
def shiftB (a s : Nat) : Nat :=
  if a = 0 then 0
  else if s < 2 ^ 64 ∧ s / 64 + wl a < 2 ^ 60 then cell (8 * (s / 64 + wl a + 1)) + 48 else 2 ^ 64

/-- The bytes that `lean_nat_big_shiftr` allocates: nothing when all limbs are shifted out. The function stops for a
    shift of `2^64` or more of a number of `2^58` words or more. -/
def shrB (a s : Nat) : Nat :=
  if s < 2 ^ 64 then (if s / 64 < wl a then cell (8 * (wl a - s / 64 + 1)) + 48 else 0)
  else if wl a < 2 ^ 58 then 0 else 2 ^ 64

/-- The bytes that the entry points of the table `BitOp` allocate. -/
def bitB (a b : Nat) : Nat := cell (8 * max (wl a) (wl b)) + 48

/-- The bytes of the products of the loop of `lean_nat_pow`, for at most `k` steps: result so far `r`, square `b`,
    exponent `e`. -/
def powStepB : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, r, b, e =>
    if e = 0 then 0
    else (if e % 2 = 0 then 0 else mulB r b) +
      (if e / 2 = 0 then 0 else mulB b b + powStepB k (if e % 2 = 0 then r else r * b) (b * b) (e / 2))

/-- The bytes that `lean_nat_pow` allocates. The function stops for an exponent of `2^64` or more, unless the base is 0 or
    1. -/
def powB (a e : Nat) : Nat := if e < 2 ^ 64 then powStepB 64 1 a e else if a < 2 then 0 else 2 ^ 64

/-- The bytes that `lean_nat_big_div` (`w = true`) and `lean_nat_big_mod` allocate. Nothing for the divisor 0 and for
    a dividend with fewer words. The functions stop for a dividend of `2^58` words or more. -/
def dmB (w : Bool) (a b : Nat) : Nat :=
  if b = 0 then 0
  else if wl b = 1 then cell (8 * (wl a + 1)) + 48
  else if wl a < wl b then 0
  else if wl a < 2 ^ 58 then
    cell (8 * (wl b + 1 + (wl b + 3) + (wl a + 2) + (wl a + 2 - wl b))) +
      (cell (8 * if w then wl a + 2 - wl b else wl b) + 48)
  else 2 ^ 64

/-- The bytes of the remainders of the loop of `lean_nat_gcd`, for at most `k` steps. Two boxes are handled without an
    allocation. -/
def gcdStepB : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, a, b => if b = 0 ∨ (a < 2 ^ 63 ∧ b < 2 ^ 63) then 0 else dmB false a b + gcdStepB k b (a % b)

/-- The bytes that `lean_nat_gcd` allocates: nothing for two boxes; otherwise the sum, the copy, and the loop. -/
def gcdB (a b : Nat) : Nat :=
  if a < 2 ^ 63 ∧ b < 2 ^ 63 then 0 else addB a b + (shiftB b 0 + gcdStepB b (a + b) b)

/-- The bytes that `lean_nat_log2` allocates: nothing. The function stops for a number of `2^57` words or more, whose
    logarithm need not fit in a box. -/
def log2B (a : Nat) : Nat := if wl a < 2 ^ 57 then 0 else 2 ^ 64

/-- A function of one number whose result is a box, and which changes no memory. -/
def BoxC1 (lim : Nat) (f : Ext) (bd op : Nat → Nat) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (x a : Nat), HeapInv m → NLA m → Room lim (bd a + c) m → x < 2 ^ 64 →
    NatObj cntRep m x a →
    OkOrFail (f #[argPtr x] m) fun r => r = (m, #[argPtr (boxWord (op a))]) ∧ op a < 2 ^ 63

theorem fnC2_of_views_all{lim : Nat} {f : Ext} {bd op : Nat → Nat → Nat}
    (h : ∀ (c : Nat) (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m →
      Room lim (bd (lval as) (lval bs) + c) m → x < 2 ^ 64 → y < 2 ^ 64 → ViewC m x as → ViewC m y bs →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetN lim c m (op (lval as) (lval bs)))) :
    FnC2 lim f (fun _ _ => True) bd op := by
  intro c m x y a b hinv hnla hroom hx hy ha hb _
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  exact h c m _ _ as bs hinv hnla hroom hx hy va vb

end PureVeir.Proof.RcRet
