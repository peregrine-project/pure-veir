module

public import PureVeir.Proof.Mpn.FftModP
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The product by three primes as a function

`pg_fft_whole(rp, up, un, vp, vn, sp)` writes the `un + vn` words of the product (`WholeSpec`), with `fftScratch un vn` words of scratch:
the 31 roots, the table and the transform of the second operand, which the three primes use in turn, and three arrays of coefficients.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## The number of layers -/

def lgEntry : MBlock :=
  { label := "entry", args := [("i", .i 64)], ops := #[.const "n" (.i 64) 32, .const "o" (.i 64) 2, .const "z" (.i 64) 0],
    term := .br "head" [("z", .i 64), ("o", .i 64), ("z", .i 64)] }
def lgBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c1" (.i 64) 1, .binop "i1" "add" (.i 64) "i" "c1", .icmp "e" 6 (.i 64) "t" "i1",
      .cast "x" "zext" (.i 1) (.i 64) "e", .binop "k1" "add" (.i 64) "k" "x", .binop "t1" "add" (.i 64) "t" "t",
      .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("t1", .i 64), ("k1", .i 64)] }
def lgDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("k", .i 64) }

def lgName : String := "pg_fft_lg"
/-- `pg_fft_lg(i) = log2 i`, for `i < 2^32`. -/
def lgFn : MFunc := { name := lgName, params := [.i 64], ret := .i 64, blocks := [lgEntry, headX ["t", "k"], lgBody, lgDone] }

/-- The contract of `pg_fft_lg`. -/
def LgSpec (tot : Bool) (g : Ext) : Prop := ∀ i, i < 2 ^ 32 → Gives tot g #[argWord i] i.log2

theorem lgFn_spec (G : Nat) : LgSpec tot (runFn tot T call G lgFn) := by
  intro i hi M hnla
  refine Safe.func (rest := [headX ["t", "k"], lgBody, lgDone]) rfl rfl (P := fun r => r = (M, #[argWord i.log2])) ?_ G
  refine Safe.step ?_
  simp only [lgEntry]
  refine op_const (v := 32) (op_const (v := 2) (op_const (v := 0) (op_nil ?_)))
  simp only [Exits]
  have hl : i.log2 < 32 := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · decide
    · exact (Nat.log2_lt (by omega)).mpr hi
  refine forX_enters (bd := lgBody) (xs := ["t", "k"]) (ys := ["t1", "k1"]) (n := 32) (K := [("n", argWord 32), ("i", argWord i)])
    (D := fun j vs m' => vs = [argWord (2 ^ (j + 1)), argWord (min j i.log2)] ∧ m' = enter M)
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by decide) (by simp) ?_ ?_ (zs := ["o", "z"]) (vs := [argWord 2, argWord 0])
    (by look []) rfl rfl ⟨by look [], by look [], trivial⟩ ⟨by look [], by look [], trivial⟩ ⟨by simp, rfl⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, rfl⟩
    obtain ⟨rn, ri, -⟩ := id hK
    obtain ⟨rt, rk, -⟩ := hX
    dsimp only at rn ri rt rk
    have hs : 2 ^ (j + 1) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : min (j + 1) i.log2 = min j i.log2 + (if 2 ^ (j + 1) < i + 1 then 1 else 0) := by
      rcases Nat.lt_or_ge j i.log2 with h | h
      · have h0 : i ≠ 0 := by rintro rfl; exact absurd h (by simp)
        have h1 := Nat.log2_self_le h0
        have h2 : 2 ^ (j + 1) ≤ 2 ^ i.log2 := Nat.pow_le_pow_right (by decide) h
        rw [ite_eq_left (by omega)]; omega
      · have h2 := Nat.lt_log2_self (n := i)
        have h3 : 2 ^ (i.log2 + 1) ≤ 2 ^ (j + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [ite_eq_right (by omega)]; omega
    have ht : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) := by rw [Nat.pow_succ]; omega
    rw [hstep, ht]
    generalize 2 ^ (j + 1) = t at rt hs
    generalize min j i.log2 = k at rk
    simp only [lgBody]
    refine op_const (v := 1) (op_add (x := i) (y := 1) (by look [ri]) (by look []) ?_)
    refine op_lt (x := t) (y := i + 1) (by look [rt]) (by look []) (by omega) (by omega) ?_
    refine op_add (x := k) (by look [rk]) (by look []) (op_add (x := t) (y := t) (by look [rt]) (by look [rt]) ?_)
    exact op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [],
      [argWord (t + t), argWord (k + if t < i + 1 then 1 else 0)], rfl, ⟨by look [], by look [], trivial⟩, rfl, rfl⟩)
  · rintro vs regs m' - rj hK hX ⟨rfl, rfl⟩
    obtain ⟨-, rk, -⟩ := hX
    simp only [Enters, show blockOf lgFn.blocks "done" = some lgDone from rfl, lgDone, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step (.ok ⟨argWord (min 32 i.log2), rk, ?_⟩)
    rw [Nat.min_eq_right (by omega)]
    exact return_self hnla _

/-! ## The value -/

theorem fftK_spec {un vn : Nat} (h4 : 4 ≤ un + vn) (h0 : 0 < un) (h0' : 0 < vn) (hl : un + vn ≤ 2 ^ 32 + 1) :
    2 ≤ fftK un vn ∧ fftK un vn ≤ 32 ∧ un + vn ≤ 2 ^ fftK un vn + 1 ∧ un ≤ 2 ^ fftK un vn ∧ vn ≤ 2 ^ fftK un vn := by
  unfold fftK
  have h1 : (un + vn - 2).log2 < 32 := (Nat.log2_lt (by omega)).mpr (by omega)
  have h2 : un + vn - 2 < 2 ^ ((un + vn - 2).log2 + 1) := Nat.lt_log2_self
  have h3 : 1 ≤ (un + vn - 2).log2 := (Nat.le_log2 (by omega)).mpr (by omega)
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

/-- The words of the last loop on the coefficients modulo the three primes. -/
theorem carries_conv {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) (hu0 : us ≠ []) (hv0 : vs ≠ [])
    (hl : us.length + vs.length ≤ 2 ^ 32 + 1) :
    let C := fun p => (List.range (us.length + vs.length - 1)).map fun j => convN us.length (us.getD · 0) (vs.getD · 0) j % p
    carries (C P1.p) (C P2.p) (C P3.p) 0 0 0 = toWords (us.length + vs.length) (lval us * lval vs) := by
  intro C
  rw [← fftMul_spec 0 us vs hu hv hu0 hv0 hl]
  have l1 := List.length_pos_iff.mpr hu0
  have l2 := List.length_pos_iff.mpr hv0
  obtain ⟨k1, k2, k3⟩ := layers_spec (len := us.length + vs.length - 1) (by omega)
  have hP : ∀ {f : Prime}, PrimeOk f → _ := fun hf => convP_spec hf (B := 0) (len := us.length + vs.length - 1) hu hv k1 k2
    (by omega) (by omega) (by omega) k3
  unfold fftMul
  dsimp only
  rw [hP P1_ok, hP P2_ok, hP P3_ok]

/-! ## The function -/

/-- The four constants of a modulus to `p`, `g`, `d`, `v`, and the call for it. -/
def whConv (f : Prime) (p g d v r x : String) : List MOp :=
  [.const p (.i 64) f.p, .const g (.i 64) f.g, .const d (.i 64) f.d, .const v (.i 64) f.pinv,
    .call r (.i 64) convName [("sp", .ptr), (x, .ptr), ("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64), ("m", .i 64), ("L", .i 64),
      ("h", .i 64), ("s", .i 64), ("b", .i 64), (p, .i 64), (g, .i 64), (d, .i 64), (v, .i 64)]]

/-- `L = k - 1`, `m = 2^k`, `h = k / 2`, `s = 2^(k mod 2)`, `b = 4^h`, and the three arrays. -/
def whSizes : List MOp :=
  [.const "c1" (.i 64) 1, .const "c2" (.i 64) 2, .binop "n" "add" (.i 64) "un" "vn", .binop "n2" "sub" (.i 64) "n" "c2",
    .binop "n1" "sub" (.i 64) "n" "c1", .call "L" (.i 64) lgName [("n2", .i 64)], .call "m2" (.i 64) topName [("n2", .i 64)],
    .binop "m" "mul" (.i 64) "c2" "m2", .binop "k" "add" (.i 64) "L" "c1", .binop "h" "udiv" (.i 64) "k" "c2",
    .binop "h2" "mul" (.i 64) "c2" "h", .binop "e" "sub" (.i 64) "k" "h2", .binop "s" "add" (.i 64) "e" "c1",
    .binop "b" "udiv" (.i 64) "m" "s", .const "c8" (.i 64) 8, .binop "om" "mul" (.i 64) "c8" "m", .const "e0" (.i 64) 248,
    .binop "o2" "mul" (.i 64) "c2" "om", .binop "oy" "add" (.i 64) "e0" "o2", .gepDyn "x1" "sp" "oy", .gepDyn "x2" "x1" "om",
    .gepDyn "x3" "x2" "om"]

def whEntry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64), ("sp", .ptr)],
    ops := (whSizes ++ (whConv P1 "pa" "ga" "da" "va" "ra" "x1" ++ (whConv P2 "pb" "gb" "db" "vb" "rb" "x2" ++
      (whConv P3 "pc" "gc" "dc" "vc" "rc" "x3" ++
        [.call "rd" (.i 64) carryName [("rp", .ptr), ("x1", .ptr), ("x2", .ptr), ("x3", .ptr), ("n1", .i 64)]]))) : List MOp).toArray,
    term := .ret ("un", .i 64) }

def wholeName : String := "pg_fft_whole"
/-- `pg_fft_whole(rp, up, un, vp, vn, sp)`. -/
def wholeFn : MFunc :=
  { name := wholeName, params := [.ptr, .ptr, .i 64, .ptr, .i 64, .ptr], ret := .i 64, blocks := [whEntry] }

structure WholeCalls (tot : Bool) (call : CallOracle) : Prop where
  lg : LgSpec tot (call (sym lgName))
  top : TopSpec tot (call (sym topName))
  conv : ∀ f, PrimeOk f → ConvSpec tot f (call (sym convName))
  carry : CarrySpec tot (call (sym carryName))

/-- **The contract of `pg_fft_whole`.** -/
def WholeSpec (tot : Bool) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (rp up vp sp un vn u v : Nat), HeapInv m → NLA m → 4 ≤ un + vn → 0 < un → 0 < vn → un + vn ≤ 2 ^ 32 + 1 →
    u < 2 ^ (64 * un) → v < 2 ^ (64 * vn) → WordsAt m up (toWords un u) → WordsAt m vp (toWords vn v) → LiveHolds m rp (8 * (un + vn)) →
    LiveHolds m sp (8 * fftScratch un vn) → Apart rp (8 * (un + vn)) up (8 * un) → Apart rp (8 * (un + vn)) vp (8 * vn) →
    Apart sp (8 * fftScratch un vn) up (8 * un) → Apart sp (8 * fftScratch un vn) vp (8 * vn) →
    Apart rp (8 * (un + vn)) sp (8 * fftScratch un vn) →
    Runs tot (g #[argPtr rp, argPtr up, argWord un, argPtr vp, argWord vn, argPtr sp] m) fun r =>
      r.2 = #[argWord un] ∧ WritesD m r.1 rp (8 * (un + vn)) sp (8 * fftScratch un vn) ∧
        WordsAt r.1 rp (toWords (un + vn) (u * v))

/-- The registers that stay after `whSizes`. -/
def whK (rp up vp sp un vn k M : Nat) : List (String × RuntimeValue) :=
  [("rp", argPtr rp), ("up", argPtr up), ("un", argWord un), ("vp", argPtr vp), ("vn", argWord vn), ("sp", argPtr sp), ("n1", argWord (un + vn - 1)),
    ("L", argWord (k - 1)), ("m", argWord M), ("h", argWord (k / 2)), ("s", argWord (2 ^ (k % 2))), ("b", argWord (4 ^ (k / 2))),
    ("x1", argPtr (sp + 8 * (31 + 2 * M))), ("x2", argPtr (sp + 8 * (31 + 3 * M))), ("x3", argPtr (sp + 8 * (31 + 4 * M)))]

theorem size_eq (k : Nat) : 2 ^ (k % 2) = k - 2 * (k / 2) + 1 ∧ 2 ^ k / 2 ^ (k % 2) = 4 ^ (k / 2) := by
  constructor
  · rcases Nat.mod_two_eq_zero_or_one k with h | h
    · rw [h, Nat.pow_zero]; omega
    · rw [h, Nat.pow_one]; omega
  · conv => lhs; rw [← Nat.mod_add_div k 2, Nat.pow_add]
    rw [four_pow]
    simp only [Nat.add_mul_mod_self_left, Nat.mod_mod]
    exact Nat.mul_div_cancel_left _ (Nat.pow_pos (by decide))

theorem wh_sizes (hC : WholeCalls tot call) {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}
    {rp up vp sp un vn : Nat} (hN : NLA m) (h4 : 4 ≤ un + vn) (h0 : 0 < un) (h0' : 0 < vn) (hl : un + vn ≤ 2 ^ 32 + 1)
    (hK : Keep [("rp", argPtr rp), ("up", argPtr up), ("un", argWord un), ("vp", argPtr vp), ("vn", argWord vn), ("sp", argPtr sp)] regs)
    (h : ∀ regs' : Regs, Keep (whK rp up vp sp un vn (fftK un vn) (2 ^ fftK un vn)) regs' → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (whSizes ++ os) (regs, m)) R := by
  obtain ⟨k2, k32, -⟩ := fftK_spec h4 h0 h0' hl
  have ek : (un + vn - 2).log2 + 1 = fftK un vn := rfl
  have eM : 2 * 2 ^ (un + vn - 2).log2 = 2 ^ fftK un vn := by rw [← ek, Nat.pow_succ, Nat.mul_comm]
  have eL : (un + vn - 2).log2 = fftK un vn - 1 := by omega
  have h1 := hC.lg (un + vn - 2) (by omega)
  have h2 := hC.top (un + vn - 2) (by omega)
  rw [eL] at h1
  generalize 2 ^ (un + vn - 2).log2 = m2 at h2 eM
  have hM : 2 ^ fftK un vn ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) k32
  clear eL ek
  generalize fftK un vn = k at *
  obtain ⟨e1, e2⟩ := size_eq k
  simp only [whK] at h
  have hs1 : 2 ^ (k % 2) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hs0 : 0 < 2 ^ (k % 2) := Nat.pow_pos (by decide)
  generalize 2 ^ (k % 2) = s at *
  generalize 2 ^ k = M at *
  generalize 4 ^ (k / 2) = b at *
  obtain ⟨r1, r2, r3, r4, r5, r6, -⟩ := hK
  dsimp only at r1 r2 r3 r4 r5 r6
  simp only [whSizes, List.cons_append, List.nil_append]
  refine op_const (v := 1) (op_const (v := 2) (op_add (x := un) (y := vn) (by look [r3]) (by look [r5]) ?_))
  refine op_sub (x := un + vn) (y := 2) (by look []) (by look []) (by omega) (by omega) ?_
  refine op_sub (x := un + vn) (y := 1) (by look []) (by look []) (by omega) (by omega) ?_
  refine call_gives [argWord (un + vn - 2)] (by run_ops []) hN h1 (call_gives [argWord (un + vn - 2)] (by run_ops []) hN h2 ?_)
  refine op_mul (x := 2) (y := m2) (by look []) (by look []) ?_
  rw [eM]
  refine op_add (x := k - 1) (y := 1) (by look []) (by look []) ?_
  rw [show k - 1 + 1 = k by omega]
  refine op_udiv (x := k) (y := 2) (by look []) (by look []) (by omega) (by decide) (by decide) ?_
  refine op_mul (x := 2) (y := k / 2) (by look []) (by look []) (op_sub (x := k) (y := 2 * (k / 2)) (by look []) (by look []) (by omega) (by omega) ?_)
  refine op_add (x := k - 2 * (k / 2)) (y := 1) (by look []) (by look []) ?_
  rw [← e1]
  refine op_udiv (x := M) (y := s) (by look []) (by look []) (by omega) hs0 hs1 ?_
  rw [e2]
  refine op_const (v := 8) (op_mul (x := 8) (y := M) (by look []) (by look []) (op_const (v := 248) ?_))
  refine op_mul (x := 2) (y := 8 * M) (by look []) (by look []) (op_add (x := 248) (y := 2 * (8 * M)) (by look []) (by look []) ?_)
  refine op_gep (p := sp) (x := 248 + 2 * (8 * M)) (by look [r6]) (by look []) ?_
  rw [show sp + (248 + 2 * (8 * M)) = sp + 8 * (31 + 2 * M) by omega]
  refine op_gep (p := sp + 8 * (31 + 2 * M)) (x := 8 * M) (by look []) (by look []) ?_
  rw [show sp + 8 * (31 + 2 * M) + 8 * M = sp + 8 * (31 + 3 * M) by omega]
  refine op_gep (p := sp + 8 * (31 + 3 * M)) (x := 8 * M) (by look []) (by look []) ?_
  rw [show sp + 8 * (31 + 3 * M) + 8 * M = sp + 8 * (31 + 4 * M) by omega]
  exact h _ ⟨by look [r1], by look [r2], by look [r3], by look [r4], by look [r5], by look [r6], by look [], by look [], by look [], by look [],
    by look [], by look [], by look [], by look [], by look [], trivial⟩

/-- The call for one prime. -/
theorem wh_conv {f : Prime} (hf : PrimeOk f) (hc : ConvSpec tot f (call (sym convName))) {p g d v r x : String} {os : List MOp} {regs : Regs}
    {m : MemoryState} {R : Regs × MemoryState → Prop} {rp up vp sp un vn k M xp : Nat} {us vs : List Nat} (hinv : HeapInv m) (hN : NLA m)
    (h2 : 2 ≤ k) (h32 : k ≤ 32) (hM : M = 2 ^ k) (lu : us.length = un) (lv : vs.length = vn) (hu : un ≤ M) (hv : vn ≤ M) (huv : un + vn ≤ M + 1)
    (wu : WordsAt m up us) (wv : WordsAt m vp vs) (hs : LiveHolds m sp (8 * (31 + 2 * M))) (hx : LiveHolds m xp (8 * M))
    (a1 : Apart sp (8 * (31 + 2 * M)) xp (8 * M)) (a2 : Apart sp (8 * (31 + 2 * M)) up (8 * un)) (a3 : Apart sp (8 * (31 + 2 * M)) vp (8 * vn))
    (a4 : Apart xp (8 * M) up (8 * un)) (a5 : Apart xp (8 * M) vp (8 * vn)) (hK : Keep (whK rp up vp sp un vn k M) regs)
    (hx' : (x, argPtr xp) ∈ whK rp up vp sp un vn k M)
    (n1 : [p, g, d, v, r].Nodup) (n2 : ((whK rp up vp sp un vn k M).all fun y => ![p, g, d, v, r].contains y.1) = true)
    (h : ∀ (regs' : Regs) (m' : MemoryState) (zs : List Nat), Keep (whK rp up vp sp un vn k M) regs' →
      WritesD m m' sp (8 * (31 + 2 * M)) xp (8 * M) → zs.length = M → WordsAt m' xp zs →
      (∀ len, len ≤ M → zs.take len = (List.range len).map fun j => convN un (us.getD · 0) (vs.getD · 0) j % f.p) →
      Runs tot (execOps T call os (regs', m')) R) :
    Runs tot (execOps T call (whConv f p g d v r x ++ os) (regs, m)) R := by
  subst hM
  have hc := hc m sp xp up vp un vn k us vs hinv hN h2 h32 lu lv hu hv huv wu wv hs hx a1 a2 a3 a4 a5
  simp only [whConv, List.cons_append, List.nil_append]
  refine op_const (v := f.p) (op_const (v := f.g) (op_const (v := f.d) (op_const (v := f.pinv) ?_)))
  have keepAll : ∀ w : RuntimeValue, Keep (whK rp up vp sp un vn k (2 ^ k)) (((((regs.set p (argWord f.p)).set g (argWord f.g)).set d
      (argWord f.d)).set v (argWord f.pinv)).set r w) := fun w =>
    (((((hK.set (all_ne n2 (by simp))).set (all_ne n2 (by simp))).set (all_ne n2 (by simp))).set (all_ne n2 (by simp))).set
      (all_ne n2 (by simp)))
  have hK4 : Keep (whK rp up vp sp un vn k (2 ^ k)) ((((regs.set p (argWord f.p)).set g (argWord f.g)).set d (argWord f.d)).set v
      (argWord f.pinv)) := ((((hK.set (all_ne n2 (by simp))).set (all_ne n2 (by simp))).set (all_ne n2 (by simp))).set (all_ne n2 (by simp)))
  have rx := hK4.get _ hx'
  obtain ⟨-, r2, r3, r4, r5, r6, -, r8, r9, r10, r11, r12, -⟩ := hK4
  dsimp only at rx r2 r3 r4 r5 r6 r8 r9 r10 r11 r12
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at n1
  refine runs_call [argPtr sp, argPtr xp, argPtr up, argWord un, argPtr vp, argWord vn, argWord (2 ^ k), argWord (k - 1), argWord (k / 2),
        argWord (2 ^ (k % 2)), argWord (4 ^ (k / 2)), argWord f.p, argWord f.g, argWord f.d, argWord f.pinv]
    (by simp only [List.mapM_cons, List.mapM_nil, rx, r2, r3, r4, r5, r6, r8, r9, r10, r11, r12, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def]
        simp [Regs.set, n1]) hc ?_
  rintro m' rs ⟨⟨w, rfl⟩, H, zs, lz, wz, hz⟩
  exact ⟨argWord w, rfl, h _ m' zs (keepAll _) H lz wz hz⟩

theorem wholeFn_spec (hC : WholeCalls tot call) (G : Nat) : WholeSpec tot (runFn tot T call G wholeFn) := by
  intro m rp up vp sp un vn u v hinv hnla h4 h0 h0' hl hu hv wu wv hr hs a1 a2 a3 a4 a5
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hN0 := hnla.depth_succ
  have wu : WordsAt (enter m) up (toWords un u) := wu
  have wv : WordsAt (enter m) vp (toWords vn v) := wv
  have hs : LiveHolds (enter m) sp (8 * fftScratch un vn) := hs
  have hr : LiveHolds (enter m) rp (8 * (un + vn)) := hr
  obtain ⟨k2, k32, b1, b2, b3⟩ := fftK_spec h4 h0 h0' hl
  have hval := carries_conv (limbs_toWords un u) (limbs_toWords vn v) (List.ne_nil_of_length_pos (by rwa [toWords_length]))
    (List.ne_nil_of_length_pos (by rwa [toWords_length])) (by rwa [toWords_length, toWords_length])
  rw [toWords_length, toWords_length, lval_toWords_of_lt hu, lval_toWords_of_lt hv] at hval
  have lu := toWords_length un u
  have lv := toWords_length vn v
  unfold fftScratch at *
  refine Safe.func (rest := []) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [whEntry, List.toList_toArray]
  refine wh_sizes hC hN0 h4 h0 h0' hl ⟨by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩ fun regs1 K1 => ?_
  generalize fftK un vn = k at *
  generalize hM : 2 ^ k = M at *
  have hM := hM.symm
  generalize toWords un u = us at *
  generalize toWords vn v = vs at *
  unfold Apart at a1 a2 a3 a4 a5
  have h64 := hs.lt
  have s0 := hs.sub (a' := sp) (n' := 8 * (31 + 2 * M)) (Nat.le_refl _) (by omega)
  have s1 := hs.sub (a' := sp + 8 * (31 + 2 * M)) (n' := 8 * M) (by omega) (by omega)
  have s2 := hs.sub (a' := sp + 8 * (31 + 3 * M)) (n' := 8 * M) (by omega) (by omega)
  have s3 := hs.sub (a' := sp + 8 * (31 + 4 * M)) (n' := 8 * M) (by omega) (by omega)
  refine wh_conv P1_ok (hC.conv P1 P1_ok) hinv' hN0 k2 k32 hM lu lv b2 b3 b1 wu wv s0 s1 (by unfold Apart; omega) (by unfold Apart; omega)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) K1 (by simp [whK]) (by decide) rfl
    fun regs2 m1 z1 K2 W1 l1 w1 q1 => ?_
  have H1 : WritesD (enter m) m1 rp (8 * (un + vn)) sp (8 * (31 + 5 * M)) := W1.widen (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩)
  refine wh_conv P2_ok (hC.conv P2 P2_ok) (H1.heapInv hinv') (H1.nla hN0) k2 k32 hM lu lv b2 b3 b1
    (W1.wordsAt wu (by unfold Apart; omega) (by unfold Apart; omega)) (W1.wordsAt wv (by unfold Apart; omega) (by unfold Apart; omega))
    (H1.live s0) (H1.live s2) (by unfold Apart; omega) (by unfold Apart; omega)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) K2 (by simp [whK]) (by decide) rfl
    fun regs3 m2 z2 K3 W2 l2 w2 q2 => ?_
  have wu2 := W2.wordsAt (W1.wordsAt wu (by unfold Apart; omega) (by unfold Apart; omega)) (by unfold Apart; omega) (by unfold Apart; omega)
  have wv2 := W2.wordsAt (W1.wordsAt wv (by unfold Apart; omega) (by unfold Apart; omega)) (by unfold Apart; omega) (by unfold Apart; omega)
  have H2 := H1.trans (W2.widen (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
  have w1 := W2.wordsAt w1 (by unfold Apart; omega) (by unfold Apart; omega)
  clear W1 W2
  refine wh_conv P3_ok (hC.conv P3 P3_ok) (H2.heapInv hinv') (H2.nla hN0) k2 k32 hM lu lv b2 b3 b1
    wu2 wv2 (H2.live s0) (H2.live s3) (by unfold Apart; omega) (by unfold Apart; omega)
    (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) K3 (by simp [whK]) (by decide) rfl
    fun regs4 m3 z3 K4 W3 l3 w3 q3 => ?_
  have H3 := H2.trans (W3.widen (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
  have w1 := W3.wordsAt w1 (by unfold Apart; omega) (by unfold Apart; omega)
  have w2 := W3.wordsAt w2 (by unfold Apart; omega) (by unfold Apart; omega)
  clear W3 wu2 wv2
  have t1 := w1.take (un + vn - 1)
  have t2 := w2.take (un + vn - 1)
  have t3 := w3.take (un + vn - 1)
  obtain ⟨g1, -, g3, -, -, -, g7, -, -, -, -, -, x1, x2, x3, -⟩ := K4
  dsimp only at g1 g3 g7 x1 x2 x3
  have en : un + vn - 1 + 1 = un + vn := by omega
  refine call_fills [argPtr rp, argPtr (sp + 8 * (31 + 2 * M)), argPtr (sp + 8 * (31 + 3 * M)), argPtr (sp + 8 * (31 + 4 * M)),
      argWord (un + vn - 1)] (by run_ops [g1, g7, x1, x2, x3])
    (hC.carry m3 rp _ _ _ (un + vn - 1) _ _ _ (H3.heapInv hinv') (H3.nla hN0) (by rw [List.length_take]; omega)
      (by rw [List.length_take]; omega) (by rw [List.length_take]; omega) t1 t2 t3 (by rw [en]; exact H3.live hr) (by unfold Apart; omega)
      (by unfold Apart; omega) (by unfold Apart; omega)) fun m4 vr zs W4 lz w4 q4 => op_nil ⟨argWord un, by look [g3], ?_⟩
  rw [en] at W4
  have H4 := H3.trans (.fst W4 (Nat.le_refl _) (Nat.le_refl _))
  obtain ⟨r1, r2⟩ := H4.return hnla
  refine ⟨rfl, r1, r2 ?_⟩
  rw [q1 _ (by omega), q2 _ (by omega), q3 _ (by omega)] at q4
  rw [← hval, ← q4]
  exact w4

end PureVeir.Proof.Mpn.Fft
