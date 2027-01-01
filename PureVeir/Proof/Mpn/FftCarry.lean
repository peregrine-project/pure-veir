module

public import PureVeir.Proof.Mpn.FftAll
public import PureVeir.Proof.Mpn.FftCrt
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The scaling factor and the last loop

* `pg_fft_factor(n, p, d)` gives the factor `scale f k` for `n = 2^k`.
* `pg_fft_dig(x, y, p, w, q)` gives one digit of the Chinese remainder.
* `pg_fft_carry(rp, ap, bp, cp, n)` writes the `n + 1` words of `carries`, with sums of 128 bits.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## The scaling factor -/

def facEntry : MBlock :=
  { label := "entry", args := [("n", .i 64), ("p", .i 64), ("d", .i 64)],
    ops := #[.const "c1" (.i 64) 1, .binop "p1" "sub" (.i 64) "p" "c1", .binop "y" "udiv" (.i 64) "p1" "n", .binop "a" "sub" (.i 64) "p" "y",
      shoupOp' "q" "a", .binop "t" "mul" (.i 64) "q" "p", .const "o" (.i 64) 0, .binop "r" "sub" (.i 64) "o" "t"],
    term := .ret ("r", .i 64) }
where shoupOp' (r w : String) : MOp := .call r (.i 64) shoupName [(w, .i 64), ("p", .i 64), ("d", .i 64)]

def facName : String := "pg_fft_factor"
/-- `pg_fft_factor(n, p, d)`: `2^64 / n` modulo `p`, for `n = 2^k`. -/
def facFn : MFunc := { name := facName, params := [.i 64, .i 64, .i 64], ret := .i 64, blocks := [facEntry] }

/-- The contract of `pg_fft_factor`. -/
def FacSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ k, k ≤ 32 → Gives tot g #[argWord (2 ^ k), argWord f.p, argWord f.d] (scale f k).w

theorem facFn_spec {f : Prime} (hf : PrimeOk f) (hS : Scal tot call) (G : Nat) : FacSpec tot f (runFn tot T call G facFn) := by
  intro k hk M hnla
  have hlt := hf.lt
  have h6 := hf.six
  have hd := hf.dlt
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (scale f k).w])) ?_ G
  refine Safe.step ?_
  have e : (scale f k).w = wSub 0 (wMul (shoup f (f.p - (f.p - 1) / 2 ^ k)).q f.p) := shoup_w _ _
  rw [e]
  have hy : (f.p - 1) / 2 ^ k ≤ f.p - 1 := Nat.div_le_self _ _
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have h0 : 0 < 2 ^ k := Nat.pow_pos (by decide)
  simp only [facEntry, facEntry.shoupOp']
  refine op_const (v := 1) (op_sub (x := f.p) (y := 1) (by look []) (by look []) (by omega) (by omega) ?_)
  refine op_udiv (x := f.p - 1) (y := 2 ^ k) (by look []) (by look []) (by omega) h0 h2 ?_
  generalize (f.p - 1) / 2 ^ k = y at hy ⊢
  refine op_sub (x := f.p) (y := y) (by look []) (by look []) (by omega) (by omega) ?_
  refine call_shoup (f := f) (w := f.p - y) hS hnla.depth_succ (by look []) (by look []) (by look []) (by omega) hd ?_
  generalize (shoup f (f.p - y)).q = q
  refine op_mul (x := q) (y := f.p) (by look []) (by look []) (op_const (v := 0) ?_)
  rw [show argWord (q * f.p) = argWord (wMul q f.p) by unfold argWord; rw [ofNat_wMul]]
  refine op_wSub (x := 0) (y := wMul q f.p) (by look []) (by look []) (wMul_lt _ _) (op_nil ?_)
  exact ⟨argWord (wSub 0 (wMul q f.p)), by look [], return_self hnla _⟩

theorem scale_lt {f : Prime} (hf : PrimeOk f) {k : Nat} (hk : k ≤ 32) :
    (scale f k).w < f.p ∧ scale f k = ⟨(scale f k).w, (scale f k).w * 2 ^ 64 / f.p⟩ := by
  have hlt := hf.lt
  have h6 := hf.six
  have h1 : 2 ^ k ∣ f.p - 1 := Nat.dvd_trans (Nat.pow_dvd_pow 2 hk) hf.order
  have h3 : 0 < (f.p - 1) / 2 ^ k := Nat.div_pos (Nat.le_of_dvd (by omega) h1) (Nat.pow_pos (by decide))
  have e : (scale f k).w = wSub 0 (wMul (shoup f (f.p - (f.p - 1) / 2 ^ k)).q f.p) := shoup_w _ _
  have hn : f.p - (f.p - 1) / 2 ^ k < f.p := by omega
  have hw : (scale f k).w < f.p := by
    rw [e, shoup_eq hf hn]
    dsimp only
    generalize f.p - (f.p - 1) / 2 ^ k = a at hn
    have h5 := Nat.mod_add_div' (a * 2 ^ 64) f.p
    have h7 := Nat.mod_lt (a * 2 ^ 64) (show 0 < f.p by omega)
    have e5 : wSub 0 (wMul (a * 2 ^ 64 / f.p) f.p) = a * 2 ^ 64 % f.p := by
      unfold wSub wMul
      generalize a * 2 ^ 64 / f.p * f.p = u at h5
      generalize a * 2 ^ 64 % f.p = v at h5 h7
      omega
    rw [e5]; exact h7
  refine ⟨hw, ?_⟩
  rw [← shoup_eq hf hw, show (scale f k).w = _ from shoup_w _ _]
  rfl

/-! ## One digit -/

/-- `(x + p - y) w` modulo `p`, below `p`. -/
def dig (x y p : Nat) (t : Tw) : Nat := red (mulLazy (wSub (wAdd x p) y) t p) p

def digEntry : MBlock :=
  { label := "entry", args := [("x", .i 64), ("y", .i 64), ("p", .i 64), ("w", .i 64), ("q", .i 64)],
    ops := #[.binop "a" "add" (.i 64) "x" "p", .binop "b" "sub" (.i 64) "a" "y", mulOp "c" "b" "w" "q",
      .call "r" (.i 64) redName [("c", .i 64), ("p", .i 64)]],
    term := .ret ("r", .i 64) }
def digName : String := "pg_fft_dig"
/-- `pg_fft_dig(x, y, p, w, q)`. -/
def digFn : MFunc := { name := digName, params := [.i 64, .i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [digEntry] }

/-- The contract of `pg_fft_dig`. -/
def DigSpec (tot : Bool) (g : Ext) : Prop :=
  ∀ x y p (t : Tw), y < 2 ^ 64 → p < 2 ^ 64 → t.q < 2 ^ 64 →
    Gives tot g #[argWord x, argWord y, argWord p, argWord t.w, argWord t.q] (dig x y p t)

theorem dig_lt (x y p : Nat) (t : Tw) : dig x y p t < 2 ^ 64 := red_lt64 (mulLazy_lt64 _ _ _)

theorem digFn_spec (hS : Scal tot call) (G : Nat) : DigSpec tot (runFn tot T call G digFn) := by
  intro x y p t hy hp hq M hnla
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (dig x y p t)])) ?_ G
  refine Safe.step ?_
  simp only [digEntry, mulOp]
  refine op_wAdd (x := x) (y := p) (by look []) (by look []) (op_wSub (x := wAdd x p) (y := y) (by look []) (by look []) hy ?_)
  refine call_mul (t := t) (p := p) hS hnla.depth_succ (by look []) (by look []) (by look []) (by look []) (wSub_lt _ _) hq ?_
  refine call_red (y := p) hS hnla.depth_succ (by look []) (by look []) (mulLazy_lt64 _ _ _) hp (op_nil ?_)
  exact ⟨argWord (dig x y p t), by look [dig], return_self hnla _⟩

/-! ## Words of 128 bits -/

/-- A register of 128 bits. -/
def argWide (x : Nat) : RuntimeValue := .int 128 (.val (BitVec.ofNat 128 x))

theorem argWide_mod (x : Nat) : argWide (x % 2 ^ 128) = argWide x := by
  unfold argWide; congr 2; apply BitVec.eq_of_toNat_eq; simp

section
variable {r a b c s t : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}

theorem op_zext {x : Nat} (h1 : regs a = some (argWord x)) (hx : x < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWide x), m)) R) :
    Runs tot (execOps T call (.cast r "zext" (.i 64) (.i 128) a :: os) (regs, m)) R := by
  run_ops [h1, Nat.reduceLT, wide_zext hx]; exact h

theorem op_wideAdd {x y : Nat} (h1 : regs a = some (argWide x)) (h2 : regs b = some (argWide y))
    (h : Runs tot (execOps T call os (regs.set r (argWide ((x + y) % 2 ^ 128)), m)) R) :
    Runs tot (execOps T call (.binop r "add" (.i 128) a b :: os) (regs, m)) R := by
  rw [argWide_mod] at h
  unfold argWide at h1 h2
  run_ops [h1, h2, wide_add]; exact h

theorem op_wideMul {x y : Nat} (h1 : regs a = some (argWide x)) (h2 : regs b = some (argWide y))
    (h : Runs tot (execOps T call os (regs.set r (argWide ((x * y) % 2 ^ 128)), m)) R) :
    Runs tot (execOps T call (.binop r "mul" (.i 128) a b :: os) (regs, m)) R := by
  rw [argWide_mod] at h
  unfold argWide at h1 h2
  run_ops [h1, h2, wide_mul]; exact h

/-- The low word. -/
theorem op_lo {x : Nat} (h1 : regs a = some (argWide x))
    (h : Runs tot (execOps T call os (regs.set r (argWord (x % 2 ^ 64)), m)) R) :
    Runs tot (execOps T call (.cast r "trunc" (.i 128) (.i 64) a :: os) (regs, m)) R := by
  unfold argWide at h1
  run_ops [h1, Nat.reduceLT, wide_trunc]
  rwa [show argWord (x % 2 ^ 64) = argWord x by unfold argWord; congr 2; apply BitVec.eq_of_toNat_eq; simp] at h

/-- The high word; `c` holds 64. -/
theorem op_hi {x : Nat} (h1 : regs a = some (argWide x)) (h2 : regs c = some (argWide 64)) (hx : x < 2 ^ 128)
    (h : Runs tot (execOps T call os ((regs.set s (argWide (x / 2 ^ 64))).set r (argWord (x / 2 ^ 64)), m)) R) :
    Runs tot (execOps T call (.binop s "lshr" (.i 128) a c :: .cast r "trunc" (.i 128) (.i 64) s :: os) (regs, m)) R := by
  unfold argWide at h1 h2
  run_ops [h1, h2, Nat.reduceLT, wide_hi, wide_trunc, Nat.mod_eq_of_lt hx]
  exact h

theorem op_constWide {v : Nat} (h : Runs tot (execOps T call os (regs.set r (argWide v), m)) R) :
    Runs tot (execOps T call (.const r (.i 128) v :: os) (regs, m)) R := by
  run_ops []; exact h
end

/-! ## The last loop -/

/-- The three digits: `r1`, `k2`, `k3`. -/
def cyDigits : List MOp :=
  [.const "p2" (.i 64) P2.p, .const "p3" (.i 64) P3.p, .const "wa" (.i 64) I12.w, .const "qa" (.i 64) I12.q, .const "wb" (.i 64) I13.w,
    .const "qb" (.i 64) I13.q, .const "wc" (.i 64) I23.w, .const "qc" (.i 64) I23.q,
    .call "k2" (.i 64) digName [("r2", .i 64), ("r1", .i 64), ("p2", .i 64), ("wa", .i 64), ("qa", .i 64)],
    .call "k0" (.i 64) digName [("r3", .i 64), ("r1", .i 64), ("p3", .i 64), ("wb", .i 64), ("qb", .i 64)],
    .call "k3" (.i 64) digName [("k0", .i 64), ("k2", .i 64), ("p3", .i 64), ("wc", .i 64), ("qc", .i 64)]]

/-- `x = p1 k2 + r1`, `lo = P12lo k3`, `hi = P12hi k3 + lo / 2^64`, each in two words. -/
def cyProds : List MOp :=
  [.const "g" (.i 128) 64, .const "e1" (.i 128) P1.p, .const "e2" (.i 128) P12lo, .const "e3" (.i 128) P12hi,
    .cast "y2" "zext" (.i 64) (.i 128) "k2", .cast "y3" "zext" (.i 64) (.i 128) "k3", .cast "y1" "zext" (.i 64) (.i 128) "r1",
    .binop "m1" "mul" (.i 128) "e1" "y2", .binop "x" "add" (.i 128) "m1" "y1", .binop "l" "mul" (.i 128) "e2" "y3",
    .binop "m2" "mul" (.i 128) "e3" "y3", .binop "ls" "lshr" (.i 128) "l" "g", .cast "lh" "trunc" (.i 128) (.i 64) "ls",
    .cast "lz" "zext" (.i 64) (.i 128) "lh", .binop "h" "add" (.i 128) "m2" "lz", .cast "x0" "trunc" (.i 128) (.i 64) "x",
    .binop "xs" "lshr" (.i 128) "x" "g", .cast "x1" "trunc" (.i 128) (.i 64) "xs", .cast "l0" "trunc" (.i 128) (.i 64) "l",
    .cast "h0" "trunc" (.i 128) (.i 64) "h", .binop "hs" "lshr" (.i 128) "h" "g", .cast "h1" "trunc" (.i 128) (.i 64) "hs"]

/-- The three sums. -/
def cySums : List MOp :=
  [.cast "u0" "zext" (.i 64) (.i 128) "c0", .cast "u1" "zext" (.i 64) (.i 128) "x0", .cast "u2" "zext" (.i 64) (.i 128) "l0",
    .binop "u3" "add" (.i 128) "u0" "u1", .binop "z0" "add" (.i 128) "u3" "u2", .cast "d0" "trunc" (.i 128) (.i 64) "z0",
    .binop "zs" "lshr" (.i 128) "z0" "g", .cast "zh" "trunc" (.i 128) (.i 64) "zs",
    .cast "v0" "zext" (.i 64) (.i 128) "zh", .cast "v1" "zext" (.i 64) (.i 128) "ca", .cast "v2" "zext" (.i 64) (.i 128) "x1",
    .cast "v3" "zext" (.i 64) (.i 128) "h0", .binop "v4" "add" (.i 128) "v0" "v1", .binop "v5" "add" (.i 128) "v4" "v2",
    .binop "z1" "add" (.i 128) "v5" "v3", .cast "n0" "trunc" (.i 128) (.i 64) "z1",
    .binop "zt" "lshr" (.i 128) "z1" "g", .cast "zi" "trunc" (.i 128) (.i 64) "zt",
    .cast "w0" "zext" (.i 64) (.i 128) "zi", .cast "w1" "zext" (.i 64) (.i 128) "cb", .cast "w2" "zext" (.i 64) (.i 128) "h1",
    .binop "w3" "add" (.i 128) "w0" "w1", .binop "z2" "add" (.i 128) "w3" "w2", .cast "n1" "trunc" (.i 128) (.i 64) "z2",
    .binop "zu" "lshr" (.i 128) "z2" "g", .cast "n2" "trunc" (.i 128) (.i 64) "zu"]

section
variable {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}

theorem digits_dig (r1 r2 r3 : Nat) :
    digits r1 r2 r3 = (dig r2 r1 P2.p I12, dig (dig r3 r1 P3.p I13) (dig r2 r1 P2.p I12) P3.p I23) := rfl

theorem cy_digits (hD : DigSpec tot (call (sym digName))) (hN : NLA m) {r1 r2 r3 : Nat} (h1 : r1 < 2 ^ 64)
    (e1 : regs "r1" = some (argWord r1)) (e2 : regs "r2" = some (argWord r2)) (e3 : regs "r3" = some (argWord r3))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["p2", "p3", "wa", "qa", "wb", "qb", "wc", "qc", "k2", "k0", "k3"].contains x.1) = true →
        Keep K regs → Keep K regs') → regs' "k2" = some (argWord (digits r1 r2 r3).1) → regs' "k3" = some (argWord (digits r1 r2 r3).2) →
      (digits r1 r2 r3).1 < 2 ^ 64 → (digits r1 r2 r3).2 < 2 ^ 64 → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (cyDigits ++ os) (regs, m)) R := by
  rw [digits_dig] at h
  dsimp only at h
  have hp2 : P2.p < 2 ^ 64 := by decide
  have hp3 : P3.p < 2 ^ 64 := by decide
  have ha : I12.q < 2 ^ 64 := by decide
  have hb : I13.q < 2 ^ 64 := by decide
  have hc : I23.q < 2 ^ 64 := by decide
  simp only [cyDigits, List.cons_append, List.nil_append]
  generalize P2.p = p2 at *
  generalize P3.p = p3 at *
  generalize I12 = ta at *
  generalize I13 = tb at *
  generalize I23 = tc at *
  refine op_const (v := p2) (op_const (v := p3) (op_const (v := ta.w) (op_const (v := ta.q) (op_const (v := tb.w) (op_const (v := tb.q)
    (op_const (v := tc.w) (op_const (v := tc.q) ?_)))))))
  refine call_gives [argWord r2, argWord r1, argWord p2, argWord ta.w, argWord ta.q] (by run_ops [e1, e2]) hN (hD r2 r1 p2 ta h1 hp2 ha) ?_
  refine call_gives [argWord r3, argWord r1, argWord p3, argWord tb.w, argWord tb.q] (by run_ops [e1, e3]) hN (hD r3 r1 p3 tb h1 hp3 hb) ?_
  have l2 := dig_lt r2 r1 p2 ta
  generalize dig r2 r1 p2 ta = k2 at *
  generalize dig r3 r1 p3 tb = k0 at *
  refine call_gives [argWord k0, argWord k2, argWord p3, argWord tc.w, argWord tc.q] (by run_ops []) hN (hD k0 k2 p3 tc l2 hp3 hc) ?_
  exact h _ (fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK) (by look []) (by look []) l2 (dig_lt _ _ _ _)

/-- The words of `x`, `lo`, `hi`. -/
theorem cy_prods {r1 k2 k3 x l hi : Nat} (h1 : r1 < 2 ^ 64) (h2 : k2 < 2 ^ 64) (h3 : k3 < 2 ^ 64) (e1 : regs "r1" = some (argWord r1))
    (e2 : regs "k2" = some (argWord k2)) (e3 : regs "k3" = some (argWord k3)) (hx : x = (P1.p * k2 + r1) % 2 ^ 128)
    (hl : l = P12lo * k3 % 2 ^ 128) (hh : hi = (P12hi * k3 + l / 2 ^ 64) % 2 ^ 128)
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["g", "e1", "e2", "e3", "y2", "y3", "y1", "m1", "x", "l", "m2", "ls", "lh", "lz", "h", "x0",
          "xs", "x1", "l0", "h0", "hs", "h1"].contains x.1) = true → Keep K regs → Keep K regs') →
      Keep [("g", argWide 64), ("x0", argWord (x % 2 ^ 64)), ("x1", argWord (x / 2 ^ 64)), ("l0", argWord (l % 2 ^ 64)),
        ("h0", argWord (hi % 2 ^ 64)), ("h1", argWord (hi / 2 ^ 64))] regs' → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (cyProds ++ os) (regs, m)) R := by
  have ex : x = (P1.p * k2 % 2 ^ 128 + r1) % 2 ^ 128 := by rw [hx, Nat.mod_add_mod]
  have eh : hi = (P12hi * k3 % 2 ^ 128 + l / 2 ^ 64) % 2 ^ 128 := by rw [hh, Nat.mod_add_mod]
  have bx : x < 2 ^ 128 := by rw [hx]; exact Nat.mod_lt _ (by decide)
  have bl : l < 2 ^ 128 := by rw [hl]; exact Nat.mod_lt _ (by decide)
  have bh : hi < 2 ^ 128 := by rw [hh]; exact Nat.mod_lt _ (by decide)
  have bl' : l / 2 ^ 64 < 2 ^ 64 := by omega
  clear hx hh
  simp only [cyProds, List.cons_append, List.nil_append]
  generalize P1.p = p1 at *
  generalize P12lo = pl at *
  generalize P12hi = ph at *
  refine op_constWide (v := 64) (op_constWide (v := p1) (op_constWide (v := pl) (op_constWide (v := ph) ?_)))
  refine op_zext (by look [e2]) h2 (op_zext (by look [e3]) h3 (op_zext (by look [e1]) h1 ?_))
  refine op_wideMul (x := p1) (y := k2) (by look []) (by look []) (op_wideAdd (y := r1) (by look []) (by look []) ?_)
  rw [← ex]
  refine op_wideMul (x := pl) (y := k3) (by look []) (by look []) (op_wideMul (x := ph) (y := k3) (by look []) (by look []) ?_)
  rw [← hl]
  refine op_hi (x := l) (by look []) (by look []) bl (op_zext (by look []) bl' (op_wideAdd (y := l / 2 ^ 64) (by look []) (by look []) ?_))
  rw [← eh]
  refine op_lo (x := x) (by look []) (op_hi (x := x) (by look []) (by look []) bx (op_lo (x := l) (by look []) (op_lo (x := hi) (by look [])
    (op_hi (x := hi) (by look []) (by look []) bh ?_))))
  exact h _ (fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK)
    ⟨by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩

theorem cy_sums {c0 c1 c2 x0 x1 l0 h0 h1 z0 z1 z2 : Nat} (b0 : c0 < 2 ^ 64) (b1 : c1 < 2 ^ 64) (b2 : c2 < 2 ^ 64) (bx0 : x0 < 2 ^ 64)
    (bx1 : x1 < 2 ^ 64) (bl0 : l0 < 2 ^ 64) (bh0 : h0 < 2 ^ 64) (bh1 : h1 < 2 ^ 64)
    (e0 : regs "c0" = some (argWord c0)) (e1 : regs "ca" = some (argWord c1)) (e2 : regs "cb" = some (argWord c2))
    (hK : Keep [("g", argWide 64), ("x0", argWord x0), ("x1", argWord x1), ("l0", argWord l0), ("h0", argWord h0), ("h1", argWord h1)] regs)
    (hz0 : z0 = (c0 + x0 + l0) % 2 ^ 128) (hz1 : z1 = (z0 / 2 ^ 64 + c1 + x1 + h0) % 2 ^ 128) (hz2 : z2 = (z1 / 2 ^ 64 + c2 + h1) % 2 ^ 128)
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["u0", "u1", "u2", "u3", "z0", "d0", "zs", "zh", "v0", "v1", "v2", "v3", "v4", "v5", "z1",
          "n0", "zt", "zi", "w0", "w1", "w2", "w3", "z2", "n1", "zu", "n2"].contains x.1) = true → Keep K regs → Keep K regs') →
      Keep [("d0", argWord (z0 % 2 ^ 64)), ("n0", argWord (z1 % 2 ^ 64)), ("n1", argWord (z2 % 2 ^ 64)), ("n2", argWord (z2 / 2 ^ 64))] regs' →
      Runs tot (execOps T call os (regs', m)) R) : Runs tot (execOps T call (cySums ++ os) (regs, m)) R := by
  obtain ⟨rg, r1, r2, r3, r4, r5, -⟩ := hK
  dsimp only at rg r1 r2 r3 r4 r5
  have ez0 : z0 = ((c0 + x0) % 2 ^ 128 + l0) % 2 ^ 128 := by omega
  have a0 : z0 < 2 ^ 128 := by omega
  have a0' : z0 / 2 ^ 64 < 2 ^ 64 := by omega
  have ez1 : z1 = (((z0 / 2 ^ 64 + c1) % 2 ^ 128 + x1) % 2 ^ 128 + h0) % 2 ^ 128 := by omega
  have a1 : z1 < 2 ^ 128 := by omega
  have a1' : z1 / 2 ^ 64 < 2 ^ 64 := by omega
  have ez2 : z2 = ((z1 / 2 ^ 64 + c2) % 2 ^ 128 + h1) % 2 ^ 128 := by omega
  have a2 : z2 < 2 ^ 128 := by omega
  clear hz0 hz1 hz2
  simp only [cySums, List.cons_append, List.nil_append]
  refine op_zext (x := c0) (by look [e0]) b0 (op_zext (x := x0) (by look [r1]) bx0 (op_zext (x := l0) (by look [r3]) bl0 ?_))
  refine op_wideAdd (x := c0) (y := x0) (by look []) (by look []) (op_wideAdd (y := l0) (by look []) (by look []) ?_)
  rw [← ez0]
  refine op_lo (x := z0) (by look []) (op_hi (x := z0) (by look []) (by look [rg]) a0 ?_)
  refine op_zext (by look []) a0' (op_zext (x := c1) (by look [e1]) b1 (op_zext (x := x1) (by look [r2]) bx1 (op_zext (x := h0) (by look [r4]) bh0 ?_)))
  refine op_wideAdd (x := z0 / 2 ^ 64) (y := c1) (by look []) (by look []) (op_wideAdd (y := x1) (by look []) (by look [])
    (op_wideAdd (y := h0) (by look []) (by look []) ?_))
  rw [← ez1]
  refine op_lo (x := z1) (by look []) (op_hi (x := z1) (by look []) (by look [rg]) a1 ?_)
  refine op_zext (by look []) a1' (op_zext (x := c2) (by look [e2]) b2 (op_zext (x := h1) (by look [r5]) bh1 ?_))
  refine op_wideAdd (x := z1 / 2 ^ 64) (y := c2) (by look []) (by look []) (op_wideAdd (y := h1) (by look []) (by look []) ?_)
  rw [← ez2]
  refine op_lo (x := z2) (by look []) (op_hi (x := z2) (by look []) (by look [rg]) a2 ?_)
  exact h _ (fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK) ⟨by look [], by look [], by look [], by look [], trivial⟩
end

def cyEntry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("ap", .ptr), ("bp", .ptr), ("cp", .ptr), ("n", .i 64)], ops := #[.const "z" (.i 64) 0],
    term := .br "head" [("z", .i 64), ("z", .i 64), ("z", .i 64), ("z", .i 64)] }
def cyLoads : List MOp :=
  [.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "a" "ap" "o", .gepDyn "b" "bp" "o", .gepDyn "pc" "cp" "o",
    .load "r1" (.i 64) "a", .load "r2" (.i 64) "b", .load "r3" (.i 64) "pc"]
def cyBody : MBlock :=
  { label := "body", args := [],
    ops := (cyLoads ++ (cyDigits ++ (cyProds ++ (cySums ++ [.gepDyn "rj" "rp" "o", .store "d0" (.i 64) "rj", .const "c1" (.i 64) 1,
      .binop "j1" "add" (.i 64) "j" "c1"]))) : List MOp).toArray,
    term := .br "head" [("j1", .i 64), ("n0", .i 64), ("n1", .i 64), ("n2", .i 64)] }
def cyDone : MBlock :=
  { label := "done", args := [], ops := #[.const "e8" (.i 64) 8, .binop "on" "mul" (.i 64) "e8" "n", .gepDyn "rn" "rp" "on",
      .store "c0" (.i 64) "rn"], term := .ret ("n", .i 64) }

def carryName : String := "pg_fft_carry"
/-- `pg_fft_carry(rp, ap, bp, cp, n)`. -/
def carryFn : MFunc :=
  { name := carryName, params := [.ptr, .ptr, .ptr, .ptr, .i 64], ret := .i 64,
    blocks := [cyEntry, headX ["c0", "ca", "cb"], cyBody, cyDone] }

/-- `(rp, ap, bp, cp, n)`: the words of the sum, from the rests modulo the three primes. -/
def CarrySpec (tot : Bool) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (rp ap bp cp n : Nat) (R1 R2 R3 : List Nat), HeapInv m → NLA m → R1.length = n → R2.length = n → R3.length = n →
    WordsAt m ap R1 → WordsAt m bp R2 → WordsAt m cp R3 → LiveHolds m rp (8 * (n + 1)) →
    Apart rp (8 * (n + 1)) ap (8 * n) → Apart rp (8 * (n + 1)) bp (8 * n) → Apart rp (8 * (n + 1)) cp (8 * n) →
    Fills tot (g #[argPtr rp, argPtr ap, argPtr bp, argPtr cp, argWord n] m) m rp (n + 1) (· = carries R1 R2 R3 0 0 0)

theorem drop_cons {l : List Nat} {j : Nat} (h : j < l.length) : l.drop j = l.getD j 0 :: l.drop (j + 1) := by
  rw [List.drop_eq_getElem_cons h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem carryFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hD : DigSpec tot (call (sym digName))) (G : Nat) : CarrySpec tot (runFn tot T call G carryFn) := by
  intro m rp ap bp cp n R1 R2 R3 hinv hnla l1 l2 l3 w1 w2 w3 hr p1 p2 p3
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hr : LiveHolds (enter m) rp (8 * (n + 1)) := hr
  have w1 : WordsAt (enter m) ap R1 := w1
  have w2 : WordsAt (enter m) bp R2 := w2
  have w3 : WordsAt (enter m) cp R3 := w3
  have h64 := hr.lt
  unfold Apart at p1 p2 p3
  refine fills_func (b := cyEntry) (rest := [headX ["c0", "ca", "cb"], cyBody, cyDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [cyEntry]
  refine op_const (v := 0) (op_nil ?_)
  simp only [Exits]
  refine forX_enters (bd := cyBody) (xs := ["c0", "ca", "cb"]) (ys := ["n0", "n1", "n2"]) (n := n)
    (K := [("rp", argPtr rp), ("ap", argPtr ap), ("bp", argPtr bp), ("cp", argPtr cp), ("n", argWord n)])
    (D := fun j vs m' => ∃ ws c0 c1 c2, vs = [argWord c0, argWord c1, argWord c2] ∧ ws.length = j ∧ c0 < 2 ^ 64 ∧ c1 < 2 ^ 64 ∧
      c2 < 2 ^ 64 ∧ Filled (enter m) m' rp (n + 1) ws ∧
      carries R1 R2 R3 0 0 0 = ws ++ carries (R1.drop j) (R2.drop j) (R3.drop j) c0 c1 c2)
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by omega) (by simp) ?_ ?_ (zs := ["z", "z", "z"])
    (vs := [argWord 0, argWord 0, argWord 0])
    (by look []) rfl rfl ⟨by look [], by look [], by look [], trivial⟩ ⟨by look [], by look [], by look [], by look [], by look [], trivial⟩
    ⟨[], 0, 0, 0, rfl, rfl, by decide, by decide, by decide, .start hr, rfl⟩
  · rintro j vs regs m' hj - rj hK hX ⟨ws, c0, c1, c2, rfl, lw, b0, b1, b2, D, hc⟩
    obtain ⟨rrp, rap, rbp, rcp, rn, -⟩ := id hK
    obtain ⟨g0, g1, g2, -⟩ := hX
    dsimp only at rrp rap rbp rcp rn g0 g1 g2
    have H := D.writes
    rw [lw] at H
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have v1 := H.wordsAt w1 (by omega)
    have v2 := H.wordsAt w2 (by omega)
    have v3 := H.wordsAt w3 (by omega)
    rw [drop_cons (l := R1) (j := j) (by omega), drop_cons (l := R2) (j := j) (by omega), drop_cons (l := R3) (j := j) (by omega),
      show ∀ r1 A r2 B r3 C, carries (r1 :: A) (r2 :: B) (r3 :: C) c0 c1 c2 = (carry c0 c1 c2 r1 (digits r1 r2 r3).1 (digits r1 r2 r3).2).1 ::
        carries A B C (carry c0 c1 c2 r1 (digits r1 r2 r3).1 (digits r1 r2 r3).2).2.1
          (carry c0 c1 c2 r1 (digits r1 r2 r3).1 (digits r1 r2 r3).2).2.2.1
          (carry c0 c1 c2 r1 (digits r1 r2 r3).1 (digits r1 r2 r3).2).2.2.2 from fun _ _ _ _ _ _ => rfl] at hc
    rw [arr_eq l1] at v1
    rw [arr_eq l2] at v2
    rw [arr_eq l3] at v3
    have s1 := load_arr hT hi v1 hj
    have s2 := load_arr hT hi v2 hj
    have s3 := load_arr hT hi v3 hj
    have hr1 := arr_word v1 hj
    generalize R1.getD j 0 = r1 at s1 hr1 hc
    generalize R2.getD j 0 = r2 at s2 hc
    generalize R3.getD j 0 = r3 at s3 hc
    simp only [cyBody, List.toList_toArray, cyLoads, List.cons_append, List.nil_append]
    refine op_const (v := 8) (op_mul (x := 8) (y := j) (by look []) (by look [rj]) ?_)
    refine op_gep (p := ap) (x := 8 * j) (by look [rap]) (by look []) (op_gep (p := bp) (x := 8 * j) (by look [rbp]) (by look [])
      (op_gep (p := cp) (x := 8 * j) (by look [rcp]) (by look []) ?_))
    refine op_load (by look []) s1 (op_load (by look []) s2 (op_load (by look []) s3 ?_))
    refine cy_digits hD hN hr1 (by look []) (by look []) (by look []) fun regs1 k1 e2 e3 d2 d3 => ?_
    have hA := k1 [("rp", argPtr rp), ("ap", argPtr ap), ("bp", argPtr bp), ("cp", argPtr cp), ("n", argWord n), ("j", argWord j),
      ("c0", argWord c0), ("ca", argWord c1), ("cb", argWord c2), ("o", argWord (8 * j)), ("r1", argWord r1)] rfl
      ⟨by look [rrp], by look [rap], by look [rbp], by look [rcp], by look [rn], by look [rj], by look [g0], by look [g1], by look [g2],
        by look [], by look [], trivial⟩
    clear k1
    generalize (digits r1 r2 r3).1 = k2 at e2 d2 hc
    generalize (digits r1 r2 r3).2 = k3 at e3 d3 hc
    unfold carry at hc
    dsimp only at hc
    generalize hx : (P1.p * k2 + r1) % 2 ^ 128 = x at hc
    generalize hl : P12lo * k3 % 2 ^ 128 = l at hc
    generalize hh : (P12hi * k3 + l / 2 ^ 64) % 2 ^ 128 = hi' at hc
    refine cy_prods hr1 d2 d3 hA.2.2.2.2.2.2.2.2.2.2.1 e2 e3 hx.symm hl.symm hh.symm fun regs2 k2' hP => ?_
    have hA2 := k2' _ rfl hA
    have bx : x < 2 ^ 128 := by rw [← hx]; exact Nat.mod_lt _ (by decide)
    have bh : hi' < 2 ^ 128 := by rw [← hh]; exact Nat.mod_lt _ (by decide)
    clear k2' hA hx hl hh
    have bx0 : x % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have bx1 : x / 2 ^ 64 < 2 ^ 64 := by omega
    have bl0 : l % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have bh0 : hi' % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have bh1 : hi' / 2 ^ 64 < 2 ^ 64 := by omega
    generalize x % 2 ^ 64 = x0 at bx0 hP hc
    generalize x / 2 ^ 64 = x1 at bx1 hP hc
    generalize l % 2 ^ 64 = l0 at bl0 hP hc
    generalize hi' % 2 ^ 64 = h0 at bh0 hP hc
    generalize hi' / 2 ^ 64 = h1 at bh1 hP hc
    generalize hz0 : (c0 + x0 + l0) % 2 ^ 128 = z0 at hc
    generalize hz1 : (z0 / 2 ^ 64 + c1 + x1 + h0) % 2 ^ 128 = z1 at hc
    generalize hz2 : (z1 / 2 ^ 64 + c2 + h1) % 2 ^ 128 = z2 at hc
    refine cy_sums b0 b1 b2 bx0 bx1 bl0 bh0 bh1 hA2.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.2.1 hA2.2.2.2.2.2.2.2.2.1 hP hz0.symm hz1.symm hz2.symm
      fun regs3 k3' hQ => ?_
    have hA3 := k3' _ rfl hA2
    have bz : z2 < 2 ^ 128 := by rw [← hz2]; exact Nat.mod_lt _ (by decide)
    clear k3' hA2 hP hz0 hz1 hz2
    obtain ⟨a1, a2, a3, a4, a5, a6, -, -, -, a7, -⟩ := hA3
    obtain ⟨q0, q1, q2, q3, -⟩ := hQ
    dsimp only at a1 a2 a3 a4 a5 a6 a7 q0 q1 q2 q3
    have e0 : z0 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have e1 : z1 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have e2 : z2 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
    have e3 : z2 / 2 ^ 64 < 2 ^ 64 := by omega
    generalize z0 % 2 ^ 64 = o0 at *
    generalize z1 % 2 ^ 64 = o1 at *
    generalize z2 % 2 ^ 64 = o2 at *
    generalize z2 / 2 ^ 64 = o3 at *
    obtain ⟨m1, st, D1⟩ := D.snoc hinv' (by omega) e0
    rw [lw] at st
    refine op_gep (p := rp) (x := 8 * j) (by look [a1]) (by look [a7]) (op_store (by look []) (by look [q0]) st ?_)
    exact op_const (v := 1) (op_add (x := j) (y := 1) (by look [a6]) (by look []) (op_nil ⟨⟨by look [a1], by look [a2], by look [a3],
      by look [a4], by look [a5], trivial⟩, by look [], [argWord o1, argWord o2, argWord o3], rfl, ⟨by look [q1], by look [q2], by look [q3],
      trivial⟩, ws ++ [o0], o1, o2, o3, rfl, by simp [lw], e1, e2, e3, D1, by rw [hc, List.append_assoc]; rfl⟩))
  · rintro vs regs m' - - hK hX ⟨ws, c0, c1, c2, rfl, lw, b0, b1, b2, D, hc⟩
    obtain ⟨rrp, -, -, -, rn, -⟩ := id hK
    obtain ⟨g0, -⟩ := hX
    dsimp only at rrp rn g0
    have h0 : carries (R1.drop n) (R2.drop n) (R3.drop n) c0 c1 c2 = [c0] := by
      rw [List.drop_eq_nil_of_le (as := R1) (i := n) (by omega)]; simp [carries]
    rw [h0] at hc
    obtain ⟨m1, st, D1⟩ := D.snoc hinv' (by omega) b0
    rw [lw] at st
    simp only [Enters, show blockOf carryFn.blocks "done" = some cyDone from rfl, cyDone, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step (op_const (v := 8) (op_mul (x := 8) (y := n) (by look []) (by look [rn]) (op_gep (p := rp) (x := 8 * n) (by look [rrp])
      (by look []) (op_store (by look []) (by look [g0]) st (op_nil ⟨argWord n, by look [rn], ?_⟩)))))
    have H := D1.writes
    have ll : (ws ++ [c0]).length = n + 1 := by simp [lw]
    rw [ll] at H
    exact fills_ret hnla H D1.words ll hc.symm

end PureVeir.Proof.Mpn.Fft
