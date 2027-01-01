module

public import PureVeir.Proof.Mpn.FftRun
public import PureVeir.Proof.Mpn.FftWord
public import PureVeir.Proof.Mpn.FftStep
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The steps on one word as functions

`pg_fft_red`, `pg_fft_mul`, `pg_fft_mont`, `pg_fft_shoup`: one block each, without memory and without a branch, so that LLVM puts them
into the loops. Each returns the word of `FftWord.lean`, in both modes (`Runs`). The high word of a product comes from a product of
128 bits. `Scal tot call` collects the four contracts; `call_red`, `call_mul`, `call_mont`, `call_shoup` are the calls in a block.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## Words -/

theorem ofNat_wAdd (x y : Nat) : BitVec.ofNat 64 (wAdd x y) = BitVec.ofNat 64 (x + y) := by
  apply BitVec.eq_of_toNat_eq; simp [wAdd]
theorem ofNat_wMul (x y : Nat) : BitVec.ofNat 64 (wMul x y) = BitVec.ofNat 64 (x * y) := by
  apply BitVec.eq_of_toNat_eq; simp [wMul]

/-- The sum as the word `wAdd`. -/
theorem word_wAdd (x y : Nat) : LLVM.Int.add (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (wAdd x y)) := by rw [word_add, ofNat_wAdd]
theorem word_wMul (x y : Nat) : LLVM.Int.mul (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (wMul x y)) := by rw [word_mul, ofNat_wMul]
theorem word_wSub {x y : Nat} (hy : y < 2 ^ 64) : LLVM.Int.sub (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) =
    .val (BitVec.ofNat 64 (wSub x y)) := word_sub_wrap hy

theorem wAdd_lt (x y : Nat) : wAdd x y < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem wSub_lt (x y : Nat) : wSub x y < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem wMul_lt (x y : Nat) : wMul x y < 2 ^ 64 := Nat.mod_lt _ (by decide)
theorem wHi_lt {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : wHi x y < 2 ^ 64 :=
  Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)
theorem red_lt64 {x m : Nat} (hx : x < 2 ^ 64) : red x m < 2 ^ 64 := by
  unfold red; split
  · exact wSub_lt _ _
  · exact hx
theorem mulLazy_lt64 (x : Nat) (t : Tw) (p : Nat) : mulLazy x t p < 2 ^ 64 := wSub_lt _ _
theorem mont_lt64 (f : Prime) (a b : Nat) : mont f a b < 2 ^ 64 := wAdd_lt _ _
theorem shoup_lt64 (f : Prime) (w : Nat) : (shoup f w).q < 2 ^ 64 := by
  unfold shoup; dsimp only; split <;> exact wAdd_lt _ _
theorem shoup_w (f : Prime) (w : Nat) : (shoup f w).w = w := by
  unfold shoup; dsimp only; split <;> rfl

theorem wide_mul (x y : Nat) : LLVM.Int.mul (.val (BitVec.ofNat 128 x)) (.val (BitVec.ofNat 128 y)) =
    .val (BitVec.ofNat 128 (x * y)) := by
  simp [LLVM.Int.mul, Id.run, BitVec.ofNat_mul]

/-- The upper half of a number of 128 bits. -/
theorem wide_hi (x : Nat) : LLVM.Int.lshr (.val (BitVec.ofNat 128 x)) (.val (BitVec.ofNat 128 64)) =
    .val (BitVec.ofNat 128 (x % 2 ^ 128 / 2 ^ 64)) := by
  simp [LLVM.Int.lshr, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem prod128 {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x * y % 2 ^ 128 / 2 ^ 64 = wHi x y := by
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hx hy) (by decide))]; rfl

/-! ## The functions -/

def redName : String := "pg_fft_red"
def mulNameF : String := "pg_fft_mul"
def montName : String := "pg_fft_mont"
def shoupName : String := "pg_fft_shoup"

/-- `h = wHi x y`, by the registers `h.x`, `h.y`, `h.m`, `h.c`, `h.s`. -/
def hiOps (h x y : String) : List MOp :=
  [.cast (h ++ "x") "zext" (.i 64) (.i 128) x, .cast (h ++ "y") "zext" (.i 64) (.i 128) y,
    .binop (h ++ "m") "mul" (.i 128) (h ++ "x") (h ++ "y"), .const (h ++ "c") (.i 128) 64,
    .binop (h ++ "s") "lshr" (.i 128) (h ++ "m") (h ++ "c"), .cast h "trunc" (.i 128) (.i 64) (h ++ "s")]

def redEntry : MBlock :=
  { label := "entry", args := [("x", .i 64), ("m", .i 64)],
    ops := #[.icmp "c" 6 (.i 64) "x" "m", .cast "z" "zext" (.i 1) (.i 64) "c",
      .binop "t" "mul" (.i 64) "z" "m", .binop "s" "add" (.i 64) "x" "t", .binop "r" "sub" (.i 64) "s" "m"],
    term := .ret ("r", .i 64) }
/-- `pg_fft_red(x, m)`: `x - m`, or `x` when `x < m`. -/
def redFn : MFunc := { name := redName, params := [.i 64, .i 64], ret := .i 64, blocks := [redEntry] }

def mulEntryF : MBlock :=
  { label := "entry", args := [("x", .i 64), ("w", .i 64), ("q", .i 64), ("p", .i 64)],
    ops := (hiOps "h" "x" "q" ++ [.binop "a" "mul" (.i 64) "x" "w", .binop "b" "mul" (.i 64) "h" "p",
      .binop "r" "sub" (.i 64) "a" "b"] : List MOp).toArray,
    term := .ret ("r", .i 64) }
/-- `pg_fft_mul(x, w, q, p)`: `x w` modulo `p`, below `2p`. -/
def mulFnF : MFunc := { name := mulNameF, params := [.i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [mulEntryF] }

def montEntry : MBlock :=
  { label := "entry", args := [("a", .i 64), ("b", .i 64), ("p", .i 64), ("v", .i 64)],
    ops := (hiOps "h" "a" "b" ++ [.binop "l" "mul" (.i 64) "a" "b", .binop "u" "mul" (.i 64) "l" "v"] ++ hiOps "k" "u" "p" ++
      [.binop "d" "add" (.i 64) "h" "p", .binop "r" "sub" (.i 64) "d" "k"] : List MOp).toArray,
    term := .ret ("r", .i 64) }
/-- `pg_fft_mont(a, b, p, pinv)`: `a b / 2^64` modulo `p`, below `2p`. -/
def montFn : MFunc := { name := montName, params := [.i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [montEntry] }

def shoupEntry : MBlock :=
  { label := "entry", args := [("w", .i 64), ("p", .i 64), ("d", .i 64)],
    ops := (.const "c4" (.i 64) 4 :: .binop "x" "mul" (.i 64) "w" "c4" :: hiOps "h" "x" "d" ++
      [.binop "q" "add" (.i 64) "x" "h", .binop "t" "mul" (.i 64) "q" "p", .const "o" (.i 64) 0,
        .binop "n" "sub" (.i 64) "o" "t", .icmp "c" 6 (.i 64) "n" "p", .cast "z" "zext" (.i 1) (.i 64) "c",
        .const "c1" (.i 64) 1, .binop "q1" "add" (.i 64) "q" "c1", .binop "r" "sub" (.i 64) "q1" "z"] : List MOp).toArray,
    term := .ret ("r", .i 64) }
/-- `pg_fft_shoup(w, p, d)`: the quotient `2^64 w / p` of a factor `w < p`. -/
def shoupFn : MFunc := { name := shoupName, params := [.i 64, .i 64, .i 64], ret := .i 64, blocks := [shoupEntry] }

/-! ## The contracts -/

/-- A function on words: the result is the word `v`, and the memory is as before. -/
def Gives (tot : Bool) (g : Ext) (as : Array RuntimeValue) (v : Nat) : Prop :=
  ∀ m, NLA m → Runs tot (g as m) fun r => r = (m, #[argWord v])

structure Scal (tot : Bool) (call : CallOracle) : Prop where
  red : ∀ x m, x < 2 ^ 64 → m < 2 ^ 64 → Gives tot (call (sym redName)) #[argWord x, argWord m] (red x m)
  mul : ∀ x w q p, x < 2 ^ 64 → q < 2 ^ 64 →
    Gives tot (call (sym mulNameF)) #[argWord x, argWord w, argWord q, argWord p] (mulLazy x ⟨w, q⟩ p)
  mont : ∀ (f : Prime) a b, a < 2 ^ 64 → b < 2 ^ 64 → f.p < 2 ^ 64 →
    Gives tot (call (sym montName)) #[argWord a, argWord b, argWord f.p, argWord f.pinv] (mont f a b)
  shoup : ∀ (f : Prime) w, f.p < 2 ^ 64 → f.d < 2 ^ 64 →
    Gives tot (call (sym shoupName)) #[argWord w, argWord f.p, argWord f.d] (shoup f w).q

theorem red_free {x m : Nat} (hx : x < 2 ^ 64) (hm : m < 2 ^ 64) :
    LLVM.Int.sub (.val (BitVec.ofNat 64 (x + (if x < m then 1 else 0) * m))) (.val (BitVec.ofNat 64 m)) =
      .val (BitVec.ofNat 64 (red x m)) := by
  have e : wSub (x + (if x < m then 1 else 0) * m) m = red x m := by
    unfold red
    by_cases h : x < m
    · rw [ite_eq_left h, ite_eq_right (by omega), Nat.one_mul]
      unfold wSub; omega
    · rw [ite_eq_right h, ite_eq_left (by omega), Nat.zero_mul, Nat.add_zero]
  exact (word_wSub hm).trans (congrArg (fun n => LLVM.Int.val (BitVec.ofNat 64 n)) e)

/-- A sum minus a word, for a difference plus a word: the subtraction is last. -/
theorem wAdd_sub {x y z : Nat} (hy : y < 2 ^ 64) : wSub (wAdd x z) y = wAdd (wSub x y) z := by
  unfold wSub wAdd; omega

theorem ofNat_wMul3 (a b c : Nat) : BitVec.ofNat 64 (a * b * c) = BitVec.ofNat 64 (wMul (wMul a b) c) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  unfold wMul
  rw [Nat.mod_mod, Nat.mod_mul_mod]

theorem redFn_spec (F : Nat) {x m : Nat} (hx : x < 2 ^ 64) (hm : m < 2 ^ 64) :
    Gives tot (runFn tot T call F redFn) #[argWord x, argWord m] (red x m) := by
  intro M hnla
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (red x m)])) ?_ F
  refine Safe.step ?_
  simp only [redEntry]
  run_ops [word_ult hx hm, Nat.reduceLT, red_free hx hm]
  exact .ok ⟨argWord (red x m), by run_ops [], return_self hnla _⟩

theorem mulFnF_spec (F : Nat) {x w q p : Nat} (hx : x < 2 ^ 64) (hq : q < 2 ^ 64) :
    Gives tot (runFn tot T call F mulFnF) #[argWord x, argWord w, argWord q, argWord p] (mulLazy x ⟨w, q⟩ p) := by
  intro M hnla
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (mulLazy x ⟨w, q⟩ p)])) ?_ F
  refine Safe.step ?_
  simp only [mulEntryF, hiOps, String.reduceAppend]
  run_ops [Nat.reduceLT, wide_zext hx, wide_zext hq, wide_mul, wide_hi, wide_trunc, prod128 hx hq]
  rw [← ofNat_wMul x w, ← ofNat_wMul _ p, word_wSub (wMul_lt _ _)]
  exact .ok ⟨argWord (mulLazy x ⟨w, q⟩ p), by run_ops [mulLazy], return_self hnla _⟩

theorem montFn_spec (F : Nat) (f : Prime) {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hp : f.p < 2 ^ 64) :
    Gives tot (runFn tot T call F montFn) #[argWord a, argWord b, argWord f.p, argWord f.pinv] (mont f a b) := by
  intro M hnla
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (mont f a b)])) ?_ F
  refine Safe.step ?_
  simp only [montEntry, hiOps, String.reduceAppend]
  have hu := wMul_lt (wMul a b) f.pinv
  run_ops [Nat.reduceLT, wide_zext ha, wide_zext hb, wide_mul, wide_hi, wide_trunc, prod128 ha hb, ofNat_wMul3, wide_zext hu,
    wide_zext hp, prod128 hu hp]
  rw [← ofNat_wAdd, word_wSub (wHi_lt hu hp), wAdd_sub (wHi_lt hu hp)]
  exact .ok ⟨argWord (mont f a b), by run_ops [mont], return_self hnla _⟩

theorem shoupFn_spec (F : Nat) (f : Prime) {w : Nat} (hp : f.p < 2 ^ 64) (hd : f.d < 2 ^ 64) :
    Gives tot (runFn tot T call F shoupFn) #[argWord w, argWord f.p, argWord f.d] (shoup f w).q := by
  intro M hnla
  refine Safe.func (rest := []) rfl rfl (P := fun r => r = (M, #[argWord (shoup f w).q])) ?_ F
  refine Safe.step ?_
  simp only [shoupEntry, hiOps, String.reduceAppend]
  have hx := wMul_lt w 4
  run_ops [Nat.reduceLT, ← ofNat_wMul, ← ofNat_wAdd, wide_zext hx, wide_zext hd, wide_mul, wide_hi, wide_trunc, prod128 hx hd,
    word_wSub (wMul_lt _ _), word_ult (wSub_lt _ _) hp]
  have hs : (shoup f w).q = if f.p ≤ wSub 0 (wMul (wAdd (wMul w 4) (wHi (wMul w 4) f.d)) f.p) then
      wAdd (wAdd (wMul w 4) (wHi (wMul w 4) f.d)) 1 else wAdd (wMul w 4) (wHi (wMul w 4) f.d) := by
    unfold shoup; dsimp only; split <;> rfl
  have hq := wAdd_lt (wMul w 4) (wHi (wMul w 4) f.d)
  generalize wAdd (wMul w 4) (wHi (wMul w 4) f.d) = q at hs hq ⊢
  generalize wSub 0 (wMul q f.p) = n at hs ⊢
  rw [word_wSub (show (if n < f.p then 1 else 0) < 2 ^ 64 by split <;> decide)]
  have e : wSub (wAdd q 1) (if n < f.p then 1 else 0) = (shoup f w).q := by
    rw [hs]; unfold wSub wAdd; split <;> split <;> omega
  rw [e]
  exact .ok ⟨argWord (shoup f w).q, by run_ops [], return_self hnla _⟩

/-! ## The calls -/

section
variable {r a b c d : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}

/-- A call of a function on words. -/
theorem call_gives {f : String} {args : List MArg} {v : Nat} (vs : List RuntimeValue)
    (hv : args.mapM (fun a => regs a.1) = some vs) (hn : NLA m) (hc : Gives tot (call (sym f)) vs.toArray v)
    (h : Runs tot (execOps T call os (regs.set r (argWord v), m)) R) :
    Runs tot (execOps T call (.call r (.i 64) f args :: os) (regs, m)) R :=
  runs_call vs hv (hc m hn) fun m' rs e => by cases e; exact ⟨_, rfl, h⟩

variable (hS : Scal tot call) (hn : NLA m)
include hS hn

theorem call_red {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (red x y)), m)) R) :
    Runs tot (execOps T call (.call r (.i 64) redName [(a, .i 64), (b, .i 64)] :: os) (regs, m)) R :=
  call_gives [argWord x, argWord y] (by simp [h1, h2]) hn (hS.red x y hx hy) h

theorem call_mul {x p : Nat} {t : Tw} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord t.w))
    (h3 : regs c = some (argWord t.q)) (h4 : regs d = some (argWord p)) (hx : x < 2 ^ 64) (hq : t.q < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (mulLazy x t p)), m)) R) :
    Runs tot (execOps T call (.call r (.i 64) mulNameF [(a, .i 64), (b, .i 64), (c, .i 64), (d, .i 64)] :: os) (regs, m)) R :=
  call_gives [argWord x, argWord t.w, argWord t.q, argWord p] (by simp [h1, h2, h3, h4]) hn (hS.mul x t.w t.q p hx hq) h

theorem call_mont {f : Prime} {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y))
    (h3 : regs c = some (argWord f.p)) (h4 : regs d = some (argWord f.pinv)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (hp : f.p < 2 ^ 64) (h : Runs tot (execOps T call os (regs.set r (argWord (mont f x y)), m)) R) :
    Runs tot (execOps T call (.call r (.i 64) montName [(a, .i 64), (b, .i 64), (c, .i 64), (d, .i 64)] :: os) (regs, m)) R :=
  call_gives [argWord x, argWord y, argWord f.p, argWord f.pinv] (by simp [h1, h2, h3, h4]) hn (hS.mont f x y hx hy hp) h

theorem call_shoup {f : Prime} {w : Nat} (h1 : regs a = some (argWord w)) (h2 : regs b = some (argWord f.p))
    (h3 : regs c = some (argWord f.d)) (hp : f.p < 2 ^ 64) (hd : f.d < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (shoup f w).q), m)) R) :
    Runs tot (execOps T call (.call r (.i 64) shoupName [(a, .i 64), (b, .i 64), (c, .i 64)] :: os) (regs, m)) R :=
  call_gives [argWord w, argWord f.p, argWord f.d] (by simp [h1, h2, h3]) hn (hS.shoup f w hp hd) h
end

end PureVeir.Proof.Mpn.Fft
