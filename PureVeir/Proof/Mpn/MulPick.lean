module

public import PureVeir.Proof.Mpn.FftWhole
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `pg_limbs_mul`: the choice of the product

`limbsMulFnK cut fcut`, `pg_limbs_mul`: the kernel, Karatsuba's method by pieces (`pg_mul_long`), or the product by three primes
(`pg_fft_whole`), as `mulAlg cut fcut` says. The blocks `long` to `longc` are the test `FftPick` (`lkLong_enters`, for both modes).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

def lkEntry : MBlock := { lmEntry with term := .condBr "c" "size" [] "oom" [] }
def lkSize : MBlock :=
  { label := "size", args := [], ops := #[.icmp "s" 6 (.i 64) "un" "vn"],
    term := .condBr "s" "swap" [] "keep" [] }
/-- `ap` is the longer operand. `bn - cut < 2^56 - cut` as words is `cut ≤ bn < 2^56`: the first test of `mulAlg`. -/
def lkPick (cut : Nat) : MBlock :=
  { label := "pick", args := [("ap", .ptr), ("an", .i 64), ("bp", .ptr), ("bn", .i 64)],
    ops := #[.const "cut" (.i 64) (cut : Int), .binop "bc" "sub" (.i 64) "bn" "cut",
      .const "top" (.i 64) ((2 ^ 56 - cut : Nat) : Int), .icmp "g" 6 (.i 64) "bc" "top"],
    term := .condBr "g" "long" [] "go" [] }

/-- `bn < fcut`. -/
def lkLong (fcut : Nat) : MBlock :=
  { label := "long", args := [], ops := #[.const "fc" (.i 64) (fcut : Int), .icmp "f1" 6 (.i 64) "bn" "fc"],
    term := .condBr "f1" "kara" [] "longa" [] }
/-- `an + bn < 2^32 + 2`. -/
def lkLongA : MBlock :=
  { label := "longa", args := [],
    ops := #[.binop "kn" "add" (.i 64) "an" "bn", .const "fl" (.i 64) ((2 ^ 32 + 2 : Nat) : Int), .icmp "f2" 6 (.i 64) "kn" "fl"],
    term := .condBr "f2" "longb" [] "kara" [] }
/-- `fftLong bn < an`. -/
def lkLongB : MBlock :=
  { label := "longb", args := [],
    ops := #[.const "f8" (.i 64) (fftLong : Int), .binop "fb" "mul" (.i 64) "f8" "bn", .icmp "f3" 6 (.i 64) "fb" "an"],
    term := .condBr "f3" "longc" [] "fft" [] }
/-- `bn < 2 fcut`. -/
def lkLongC (fcut : Nat) : MBlock :=
  { label := "longc", args := [], ops := #[.const "fd" (.i 64) ((2 * fcut : Nat) : Int), .icmp "f4" 6 (.i 64) "bn" "fd"],
    term := .condBr "f4" "kara" [] "fft" [] }

def lkKara : MBlock :=
  { label := "kara", args := [],
    ops := #[.const "d8" (.i 64) 8, .const "d10" (.i 64) 10, .const "d3" (.i 64) 3,
      .binop "sk" "mul" (.i 64) "d8" "k", .binop "t0" "mul" (.i 64) "d10" "bn",
      .binop "tn" "add" (.i 64) "t0" "d3", .binop "st" "mul" (.i 64) "d8" "tn",
      .call "rk" .ptr "pg_alloc" [("sk", .i 64)], .call "tp" .ptr "pg_alloc" [("st", .i 64)],
      .call "zk" (.i 64) "pg_limbs_zero" [("rk", .ptr), ("k", .i 64)],
      .call "mk" (.i 64) mulLongName
        [("rk", .ptr), ("ap", .ptr), ("an", .i 64), ("bp", .ptr), ("bn", .i 64), ("tp", .ptr)],
      .call "fr" .ptr "pg_free" [("tp", .ptr)],
      .call "rs" .ptr "pg_limbs_nat" [("rk", .ptr), ("k", .i 64)]],
    term := .ret ("rs", .ptr) }

/-- The size of the scratch, `31 + 10 * 2^(log2 (kn - 2))` words. -/
def lkFftSize : List MOp :=
  [.const "e8" (.i 64) 8, .const "e2" (.i 64) 2, .const "e5" (.i 64) 5, .const "e31" (.i 64) 31, .binop "sf" "mul" (.i 64) "e8" "k",
    .binop "n3" "sub" (.i 64) "kn" "e2", .call "fm" (.i 64) Fft.topName [("n3", .i 64)], .binop "fm2" "mul" (.i 64) "e2" "fm",
    .binop "t5" "mul" (.i 64) "e5" "fm2", .binop "fw" "add" (.i 64) "e31" "t5", .binop "su" "mul" (.i 64) "e8" "fw"]
/-- The product by three primes writes the `an + bn` words `kn` of the product; the array needs no zeros. -/
def lkFft : MBlock :=
  { label := "fft", args := [],
    ops := (lkFftSize ++ ([.call "rf" .ptr "pg_alloc" [("sf", .i 64)], .call "tf" .ptr "pg_alloc" [("su", .i 64)],
      .call "mf" (.i 64) Fft.wholeName
        [("rf", .ptr), ("ap", .ptr), ("an", .i 64), ("bp", .ptr), ("bn", .i 64), ("tf", .ptr)],
      .call "ff" .ptr "pg_free" [("tf", .ptr)],
      .call "rz" .ptr "pg_limbs_nat" [("rf", .ptr), ("kn", .i 64)]] : List MOp)).toArray,
    term := .ret ("rz", .ptr) }

/-- `pg_limbs_mul(up, un, vp, vn)`: the number `up[0..un] * vp[0..vn]`, by the product that `mulAlg cut fcut` chooses. -/
def limbsMulFnK (cut fcut : Nat) : MFunc :=
  { name := "pg_limbs_mul", params := [.ptr, .i 64, .ptr, .i 64], ret := .ptr,
    blocks := [lkEntry, lkSize,
      hopBlock "swap" "pick" [("vp", .ptr), ("vn", .i 64), ("up", .ptr), ("un", .i 64)],
      hopBlock "keep" "pick" [("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64)],
      lkPick cut, lmGo, lkLong fcut, lkLongA, lkLongB, lkLongC fcut, lkKara, lkFft, oomB] }

namespace Fft

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

theorem op_ult {r a b : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop} {x y : Nat}
    (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argBit (x < y)), m)) R) :
    Runs tot (execOps T call (.icmp r 6 (.i 64) a b :: os) (regs, m)) R := by
  run_ops [h1, h2, word_ult hx hy]
  simpa only [argBit] using h

/-- The jump of this file is that of `Mpn/Rules.lean`. -/
theorem enters_false {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop} {regs : Regs} {m : MemoryState} {l : String}
    {args : List MArg} : Enters false T call bs Q regs m l args ↔ Mpn.Enters T call bs Q regs m l args := by
  unfold Enters Mpn.Enters
  cases blockOf bs l with
  | none => exact Iff.rfl
  | some b => cases args.mapM (fun a => regs a.1) with
    | none => exact Iff.rfl
    | some vs => dsimp only; cases bindInto regs b.args vs <;> exact Iff.rfl

/-- The registers of the operands. -/
def lkK (ap an bp bn k : Nat) : List (String × RuntimeValue) :=
  [("ap", argPtr ap), ("an", argWord an), ("bp", argPtr bp), ("bn", argWord bn), ("k", argWord k)]

/-- **The test `FftPick`.** -/
theorem lkLong_enters {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop} {fcut ap an bp bn k : Nat} {regs : Regs} {m : MemoryState}
    (b1 : blockOf bs "long" = some (lkLong fcut)) (b2 : blockOf bs "longa" = some lkLongA) (b3 : blockOf bs "longb" = some lkLongB)
    (b4 : blockOf bs "longc" = some (lkLongC fcut)) (hf : fcut ≤ 2 ^ 56) (hb : bn < 2 ^ 56) (ha : an < 2 ^ 60)
    (hK : Keep (lkK ap an bp bn k) regs)
    (h1 : ∀ regs', FftPick fcut an bn → Keep (("kn", argWord (an + bn)) :: lkK ap an bp bn k) regs' → Enters tot T call bs Q regs' m "fft" [])
    (h2 : ∀ regs', ¬ FftPick fcut an bn → Keep (lkK ap an bp bn k) regs' → Enters tot T call bs Q regs' m "kara" []) :
    Enters tot T call bs Q regs m "long" [] := by
  have hl : fftLong = 8 := rfl
  unfold FftPick at h1 h2
  rw [hl] at h1 h2
  obtain ⟨-, r2, -, r4, -⟩ := id hK
  dsimp only at r2 r4
  simp only [Enters, b1, lkLong, List.mapM_nil, bindInto, Option.pure_def]
  refine Safe.step ?_
  refine op_const (v := fcut) (op_ult (x := bn) (y := fcut) (by look [r4]) (by look []) (by omega) (by omega) (op_nil ?_))
  refine ⟨bn < fcut, inferInstance, by look [], fun h => h2 _ (by omega) (by keep hK), fun h => ?_⟩
  simp only [Enters, b2, lkLongA, List.mapM_nil, bindInto, Option.pure_def]
  refine Safe.step ?_
  refine op_add (x := an) (y := bn) (by look [r2]) (by look [r4]) (op_const (v := 2 ^ 32 + 2) ?_)
  refine op_ult (x := an + bn) (y := 2 ^ 32 + 2) (by look []) (by look []) (by omega) (by decide) (op_nil ?_)
  refine ⟨an + bn < 2 ^ 32 + 2, inferInstance, by look [], fun h' => ?_, fun h' => h2 _ (by omega) (by keep hK)⟩
  simp only [Enters, b3, lkLongB, List.mapM_nil, bindInto, Option.pure_def]
  refine Safe.step ?_
  refine op_const (v := 8) (op_mul (x := 8) (y := bn) (by look []) (by look [r4]) ?_)
  refine op_ult (x := 8 * bn) (y := an) (by look []) (by look [r2]) (by omega) (by omega) (op_nil ?_)
  refine ⟨8 * bn < an, inferInstance, by look [], fun h3 => ?_, fun h3 => h1 _ (by omega) ⟨by look [], by keep hK⟩⟩
  simp only [Enters, b4, lkLongC, List.mapM_nil, bindInto, Option.pure_def]
  refine Safe.step ?_
  refine op_const (v := 2 * fcut) (op_ult (x := bn) (y := 2 * fcut) (by look [r4]) (by look []) (by omega) (by omega) (op_nil ?_))
  exact ⟨bn < 2 * fcut, inferInstance, by look [], fun h4 => h2 _ (by omega) (by keep hK), fun h4 => h1 _ (by omega) ⟨by look [], by keep hK⟩⟩

/-- **The sizes of the block `fft`.** -/
theorem lkFft_size {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop} {ap an bp bn k : Nat}
    (ht : TopSpec tot (call (sym topName))) (hN : NLA m) (h4 : 4 ≤ an + bn) (hl : an + bn ≤ 2 ^ 32 + 1)
    (hK : Keep (("kn", argWord (an + bn)) :: lkK ap an bp bn k) regs)
    (h : ∀ regs', Keep (("sf", argWord (8 * k)) :: ("su", argWord (8 * fftScratch an bn)) :: ("kn", argWord (an + bn)) :: lkK ap an bp bn k)
      regs' → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (lkFftSize ++ os) (regs, m)) R := by
  have h1 := ht (an + bn - 2) (by omega)
  have e : fftScratch an bn = 31 + 5 * (2 * 2 ^ (an + bn - 2).log2) := by
    unfold fftScratch fftK; rw [Nat.pow_succ, Nat.mul_comm _ 2]
  rw [e] at h
  generalize 2 ^ (an + bn - 2).log2 = M at h1 h
  obtain ⟨r0, r1, r2, r3, r4, r5, -⟩ := id hK
  dsimp only at r0 r5
  simp only [lkFftSize, List.cons_append, List.nil_append]
  refine op_const (v := 8) (op_const (v := 2) (op_const (v := 5) (op_const (v := 31) ?_)))
  refine op_mul (x := 8) (y := k) (by look []) (by look [r5]) ?_
  refine op_sub (x := an + bn) (y := 2) (by look [r0]) (by look []) (by omega) (by omega) ?_
  refine call_gives [argWord (an + bn - 2)] (by run_ops []) hN h1 ?_
  refine op_mul (x := 2) (y := M) (by look []) (by look []) (op_mul (x := 5) (y := 2 * M) (by look []) (by look []) ?_)
  refine op_add (x := 31) (y := 5 * (2 * M)) (by look []) (by look []) (op_mul (x := 8) (by look []) (by look []) ?_)
  exact h _ ⟨by look [], by look [], by keep hK⟩

/-- The scratch is small: its size and the size of the result are words. -/
theorem fftScratch_le {un vn : Nat} (h4 : 4 ≤ un + vn) (h0 : 0 < un) (h0' : 0 < vn) (hl : un + vn ≤ 2 ^ 32 + 1) :
    0 < fftScratch un vn ∧ fftScratch un vn ≤ 31 + 5 * 2 ^ 32 := by
  have h : 2 ^ fftK un vn ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (fftK_spec h4 h0 h0' hl).2.1
  unfold fftScratch; omega

end Fft

end PureVeir.Proof.Mpn
