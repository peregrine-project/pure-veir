import PureVeir.Proof.Mpn.FftWord

/-!
# Evaluations of the product by three primes

`bad B L`: the pairs of lengths in `L` for which `fftMul B` differs from the words of the product, on three pairs of
operands: all bits 1, a power of two and all bits 1, and two mixed numbers. None are expected. These are evaluations of the
definitions of `FftWord.lean`, not proofs.

Branches: `4`, `8`, `16`, ... words (even and odd numbers of layers); `B = 0` (only the recursion), `B = 3, 4` (recursion above
loops), `B = 12` (the size of the program; recursion only from 8192 words on).
-/

open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Fft

namespace PureVeirTest.Mpn.Fft

/-- A number of `n` words without a pattern. -/
def mixed (s n : Nat) : Nat :=
  (List.range n).foldl (fun x i => (x * 6364136223846793005 + (s + i) * 1442695040888963407) % 2 ^ (64 * n)) (s + 1)

def ops (n k : Nat) : List (Nat × Nat) :=
  [(2 ^ (64 * n) - 1, 2 ^ (64 * k) - 1), (2 ^ (64 * n - 1), 2 ^ (64 * k) - 1), (mixed 3 n, mixed 8 k)]

def bad (B : Nat) (L : List (Nat × Nat)) : List (Nat × Nat) :=
  L.filter fun (n, k) => (ops n k).any fun (a, b) => fftMul B (toWords n a) (toWords k b) != toWords (n + k) (a * b)

/-- All pairs up to 9 words: the transforms have 4, 8, 16 and 32 words. -/
def small : List (Nat × Nat) := (List.range 9).flatMap fun i => (List.range 9).map fun j => (i + 1, j + 1)
/-- Around the powers of two, equal and unequal. -/
def middle : List (Nat × Nat) :=
  [(16, 17), (17, 16), (16, 16), (33, 32), (32, 32), (33, 7), (1, 64), (64, 1), (1, 65), (64, 65), (65, 64), (100, 29), (128, 129)]

#guard bad 0 small == []
#guard bad 3 small == []
#guard bad 12 small == []
#guard bad 0 middle == []
#guard bad 3 middle == []
#guard bad 4 middle == []
#guard bad 12 middle == []

/-- The words `0`, `1`, `p`, `2p`, `4p`, their neighbours and the largest ones, where the corrections change. -/
def edges : List Nat := [0, 1, 2 ^ 63, 2 ^ 64 - 1] ++ [P1.p, P2.p, P3.p].flatMap fun p => [p - 1, p, p + 1, 2 * p - 1, 2 * p, 2 * p + 1, 4 * p - 1, 4 * p]

#guard edges.all fun x => edges.all fun y => fftMul 12 [x, y] [y, x] == toWords 4 (lval [x, y] * lval [y, x])

/-! The operations alone. The checks of `mulLazy` and `bf4` take every edge below their bounds. -/

#guard [P1, P2, P3].all fun f => (List.range 31).all fun j => shoup f (f.root (j + 2)) == f.rootTw (j + 2)
#guard [P1, P2, P3].all fun f => [0, 1, 2, f.p / 2, f.p - 2, f.p - 1].all fun w =>
  shoup f w == ⟨w, w * 2 ^ 64 / f.p⟩ && edges.all fun x => mulLazy x (shoup f w) f.p % f.p == x * w % f.p && mulLazy x (shoup f w) f.p < 2 * f.p
#guard [P1, P2, P3].all fun f => (List.range 31).all fun k => (scale f (k + 2)).w * 2 ^ (k + 2) % f.p == 2 ^ 64 % f.p

end PureVeirTest.Mpn.Fft
