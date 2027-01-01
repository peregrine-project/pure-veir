import PureVeirTest.RcNumRt.Entry

/-!
# The choice of the product in VeIR's interpreter: the harness

`checkMul L`: for each pair `(n, k)` of lengths in words, `lean_nat_big_mul` runs in the parsed module of `cntFns` on
three pairs of operands of these lengths: all bits 1 (every carry), a power of two and all bits 1 (words 0 below), and
two mixed numbers. Compared are the value, the live objects (`tidy`), the number of allocated objects, and the size of the third: 4
with a scratch array (buffer, product, scratch, number), 3 with the kernel. The size of the scratch is `MulAlg.scratch`, so the
check also says which product ran. `checkMulAt cut fcut L` does the same for other crossovers, with the functions that depend on them.
These are evaluations, not proofs. The checks are in `KaraA.lean` to `KaraC.lean` and `FftA.lean` to `FftC.lean`.
-/

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt
open PureVeirTest.VeirCheck PureVeir.Proof.Mpn.BigCheck PureVeir.Proof.RcMain.Free PureVeirTest.RcFree

namespace PureVeirTest.RcNumRt

/-- A number of `n` words without a pattern, with the highest bit 1. -/
def mixed (s n : Nat) : Nat :=
  2 ^ (64 * n - 1) + (List.range n).foldl (fun x i => (x * 6364136223846793005 + (s + i) * 1442695040888963407) %
    2 ^ (64 * n - 1)) (s + 1)

def opsOf (n k : Nat) : List (Nat × Nat) :=
  [(2 ^ (64 * n) - 1, 2 ^ (64 * k) - 1), (2 ^ (64 * n - 1), 2 ^ (64 * k) - 1), (mixed 3 n, mixed 8 k)]

/-- `cntMod` with the crossovers `cut` and `fcut`. -/
def modWith (cut fcut : Nat) : MModule :=
  { cntMod with funcs := cntMod.funcs.map fun f =>
      if f.name == karaName then karaFn cut else if f.name == mulLongName then mulLongFn cut
      else if f.name == "pg_limbs_mul" then limbsMulFnK cut fcut else f }

def checkMulAt (cut fcut : Nat) (L : List (Nat × Nat)) (ops : Nat → Nat → List (Nat × Nat) := opsOf) : Except String Nat := do
  let (ctx, o) ← parseModule (modWith cut fcut).print
  let M := envC ctx o
  let mut c := 0
  for (n, k) in L do
    for (a, b) in ops n k do
      let (m, x) ← mkC (MemoryState.ofModule M heapLimit) a
      let (m, y) ← mkC m b
      let (m', r) ← okOf s!"{n} {k}" (interpretSym M (sym "lean_nat_big_mul") #[x, y] m)
      unless (← rdNat m' r) == a * b do throw s!"differ at {(n, k)}"
      unless tidy m m' [x, y] r do throw s!"objects at {(n, k)}: {repr (liveO m.objects.size m')}"
      let alg := mulAlg cut fcut n k
      let want := match alg with | .base => 3 | .kara | .fft => 4
      unless m'.objects.size - m.objects.size == want do throw s!"the other product at {(n, k)}"
      if want == 4 then
        unless (m'.objects[m.objects.size + 2]?.map (·.size)) == some (8 * alg.scratch n k) do throw s!"the scratch at {(n, k)}"
      c := c + 1
  return c

def checkMul (L : List (Nat × Nat)) : Except String Nat := checkMulAt karaCut fftCut L

end PureVeirTest.RcNumRt
