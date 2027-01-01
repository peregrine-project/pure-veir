import PureVeirTest.RcNumRt.Kara

/-! The product by three primes at small crossovers, so that every branch of the choice `mulAlg` runs but the one for more than
`2^32 + 1` words: below and at the crossover, the ratio of the lengths at 8 and past it, the shorter operand at twice the crossover, both
orders of the operands. An odd and an even number of layers, and lengths at a power of two and past it. -/

open PureVeir.Compiler PureVeirTest.RcNumRt PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

-- a register has one definition in a function: the parser and LLVM need it, the model does not see it
def resultOf : MOp → Option String
  | .const r .. => some r
  | .binop r .. => some r
  | .icmp r .. => some r
  | .cast r .. => some r
  | .gep r .. => some r
  | .gepDyn r .. => some r
  | .load r .. => some r
  | .store .. => none
  | .call r .. => some r
  | .callInd r .. => some r
  | .addressof r .. => some r
  | .alloca r .. => some r
  | .memcpy .. => none

def twice : List String → List String
  | [] => []
  | x :: xs => if xs.contains x then x :: twice xs else twice xs

#guard cntFns.all fun f => (twice (f.blocks.flatMap fun b => b.args.map (·.1) ++ b.ops.toList.filterMap resultOf)).isEmpty

-- the three products and the tests of `FftPick`
/-- info: ["base", "kara", "kara", "fft", "fft", "fft", "kara", "kara", "fft", "fft"] -/
#guard_msgs in
#eval [(15, 15), (17, 17), (60, 17), (18, 18), (20, 18), (144, 18), (145, 18), (290, 35), (289, 36), (36, 289)].map fun (n, k) =>
  match mulAlg 16 18 (max n k) (min n k) with | .base => "base" | .kara => "kara" | .fft => "fft"

/-- info: Except.ok 30 -/
#guard_msgs in
#eval checkMulAt 16 18 [(15, 15), (17, 17), (60, 17), (18, 18), (20, 18), (144, 18), (145, 18), (290, 35), (289, 36), (36, 289)]
