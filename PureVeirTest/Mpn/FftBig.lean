import PureVeirTest.Mpn.Fft

/-! One product with transforms of 8192 words and the blocks of the program (`B = 12`): the recursion above the loops at its real size.
The operands have all bits 1, which gives the largest coefficients and carries. -/

open PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Fft

#guard layers (4100 + 3000 - 1) == 13
#guard fftMul 12 (toWords 4100 (2 ^ (64 * 4100) - 1)) (toWords 3000 (2 ^ (64 * 3000) - 1)) ==
  toWords 7100 ((2 ^ (64 * 4100) - 1) * (2 ^ (64 * 3000) - 1))
