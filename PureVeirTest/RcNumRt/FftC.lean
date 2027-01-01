import PureVeirTest.RcNumRt.Kara

/-! The module of the runtime itself, at its crossover `fftCut`. -/

open PureVeirTest.RcNumRt PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

example : mulAlg karaCut fftCut 256 256 = .fft ∧ mulAlg karaCut fftCut 255 255 = .kara := by decide

/-- info: Except.ok 1 -/
#guard_msgs in
#eval checkMulAt karaCut fftCut [(256, 256)] fun n k => [(mixed 3 n, mixed 8 k)]
