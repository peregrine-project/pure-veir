import PureVeirTest.Harness

namespace PureVeirTest.HarnessTest

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fib10 : Nat := fib 10

#lambda_pure fib10

structure P where
  a : Nat
  b : UInt8

def mkP : P := ⟨3, 7⟩

#lambda_pure mkP

end PureVeirTest.HarnessTest
