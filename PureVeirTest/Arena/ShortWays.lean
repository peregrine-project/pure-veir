import PureVeir.Proof.Arena.CheckN
import PureVeir.Proof.RcBlink.DecLink

/-!
# The arena check accepts the short ways of `Nat.mul` and `Nat.shiftLeft`

`arTable` and `arTableN` are the computed premises of the program theorems for the arena. They are decided here in the
kernel for the table of the two emitted functions, whose short ways compute on 128 bits, and of `pg_inc`, whose test on a
full count asks `pg_alloc` for `2^64 - 1` bytes.
-/

open PureVeir PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Arena

namespace PureVeirTest.Arena.ShortWays

def t : List (ByteArray × MFunc) :=
  [mulFn "Nat.mul", shlFn "Nat.shiftLeft", incFnLit].map fun f => (sym f.name, f)

example : arTable [] t = true := by decide +kernel
example : arTableN [] t = true := by decide +kernel

/-- `shlFn` without the test of the low bits: the check refuses arithmetic on an address that may be an object. -/
def badShl : MFunc :=
  { shlFn "Nat.shiftLeft" with blocks := (shlFn "Nat.shiftLeft").blocks.map fun b =>
      if b.label == "entry" then { b with term := .br "small" [] } else b }

example : arTable [] [(sym "Nat.shiftLeft", badShl)] = false := by decide +kernel

end PureVeirTest.Arena.ShortWays
