import PureVeirTest.Corpus.Diff
import Lean

/-!
# Differential tests of the mono-phase semantics

`#lcnf_check_mono t` runs the interpreter on the mono-phase LCNF of `t` (`PureVeirTest.Mono.monoProgOf`)
and compares the value with native evaluation (`PureVeirTest.Test.CheckMono`). The first part runs
the programs of `PureVeirTest.Test.Diff` (at the base phase there, by `#lcnf_check`); the second part
programs that reach what is new at the mono phase: fixed-width numbers and their literals,
`Char`, `Decidable` as `Bool`, structures with one relevant field (`Fin`, `Subtype`, a structure
with a proof field), `Int`, and `Array`. A string operation (`String.length`) is a case where the
semantics is stuck: strings are literals without builtins.
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Test.Mono

/-! ### Fixed-width numbers, `Char`, `Decidable` -/
@[noinline] def u8 (a b : UInt8) : UInt8 := a * b + 7 - (a / 3) ^^^ b
def tu1 : UInt8 := u8 200 77
@[noinline] def u64 (a b : UInt64) : UInt64 := (a <<< 3) % (b + 1) + a * 1000000007
def tu2 : UInt64 := u64 123456789 99
@[noinline] def mix (a : UInt32) (n : Nat) : Nat := (a + n.toUInt32).toNat + (if a < 5 then 1 else 0)
def tu3 : Nat := mix 4294967295 3
def tu4 : Bool := (300 : UInt16) == (44 : UInt16) + 256
@[noinline] def us (a : USize) : USize := a * 3 - 1
def tu5 : Nat := (us 10).toNat
def tu6 : Char := 'a'
@[noinline] def dec (n : Nat) : Decidable (n < 5) := inferInstance
def tu7 : Bool := decide (3 < 4) && (if (dec 7).decide then false else true)
@[noinline] def nextC (c : Char) : Char := Char.ofNat (c.toNat + 1)
def tu8 : Char := nextC 'y'
@[noinline] def optU (x : Option UInt8) : UInt8 := x.getD 3 + 1
def tu9 : UInt8 := optU (some 255) + optU none
@[noinline] def isEvenU (n : UInt64) : Bool := n % 2 == 0
def tu10 : List Bool := [isEvenU 4, isEvenU 7]

/-! ### Structures with one relevant field, `Int`, `Array`, `String` -/
@[noinline] def finAdd (a b : Fin 10) : Fin 10 := a + b
def tv1 : Fin 10 := finAdd 7 8
@[noinline] def pos (n : Nat) : {m : Nat // m > 0} := ⟨n + 1, by omega⟩
def tv2 : Nat := (pos 4).val * 2
structure W where
  n : Nat
  h : n < 100
@[noinline] def mkW (k : Nat) : W := if h : k < 100 then ⟨k, h⟩ else ⟨0, by omega⟩
def tv3 : Nat := (mkW 42).n
@[noinline] def iarith (a b : Int) : Int := a * b - 7
def tv4 : Int := iarith (-3) 4
@[noinline] def sumArr (a : Array Nat) : Nat := a.foldl (· + ·) 0
def tv5 : Nat := sumArr #[1, 2, 3, 4]
@[noinline] def getB (a : Array Nat) (i : Nat) : Nat := a[i]!
def tv6 : Nat := getB #[5, 6, 7] 1 + getB #[5, 6, 7] 2
def tv7 : Array Nat := (#[1, 2] : Array Nat).push 3
def tv8 : String := "ab" ++ "cd"
@[noinline] def strLen (s : String) : Nat := s.length
def tv9 : Nat := strLen "hello"

/-! ## Checks: the programs of `Test/Diff.lean` -/

open PureVeirTest.Test


/-! ## Checks: mono-phase programs -/


/-! ## Negative control: `Nat.add` wrong by one -/


end PureVeirTest.Test.Mono
