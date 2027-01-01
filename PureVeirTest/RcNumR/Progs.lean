/-!
# Programs with numbers of `2^63` and more

Five cases, as Lean programs. The functions are not inlined or specialised, so the numbers
are computed at run time. Each program frees every number but its result.
-/

namespace PureVeirTest.RcNumR

set_option compiler.extract_closed false

@[noinline] def mulN (a b : Nat) : Nat := a * b
@[noinline] def addN (a b : Nat) : Nat := a + b
@[noinline] def subN (a b : Nat) : Nat := a - b
@[noinline] def modN (a b : Nat) : Nat := a % b
@[noinline] def divN (a b : Nat) : Nat := a / b

/-- A modulus near `2^126`. The emitter refuses literals from `2^63`, so it is computed. -/
@[noinline] def modulus (k : Nat) : Nat := addN (mulN 9223372036854775807 9223372036854775807) k

/-! ## Results that cross `2^63` in both directions -/

/-- `n` times above `2^63` and back below. -/
@[noinline] def cross : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => cross n (subN (divN (mulN (addN a 9223372036854775807) 4611686018427387904) 4611686018427387904) 9223372036854775806)

/-- The result is a box. -/
def crossT : Nat := cross 6 5
/-- The result is `2^63 - 1`, the largest box. -/
def edgeBelowT : Nat := subN (addN 9223372036854775807 (cross 2 1)) 3
/-- The result is `2^63`, the smallest number object. -/
def edgeAboveT : Nat := subN (addN 9223372036854775807 (cross 2 1)) 2

/-! ## A number captured in a closure -/

@[noinline] def mulAdd (c a x : Nat) : Nat := modN (a * x + c) (modulus 13)
@[noinline, nospecialize] def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => iter f n (f a)

/-- A closure with two captured number objects, applied five times. -/
def closT : Nat := iter (mulAdd (mulN 9223372036854775807 3) (mulN 9223372036854775807 9223372036854775807)) 5 7
/-- The closure is dropped without a call. -/
def dropT : Nat := iter (mulAdd (mulN 9223372036854775807 3) (mulN 9223372036854775807 9223372036854775807)) 0 7

/-! ## A number in a reused cell -/

@[noinline] def build : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => build n (mulN n 9223372036854775807 :: l)
/-- The cell of the argument is used again: the old number is freed, a new one stands at its place. -/
@[noinline] def sqL : List Nat → List Nat
  | [] => []
  | x :: l => modN (mulN x x) (modulus 13) :: sqL l
/-- Between boxes and number objects in the same cell. -/
@[noinline] def downL : List Nat → List Nat
  | [] => []
  | x :: l => divN x 9223372036854775807 :: downL l
@[noinline] def sumL : List Nat → Nat
  | [] => 0
  | x :: l => addN x (sumL l)

/-- Number objects before and after. -/
def cellT : Nat := sumL (sqL (build 6 []))
/-- Boxes come back into the cells. -/
def cellTwiceT : Nat := sumL (sqL (sqL (build 6 [])))
def cellDownT : Nat := sumL (sqL (downL (build 6 [])))

/-- The gate refuses this self tail call: it has no operation on a count before it (`hasSelfTail`). -/
@[noinline] def sumTail : List Nat → Nat → Nat
  | [], a => a
  | x :: l, a => sumTail l (addN a x)
def tailT : Nat := sumTail (sqL (build 6 [])) 0

/-! ## `a % b` that returns its argument -/

/-- `a % b = a`, with `a` used again after it. -/
@[noinline] def modArg (a b : Nat) : Nat := addN (modN a b) a
/-- The divisor has more digits. -/
def modLessT : Nat := modArg (mulN 9223372036854775807 5) (mulN (mulN 9223372036854775807 9223372036854775807) 16)
/-- The divisor is 0. -/
def modZeroT : Nat := modArg (mulN 9223372036854775807 5) (subN 3 3)
/-- The argument is not used again: the result is the only reference. -/
def modLastT : Nat := modN (mulN 9223372036854775807 5) (subN 3 3)
/-- The same number of digits: a copy. -/
def modCopyT : Nat := modArg (addN 9223372036854775807 1) (addN 9223372036854775807 2)

/-! ## Two references to one number -/

@[noinline] def twice (a : Nat) : Nat × Nat := (a, a)
@[noinline] def both (p : Nat × Nat) : Nat := match p with | (a, b) => addN (mulN a b) (subN a b)
/-- Both fields of a pair and both arguments of a product are the same object. -/
def twoT : Nat := both (twice (mulN 9223372036854775807 9223372036854775807))
/-- `a op a` for one object. -/
@[noinline] def selfOps (a : Nat) : Nat := addN (addN (modN a a) (divN a a)) (addN (a * a) (a + a))
def selfT : Nat := selfOps (mulN 9223372036854775807 3)

/-! ## A loop with a large accumulator -/

@[noinline] def factG : Nat → Nat → Nat
  | 0, a => a
  | n + 1, a => factG n ((n + 1) * a)
def factT : Nat := factG 30 1

end PureVeirTest.RcNumR
