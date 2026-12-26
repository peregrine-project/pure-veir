import Lean

/-!
# Differential tests of the LCNF semantics

Each `#lcnf_check t` runs the semantics of `PureVeirTest.Semantics` on the base-phase LCNF of `t` and
compares the result with native evaluation (see `PureVeirTest.Test.Check`). The expected messages are
fixed with `#guard_msgs`, so building this module fails if a result changes or a check fails.
The info message prints the value of the semantics: `□` is `Val.erased`, here the erased type
parameters of `List`, `Option` and `Prod`.

The corpus covers arithmetic on Nat builtins, structural, well-founded and mutual recursion,
join points, local functions, partial application of a global function, higher-order functions,
`if`/`decide`, `Option`, structures and projections, a user inductive, and a string literal.
Some programs are constant-folded by the compiler before the base phase is stored; the arithmetic
tests go through `@[noinline]` functions so that the Nat builtins are exercised.
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Test

/-! ### Arithmetic and literals -/
-- `@[noinline]` keeps the compiler from folding the arithmetic to a literal.
@[noinline] def arith (a b c : Nat) : Nat := a + b * c - 1
def t01 : Nat := arith 2 3 4
@[noinline] def arith2 (a b : Nat) : Nat := a / b + a % b + 2 ^ b
def t02 : Nat := arith2 100 7
@[noinline] def cmps (a b : Nat) : List Bool :=
  [Nat.ble a b, Nat.blt a b, a == b, decide (a = b), decide (a < b), decide (a ≤ b)]
def t36 : List Bool := cmps 3 5 ++ cmps 5 5 ++ cmps 7 2
def t03 : Bool := (17 == 17) && !(3 == 4) || false

/-! ### Structural recursion -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)
def t04 : Nat := fib 15
def sumTo : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) + sumTo n
def t05 : Nat := sumTo 200
def rev : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => rev xs (x :: acc)
def t06 : List Nat := rev [1, 2, 3, 4, 5] []
def t07 : Nat := [3, 1, 4, 1, 5, 9, 2, 6].length

/-! ### Well-founded recursion -/
def gcd' (a b : Nat) : Nat :=
  if h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)
def t08 : Nat := gcd' 1071 462
def log2' (n : Nat) : Nat := if n < 2 then 0 else 1 + log2' (n / 2)
def t09 : Nat := log2' 1000000
def digits (n : Nat) : List Nat := if n < 10 then [n] else digits (n / 10) ++ [n % 10]
def t10 : List Nat := digits 9876543

/-! ### Mutual recursion -/
mutual
  def isEven : Nat → Bool
    | 0 => true
    | n + 1 => isOdd n
  def isOdd : Nat → Bool
    | 0 => false
    | n + 1 => isEven n
end
def t11 : Bool := isEven 101
def t12 : List Bool := [0, 1, 2, 7, 10].map isOdd

/-! ### Join points: matches whose branches share a continuation -/
def classify (n : Nat) : Nat :=
  let k := match n % 3 with
    | 0 => 10
    | 1 => 20
    | _ => 30
  k + n
def t13 : List Nat := [0, 1, 2, 3, 4, 5].map classify
def jp (a b : Nat) : Nat :=
  let x := if a < b then a * 2 else b + 7
  let y := if x % 2 == 0 then x / 2 else x
  x + y
def t14 : Nat := jp 3 9 + jp 9 3

/-! ### Local functions -/
def withLocal (n : Nat) : Nat :=
  let rec go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => go k (acc + k * k)
  go n 0
def t15 : Nat := withLocal 30
def t16 : Nat :=
  let f := fun (x : Nat) => x * x + 1
  f 3 + f 4

/-! ### Partial application of a global function -/
def add3 (a b c : Nat) : Nat := a + 10 * b + 100 * c
def t17 : List Nat := [1, 2, 3].map (add3 4 5)
def t18 : Nat := (List.foldl (add3 1) 0 [2, 3])

/-! ### Higher-order functions -/
def t19 : List Nat := ([1, 2, 3, 4, 5].map (· * 2)).filter (· > 4)
def t20 : Nat := [1, 2, 3, 4, 5].foldl (· + ·) 0
def t21 : Nat := [1, 2, 3, 4].foldr (fun x acc => x + 2 * acc) 0
def twice (f : Nat → Nat) (x : Nat) : Nat := f (f x)
def t22 : Nat := twice (twice (· + 3)) 1
def t23 : List (List Nat) := [[1, 2], [3]].map (·.map (· + 1))

/-! ### `if` and `decide` -/
def t24 : Bool := decide (3 < 5) && decide (5 ≤ 5) && !decide (7 = 8)
def t25 : Nat := if 10 ≤ 3 then 1 else if 4 = 4 then 2 else 3
def t26 : Option Nat := [1, 2, 3, 4].find? (· > 2)

/-! ### Option -/
def safeDiv (a b : Nat) : Option Nat := if b == 0 then none else some (a / b)
def t27 : List (Option Nat) := [safeDiv 10 2, safeDiv 1 0]
def t28 : Option Nat := (safeDiv 100 5).bind (safeDiv · 2)

/-! ### Structures and projections -/
structure Point where
  x : Nat
  y : Nat
  deriving Lean.ToExpr
def Point.add (p q : Point) : Point := ⟨p.x + q.x, p.y + q.y⟩
def t29 : Point := (Point.mk 1 2).add ⟨10, 20⟩
def t30 : Nat := let p : Point := ⟨3, 4⟩; p.x * p.x + p.y * p.y
def t31 : Nat × Bool := ((5, true).1 + 1, !(5, true).2)

/-! ### A user inductive -/
inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)
  deriving Lean.ToExpr
def Tree.insert : Tree → Nat → Tree
  | .leaf, n => .node .leaf n .leaf
  | .node l v r, n => if n < v then .node (l.insert n) v r else .node l v (r.insert n)
def Tree.toList : Tree → List Nat
  | .leaf => []
  | .node l v r => l.toList ++ [v] ++ r.toList
def t32 : Tree := [5, 2, 8].foldl Tree.insert .leaf
def t33 : List Nat := ([5, 3, 8, 1, 4, 7, 9, 2, 6].foldl Tree.insert .leaf).toList
def Tree.size : Tree → Nat
  | .leaf => 0
  | .node l _ r => l.size + 1 + r.size
def t34 : Nat := ((List.range 20).foldl Tree.insert .leaf).size

/-! ### Strings -/
def t35 : String := "lcnf"

/-! ### Partial application that survives specialization

`@[nospecialize]` keeps `myMap` from being specialized to its function argument, so the partial
applications `add3 4 5` (a global with code) and `Nat.add 7` (a builtin) are evaluated to
`Val.fn` values and applied inside `myMap`. -/
@[nospecialize] def myMap (f : Nat → Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => f x :: myMap f xs
def t37 : List Nat := myMap (add3 4 5) [1, 2, 3]
def t38 : List Nat := myMap (Nat.add 7) [1, 2]

/-! ## Checks -/





















-- Known stuck case: `List.foldr` is implemented by `List.foldrTR`, which converts the list to an
-- `Array` and folds over it with `USize` indices (`Array.size`, `USize.ofNat`, `Array.uget`, ...).
-- The program built by `progOf` has no builtins for `Array` or `USize`, so the semantics is stuck.


















/-! ### Negative control

With `lcnfCheck.perturb`, `Nat.add` is interpreted as `a + b + 1`; the checker must then report a
mismatch. -/


end PureVeirTest.Test
