import PureVeirTest.ArrFront.ModRuns

/-!
# λpure programs with arrays written by hand

The programs that push to and copy arrays (`RcArray/PushProgs.lean`, `RcArray/CopyProgs.lean`), each next to a Lean
function with the same loops. There the arrays stood in a memory of their own; here they pass the premises and the runs
of `premA`. `HandRuns.lean` runs them, `RandProgs.lean` uses the constructors for random programs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeirTest.RcMain

namespace PureVeirTest.ArrFront.Hand

def e : Arg .impure := .erased
def fv (n : Nat) : Arg .impure := .fvar (v n)
def mkA (n x : Nat) : LetValue .impure := .fap ``Array.replicate #[e, fv n, fv x]
def setA (a i x : Nat) : LetValue .impure := .fap ``Array.set #[e, fv a, fv i, fv x, e]
def setB (a i x : Nat) : LetValue .impure := .fap ``Array.set! #[e, fv a, fv i, fv x]
def getA (a i : Nat) : LetValue .impure := .fap ``Array.getInternal #[e, fv a, fv i, e]
def getB (d a i : Nat) : LetValue .impure := .fap ``Array.get!Internal #[e, fv d, fv a, fv i]
def sizeA (a : Nat) : LetValue .impure := .fap ``Array.size #[e, fv a]
def pushA (a x : Nat) : LetValue .impure := .fap ``Array.push #[e, fv a, fv x]
def popA (a : Nat) : LetValue .impure := .fap ``Array.pop #[e, fv a]
def emptyA (c : Nat) : LetValue .impure := .fap ``Array.emptyWithCapacity #[e, fv c]
def mkEmptyA (c : Nat) : LetValue .impure := .fap ``Array.mkEmpty #[e, fv c]

def lets : List (Nat × LetValue .impure) → Code .impure → Code .impure
  | [], k => k
  | (n, x) :: r, k => .let (lt n x) (lets r k)
def mk (nm : Name) (ls : List (Nat × LetValue .impure)) (r : Nat) : Decl .impure := decl nm [] (lets ls (.return (v r)))

/-- `x := (a == b)`, then the two branches. -/
def ifEq (x a b : Nat) (no yes : Code .impure) : Code .impure := .let (lt x (app2 ``Nat.beq a b) u8) (ite' x no yes)
def ifLe (x a b : Nat) (no yes : Code .impure) : Code .impure := .let (lt x (app2 ``Nat.ble a b) u8) (ite' x no yes)

/-! ## An array of `n` numbers and its sum -/

def buildN : Name := `ArrP.build
/-- `build a i n := if i = n then a else build (a.push i) (i + 1) n`. -/
def buildD : Decl .impure := decl buildN [0, 1, 2] <|
  ifEq 3 1 2 (lets [(4, nat 1), (5, app2 ``Nat.add 1 4), (6, pushA 0 1), (7, .fap buildN #[fv 6, fv 5, fv 2])] (.return (v 7)))
    (.return (v 0))
def sumAN : Name := `ArrP.sumA
/-- `sumA a i s := if i = 0 then s else sumA a (i - 1) (s + a[i - 1])`. -/
def sumAD : Decl .impure := decl sumAN [10, 11, 12] <|
  .let (lt 13 (nat 0)) <| ifEq 14 11 13
    (lets [(15, nat 1), (16, app2 ``Nat.sub 11 15), (17, getA 10 16), (18, app2 ``Nat.add 12 17),
      (19, .fap sumAN #[fv 10, fv 16, fv 18])] (.return (v 19)))
    (.return (v 12))
/-- `(build #[] 0 n).sum`, from the capacity `c`. -/
def sum (c n : Nat) : Decl .impure := mk `ArrP.sum
  [(31, nat c), (32, emptyA 31), (33, nat 0), (34, nat n), (35, .fap buildN #[fv 32, fv 33, fv 34]), (36, sizeA 35),
   (37, .fap sumAN #[fv 35, fv 36, fv 33])] 37
def build (n : Nat) : Array Nat := (List.range n).foldl (fun a i => a.push i) #[]
def sumL (n : Nat) : Nat := (build n).foldl (· + ·) 0

/-! ## Push on a shared array -/

/-- `a := build #[] 0 n; b := a.push 7; c := b.push 9; a.size + 100 * b.size + 10000 * c.size + b[n] + c[n + 1]`. -/
def shPush (n : Nat) : Decl .impure := mk `ArrP.shPush
  [(31, nat 0), (32, mkEmptyA 31), (34, nat n), (35, .fap buildN #[fv 32, fv 31, fv 34]), (36, nat 7), (37, pushA 35 36),
   (38, nat 9), (39, pushA 37 38), (40, sizeA 35), (41, sizeA 37), (42, sizeA 39), (43, nat 100), (44, app2 ``Nat.mul 43 41),
   (45, app2 ``Nat.add 40 44), (46, nat 10000), (47, app2 ``Nat.mul 46 42), (48, app2 ``Nat.add 45 47), (49, getA 37 40),
   (50, getA 39 41), (51, app2 ``Nat.add 48 49), (52, app2 ``Nat.add 51 50)] 52
def shPushL (n : Nat) : Nat :=
  let a := build n; let b := a.push 7; let c := b.push 9
  a.size + 100 * b.size + 10000 * c.size + b[n]! + c[n + 1]!
/-- An array pushed onto itself: `a := build #[] 0 n; b := a.push a; b.size + 100 * b[n].size`. -/
def selfPush (n : Nat) : Decl .impure := mk `ArrP.selfPush
  [(31, nat 0), (32, mkEmptyA 31), (34, nat n), (35, .fap buildN #[fv 32, fv 31, fv 34]), (36, pushA 35 35), (37, getA 36 34),
   (38, sizeA 36), (39, sizeA 37), (40, nat 100), (41, app2 ``Nat.mul 40 39), (42, app2 ``Nat.add 38 41)] 42

/-! ## A stack -/

def drainN : Name := `ArrP.drain
/-- `drain a s := if a.size = 0 then s else drain a.pop (2 * s + a[a.size - 1])`. -/
def drainD : Decl .impure := decl drainN [10, 11] <|
  .let (lt 12 (sizeA 10)) <| .let (lt 13 (nat 0)) <| ifEq 14 12 13
    (lets [(15, nat 1), (16, app2 ``Nat.sub 12 15), (17, getA 10 16), (18, app2 ``Nat.add 11 11), (19, app2 ``Nat.add 18 17),
      (20, popA 10), (21, .fap drainN #[fv 20, fv 19])] (.return (v 21)))
    (.return (v 11))
/-- The array is drained and is read again afterwards, so the first `pop` copies; the last `pop` is on an empty array. -/
def stack (n : Nat) : Decl .impure := mk `ArrP.stack
  [(31, nat 0), (32, emptyA 31), (34, nat n), (35, .fap buildN #[fv 32, fv 31, fv 34]), (36, .fap drainN #[fv 35, fv 31]),
   (37, sizeA 35), (38, app2 ``Nat.add 36 37), (39, emptyA 34), (40, popA 39), (41, sizeA 40), (42, app2 ``Nat.add 38 41)] 42
def drainL : Nat → Array Nat → Nat → Nat
  | 0, _, s => s
  | n + 1, a, s => drainL n a.pop (2 * s + a.back!)
def stackL (n : Nat) : Nat := drainL n (build n) 0 + n

/-! ## A sieve -/

def onesN : Name := `ArrP.ones
/-- `ones a i := if i = 0 then a else ones (a.push 1) (i - 1)`. -/
def onesD : Decl .impure := decl onesN [0, 1] <|
  .let (lt 2 (nat 0)) <| ifEq 3 1 2
    (lets [(4, nat 1), (5, app2 ``Nat.sub 1 4), (6, pushA 0 4), (7, .fap onesN #[fv 6, fv 5])] (.return (v 7)))
    (.return (v 0))
def markN : Name := `ArrP.mark
/-- `mark a j p n := if n ≤ j then a else mark (a.set! j 0) (j + p) p n`. -/
def markD : Decl .impure := decl markN [0, 1, 2, 3] <|
  ifLe 4 3 1 (lets [(5, nat 0), (6, setB 0 1 5), (7, app2 ``Nat.add 1 2), (8, .fap markN #[fv 6, fv 7, fv 2, fv 3])] (.return (v 8)))
    (.return (v 0))
def loopN : Name := `ArrP.loop
/-- `loop a ps i n`: the primes from `i` to `n - 1` are pushed onto `ps`; `a[k] = 1` if no prime below `i` divides `k`. -/
def loopD : Decl .impure := decl loopN [0, 1, 2, 3] <|
  ifLe 4 3 2
    (lets [(5, getA 0 2), (6, nat 1), (7, app2 ``Nat.add 2 6)] <| ifEq 8 5 6
      (lets [(9, .fap loopN #[fv 0, fv 1, fv 7, fv 3])] (.return (v 9)))
      (lets [(10, app2 ``Nat.add 2 2), (11, .fap markN #[fv 0, fv 10, fv 2, fv 3]), (12, pushA 1 2),
        (13, .fap loopN #[fv 11, fv 12, fv 7, fv 3])] (.return (v 13))))
    (.return (v 1))
/-- The primes below `n`: `1000 * number + sum`. -/
def sieve (n : Nat) : Decl .impure := mk `ArrP.sieve
  [(31, nat n), (32, emptyA 31), (33, .fap onesN #[fv 32, fv 31]), (34, nat 0), (35, emptyA 34), (36, nat 2),
   (37, .fap loopN #[fv 33, fv 35, fv 36, fv 31]), (38, sizeA 37), (39, .fap sumAN #[fv 37, fv 38, fv 34]), (40, nat 1000),
   (41, app2 ``Nat.mul 40 38), (42, app2 ``Nat.add 41 39)] 42
def sieveL (n : Nat) : Nat :=
  let ps := (List.range n).filter fun i => 2 ≤ i && (List.range i).all fun d => d < 2 || i % d != 0
  1000 * ps.length + ps.foldl (· + ·) 0

/-! ## The functions one by one -/

/-- `[2, 3, 5]` by pushes in register 13, then the operation, then `size * 10000 + a[0] * 100 + a[size - 1]`. -/
def one (op : List (Nat × LetValue .impure)) (r : Nat) : Decl .impure := mk `ArrP.one
  ([(1, nat 0), (2, emptyA 1), (3, nat 2), (4, pushA 2 3), (5, nat 3), (6, pushA 4 5), (7, nat 5), (13, pushA 6 7)] ++ op ++
   [(40, sizeA r), (41, nat 1), (42, app2 ``Nat.sub 40 41), (43, getA r 1), (44, getA r 42), (45, nat 10000),
    (46, app2 ``Nat.mul 40 45), (47, nat 100), (48, app2 ``Nat.mul 43 47), (49, app2 ``Nat.add 46 48),
    (50, app2 ``Nat.add 49 44)]) 50
def oneL (a : Array Nat) : Nat := a.size * 10000 + a[0]! * 100 + a[a.size - 1]!

/-- An array put into itself: `a := [0,0]; b := a.set 0 a; b[0].size + b.size` = 4. -/
def self : Decl .impure := mk `ArrT.self
  [(1, nat 2), (2, nat 0), (3, mkA 1 2), (4, nat 0), (5, setA 3 4 3), (6, getA 5 4), (7, sizeA 6),
   (8, sizeA 5), (9, app2 ``Nat.add 7 8)] 9
/-- Arrays of arrays, `set!` in and out of bounds, an empty array, unused results. -/
def nested : Decl .impure := mk `ArrT.nested
  [(1, nat 3), (2, nat 5), (3, mkA 1 2), (4, nat 2), (5, mkA 4 3), (6, nat 0), (7, mkA 6 3),
   (8, nat 9), (9, setB 5 8 7), (10, setB 9 6 7), (11, getA 10 6), (12, sizeA 11), (13, nat 1),
   (14, getA 10 13), (15, getA 14 13), (16, app2 ``Nat.add 12 15), (17, setB 10 13 3)] 16

/-! ## The check -/

/-- What fails in two settings of the emitter that differ in each choice. -/
def bad2 (ds : List (Decl .impure)) (root : Name) (k : Nat) : List String :=
  RcNumR.ModRuns.bad (premA ds root .brn true true k) ++ RcNumR.ModRuns.bad (premA ds root .br false false k)
def okD (lib : List (Decl .impure)) (d : Decl .impure) (k : Nat) : Bool := (bad2 (lib ++ [d]) d.name k).isEmpty

end PureVeirTest.ArrFront.Hand
