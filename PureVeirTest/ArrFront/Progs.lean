/-!
# Programs with arrays

Lean programs as a user writes them. The functions are not inlined or specialised, so they run in the module.
-/

namespace PureVeirTest.ArrFront

set_option compiler.extract_closed false

/-! ## An array of numbers -/

@[noinline] def fill : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => fill n (a.push (n * 7 % 11))
@[noinline] def sumTo (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumTo a n + a[n]!

/-- Pushes in place and reads. -/
def sumT : Nat := let a := fill 12 #[]; sumTo a a.size

/-! ## Sorting in place -/

/-- The element at `i` moves down to its place. -/
@[noinline] def sift : Nat → Array Nat → Array Nat
  | 0, a => a
  | i + 1, a =>
    let x := a[i]!
    let y := a[i + 1]!
    if y < x then sift i ((a.set! i y).set! (i + 1) x) else a
@[noinline] def sortUp : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | k + 1, i, a => sortUp k (i + 1) (sift i a)
/-- The digits of the array as one number. -/
@[noinline] def digits (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digits a n * 11 + a[n]!

def sortT : Nat := let a := sortUp 12 0 (fill 12 #[]); digits a a.size
/-- The array is used again after the sort, so the first write copies it. -/
def sortSharedT : Nat := let a := fill 12 #[]; digits (sortUp 12 0 a) 12 + digits a 12

/-! ## Union-find -/

@[noinline] def ids : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => ids n (a.push a.size)
@[noinline] def root (a : Array Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => let p := a[x]!; if p = x then x else root a k p
@[noinline] def union (a : Array Nat) (x y : Nat) : Array Nat :=
  let r := root a a.size x
  let s := root a a.size y
  a.set! r s
@[noinline] def joins : Nat → Array Nat → Array Nat
  | 0, a => a
  | n + 1, a => joins n (union a (n * 5 % 17) (n * n % 17))
@[noinline] def classes (a : Array Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => if a[n]! = n then classes a n + 1 else classes a n
def unionT : Nat := classes (joins 9 (ids 17 #[])) 17

/-! ## A sieve -/

@[noinline] def strike : Nat → Nat → Nat → Array Nat → Array Nat
  | 0, _, _, a => a
  | k + 1, p, i, a => if i < a.size then strike k p (i + p) (a.set! i 0) else a
@[noinline] def sieve : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | k + 1, p, a => sieve k (p + 1) (if a[p]! = 0 then a else strike a.size p (p * p) a)
/-- The sum of the primes below 50. -/
def sieveT : Nat :=
  let a := sieve 6 2 ((Array.replicate 50 1).set! 0 0 |>.set! 1 0)
  let rec go : Nat → Nat
    | 0 => 0
    | n + 1 => go n + n * a[n]!
  go 50

/-! ## Arrays of objects -/

/-- An array of closures. -/
@[noinline] def adders : Nat → Array (Nat → Nat) → Array (Nat → Nat)
  | 0, a => a
  | n + 1, a => adders n (a.push fun x => x * n + 1)
@[noinline] def applyAll (a : Array (Nat → Nat)) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => applyAll a n ((a[n]?.getD id) x)
def closT : Nat := let a := adders 6 #[]; applyAll a a.size 3

/-- An array of arrays: rows with a common row, and a write into one of them. -/
@[noinline] def rows : Nat → Array Nat → Array (Array Nat) → Array (Array Nat)
  | 0, _, m => m
  | n + 1, r, m => rows n r (m.push r)
@[noinline] def setAt (m : Array (Array Nat)) (i j v : Nat) : Array (Array Nat) :=
  let r := m[i]?.getD #[]
  let m := m.set! i #[]
  m.set! i (r.set! j v)
@[noinline] def sumRows (m : Array (Array Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 => sumRows m n * 3 + sumTo (m[n]?.getD #[]) 4
def rowsT : Nat :=
  let m := rows 5 (fill 4 #[]) #[]
  let m := setAt (setAt m 1 2 100) 1 3 50
  sumRows m m.size

/-- Numbers of `2^64` and more. -/
@[noinline] def bigs : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | n + 1, x, a => bigs n (x * 4611686018427387904) (a.push x)
@[noinline] def replaceBig (a : Array Nat) (i x : Nat) : Array Nat := a.set! i (a[i]! + x)
def bigT : Nat :=
  let a := bigs 5 3 #[]
  let a := replaceBig (replaceBig a 2 9) 7 1
  sumTo a a.size + a[4]!

/-! ## `pop`, reads and writes out of bounds, `get` with a proof -/

@[noinline] def popAll : Nat → Array Nat → Nat → Nat
  | 0, a, s => s + a.size
  | n + 1, a, s => popAll n a.pop (s * 2 + a[a.size - 1]!)
def popT : Nat := let a := fill 6 #[]; popAll 8 a 1 + a.size
@[noinline] def getOr (a : Array Nat) (i d : Nat) : Nat := if h : i < a.size then a[i] else d
@[noinline] def setOr (a : Array Nat) (i v : Nat) : Array Nat := if h : i < a.size then a.set i v else a
def boundsT : Nat :=
  let a := setOr (setOr (fill 5 #[]) 2 77) 9 5
  let b := a.set! 100 1
  getOr b 2 1 + getOr b 9 1000 + b[40]!

/-! ## Loops

The compiled forms of `for x in a`, `Array.foldl` and `Array.map` have indices of the type `USize`, which the counted
programs do not have; `LibLoops.lean` runs them after the pass `uszDs`. These loops have indices of the type `Nat`. -/

@[noinline] def rangeSum (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:a.size] do s := s + a[i]! * i
  return s
def rangeT : Nat := rangeSum (fill 9 #[])
/-- A fold with a closure. The counted programs apply a closure to one argument at a time, so it takes a pair. -/
@[noinline, nospecialize] def foldN (f : Nat × Nat → Nat) (a : Array Nat) : Nat → Nat → Nat → Nat
  | 0, _, s => s
  | k + 1, i, s => foldN f a k (i + 1) (f (s, a[i]!))
def foldT : Nat := let a := fill 9 #[]; foldN (fun p => p.1 * 3 + p.2) a a.size 0 0
/-- A map with a closure; each element leaves the array while its new value is computed, so the array stays in place. -/
@[noinline, nospecialize] def mapN (f : Nat → Nat) : Nat → Nat → Array Nat → Array Nat
  | 0, _, a => a
  | k + 1, i, a => let x := a[i]!; let a := a.set! i 0; mapN f k (i + 1) (a.set! i (f x))
def mapT : Nat := sumTo (mapN (· + 5) 9 0 (fill 9 #[])) 9

end PureVeirTest.ArrFront
