import PureVeirTest.ArrFront.Hand

/-!
# Random programs with arrays

`gen seed`: a λpure program of 30 steps on a pool of numbers, arrays of numbers and arrays of arrays. A step takes its
arguments from the whole pool, so arrays are used again after an update and rows are shared. The generator computes the
value of each register on lists as it goes, so the expected value does not come from the semantics that is tested. The program
ends with a sum over some numbers and the last arrays; two loops of `Hand.lean` are called as functions.

`okS n seeds`: `premA` holds for the programs of the seeds `n, n + 1, …`, each in one of the 12 settings of the emitter.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcRlink
open PureVeirTest.RcMain

namespace PureVeirTest.ArrFront.Rand

open Hand

structure G where
  s : Nat
  next : Nat := 100
  code : List (Nat × LetValue .impure) := []
  nums : Array (Nat × Nat) := #[]
  arrs : Array (Nat × List Nat) := #[]
  mats : Array (Nat × List (List Nat)) := #[]

abbrev M := StateM G

def rnd (n : Nat) : M Nat := modifyGet fun g =>
  let s := (g.s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
  (s / 2 ^ 33 % n, { g with s := s })
/-- A new register for `x`. -/
def emit (x : LetValue .impure) : M Nat := modifyGet fun g => (g.next, { g with next := g.next + 1, code := (g.next, x) :: g.code })
def num (x : LetValue .impure) (k : Nat) : M Unit := do let r ← emit x; modify fun g => { g with nums := g.nums.push (r, k) }
def arr (x : LetValue .impure) (k : List Nat) : M Unit := do let r ← emit x; modify fun g => { g with arrs := g.arrs.push (r, k) }
def mat (x : LetValue .impure) (k : List (List Nat)) : M Unit := do
  let r ← emit x; modify fun g => { g with mats := g.mats.push (r, k) }
/-- An element of the pool; every second time one of the last three. -/
def pick (a : Array (Nat × α)) (d : Nat × α) : M (Nat × α) := do
  let c ← rnd 2
  let i ← rnd (if c = 0 then a.size else min 3 a.size)
  return a.getD (a.size - 1 - i) d
def pN : M (Nat × Nat) := do pick (← get).nums (0, 0)
def pA : M (Nat × List Nat) := do pick (← get).arrs (0, [])
def pM : M (Nat × List (List Nat)) := do pick (← get).mats (0, [])
/-- A literal of at most `n`, in a new register. -/
def small (n : Nat) : M (Nat × Nat) := do let k ← rnd (n + 1); return (← emit (nat k), k)

/-- One step; the array operations are on numbers (`t = 0`) or on arrays. -/
def step : M Unit := do
  let c ← rnd 20
  let t ← rnd 3
  match c with
  | 0 => let k ← rnd (2 ^ 31); num (nat k) k
  | 1 => let (a, x) ← pN; let (b, y) ← pN; if x * y < 2 ^ 400 then num (app2 ``Nat.mul a b) (x * y)
  | 2 => let (a, x) ← pN; let (b, y) ← pN; num (app2 ``Nat.add a b) (x + y)
  | 3 => let (a, x) ← pN; let (b, y) ← pN; num (app2 ``Nat.sub a b) (x - y)
  | 4 => let (n, k) ← small 5; if t = 0 then mat (emptyA n) [] else arr (mkEmptyA n) []; discard (pure k)
  | 5 => let (n, k) ← small 6; if t = 0 then let (a, x) ← pA; mat (mkA n a) (.replicate k x)
         else let (a, x) ← pN; arr (mkA n a) (.replicate k x)
  | 6 | 7 | 8 | 9 =>
    if t = 0 then let (m, xs) ← pM; let (a, x) ← pA; mat (pushA m a) (xs ++ [x])
    else let (a, xs) ← pA; let (b, x) ← pN; arr (pushA a b) (xs ++ [x])
  | 10 => if t = 0 then let (m, xs) ← pM; mat (popA m) xs.dropLast else let (a, xs) ← pA; arr (popA a) xs.dropLast
  | 11 | 12 | 13 => let (i, k) ← small 6
                    if t = 0 then let (m, xs) ← pM; let (a, x) ← pA; mat (setB m i a) (xs.set k x)
                    else let (a, xs) ← pA; let (b, x) ← pN; arr (setB a i b) (xs.set k x)
  | 14 => let (i, k) ← small 3
          if t = 0 then let (m, xs) ← pM; let (a, x) ← pA; if k < xs.length then mat (setA m i a) (xs.set k x)
          else let (a, xs) ← pA; let (b, x) ← pN; if k < xs.length then arr (setA a i b) (xs.set k x)
  | 15 | 16 => let (i, k) ← small 6
               if t = 0 then let (a, xs) ← pA; let (d, y) ← pN; num (getB d a i) (xs[k]?.getD y)
               else let (m, xs) ← pM; let (d, y) ← pA; arr (getB d m i) (xs[k]?.getD y)
  | 17 => let (i, k) ← small 3
          if t = 0 then let (a, xs) ← pA; if let some x := xs[k]? then num (getA a i) x
          else let (m, xs) ← pM; if let some x := xs[k]? then arr (getA m i) x
  | 18 => if t = 0 then let (m, xs) ← pM; num (sizeA m) xs.length else let (a, xs) ← pA; num (sizeA a) xs.length
  | _ => let (a, xs) ← pA; let (i, k) ← small 4; let (n, l) ← small 4
         let j ← emit (app2 ``Nat.add i n)
         arr (.fap buildN #[fv a, fv i, fv j]) (xs ++ (List.range l).map (· + k))

/-- `s := s + the sum of the array a`. -/
def addSum (s : Nat × Nat) (a : Nat × List Nat) : M (Nat × Nat) := do
  let n ← emit (sizeA a.1)
  return (← emit (.fap sumAN #[fv a.1, fv n, fv s.1]), s.2 + a.2.foldl (· + ·) 0)

def prog : M (Nat × Nat) := do
  num (nat 3) 3; num (nat (2 ^ 62)) (2 ^ 62); let z ← emit (nat 0)
  arr (emptyA z) []; mat (mkEmptyA z) []
  for _ in [0:30] do step
  let mut s := (z, 0)
  for _ in [0:4] do let (a, x) ← pN; s := (← emit (app2 ``Nat.add s.1 a), s.2 + x)
  for _ in [0:3] do s ← addSum s (← pA)
  for _ in [0:2] do
    let (m, xs) ← pM
    s := (← emit (app2 ``Nat.add s.1 (← emit (sizeA m))), s.2 + xs.length)
    if let some x := xs[0]? then s ← addSum s (← emit (getA m z), x)
  return s

/-- The program of a seed and its value. -/
def gen (seed : Nat) : Decl .impure × Nat :=
  let ((r, k), g) := prog.run { s := seed * 7919 + 13 }
  (mk `ArrR.main g.code.reverse r, k)

/-- What fails for a seed. -/
def badS (seed : Nat) : List String :=
  let (d, k) := gen seed
  let K := [Kd.br, .brn, .brd][seed % 3]?.getD .br
  RcNumR.ModRuns.bad (premA [buildD, sumAD, d] d.name K (seed / 3 % 2 == 0) (seed / 6 % 2 == 0) k)
def okS (n seeds : Nat) : List (Nat × List String) :=
  ((List.range seeds).map fun i => (n + i, badS (n + i))).filter fun x => !x.2.isEmpty

/-- The array functions that a program calls. -/
def used (seed : Nat) : List Name :=
  go (match (gen seed).1.value with | .code c => c | _ => .unreach default) 300
where go : Code .impure → Nat → List Name
  | .let d k, n + 1 => (match d.value with | .fap f _ => [f] | _ => []) ++ go k n
  | _, _ => []

end PureVeirTest.ArrFront.Rand
