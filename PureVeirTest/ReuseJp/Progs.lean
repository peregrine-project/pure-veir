/-!
# Programs with a constructor behind a join point

`lifeT`: Conway's game of life on lists of cells (after `spectral/life` of nofib); `tally` counts in a list, and the test
of two pairs becomes join points. The other programs have one shape each: the join point reached from several places,
from a path that has built a cell already, from no path, and nested join points.
-/

set_option compiler.extract_closed false

namespace PureVeirTest.ReuseJp

abbrev Cell := Nat × Nat
def same (c d : Cell) : Bool := c.1 == d.1 && c.2 == d.2
def alive (g : List Cell) (c : Cell) : Bool := g.any fun d => same c d
def neighbours : Cell → List Cell
  | (x, y) =>
    [(x - 1, y - 1), (x - 1, y), (x - 1, y + 1), (x, y - 1), (x, y + 1), (x + 1, y - 1), (x + 1, y), (x + 1, y + 1)]
def survivors (g : List Cell) : List Cell :=
  g.filter fun c =>
    let k := ((neighbours c).filter (alive g)).length
    k == 2 || k == 3
def tally (c : Cell) : List (Cell × Nat) → List (Cell × Nat)
  | [] => [(c, 1)]
  | (d, k) :: l => if same c d then (d, k + 1) :: l else (d, k) :: tally c l
/-- `List.flatMap` runs over an array, which the counting harness does not link. -/
def allNb : List Cell → List Cell
  | [] => []
  | c :: g => neighbours c ++ allNb g
def births (g : List Cell) : List Cell :=
  let dead := (allNb g).filter fun c => !alive g c
  ((dead.foldl (fun l c => tally c l) []).filter fun e => e.2 == 3).map (·.1)
def generation (g : List Cell) : List Cell := survivors g ++ births g
def generations : Nat → List Cell → List Cell
  | 0, g => g
  | n + 1, g => generations n (generation g)
/-- A glider, two generations. -/
def lifeT : Nat := (generations 2 [(11, 10), (12, 11), (10, 12), (11, 12), (12, 12)]).foldl (fun s c => s * 3 + c.1 + c.2) 0
def tallyT : Nat := (([(1, 2), (3, 4), (1, 2), (5, 6), (3, 4), (3, 4)] : List Cell).foldl (fun l c => tally c l) []).foldl
  (fun s e => s * 5 + e.2) 0

@[noinline] def mk : Nat → List Nat
  | 0 => []
  | n + 1 => n :: mk n
@[noinline] def sum : List Nat → Nat
  | [] => 0
  | x :: l => x + sum l

/-- The value of the new cell is chosen first: every path reaches the join point. -/
@[noinline] def clampL (a b : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => let y := if x < a then a else if b < x then b else x
              let z := if y % 3 == 0 then y + 1 else if y % 3 == 1 then y + 2 else y
              z :: clampL a b l
def clampT : Nat := sum (clampL 3 7 (mk 12))

/-- One path does not reach the join point and builds no cell. -/
@[noinline] def dropL (a b : Nat) : List Nat → List Nat
  | [] => []
  | x :: l => if x == a then l else (if x == b || x == b + 2 then x + 10 else x + 20) :: dropL a b l
def dropT : Nat := sum (dropL 1 4 (mk 9))

/-- A path builds a cell before the test and one after it. -/
@[noinline] def twoL (a b : Nat) : List Nat → List Nat
  | [] => []
  | x :: l =>
    let r := if x < a then [x] else if x < b then [x + 1] else []
    if x == a || x == b then r else x :: r ++ twoL a b l
def twoT : Nat := sum (twoL 3 6 (mk 9))

@[noinline] def cons2 (x : Nat) (l : List Nat) : List Nat := x :: l
/-- The new cells take nothing from the list, so the list is borrowed if its cells are not reused; `sharedT` keeps it. -/
@[noinline] def tagL (a b : Nat) : List Nat → List Nat
  | [] => cons2 a (mk 0)
  | x :: l => let y := if x == a then b else if x == b then a else x + a
              [y * y + sum l]
@[noinline] def tagN (l : List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sum (tagL n (n + 1) l) + tagN l n
def sharedT : Nat := let l := mk 6; tagN l 5 + sum l

/-- A cell is built on each path before the join point, and in the join point only for one element. -/
@[noinline] def rareL (a b : Nat) : List Nat → Nat → Nat
  | [], s => s
  | x :: l, s =>
    let t := if x < b then sum (cons2 x [s]) else if x == b then s else x
    if t * t + 1 == a then sum (cons2 t [t]) else rareL a b l t
def rareT : Nat := rareL 0 100 (mk 9) 0

/-- Insertion in a sorted association list with a test on pairs. -/
@[noinline] def insK (k v : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(k, v)]
  | (a, b) :: l => if a == k && b != v || b == 0 then (a, b + v) :: l else (a, b) :: insK k v l
def insT : Nat := ((mk 9).foldl (fun l x => insK (x % 4) x l) []).foldl (fun s e => s * 3 + e.1 + e.2) 0

end PureVeirTest.ReuseJp
