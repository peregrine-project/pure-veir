/-!
# Programs that return a part of an object

A lookup returns an element of a list that is used again; a path returns a subtree; `pickLast` drops the list after the
lookup; `unionL` is a union-find on a list of parents; `both` returns a parameter in one branch and a field in the other;
`takeIt` stores the element that it finds in a new object; `viaJp` returns the field through a join point.
-/

set_option compiler.extract_closed false

namespace PureVeirTest.BorrowRet

inductive Tree where
  | leaf
  | node (l : Tree) (x : Nat × Nat) (r : Tree)

@[noinline] def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (n, n * 7 % 5) :: pairs n
@[noinline] def look (d : Nat × Nat) : List (Nat × Nat) → Nat → Nat × Nat
  | [], _ => d
  | p :: l, k => if p.1 == k then p else look d l k
@[noinline] def lookAll (l : List (Nat × Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 => (look (0, 0) l n).2 + lookAll l n
/-- Each lookup reads the list, which stays alive. -/
def lookT : Nat := lookAll (pairs 12) 12

/-- The list dies with the lookup. -/
@[noinline] def pickLast (n : Nat) : Nat := (look (5, 5) (pairs n) 0).1
def pickT : Nat := pickLast 9

@[noinline] def findB (p : Nat → Bool) : List Nat → Option Nat
  | [] => none
  | x :: l => if p x then some x else findB p l
def findT : Nat := let l := [3, 5, 8, 9]; ((findB (· > 6) l).getD 0) + ((findB (· > 60) l).getD 1) + l.length

def nthT : Nat := let l := pairs 10; (l.getD 3 (0, 0)).2 + (l.getD 30 (4, 4)).2 + (l.getD 9 (0, 0)).1

@[noinline] def build : Nat → Nat → Tree
  | 0, _ => .leaf
  | d + 1, x => .node (build d (2 * x)) (x, x + 1) (build d (2 * x + 1))
@[noinline] def down : Tree → Nat → Tree
  | .leaf, _ => .leaf
  | .node l x r, 0 => .node l x r
  | .node l _ r, k + 1 => if k % 2 == 0 then down l k else down r k
@[noinline] def topX : Tree → Nat
  | .leaf => 0
  | .node _ x _ => x.1
@[noinline] def paths (t : Tree) : Nat → Nat
  | 0 => 0
  | k + 1 => topX (down t k) + paths t k
/-- A path returns a subtree. -/
def pathT : Nat := paths (build 4 1) 5

@[noinline] def parent : List Nat → Nat → Nat
  | [], i => i
  | p :: l, i => match i with | 0 => p | i + 1 => parent l i
@[noinline] def rootL (l : List Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => let p := parent l x; if p == x then x else rootL l n p
@[noinline] def setL : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | p :: l, i, v => match i with | 0 => v :: l | i + 1 => p :: setL l i v
@[noinline] def unionL (l : List Nat) (x y : Nat) : List Nat := setL l (rootL l 20 x) (rootL l 20 y)
@[noinline] def joinsL : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => joinsL n (unionL l n (n + 2))
def unionT : Nat := let l := joinsL 6 (List.range 8); (List.range 8).foldl (fun s x => s * 3 + rootL l 20 x) 0

@[noinline] def both (a : List Nat) (t : Nat × List Nat) (b : Bool) : List Nat := if b then a else t.2
@[noinline] def len : List Nat → Nat
  | [] => 0
  | _ :: l => len l + 1
@[noinline] def bothN (a : List Nat) (t : Nat × List Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => len (both a t (n % 2 == 0)) + bothN a t n
def bothT : Nat := let l := List.range 4; bothN l (3, 7 :: l) 6

/-- The element goes into a new object, so its list is still consumed by the use of a field. -/
@[noinline] def takeIt : List (Nat × Nat) → Nat → List (Nat × Nat)
  | [], _ => []
  | p :: l, k => if p.1 == k then [p] else takeIt l k
@[noinline] def takes (l : List (Nat × Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 => (match takeIt l n with | [] => 0 | p :: _ => p.2) + takes l n
def takeT : Nat := takes (pairs 8) 8

@[noinline] def viaJp (t : (Nat × Nat) × (Nat × Nat)) (n : Nat) : Nat × Nat :=
  let p := if n % 3 == 0 then t.1 else if n % 3 == 1 then t.2 else t.1
  p
@[noinline] def viaN (t : (Nat × Nat) × (Nat × Nat)) : Nat → Nat
  | 0 => 0
  | n + 1 => (viaJp t n).1 + viaN t n
def viaT : Nat := viaN ((1, 2), (3, 4)) 9

/-- A loop that returns the rest of its list, after which the list is dead. -/
@[noinline] def dropW : List Nat → Nat → List Nat
  | [], _ => []
  | x :: l, k => if x < k then dropW l k else x :: l
@[noinline] def dropAll (l : List Nat) : Nat → Nat
  | 0 => len l
  | n + 1 => len (dropW l n) + dropAll l n
def dropT : Nat := dropAll (List.range 9) 9 + len (dropW (List.range 12) 5)

/-- The tail is returned, and the list was not used by others. -/
@[noinline] def tl : List Nat → List Nat
  | [] => []
  | _ :: l => l
@[noinline] def tls : Nat → List Nat → Nat
  | 0, l => len l
  | n + 1, l => tls n (tl l)
def tlT : Nat := tls 5 (List.range 9)

/-! The returned field is changed in place afterwards. If `step` borrows the pair, the pair lives during `bump`, and
`bump` finds each cell shared. -/

@[noinline] def fstL (p : List Nat × Nat) : List Nat := p.1
@[noinline] def bump : List Nat → List Nat
  | [] => []
  | x :: l => (x + 1) :: bump l
@[noinline] def step (p : List Nat × Nat) : List Nat := bump (fstL p)
def stepT : Nat := len (step (List.range 9, 3))

/-- The same through a second function and a loop that returns an element. -/
@[noinline] def lookL : List (Nat × List Nat) → Nat → List Nat
  | [], _ => []
  | p :: l, k => if p.1 == k then p.2 else lookL l k
@[noinline] def lookL2 (l : List (Nat × List Nat)) (k : Nat) : List Nat := if k < 5 then lookL l k else []
@[noinline] def step2 (l : List (Nat × List Nat)) (k : Nat) : List Nat := bump (lookL2 l k)
@[noinline] def table : Nat → List (Nat × List Nat)
  | 0 => []
  | n + 1 => (n, List.range (n + 6)) :: table n
def step2T : Nat := len (step2 (table 4) 1)

/-- A number of the list is used by a constructor: the size of a list is no part of it. -/
@[noinline] def sizes (l : List Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => len l :: sizes l n
def sizesT : Nat := let l := List.range 5; len (sizes l 6) + len l

end PureVeirTest.BorrowRet
