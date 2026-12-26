import Lean

/-!
# The benchmark programs under the LCNF semantics

The programs of `benchmarks/TESTS`, copied from `benchmarks/FromLeanCommon.lean` and
`benchmarks/FromLeanCommon/*.lean` with their names, each source file in a namespace of its own
under `PureVeirTest.Bench`. `<prog>_t` is a parameterless instance of `<prog>` at a small input; it is
checked with `#lcnf_check` (see `PureVeirTest.Test.Check`) under `#guard_msgs`. The classification of
the results is not part of this repository.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

-- from benchmarks/FromLeanCommon.lean
namespace PureVeirTest.Bench.Top
/-
Test programs to be used with the "runonce" or "repeat" runners.
Since they don't depend on the argument Lean's closed term extraction must be deactivated to avoid adding startup overhead to everything.
Not really interesting for benchmarking I think.
-/
set_option compiler.extract_closed false in
def unit (_: Unit): Unit := .unit

set_option compiler.extract_closed false in
def demo0 (_: Unit): List Unit := [.unit, .unit, .unit]

set_option compiler.extract_closed false in
def demo1 (_: Unit): List Bool := List.replicate 5000 true |>.append <| List.replicate 3000 false

set_option compiler.extract_closed false in
def demo1_tc (_: Unit): List Bool := List.replicate 5000 true ++ List.replicate 3000 false

def repeat2 (x y: α) (n: Nat): List α :=
  match n with
  | 0 => []
  | n+1 => x :: y :: repeat2 x y n

set_option compiler.extract_closed false in
def demo2 (_: Unit) := List.map not (repeat2 true false 100)

set_option compiler.extract_closed false in
def demo3 (_: Unit) := and

set_option compiler.extract_closed false in
def cube (_: Unit) := 300^3

/-
Programs to be compiled with the "natio" runner, more interesting to benchmark.
-/

-- List.sum has a bug which causes the csimp List.foldr -> List.foldrTR not to apply, which leads to stack overflows.
-- https://github.com/leanprover/lean4/issues/7750
def list_sum_foldl n := List.replicate n 1 |>.foldl Nat.add 0

def list_sum_foldr n := List.replicate n 1 |>.foldr Nat.add 0

def list_sum_rev n := List.replicate n 1 |>.foldl Nat.add 0

def shared_list_sum_foldl n :=
  let l := List.replicate n 1
  let res := l.foldl Nat.add 0
  res + l[0]!

def shared_list_sum_foldr n :=
  let l := List.replicate n 1
  let res := l.foldr Nat.add 0
  res + l[0]!

def shared_list_sum_rev n :=
  let l := List.replicate n 1
  let res := l.reverse.foldl Nat.add 0
  res + l[0]!

def triangle_foldl (n: Nat) := List.range n |>.foldl Nat.add 0

def triangle_rec: Nat -> Nat
  | 0 => 0
  | n+1 => triangle_rec n + n

def triangle_acc_loop (acc: Nat): Nat -> Nat
  | 0 => acc
  | n+1 => triangle_acc_loop (n + acc) n

def triangle_acc := triangle_acc_loop 0

def iflazy (n: Nat): Nat := if n = 0 then 42 else iflazy (n-1)

mutual
def even: Nat -> Nat
  | 0 => 1
  | n+1 => odd n
def odd: Nat -> Nat
  | 0 => 0
  | n+1 => even n
end

-- Test whether Int.casesOn is implemented correctly (not for use as a benchmark).
-- add the line "intcases:natio" to TESTS to build.
/-
def intcases (n: Nat): Nat :=
  let i := Int.ofNat n
  match i - 10 with
  | .ofNat n => n
  | .negSucc n => n
-/

end PureVeirTest.Bench.Top

-- from benchmarks/FromLeanCommon/binarytrees.lean
namespace PureVeirTest.Bench.F_binarytrees
/-
Example binarytrees.lean from the Counting Bean tests, with some modifications:
- UInt32 has been replaced with Nat
- Async Tasks have been removed and replaced with synchronous operations
- I/O functions have been axiomatized and string literals removed
-/
namespace BinaryTrees

inductive Tree
  | nil
  | node (l r : Tree)
instance : Inhabited Tree := ⟨.nil⟩

-- This function has an extra argument to suppress the
-- common sub-expression elimination optimization
partial def make' (n d : Nat) : Tree :=
  if d = 0 then .node .nil .nil
  else .node (make' n (d - 1)) (make' (n + 1) (d - 1))

-- build a tree
def make (d : Nat) := make' d d

def check : Tree → Nat
  | .nil => 0
  | .node l r => 1 + check l + check r

def minN := 4

-- allocate and check lots of trees
partial def sumT (d i t : Nat) : Nat :=
  if i = 0 then t
  else
    let a := check (make d)
    sumT d (i-1) (t + a)

-- generate many trees
partial def depth (d m : Nat) : List (Nat × Nat × Nat) :=
  if d ≤ m then
    let n := 2 ^ (m - d + minN)
    (n, d, sumT d n 0) :: depth (d+2) m
  else []
end BinaryTrees

open BinaryTrees

def binarytrees (n: Nat): Nat :=
  -- let maxN := Nat.max (minN + 2) n
  let maxN := n
  let stretchN := maxN + 1

  -- stretch memory tree
  let c := check (make stretchN)
  -- out "stretch tree" stretchN c

  -- allocate a long lived tree
  let long := make maxN

  -- allocate, walk, and deallocate many bottom-up binary trees
  let vs := (depth minN maxN)  -- `using` (parList $ evalTuple3 r0 r0 rseq)
  -- vs.forM (fun (m, d, i) => out s!"{m}\t trees" d i.get)
  let v := vs.map (fun (m, d, i) => m + d + i) |>.foldl Nat.add 0

  -- confirm the long-lived binary tree still exists
  -- out "long lived tree" maxN (check long)
  let l := check long
  c + v + l

end PureVeirTest.Bench.F_binarytrees

-- from benchmarks/FromLeanCommon/const_fold.lean
namespace PureVeirTest.Bench.F_const_fold
inductive Expr
| Var : Nat → Expr
| Val : Nat → Expr
| Add : Expr → Expr → Expr
| Mul : Expr → Expr → Expr

namespace Expr
open Nat

def mkExpr : Nat → Nat → Expr
| 0,     v => if v = 0 then Var 1 else Val v
| n+1,   v => Add (mkExpr n (v+1)) (mkExpr n (v-1))

def appendAdd : Expr → Expr → Expr
| Add e₁ e₂,   e₃ => Add e₁ (appendAdd e₂ e₃)
| e₁,          e₂ => Add e₁ e₂

def appendMul : Expr → Expr → Expr
| Mul e₁ e₂,   e₃ => Mul e₁ (appendMul e₂ e₃)
| e₁,          e₂ => Mul e₁ e₂

def reassoc : Expr → Expr
| Add e₁ e₂   =>
  let e₁' := reassoc e₁;
  let e₂' := reassoc e₂;
  appendAdd e₁' e₂'
| Mul e₁ e₂   =>
  let e₁' := reassoc e₁;
  let e₂' := reassoc e₂;
  appendMul e₁' e₂'
| e => e

def constFolding : Expr → Expr
| Add e₁ e₂   =>
  let e₁ := constFolding e₁;
  let e₂ := constFolding e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a+b)
   | Val a, Add e (Val b) => Add (Val (a+b)) e
   | Val a, Add (Val b) e => Add (Val (a+b)) e
   | _,     _             => Add e₁ e₂)
| Mul e₁ e₂   =>
  let e₁ := constFolding e₁;
  let e₂ := constFolding e₂;
  (match e₁, e₂ with
   | Val a, Val b         => Val (a*b)
   | Val a, Mul e (Val b) => Mul (Val (a*b)) e
   | Val a, Mul (Val b) e => Mul (Val (a*b)) e
   | _,     _             => Mul e₁ e₂)
| e         => e

def size : Expr → Nat
| Add l r   => size l + size r + 1
| Mul l r   => size l + size r + 1
| Val _ | Var _ => 1

def eval : Expr → Nat
| Var _   => 0
| Val v   => v
| Add l r   => eval l + eval r
| Mul l r   => eval l * eval r

end Expr

open Expr

def const_fold (n: Nat): Nat:=
  let e  := (mkExpr n 1)
  let v₁ := eval e
  let v₂ := eval (constFolding (reassoc e))
  v₁ + v₂

end PureVeirTest.Bench.F_const_fold

-- from benchmarks/FromLeanCommon/deriv.lean
namespace PureVeirTest.Bench.F_deriv
/- Benchmark for new code generator -/
/-
Adaptations to make it run with erasure to λbox:
- removed IO wrapper and printing
-/

namespace Deriv

inductive Expr
| Val : Int → Expr
| Var : Nat → Expr
| Add : Expr → Expr → Expr
| Mul : Expr → Expr → Expr
| Pow : Expr → Expr → Expr
| Ln  : Expr → Expr

namespace Expr

partial def pown : Int → Int → Int
| _, 0 => 1
| a, 1 => a
| a, n =>
  let b := pown a (n / 2);
  b * b * (if n % 2 = 0 then 1 else a)

partial def add : Expr → Expr → Expr
| Val n,     Val m           => Val (n + m)
| Val 0,     f               => f
| f,         Val 0           => f
| f,         Val n           => add (Val n) f
| Val n,     Add (Val m) f   => add (Val (n+m)) f
| f,         Add (Val n) g   => add (Val n) (add f g)
| Add f g,   h               => add f (add g h)
| f,         g               => Add f g

partial def mul : Expr → Expr → Expr
| Val n,     Val m           => Val (n*m)
| Val 0,     _               => Val 0
| _,         Val 0           => Val 0
| Val 1,     f               => f
| f,         Val 1           => f
| f,         Val n           => mul (Val n) f
| Val n,     Mul (Val m) f   => mul (Val (n*m)) f
| f,         Mul (Val n) g   => mul (Val n) (mul f g)
| Mul f g,   h               => mul f (mul g h)
| f,         g               => Mul f g

def pow : Expr → Expr → Expr
| Val m,   Val n   => Val (pown m n)
| _,       Val 0   => Val 1
| f,       Val 1   => f
| Val 0,   _       => Val 0
| f,       g       => Pow f g

def ln : Expr → Expr
| Val 1   => Val 0
| f       => Ln f

def d (x : Nat) : Expr → Expr
| Val _     => Val 0
| Var y     => if x = y then Val 1 else Val 0
| Add f g   => add (d x f) (d x g)
| Mul f g   => add (mul f (d x g)) (mul g (d x f))
| Pow f g   => mul (pow f g) (add (mul (mul g (d x f)) (pow f (Val (-1)))) (mul (ln f) (d x g)))
| Ln f      => mul (d x f) (pow f (Val (-1)))

def count : Expr → Nat
| Val _   => 1
| Var _   => 1
| Add f g   => count f + count g
| Mul f g   => count f + count g
| Pow f g   => count f + count g
| Ln f      => count f

def nestAux (s : Nat) (f : Nat → Expr → Expr) : Nat → Expr → Expr
| 0,       e => e
| m@(n+1), e => f (s - m) e |> nestAux s f n

def nest (f : Nat → Expr → Expr) (n : Nat) (e : Expr) : Expr :=
nestAux n f n e

def deriv (_ : Nat) (e : Expr) : Expr :=
  d 0 e

end Expr
end Deriv

open Deriv Expr

def deriv (n: Nat): Nat :=
  let e := pow (Var 0) (Var 0);
  nest Deriv.Expr.deriv n e |> count

end PureVeirTest.Bench.F_deriv

-- from benchmarks/FromLeanCommon/qsort.lean
namespace PureVeirTest.Bench.F_qsort
/- Removed printing and switched to using the regular Array.qsort. -/

namespace Qsort

abbrev Elem := Nat

def badRand (seed : Elem) : Elem :=
(seed * 1664525 + 1013904223) % UInt32.size

def mkRandomArray : Nat → Elem → Array Elem → Array Elem
| 0,   _, as => as
| i+1, seed, as => mkRandomArray i (badRand seed) (as.push seed)

-- return 0 if sorted and 1 if not
partial def checkSortedAux (a : Array Elem) : Nat → Nat
| i =>
  if i < a.size - 1 then
    if a[i]! <= a[i+1]! then checkSortedAux a (i+1) else 1
  else
    0

end Qsort
open Qsort

def qsort (n: Nat): Nat :=
  List.range n
  |>.map (fun i =>
    let xs := mkRandomArray i i Array.empty
    let xs := Array.qsort xs (fun a b => a < b)
    checkSortedAux xs 0)
  |>.foldl Nat.add 0

end PureVeirTest.Bench.F_qsort

-- from benchmarks/FromLeanCommon/qsort_fin.lean
namespace PureVeirTest.Bench.F_qsort_fin
/- A version of the qsort benchmark operating on `Fin n` to test pruning and unboxing. -/

namespace QsortFin

abbrev Elem := Fin UInt32.size

def badRand (seed : Elem) : Elem :=
  -- Using the default ofNat instance for Fin inserts a runtime modulo operation silently.
  -- Recall that operations on Fin n are performed modulo n, so this is the same as the version with raw `Nat`s.
  seed * ⟨1664525, by unfold UInt32.size; omega⟩ + ⟨1013904223, by unfold UInt32.size; omega⟩  

def mkRandomArray : Nat → Elem → Array Elem → Array Elem
| 0,   _, as => as
| i+1, seed, as => mkRandomArray i (badRand seed) (as.push seed)

-- return 0 if sorted and 1 if not
partial def checkSortedAux (a : Array Elem) : Nat → Nat
| i =>
  if i < a.size - 1 then
    if a[i]! <= a[i+1]! then checkSortedAux a (i+1) else 1
  else
    0

end QsortFin
open QsortFin

def qsort_fin (n: Nat): Nat :=
  List.range n
  |>.map (fun i =>
    let xs := mkRandomArray i (Fin.ofNat _ i) Array.empty
    let xs := Array.qsort xs (fun a b => a < b)
    checkSortedAux xs 0)
  |>.foldl Nat.add 0

end PureVeirTest.Bench.F_qsort_fin

-- from benchmarks/FromLeanCommon/qsort_single.lean
namespace PureVeirTest.Bench.F_qsort_single
/- Removed printing and switched to using the regular Array.qsort. -/

namespace QsortSingle

abbrev Elem := Nat

def badRand (seed : Elem) : Elem :=
(seed * 1664525 + 1013904223) % UInt32.size

def mkRandomArray : Nat → Elem → Array Elem → Array Elem
| 0,   _, as => as
| i+1, seed, as => mkRandomArray i (badRand seed) (as.push seed)

-- return 0 if sorted and 1 if not
partial def checkSortedAux (a : Array Elem) : Nat → Nat
| i =>
  if i < a.size - 1 then
    if a[i]! <= a[i+1]! then checkSortedAux a (i+1) else 1
  else
    0

end QsortSingle
open QsortSingle

def qsort_single (n: Nat): Nat :=
  let xs := mkRandomArray n n Array.empty
  let xs := Array.qsort xs (fun a b => a < b)
  checkSortedAux xs 0

end PureVeirTest.Bench.F_qsort_single

-- from benchmarks/FromLeanCommon/rbmap_beans.lean
namespace PureVeirTest.Bench.F_rbmap_beans
/-
Copyright (c) 2017 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Sebastian Ullrich
-/
namespace RBMapBeans

inductive Color
  | red | black

inductive Tree where
  | leaf
  | node : Color → Tree → Nat → Bool → Tree → Tree

def fold (f : Nat → Bool → σ → σ) : Tree → σ → σ
  | .leaf,           b => b
  | .node _ l k v r, b => fold f r (f k v (fold f l b))

@[inline]
def balance1 : Nat → Bool → Tree → Tree → Tree
  | kv, vv, t, .node _ (.node .red l kx vx r₁) ky vy r₂   => .node .red (.node .black l kx vx r₁) ky vy (.node .black r₂ kv vv t)
  | kv, vv, t, .node _ l₁ ky vy (.node .red l₂ kx vx r)   => .node .red (.node .black l₁ ky vy l₂) kx vx (.node .black r kv vv t)
  | kv, vv, t, .node _ l  ky vy r                         => .node .black (.node .red l ky vy r) kv vv t
  | _,  _,  _, _                                          => .leaf

@[inline]
def balance2 : Tree → Nat → Bool → Tree → Tree
  | t, kv, vv, .node _ (.node .red l kx₁ vx₁ r₁) ky vy r₂  => .node .red (.node .black t kv vv l) kx₁ vx₁ (.node .black r₁ ky vy r₂)
  | t, kv, vv, .node _ l₁ ky vy (.node .red l₂ kx₂ vx₂ r₂) => .node .red (.node .black t kv vv l₁) ky vy (.node .black l₂ kx₂ vx₂ r₂)
  | t, kv, vv, .node _ l ky vy r                           => .node .black t kv vv (.node .red l ky vy r)
  | _, _,  _,  _                                           => .leaf

def isRed : Tree → Bool
  | .node .red .. => true
  | _             => false

def ins (kx : Nat) (vx : Bool) : Tree → Tree
  | .leaf => .node .red .leaf kx vx .leaf
  | .node .red a ky vy b =>
    (if kx < ky then .node .red (ins kx vx a) ky vy b
     else if kx = ky then .node .red a kx vx b
     else .node .red a ky vy (ins kx vx b))
  | .node .black a ky vy b =>
      if kx < ky then
        (if isRed a then balance1 ky vy b (ins kx vx a)
         else .node .black (ins kx vx a) ky vy b)
      else if kx = ky then .node .black a kx vx b
      else if isRed b then balance2 a ky vy (ins kx vx b)
      else .node .black a ky vy (ins kx vx b)

def setBlack : Tree → Tree
  | .node _ l k v r   => .node .black l k v r
  | e                 => e

def insert (k : Nat) (v : Bool) (t : Tree) : Tree :=
  if isRed t then setBlack (ins k v t)
  else ins k v t

def mkMapAux : Nat → Tree → Tree
  | 0,   m => m
  | n+1, m => mkMapAux n (insert n (n % 10 = 0) m)

def mkMap (n : Nat) :=
  mkMapAux n .leaf

end RBMapBeans

def rbmap_beans (n: Nat): Nat :=
  let m := RBMapBeans.mkMap n
  let v := RBMapBeans.fold (fun _ v r => if v then r + 1 else r) m 0
  v

end PureVeirTest.Bench.F_rbmap_beans

-- from benchmarks/FromLeanCommon/rbmap_std.lean
namespace PureVeirTest.Bench.F_rbmap_std
-- import Lean.Data.RBMap
/-
Importing from Lean.Data.RBMap imports the entirety of Lean,
which leads to a runtime (!) overhead of about 50ms.
https://leanprover.zulipchat.com/#narrow/channel/270676-lean4/topic/.60import.20Lean.60.20influencing.20executable.20startup.20time
Instead, inlined the necessary bits.
-/

namespace RBMapStd
universe u v

inductive RBColor where
  | red | black

inductive RBNode (α : Type u) (β : α → Type v) where
  | leaf                                                                                        : RBNode α β
  | node  (color : RBColor) (lchild : RBNode α β) (key : α) (val : β key) (rchild : RBNode α β) : RBNode α β

namespace RBNode
variable {α : Type u} {β : α → Type v} {σ : Type w}

open RBColor Nat

-- @[specialize] def fold (f : σ → (k : α) → β k → σ) : (init : σ) → RBNode α β → σ
def fold (f : σ → (k : α) → β k → σ) : (init : σ) → RBNode α β → σ
  | b, leaf           => b
  | b, node _ l k v r => fold f (f (fold f b l) k v) r

-- the first half of Okasaki's `balance`, concerning red-red sequences in the left child
@[inline] def balance1 : RBNode α β → (a : α) → β a → RBNode α β → RBNode α β
  | node red (node red a kx vx b) ky vy c, kz, vz, d
  | node red a kx vx (node red b ky vy c), kz, vz, d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a,                                     kx, vx, b => node black a kx vx b

-- the second half, concerning red-red sequences in the right child
@[inline] def balance2 : RBNode α β → (a : α) → β a → RBNode α β → RBNode α β
  | a, kx, vx, node red (node red b ky vy c) kz vz d
  | a, kx, vx, node red b ky vy (node red c kz vz d) => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, b                                     => node black a kx vx b

def isRed : RBNode α β → Bool
  | node red .. => true
  | _           => false

def isBlack : RBNode α β → Bool
  | node black .. => true
  | _             => false

section Insert

variable (cmp : α → α → Ordering)

@[specialize] def ins : RBNode α β → (k : α) → β k → RBNode α β
  | leaf,               kx, vx => node red leaf kx vx leaf
  | node red a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => node red (ins a kx vx) ky vy b
    | Ordering.gt => node red a ky vy (ins b kx vx)
    | Ordering.eq => node red a kx vx b
  | node black a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => balance1 (ins a kx vx) ky vy b
    | Ordering.gt => balance2 a ky vy (ins b kx vx)
    | Ordering.eq => node black a kx vx b

def setBlack : RBNode α β → RBNode α β
  | node _ l k v r => node black l k v r
  | e              => e

@[specialize] def insert (t : RBNode α β) (k : α) (v : β k) : RBNode α β :=
  if isRed t then setBlack (ins cmp t k v)
  else ins cmp t k v

end Insert

def setRed : RBNode α β → RBNode α β
  | node _ a k v b => node red a k v b
  | e              => e

def balLeft : RBNode α β → (k : α) → β k → RBNode α β → RBNode α β
  | node red a kx vx b,   k, v, r                    => node red (node black a kx vx b) k v r
  | l, k, v, node black a ky vy b                    => balance2 l k v (node red a ky vy b)
  | l, k, v, node red (node black a ky vy b) kz vz c => node red (node black l k v a) ky vy (balance2 b kz vz (setRed c))
  | l, k, v, r                                       => node red l k v r -- unreachable

def balRight (l : RBNode α β) (k : α) (v : β k) (r : RBNode α β) : RBNode α β :=
  match r with
  | (node red b ky vy c) => node red l k v (node black b ky vy c)
  | _ => match l with
    | node black a kx vx b                    => balance1 (node red a kx vx b) k v r
    | node red a kx vx (node black b ky vy c) => node red (balance1 (setRed a) kx vx b) ky vy (node black c k v r)
    | _                                       => node red l k v r -- unreachable

/-- The number of nodes in the tree. -/
@[local simp] def size : RBNode α β → Nat
  | leaf => 0
  | node _ x _ _ y => x.size + y.size + 1

def appendTrees :  RBNode α β → RBNode α β → RBNode α β
  | leaf, x => x
  | x, leaf => x
  | node red a kx vx b,   node red c ky vy d   =>
    match appendTrees b c with
    | node red b' kz vz c' => node red (node red a kx vx b') kz vz (node red c' ky vy d)
    | bc                   => node red a kx vx (node red bc ky vy d)
  | node black a kx vx b,   node black c ky vy d   =>
     match appendTrees b c with
     | node red b' kz vz c' => node red (node black a kx vx b') kz vz (node black c' ky vy d)
     | bc                   => balLeft a kx vx (node black bc ky vy d)
   | a, node red b kx vx c   => node red (appendTrees a b) kx vx c
   | node red a kx vx b,   c => node red a kx vx (appendTrees b c)
termination_by x y => x.size + y.size

section Erase

variable (cmp : α → α → Ordering)

@[specialize] def del (x : α) : RBNode α β → RBNode α β
  | leaf           => leaf
  | node _ a y v b =>
    match cmp x y with
    | Ordering.lt =>
      if a.isBlack then balLeft (del x a) y v b
      else node red (del x a) y v b
    | Ordering.gt =>
      if b.isBlack then balRight a y v (del x b)
      else node red a y v (del x b)
    | Ordering.eq => appendTrees a b

@[specialize] def erase (x : α) (t : RBNode α β) : RBNode α β :=
  let t := del cmp x t;
  t.setBlack

end Erase

inductive WellFormed (cmp : α → α → Ordering) : RBNode α β → Prop where
  | leafWff : WellFormed cmp leaf
  | insertWff {n n' : RBNode α β} {k : α} {v : β k} : WellFormed cmp n → n' = insert cmp n k v → WellFormed cmp n'
  | eraseWff {n n' : RBNode α β} {k : α} : WellFormed cmp n → n' = erase cmp k n → WellFormed cmp n'

end RBNode

open RBNode

def RBMap (α : Type u) (β : Type v) (cmp : α → α → Ordering) : Type (max u v) :=
  {t : RBNode α (fun _ => β) // t.WellFormed cmp }

@[inline] def mkRBMap (α : Type u) (β : Type v) (cmp : α → α → Ordering) : RBMap α β cmp :=
  ⟨leaf, WellFormed.leafWff⟩

@[inline] def RBMap.empty {α : Type u} {β : Type v} {cmp : α → α → Ordering} : RBMap α β cmp :=
  mkRBMap ..

namespace RBMap

@[inline] def insert : RBMap α β cmp → α → β → RBMap α β cmp
  | ⟨t, w⟩, k, v => ⟨t.insert cmp k v, WellFormed.insertWff w rfl⟩

@[inline] def fold (f : σ → α → β → σ) : (init : σ) → RBMap α β cmp → σ
  | b, ⟨t, _⟩ => t.fold f b

end RBMap

-- Unsure why this isn't already defined somewhere.
def cmp (n m : Nat) : Ordering :=
  bif n.blt m then .lt
  else bif m.blt n then .gt
  else .eq

abbrev Tree := RBMap Nat Bool cmp

def mkMapAux : Nat → Tree → Tree
  | 0,   m => m
  | n+1, m => mkMapAux n (RBMap.insert m n (n % 10 = 0))

def mkMap (n : Nat) :=
  mkMapAux n RBMap.empty

end RBMapStd

def rbmap_std (n: Nat): Nat :=
  let m := RBMapStd.mkMap n
  let v := m.fold (fun r _ v => if v then r + 1 else r) 0
  v

end PureVeirTest.Bench.F_rbmap_std

-- from benchmarks/FromLeanCommon/rbmap_mono.lean
namespace PureVeirTest.Bench.F_rbmap_mono
/-
This is rbmap_std with the code specialized for maps Nat -> Bool. Maps still carry the invariant.
-/

namespace RBMapMono

inductive RBColor where
  | red | black

inductive RBNode where
  | leaf                                                                                        : RBNode
  | node  (color : RBColor) (lchild : RBNode) (key : Nat) (val : Bool) (rchild : RBNode) : RBNode

namespace RBNode
variable {α : Type u} {β : α → Type v} {σ : Type w}

open RBColor Nat

-- @[specialize] def fold (f : σ → (k : α) → β k → σ) : (init : σ) → RBNode → σ
def fold (f : σ → Nat → Bool → σ) : (init : σ) → RBNode → σ
  | b, leaf           => b
  | b, node _ l k v r => fold f (f (fold f b l) k v) r

-- the first half of Okasaki's `balance`, concerning red-red sequences in the left child
@[inline] def balance1 : RBNode → Nat → Bool → RBNode → RBNode
  | node red (node red a kx vx b) ky vy c, kz, vz, d
  | node red a kx vx (node red b ky vy c), kz, vz, d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a,                                     kx, vx, b => node black a kx vx b

-- the second half, concerning red-red sequences in the right child
@[inline] def balance2 : RBNode → Nat → Bool → RBNode → RBNode
  | a, kx, vx, node red (node red b ky vy c) kz vz d
  | a, kx, vx, node red b ky vy (node red c kz vz d) => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, b                                     => node black a kx vx b

def isRed : RBNode → Bool
  | node red .. => true
  | _           => false

def isBlack : RBNode → Bool
  | node black .. => true
  | _             => false

def cmp (n m : Nat) : Ordering :=
  bif n.blt m then .lt
  else bif m.blt n then .gt
  else .eq

section Insert

def ins : RBNode → Nat → Bool → RBNode
  | leaf,               kx, vx => node red leaf kx vx leaf
  | node red a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => node red (ins a kx vx) ky vy b
    | Ordering.gt => node red a ky vy (ins b kx vx)
    | Ordering.eq => node red a kx vx b
  | node black a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => balance1 (ins a kx vx) ky vy b
    | Ordering.gt => balance2 a ky vy (ins b kx vx)
    | Ordering.eq => node black a kx vx b

def setBlack : RBNode → RBNode
  | node _ l k v r => node black l k v r
  | e              => e

def insert (t : RBNode) (k : Nat) (v : Bool) : RBNode :=
  if isRed t then setBlack (ins t k v)
  else ins t k v

end Insert

def setRed : RBNode → RBNode
  | node _ a k v b => node red a k v b
  | e              => e

def balLeft : RBNode → Nat → Bool → RBNode → RBNode
  | node red a kx vx b,   k, v, r                    => node red (node black a kx vx b) k v r
  | l, k, v, node black a ky vy b                    => balance2 l k v (node red a ky vy b)
  | l, k, v, node red (node black a ky vy b) kz vz c => node red (node black l k v a) ky vy (balance2 b kz vz (setRed c))
  | l, k, v, r                                       => node red l k v r -- unreachable

def balRight (l : RBNode) (k : Nat) (v : Bool) (r : RBNode) : RBNode :=
  match r with
  | (node red b ky vy c) => node red l k v (node black b ky vy c)
  | _ => match l with
    | node black a kx vx b                    => balance1 (node red a kx vx b) k v r
    | node red a kx vx (node black b ky vy c) => node red (balance1 (setRed a) kx vx b) ky vy (node black c k v r)
    | _                                       => node red l k v r -- unreachable

/-- The number of nodes in the tree. -/
@[local simp] def size : RBNode → Nat
  | leaf => 0
  | node _ x _ _ y => x.size + y.size + 1

def appendTrees :  RBNode → RBNode → RBNode
  | leaf, x => x
  | x, leaf => x
  | node red a kx vx b,   node red c ky vy d   =>
    match appendTrees b c with
    | node red b' kz vz c' => node red (node red a kx vx b') kz vz (node red c' ky vy d)
    | bc                   => node red a kx vx (node red bc ky vy d)
  | node black a kx vx b,   node black c ky vy d   =>
     match appendTrees b c with
     | node red b' kz vz c' => node red (node black a kx vx b') kz vz (node black c' ky vy d)
     | bc                   => balLeft a kx vx (node black bc ky vy d)
   | a, node red b kx vx c   => node red (appendTrees a b) kx vx c
   | node red a kx vx b,   c => node red a kx vx (appendTrees b c)
termination_by x y => x.size + y.size

section Erase

@[specialize] def del (x : Nat) : RBNode → RBNode
  | leaf           => leaf
  | node _ a y v b =>
    match cmp x y with
    | Ordering.lt =>
      if a.isBlack then balLeft (del x a) y v b
      else node red (del x a) y v b
    | Ordering.gt =>
      if b.isBlack then balRight a y v (del x b)
      else node red a y v (del x b)
    | Ordering.eq => appendTrees a b

@[specialize] def erase (x : Nat) (t : RBNode) : RBNode :=
  let t := del x t;
  t.setBlack

end Erase

inductive WellFormed : RBNode → Prop where
  | leafWff : WellFormed leaf
  | insertWff {n n' : RBNode} {k : Nat} {v : Bool} : WellFormed n → n' = insert n k v → WellFormed n'
  | eraseWff {n n' : RBNode} {k : Nat} : WellFormed n → n' = erase k n → WellFormed n'

end RBNode

open RBNode

def RBMap : Type :=
  {t : RBNode // t.WellFormed }

@[inline] def RBMap.empty : RBMap :=
  ⟨leaf, WellFormed.leafWff⟩

namespace RBMap

@[inline] def insert : RBMap → Nat → Bool → RBMap
  | ⟨t, w⟩, k, v => ⟨t.insert k v, WellFormed.insertWff w rfl⟩

@[inline] def fold (f : σ → Nat → Bool → σ) : (init : σ) → RBMap → σ
  | b, ⟨t, _⟩ => t.fold f b

end RBMap

abbrev Tree := RBMap

def mkMapAux : Nat → Tree → Tree
  | 0,   m => m
  | n+1, m => mkMapAux n (RBMap.insert m n (n % 10 = 0))

def mkMap (n : Nat) :=
  mkMapAux n RBMap.empty

end RBMapMono

def rbmap_mono (n: Nat): Nat :=
  let m := RBMapMono.mkMap n
  let v := m.fold (fun r _ v => if v then r + 1 else r) 0
  v

end PureVeirTest.Bench.F_rbmap_mono

-- from benchmarks/FromLeanCommon/rbmap_raw.lean
namespace PureVeirTest.Bench.F_rbmap_raw
/-
This is rbmap_std_mono but directly manipulating RBNode without the invariant.
Should correspond closely to what the "old" rbmap is doing.
-/

namespace RBMapRaw

inductive RBColor where
  | red | black

inductive RBNode where
  | leaf                                                                                        : RBNode
  | node  (color : RBColor) (lchild : RBNode) (key : Nat) (val : Bool) (rchild : RBNode) : RBNode

namespace RBNode
variable {α : Type u} {β : α → Type v} {σ : Type w}

open RBColor Nat

-- @[specialize] def fold (f : σ → (k : α) → β k → σ) : (init : σ) → RBNode → σ
def fold (f : σ → Nat → Bool → σ) : (init : σ) → RBNode → σ
  | b, leaf           => b
  | b, node _ l k v r => fold f (f (fold f b l) k v) r

-- the first half of Okasaki's `balance`, concerning red-red sequences in the left child
@[inline] def balance1 : RBNode → Nat → Bool → RBNode → RBNode
  | node red (node red a kx vx b) ky vy c, kz, vz, d
  | node red a kx vx (node red b ky vy c), kz, vz, d => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a,                                     kx, vx, b => node black a kx vx b

-- the second half, concerning red-red sequences in the right child
@[inline] def balance2 : RBNode → Nat → Bool → RBNode → RBNode
  | a, kx, vx, node red (node red b ky vy c) kz vz d
  | a, kx, vx, node red b ky vy (node red c kz vz d) => node red (node black a kx vx b) ky vy (node black c kz vz d)
  | a, kx, vx, b                                     => node black a kx vx b

def isRed : RBNode → Bool
  | node red .. => true
  | _           => false

def isBlack : RBNode → Bool
  | node black .. => true
  | _             => false

def cmp (n m : Nat) : Ordering :=
  bif n.blt m then .lt
  else bif m.blt n then .gt
  else .eq

section Insert

def ins : RBNode → Nat → Bool → RBNode
  | leaf,               kx, vx => node red leaf kx vx leaf
  | node red a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => node red (ins a kx vx) ky vy b
    | Ordering.gt => node red a ky vy (ins b kx vx)
    | Ordering.eq => node red a kx vx b
  | node black a ky vy b, kx, vx =>
    match cmp kx ky with
    | Ordering.lt => balance1 (ins a kx vx) ky vy b
    | Ordering.gt => balance2 a ky vy (ins b kx vx)
    | Ordering.eq => node black a kx vx b

def setBlack : RBNode → RBNode
  | node _ l k v r => node black l k v r
  | e              => e

def insert (t : RBNode) (k : Nat) (v : Bool) : RBNode :=
  if isRed t then setBlack (ins t k v)
  else ins t k v

end Insert

end RBNode

open RBNode

abbrev Tree := RBNode

def mkMapAux : Nat → Tree → Tree
  | 0,   m => m
  | n+1, m => mkMapAux n (m.insert n (n % 10 = 0))

def mkMap (n : Nat) :=
  mkMapAux n .leaf

end RBMapRaw

def rbmap_raw (n: Nat): Nat :=
  let m := RBMapRaw.mkMap n
  let v := m.fold (fun r _ v => if v then r + 1 else r) 0
  v

end PureVeirTest.Bench.F_rbmap_raw

-- from benchmarks/FromLeanCommon/unionfind.lean
namespace PureVeirTest.Bench.F_unionfind
namespace UnionFind

def StateT' (m : Type → Type) (σ : Type) (α : Type) := σ → m (α × σ)
namespace StateT'
variable {m : Type → Type} [Monad m] {σ : Type} {α β : Type}
@[inline] protected def pure (a : α) : StateT' m σ α := fun s => pure (a, s)
@[inline] protected def bind (x : StateT' m σ α) (f : α → StateT' m σ β) : StateT' m σ β := fun s => do let (a, s') ← x s; f a s'
@[inline] def read : StateT' m σ σ := fun s => pure (s, s)
@[inline] def write (s' : σ) : StateT' m σ Unit := fun _ => pure ((), s')
@[inline] def updt (f : σ → σ) : StateT' m σ Unit := fun s => pure ((), f s)
instance : Monad (StateT' m σ) :=
{pure := @StateT'.pure _ _ _, bind := @StateT'.bind _ _ _}
end StateT'

def ExceptT' (m : Type → Type) (ε : Type) (α : Type) := m (Except ε α)
namespace ExceptT'
variable {m : Type → Type} [Monad m] {ε : Type} {α β : Type}
@[inline] protected def pure (a : α) : ExceptT' m ε α := (pure (Except.ok a) : m (Except ε α))
@[inline] protected def bind (x : ExceptT' m ε α) (f : α → ExceptT' m ε β) : ExceptT' m ε β :=
(do { let v ← x; match v with
       | Except.error e => pure (Except.error e)
       | Except.ok a    => f a } : m (Except ε β))
@[inline] def error (e : ε) : ExceptT' m ε α := (pure (Except.error e) : m (Except ε α))
@[inline] def lift (x : m α) : ExceptT' m ε α := (do {let a ← x; pure (Except.ok a) } : m (Except ε α))
instance : Monad (ExceptT' m ε) :=
{pure := @ExceptT'.pure _ _ _, bind := @ExceptT'.bind _ _ _}
end ExceptT'

abbrev Node := Nat

structure nodeData where
  find: Node
  rank: Nat := 0

abbrev ufData := Array nodeData

inductive Exn where
  | outOfFuel
  | invalidNode
  | nodesNotEqual
  | inputLT2

abbrev M (α : Type) := ExceptT' (StateT' Id ufData) Exn α
@[inline] def read : M ufData := ExceptT'.lift StateT'.read
@[inline] def write (s : ufData) : M Unit := ExceptT'.lift (StateT'.write s)
@[inline] def updt (f : ufData → ufData) : M Unit := ExceptT'.lift (StateT'.updt f)
@[inline] def error {α : Type} (e : Exn) : M α := ExceptT'.error e
def run {α : Type} (x : M α) (s : ufData := ∅) : Except Exn α × ufData :=
x s

def capacity : M Nat :=
do let d ← read; pure d.size

def findEntryAux : Nat → Node → M nodeData
| 0,   n => error .outOfFuel
| i+1, n =>
  do let s ← read;
     if h : n < s.size then
       do { let e := s[n];
            if e.find = n then pure e
            else do let e₁ ← findEntryAux i e.find;
                    updt (fun s => s.set! n e₁);
                    pure e₁ }
     else error .invalidNode

def findEntry (n : Node) : M nodeData :=
do let c ← capacity;
   findEntryAux c n

def find (n : Node) : M Node :=
do let e ← findEntry n; pure e.find

def mk : M Node :=
do let n ← capacity;
   updt $ fun s => s.push {find := n, rank := 1};
   pure n

def union (n₁ n₂ : Node) : M Unit :=
do let r₁ ← findEntry n₁;
   let r₂ ← findEntry n₂;
   if r₁.find = r₂.find then pure ()
   else updt $ fun s =>
     if r₁.rank < r₂.rank then s.set! r₁.find { find := r₂.find }
     else if r₁.rank = r₂.rank then
        let s₁ := s.set! r₁.find { find := r₂.find };
        s₁.set! r₂.find { r₂ with rank := r₂.rank + 1 }
     else s.set! r₂.find { find := r₁.find }


def mkNodes : Nat → M Unit
| 0   => pure ()
| n+1 => do _ ← mk; mkNodes n

def checkEq (n₁ n₂ : Node) : M Unit :=
do let r₁ ← find n₁; let r₂ ← find n₂;
   unless (r₁ = r₂) do error .nodesNotEqual

def mergePackAux : Nat → Nat → Nat → M Unit
| 0,   _, _ => pure ()
| i+1, n, d => do
  let c ← capacity;
  if (n+d) < c
  then union n (n+d) *> mergePackAux i (n+1) d
  else pure ()

def mergePack (d : Nat) : M Unit :=
do let c ← capacity; mergePackAux c 0 d

def numEqsAux : Nat → Node → Nat → M Nat
| 0,   _, r => pure r
| i+1, n, r =>
  do let c ← capacity;
     if n < c
     then do { let n₁ ← find n; numEqsAux i (n+1) (if n = n₁ then r else r+1) }
     else pure r

def numEqs : M Nat :=
do let c ← capacity;
   numEqsAux c 0 0

def test (n : Nat) : M Nat :=
if n < 2 then error .inputLT2
else do
  mkNodes n;
  mergePack 50000;
  mergePack 10000;
  mergePack 5000;
  mergePack 1000;
  numEqs

end UnionFind

open UnionFind

def unionfind (n: Nat) : Nat :=
match run (test n) with
| (Except.ok v, _)    => v
| (Except.error e, _) =>
  match e with
  | .outOfFuel => 413
  | .invalidNode => 404
  | .nodesNotEqual => 666
  | .inputLT2 => 400

end PureVeirTest.Bench.F_unionfind

-- from benchmarks/FromLeanCommon/unionfind_noinline.lean
namespace PureVeirTest.Bench.F_unionfind_noinline
namespace UnionFindNoInline

def StateT' (m : Type → Type) (σ : Type) (α : Type) := σ → m (α × σ)
namespace StateT'
variable {m : Type → Type} [Monad m] {σ : Type} {α β : Type}
protected def pure (a : α) : StateT' m σ α := fun s => pure (a, s)
protected def bind (x : StateT' m σ α) (f : α → StateT' m σ β) : StateT' m σ β := fun s => do let (a, s') ← x s; f a s'
def read : StateT' m σ σ := fun s => pure (s, s)
def write (s' : σ) : StateT' m σ Unit := fun _ => pure ((), s')
def updt (f : σ → σ) : StateT' m σ Unit := fun s => pure ((), f s)
instance : Monad (StateT' m σ) :=
{pure := @StateT'.pure _ _ _, bind := @StateT'.bind _ _ _}
end StateT'

def ExceptT' (m : Type → Type) (ε : Type) (α : Type) := m (Except ε α)
namespace ExceptT'
variable {m : Type → Type} [Monad m] {ε : Type} {α β : Type}
protected def pure (a : α) : ExceptT' m ε α := (pure (Except.ok a) : m (Except ε α))
protected def bind (x : ExceptT' m ε α) (f : α → ExceptT' m ε β) : ExceptT' m ε β :=
(do { let v ← x; match v with
       | Except.error e => pure (Except.error e)
       | Except.ok a    => f a } : m (Except ε β))
def error (e : ε) : ExceptT' m ε α := (pure (Except.error e) : m (Except ε α))
def lift (x : m α) : ExceptT' m ε α := (do {let a ← x; pure (Except.ok a) } : m (Except ε α))
instance : Monad (ExceptT' m ε) :=
{pure := @ExceptT'.pure _ _ _, bind := @ExceptT'.bind _ _ _}
end ExceptT'

abbrev Node := Nat

structure nodeData where
  find: Node
  rank: Nat := 0

abbrev ufData := Array nodeData

inductive Exn where
  | outOfFuel
  | invalidNode
  | nodesNotEqual
  | inputLT2

abbrev M (α : Type) := ExceptT' (StateT' Id ufData) Exn α
def read : M ufData := ExceptT'.lift StateT'.read
def write (s : ufData) : M Unit := ExceptT'.lift (StateT'.write s)
def updt (f : ufData → ufData) : M Unit := ExceptT'.lift (StateT'.updt f)
def error {α : Type} (e : Exn) : M α := ExceptT'.error e
def run {α : Type} (x : M α) (s : ufData := ∅) : Except Exn α × ufData :=
x s

def capacity : M Nat :=
do let d ← read; pure d.size

def findEntryAux : Nat → Node → M nodeData
| 0,   n => error .outOfFuel
| i+1, n =>
  do let s ← read;
     if h : n < s.size then
       do { let e := s[n];
            if e.find = n then pure e
            else do let e₁ ← findEntryAux i e.find;
                    updt (fun s => s.set! n e₁);
                    pure e₁ }
     else error .invalidNode

def findEntry (n : Node) : M nodeData :=
do let c ← capacity;
   findEntryAux c n

def find (n : Node) : M Node :=
do let e ← findEntry n; pure e.find

def mk : M Node :=
do let n ← capacity;
   updt $ fun s => s.push {find := n, rank := 1};
   pure n

def union (n₁ n₂ : Node) : M Unit :=
do let r₁ ← findEntry n₁;
   let r₂ ← findEntry n₂;
   if r₁.find = r₂.find then pure ()
   else updt $ fun s =>
     if r₁.rank < r₂.rank then s.set! r₁.find { find := r₂.find }
     else if r₁.rank = r₂.rank then
        let s₁ := s.set! r₁.find { find := r₂.find };
        s₁.set! r₂.find { r₂ with rank := r₂.rank + 1 }
     else s.set! r₂.find { find := r₁.find }


def mkNodes : Nat → M Unit
| 0   => pure ()
| n+1 => do _ ← mk; mkNodes n

def checkEq (n₁ n₂ : Node) : M Unit :=
do let r₁ ← find n₁; let r₂ ← find n₂;
   unless (r₁ = r₂) do error .nodesNotEqual

def mergePackAux : Nat → Nat → Nat → M Unit
| 0,   _, _ => pure ()
| i+1, n, d => do
  let c ← capacity;
  if (n+d) < c
  then union n (n+d) *> mergePackAux i (n+1) d
  else pure ()

def mergePack (d : Nat) : M Unit :=
do let c ← capacity; mergePackAux c 0 d

def numEqsAux : Nat → Node → Nat → M Nat
| 0,   _, r => pure r
| i+1, n, r =>
  do let c ← capacity;
     if n < c
     then do { let n₁ ← find n; numEqsAux i (n+1) (if n = n₁ then r else r+1) }
     else pure r

def numEqs : M Nat :=
do let c ← capacity;
   numEqsAux c 0 0

def test (n : Nat) : M Nat :=
if n < 2 then error .inputLT2
else do
  mkNodes n;
  mergePack 50000;
  mergePack 10000;
  mergePack 5000;
  mergePack 1000;
  numEqs

end UnionFindNoInline

open UnionFindNoInline

def unionfind_noinline (n: Nat) : Nat :=
match run (test n) with
| (Except.ok v, _)    => v
| (Except.error e, _) =>
  match e with
  | .outOfFuel => 413
  | .invalidNode => 404
  | .nodesNotEqual => 666
  | .inputLT2 => 400

end PureVeirTest.Bench.F_unionfind_noinline

/-! ## Instances and checks -/

namespace PureVeirTest.Bench

open Top in
section
-- runonce / repeat programs: `Unit → α`
def unit_t : Unit := unit ()
def demo0_t : List Unit := demo0 ()
def demo1_t : List Bool := demo1 ()
def demo1_tc_t : List Bool := demo1_tc ()
def demo2_t : List Bool := demo2 ()
def cube_t : Nat := cube ()
-- natio programs: `Nat → Nat`
def even_t : Nat := even 11
def iflazy_t : Nat := iflazy 20
def list_sum_foldl_t : Nat := list_sum_foldl 10
def list_sum_foldr_t : Nat := list_sum_foldr 10
def list_sum_rev_t : Nat := list_sum_rev 10
def triangle_foldl_t : Nat := triangle_foldl 10
def triangle_acc_t : Nat := triangle_acc 10
def triangle_rec_t : Nat := triangle_rec 10
end

def rbmap_beans_t : Nat := F_rbmap_beans.rbmap_beans 30
def rbmap_std_t : Nat := F_rbmap_std.rbmap_std 30
def rbmap_mono_t : Nat := F_rbmap_mono.rbmap_mono 30
def rbmap_raw_t : Nat := F_rbmap_raw.rbmap_raw 30
def binarytrees_t : Nat := F_binarytrees.binarytrees 4
def const_fold_t : Nat := F_const_fold.const_fold 4
def deriv_t : Nat := F_deriv.deriv 2
def qsort_t : Nat := F_qsort.qsort 5
def qsort_fin_t : Nat := F_qsort_fin.qsort_fin 5
def qsort_single_t : Nat := F_qsort_single.qsort_single 10
def unionfind_t : Nat := F_unionfind.unionfind 1010
def unionfind_noinline_t : Nat := F_unionfind_noinline.unionfind_noinline 1010


end PureVeirTest.Bench
