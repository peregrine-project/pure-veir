import PureVeirTest.RcNumR.Prem

/-!
# Polymorphic functions at two types pass the gate

`rev` is an append on `List α`. `both5` uses it at `List (Nat × Nat)` and at `List Nat`, `mix` through a second polymorphic
function, `mapT` uses a map with two closures. The gate asks nothing about the sizes of the objects.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcRlink.Term
open PureVeirTest.RcNumAlloc (eN)
open PureVeirTest.Loop (bad)

namespace PureVeirTest.RcNumR

set_option compiler.extract_closed false

@[nospecialize] def rev {α : Type} : List α → List α → List α
  | .nil, out => out
  | .cons a l, out => .cons a (rev l out)
@[nospecialize] def rev2 {α : Type} (l : List α) : List α := rev (rev l .nil) .nil
@[nospecialize] def mapP {α β : Type} (f : α → β) : List α → List β
  | .nil => .nil
  | .cons a l => .cons (f a) (mapP f l)
@[noinline] def nums : Nat → List Nat
  | 0 => .nil
  | n + 1 => .cons n (nums n)
@[noinline] def pairs : Nat → List (Nat × Nat)
  | 0 => .nil
  | n + 1 => .cons (n, n + 1) (pairs n)
@[noinline] def sumNums : List Nat → Nat
  | .nil => 0
  | .cons a l => a + sumNums l
@[noinline] def sumPairs : List (Nat × Nat) → Nat
  | .nil => 0
  | .cons (a, b) l => a * b + sumPairs l

def both5 : Nat := sumPairs (rev (pairs 5) .nil) + sumNums (rev (nums 5) .nil)
def pairs5 : Nat := sumPairs (rev (pairs 5) .nil)
def mix : Nat := sumPairs (rev2 (pairs 3)) + sumNums (rev2 (nums 4))
@[noinline] def toPair (n : Nat) : Nat × Nat := (n, n + 1)
@[noinline] def addPair (p : Nat × Nat) : Nat := p.1 + p.2
def mapT : Nat := sumPairs (mapP toPair (nums 4)) + sumNums (mapP addPair (pairs 3))

lcnf_of both5 both5Ds
lcnf_of pairs5 pairs5Ds
lcnf_of mix mixDs
lcnf_of mapT mapTDs

-- all premises of `rcFrontP_big_start` and the run, for all settings of the emitter
#guard badP both5Ds ``both5 both5 == []
#guard badP pairs5Ds ``pairs5 pairs5 == []
#guard badP mixDs ``mix mix == []
#guard badP mapTDs ``mapT mapT == []

end PureVeirTest.RcNumR
