import Lean

/-!
# Checks of the Int and Array builtins

Each builtin of `PureVeirTest.Builtins.corpusPrim?` (file `Test/Builtins.lean`) is called from a
`@[noinline]` function, so that the compiler does not fold the call, and the result is compared
with native evaluation by `#lcnf_check` under `#guard_msgs`.
-/

namespace PureVeirTest.Test.Builtins

/-! ### Int -/
@[noinline] def intOps (a b : Int) : List Int := [a + b, a - b, a * b, a / b, a % b, -a]
def b01 : List Int := intOps 17 5 ++ intOps (-17) 5 ++ intOps 17 (-5) ++ intOps (-17) (-5) ++ intOps 3 0
@[noinline] def intCmps (a b : Int) : List Bool := [decide (a = b), decide (a < b), decide (a ≤ b)]
def b02 : List Bool := intCmps (-3) 2 ++ intCmps 2 2 ++ intCmps 4 (-1)
@[noinline] def intAbs (a : Int) : Nat := a.natAbs
def b03 : List Nat := [intAbs (-7), intAbs 7, intAbs 0]

/-! ### Array -/
@[noinline] def mk (n : Nat) : Array Nat := Id.run do
  let mut a := Array.emptyWithCapacity n
  for i in [0:n] do a := a.push (i * i)
  return a
def b04 : List Nat := (mk 6).toList
def b05 : Nat := (mk 6).size
@[noinline] def gets (a : Array Nat) (i : Nat) : List Nat :=
  [a[i]!, if h : i < a.size then a[i] else 99, a.getD i 77]
@[noinline] def gets' (a : Array Nat) (i : Nat) : List Nat :=
  [if h : i < a.size then a[i] else 99, a.getD i 77]
-- `a[i]!` out of range is in `Test/CorpusDefects.lean`: the semantics does not evaluate the
-- parameterless instance `instInhabitedNat` that gives the default.
def b06 : List Nat := gets (mk 5) 3 ++ gets' (mk 5) 9
@[noinline] def sets (a : Array Nat) (i v : Nat) : List Nat := (a.set! i v).toList
def b07 : List Nat := sets (mk 4) 2 100
@[noinline] def setFin (a : Array Nat) (i : Nat) (v : Nat) : List Nat :=
  if h : i < a.size then (a.set i v).toList else []
def b08 : List Nat := setFin (mk 4) 1 50
@[noinline] def swaps (a : Array Nat) (i j : Nat) : List Nat :=
  if h : i < a.size ∧ j < a.size then (a.swap i j h.1 h.2).toList else []
def b09 : List Nat := swaps (mk 5) 0 4
@[noinline] def pops (a : Array Nat) : List Nat := a.pop.toList
def b10 : List Nat := pops (mk 4) ++ pops #[]
@[noinline] def repl (n v : Nat) : List Nat := (Array.replicate n v).toList
def b11 : List Nat := repl 3 8
@[noinline] def emptyArr (n : Nat) : List Nat := (Array.mkEmpty n : Array Nat).toList ++ [n]
def b12 : List Nat := emptyArr 4
@[noinline] def sortArr (a : Array Nat) : List Nat := (a.qsort (· < ·)).toList
def b13 : List Nat := sortArr #[5, 3, 9, 1, 7, 2, 8]

/-! ### String equality and quotients -/
@[noinline] def strEqs (a b : String) : List Bool := [decide (a = b), a == b]
def b14 : List Bool := strEqs "ab" "ab" ++ strEqs "ab" "abc"
def Mod3 : Nat → Nat → Prop := fun a b => a % 3 = b % 3
@[noinline] def mkQ (n : Nat) : Quot Mod3 := Quot.mk _ n
@[noinline] def liftQ (q : Quot Mod3) : Nat := Quot.lift (· % 3) (fun _ _ h => h) q
def b15 : Nat := liftQ (mkQ 11)



end PureVeirTest.Test.Builtins
