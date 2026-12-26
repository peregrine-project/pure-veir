import PureVeirTest.ImpureCheck

/-!
# Differential tests of the impure semantics: constructs new at the `toImpure` stage

Programs that reach what the programs of `Test/Diff.lean` and `Test/DiffMono.lean` do not:
constructors with scalar fields (`sset`, `uset`, `sproj`, `uproj`), a `cases` with a `default`
alternative, an enumeration with more than two constructors, an over-application of a top-level
function (`fap` then `ap`), a partial application of a builtin, and closures stored in a data
structure.
-/

set_option linter.unusedVariables false

namespace PureVeirTest.Extra

/-! ### Scalar fields -/
structure SP where
  a : UInt8
  n : Nat
  b : UInt64
  c : UInt16
  deriving Lean.ToExpr

@[noinline] def mkSP (k : Nat) : SP := ⟨k.toUInt8 + 1, k * 2, k.toUInt64 * 1000, k.toUInt16 + 7⟩
@[noinline] def sumSP (s : SP) : Nat := s.a.toNat + s.n + s.b.toNat + s.c.toNat
def x01 : Nat := sumSP (mkSP 5)
def x02 : SP := mkSP 9

structure SU where
  u : USize
  n : Nat
  deriving Lean.ToExpr

@[noinline] def mkSU (k : Nat) : SU := ⟨k.toUSize * 3, k + 1⟩
@[noinline] def useSU (s : SU) : Nat := s.u.toNat + s.n
def x03 : Nat := useSU (mkSU 14)

/-! ### Enumerations and `default` alternatives -/
inductive Color where
  | red | green | blue | black
  deriving Lean.ToExpr

@[noinline] def next : Color → Color
  | .red => .green
  | .green => .blue
  | _ => .red

@[noinline] def isRed : Color → Bool
  | .red => true
  | _ => false

def x04 : List Color := [next .red, next .green, next .blue, next .black]
def x05 : List Bool := [isRed .red, isRed .blue]

inductive Shape where
  | circle (r : Nat)
  | rect (w h : Nat)
  | tri (a b c : Nat)
  | dot
  deriving Lean.ToExpr

@[noinline] def area : Shape → Nat
  | .rect w h => w * h
  | .circle r => 3 * r * r
  | _ => 0

def x06 : List Nat := [area (.circle 2), area (.rect 3 4), area (.tri 1 2 3), area .dot]

/-! ### Closures -/
@[noinline] def pick (b : Bool) : Nat → Nat → Nat := if b then (· + ·) else (· * ·)
-- `pick true 3 4`: an over-application of `pick`.
def x07 : Nat := pick true 3 4 + pick false 3 4
@[noinline] def applyAll (fs : List (Nat → Nat)) (x : Nat) : List Nat := fs.map (· x)
def x08 : List Nat := applyAll [Nat.add 1, Nat.mul 3, fun y => y - 2, Nat.succ] 10
@[noinline] def compose (f g : Nat → Nat) : Nat → Nat := fun x => f (g x)
def x09 : Nat := (compose (· + 1) (· * 2)) 20

/-! ### Checks -/
/-- info: PureVeirTest.Extra.x01 = 5028 -/
#guard_msgs in
#lcnf_check_impure x01
/-- info: PureVeirTest.Extra.x02 = (PureVeirTest.Extra.SP.mk 18 #9=16 #1=9000 #11=10) -/
#guard_msgs in
#lcnf_check_impure x02
/-- info: PureVeirTest.Extra.x03 = 57 -/
#guard_msgs in
#lcnf_check_impure x03
/--
info: PureVeirTest.Extra.x04 = (List.cons 1 (List.cons 2 (List.cons 0 (List.cons 0 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure x04
/-- info: PureVeirTest.Extra.x05 = (List.cons 1 (List.cons 0 List.nil)) -/
#guard_msgs in
#lcnf_check_impure x05
/--
info: PureVeirTest.Extra.x06 = (List.cons 12 (List.cons 12 (List.cons 0 (List.cons 0 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure x06
/-- info: PureVeirTest.Extra.x07 = 19 -/
#guard_msgs in
#lcnf_check_impure x07
/--
info: PureVeirTest.Extra.x08 = (List.cons 11 (List.cons 30 (List.cons 8 (List.cons 11 List.nil))))
-/
#guard_msgs in
#lcnf_check_impure x08
/-- info: PureVeirTest.Extra.x09 = 41 -/
#guard_msgs in
#lcnf_check_impure x09

end PureVeirTest.Extra
