import PureVeirTest.VeirHarness
import PureVeirTest.Harness

/-!
# VeIR differential tests (the first emitter development): the constructs of the emitter

Programs chosen for the constructs of design §3.5: closures (partial, exact and over-application,
closures as values read back from the heap), scalar fields, nullary constructors, join points and
self tail calls. A layout negative control (`veirCheck.mutate`) closes the file. `#veir_features` lists the constructs present in each compiled module (static
counts on the `MModule`): `clo` closure allocations, `ap` calls of `pg_apply_1`, `loop` self tail
calls compiled to a loop header, `jp` join-point blocks, `switch` case switches, `alloc` other
`pg_alloc` calls, `istore` stores of integers (headers, closure fields, scalar fields).
-/

set_option linter.unusedVariables false

namespace PureVeirTest.VeirFeat

@[noinline] def add3 (a b c : Nat) : Nat := a + 10 * b + 100 * c
@[noinline] def mk (a : Nat) : Nat → Nat → Nat := add3 a
@[noinline] def app2 (f : Nat → Nat → Nat) (x y : Nat) : Nat := f x y
@[noinline] def app1 (f : Nat → Nat) (x : Nat) : Nat := f x
/-- exact application of a closure with one fixed argument -/
def f_exact : Nat := app2 (mk 1) 2 3
/-- partial application of a closure, then exact -/
def f_partial : Nat := app1 (mk 4 5) 6
/-- closures as values: the result holds partial applications, read back from the heap -/
def f_values : List (Nat → Nat) := [add3 1 2, mk 3 4, Nat.add 7]
/-- over-application: `sel` has arity 1 and returns a closure of arity 2 -/
@[noinline] def sel (b : Bool) : Nat → Nat → Nat := if b then add3 0 else fun x y => x * y
@[noinline] def apSel (g : Bool → Nat → Nat → Nat) (b : Bool) : Nat := g b 3 4
def f_over : Nat := apSel sel true + apSel sel false

/-- a self tail call: a loop -/
@[noinline] def sumTo (n acc : Nat) : Nat := match n with
  | 0 => acc
  | n + 1 => sumTo n (acc + n + 1)
def f_loop : Nat := sumTo 200 0

/-- a self tail call through scalars -/
@[noinline] def count8 : Nat → UInt8 → UInt64 → UInt64
  | 0, _, acc => acc
  | n + 1, i, acc => if i == 0 then acc else count8 n (i - 1) (acc + i.toUInt64 * 3)
def f_loop8 : UInt64 := count8 300 250 7

/-- join points -/
@[noinline] def jps (a b : Nat) : Nat :=
  let x := if a < b then a + 1 else b * 2
  let y := if x % 3 == 0 then x / 3 else x + 7
  x + y
def f_jp : List Nat := [jps 1 5, jps 9 2, jps 4 4]

/-- nullary constructors next to constructors with fields -/
inductive T where
  | leaf
  | node (l : T) (k : Nat) (r : T)
  | mark
@[noinline] def insert (k : Nat) : T → T
  | .leaf | .mark => .node .leaf k .mark
  | .node l k' r => if k < k' then .node (insert k l) k' r else .node l k' (insert k r)
def f_tree : T := [5, 2, 8, 1, 9, 3].foldl (fun t k => insert k t) .leaf

/-- scalar fields of all widths -/
structure S where
  a : UInt8
  b : UInt16
  c : UInt32
  d : UInt64
  e : USize
  n : Nat
@[noinline] def mkS (k : Nat) : S := ⟨k.toUInt8, (k * 7).toUInt16, (k * 1000).toUInt32,
  k.toUInt64 * 123456789, (k + 1).toUSize, k⟩
@[noinline] def sumS (s : S) : Nat := s.a.toNat + s.b.toNat + s.c.toNat + s.d.toNat + s.e.toNat + s.n
def f_scalars : S := mkS 200
def f_scalarsum : Nat := sumS (mkS 77)
/-- a boxed `UInt64` in an object field -/
def f_boxed64 : List UInt64 := [1, 2 ^ 40, 2 ^ 63 + 5]

/--
info: f_exact: agree: 321
f_partial: agree: 654
f_values: agree: (List.cons <pap PureVeirTest.VeirFeat.add3 2> (List.cons <pap PureVeirTest.VeirF …
f_over: agree: 442
f_loop: agree: 20100
f_loop8: agree: 94132
f_jp: agree: (List.cons 11 (List.cons 15 (List.cons 23 List.nil)))
f_tree: agree: (PureVeirTest.VeirFeat.T.node (PureVeirTest.VeirFeat.T.node (PureVeirTest.VeirFe …
f_scalars: agree: (PureVeirTest.VeirFeat.S.mk 200 #1=201 #2=24691357800 #10=200000 #14=1400 #16=20 …
f_scalarsum: agree: 9506250524
f_boxed64: agree: (List.cons 1 (List.cons 1099511627776 (List.cons 9223372036854775813 List.nil)))
total 11: agree 11
-/
#guard_msgs in
#veir_check f_exact f_partial f_values f_over f_loop f_loop8 f_jp f_tree f_scalars f_scalarsum f_boxed64
/--
info: f_exact: clo 1, ap 2, loop 0, jp 0, switch 0, alloc 0, istore 3
f_partial: clo 1, ap 1, loop 0, jp 0, switch 0, alloc 0, istore 3
f_values: clo 3, ap 0, loop 0, jp 0, switch 0, alloc 3, istore 12
f_over: clo 1, ap 3, loop 0, jp 0, switch 1, alloc 0, istore 3
f_loop: clo 0, ap 0, loop 1, jp 0, switch 1, alloc 0, istore 0
f_loop8: clo 0, ap 0, loop 1, jp 0, switch 2, alloc 0, istore 0
f_jp: clo 0, ap 0, loop 0, jp 1, switch 2, alloc 3, istore 3
f_tree: clo 0, ap 0, loop 1, jp 0, switch 3, alloc 9, istore 9
f_scalars: clo 0, ap 0, loop 0, jp 0, switch 0, alloc 1, istore 6
f_scalarsum: clo 0, ap 0, loop 0, jp 0, switch 1, alloc 1, istore 6
f_boxed64: clo 0, ap 0, loop 0, jp 0, switch 1, alloc 6, istore 9
-/
#guard_msgs in
#veir_features f_exact f_partial f_values f_over f_loop f_loop8 f_jp f_tree f_scalars f_scalarsum f_boxed64

end PureVeirTest.VeirFeat

/-! Negative control of the layout: with the tag byte of every constructor header off by one,
the harness reports the difference. -/
namespace PureVeirTest.VeirFeat
/--
info: f_tree: ub: VeIR: undefined behaviour
f_scalars: differ: PureVeirTest.VeirFeat.S.mk: header rc 0 other 1 tag 1, expected 0 1 0
f_jp: differ: List.cons: header rc 0 other 2 tag 2, expected 0 2 1
total 3: ub 1, differ 2
-/
#guard_msgs in
set_option veirCheck.mutate true in
#veir_check f_tree f_scalars f_jp
end PureVeirTest.VeirFeat
