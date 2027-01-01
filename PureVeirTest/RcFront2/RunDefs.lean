import PureVeirTest.RcNumAlloc.Run

/-!
# Results of `2^63` and more, evaluated: definitions

`runBig`: VeIR's run of the emitted, printed and parsed module with both allocators. The result may be a box or a
number object. `okBig`: the computed premises of `rcFrontB_num`, and what `RunArenaN` says of the final memory: the
value, count 1 of a number object, every block of the arena on a free list, and as live new objects exactly the
header and the digits of the result (none if it is a box).

The tests are in `RunBig.lean`, `RunLeft.lean`, `RunRight.lean`, `RunGrow.lean`; they do not depend on each other.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcBlink PureVeir.Proof.Arena
open Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity PureVeirTest.RcMain
open PureVeirTest.Arena PureVeirTest.Arena.FrontRun
open PureVeirTest.RcLive (rd)

namespace PureVeirTest.RcFront2

open PureVeirTest.RcNumAlloc hiding mainN

/-- The root of the programs. -/
abbrev rootN : Name := PureVeirTest.RcNumAlloc.mainN

structure ResN where
  num : Nat
  /-- The count of the number object; `none` for a box. -/
  cnt : Option Nat
  used : Nat
  onLists : Nat
  /-- The addresses of the live new objects. -/
  live : List Nat
  /-- The addresses of the header and the digits of the result. -/
  want : List Nat
  behind : Bool
  deriving DecidableEq, Repr

/-- The number of `n` limbs at `a`. -/
def limbsVal (m : MemoryState) (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => rd m a 8 + 2 ^ 64 * limbsVal m (a + 8) n

def runBigC (C : Compiled) (root : Name) : Except String ResN := do
  let (ctx, mop) ← parseModule C.module.print
  let M := envOwn ctx mop
  let m := startM M
  match interpretSym M (sym (mangle (nameStr root))) #[] m with
  | .ok (m', #[.addr (.val p)]) =>
    let a := p.address.toNat
    let new := m'.objects.toList.drop m.objects.size
    let isBox := a % 2 == 1
    if !isBox && rd m' (a + 7) 1 != 250 then throw "the result is no number"
    return { num := if isBox then a / 2 else limbsVal m' (rd m' (a + 24) 8) (rd m' (a + 16) 8),
             cnt := if isBox then none else some (rd m' a 4),
             used := rd m' allocState 8 - 2 ^ 20, onLists := onListsAll m',
             live := (new.filter (·.live)).map (·.base.toNat),
             want := if isBox then [] else [a, rd m' (a + 24) 8],
             behind := new.all fun o => decide (m.nextBase ≤ o.base.toNat) }
  | .ok _ => throw "the result is no address"
  | .ub _ => throw "undefined behaviour"
  | .fail _ => throw "the run fails"

def runBig (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) : Except String ResN := do
  runBigC (← compOwn ds root projB alc on) root

def okBig (ds : List (Decl .impure)) (root : Name) (projB alc on : Bool) (k : Nat) : Bool :=
  (match premOwn ds root projB alc on with | .ok l => l.all (·.2) | .error _ => false) &&
  (match runBig ds root projB alc on with
    | .ok r => r.num == k && r.cnt == (if k < 2 ^ 63 then none else some 1) && r.used == r.onLists &&
        r.behind && r.live.length == r.want.length && r.want.all r.live.contains
    | .error _ => false)

/-! ## Programs with one operation on a product -/

/-- `main := (x * y) op z`, for a function `op` on `Nat`. -/
def opDs (op : Name) (x y z : Nat) : List (Decl .impure) :=
  [decl rootN [] (.let (lt 1 (nat x)) <| .let (lt 2 (nat y)) <| .let (lt 3 (app2 ``Nat.mul 1 2)) <|
    .let (lt 4 (nat z)) <| .let (lt 5 (app2 op 3 4)) <| .return (v 5))]

/-- `main := z op (x * y)`. -/
def opDs' (op : Name) (x y z : Nat) : List (Decl .impure) :=
  [decl rootN [] (.let (lt 1 (nat x)) <| .let (lt 2 (nat y)) <| .let (lt 3 (app2 ``Nat.mul 1 2)) <|
    .let (lt 4 (nat z)) <| .let (lt 5 (app2 op 4 3)) <| .return (v 5))]

/-- `main := let p := x * y; p op p`: both arguments are the same object. -/
def sqDs (op : Name) (x y : Nat) : List (Decl .impure) :=
  [decl rootN [] (.let (lt 1 (nat x)) <| .let (lt 2 (nat y)) <| .let (lt 3 (app2 ``Nat.mul 1 2)) <|
    .let (lt 5 (app2 op 3 3)) <| .return (v 5))]

/-- The operations with their functions. -/
def ops : List (Name × (Nat → Nat → Nat)) :=
  [(``Nat.add, (· + ·)), (``Nat.sub, (· - ·)), (``Nat.mul, (· * ·)), (``Nat.div, (· / ·)), (``Nat.mod, (· % ·))]

def triples : List (Nat × Nat × Nat) :=
  [(2 ^ 40, 2 ^ 40, 0), (2 ^ 40, 2 ^ 40, 1), (2 ^ 40, 2 ^ 40, 2 ^ 62), (2 ^ 32, 2 ^ 31, 2 ^ 63 - 1),
   (2 ^ 63 - 1, 2 ^ 63 - 1, 1000003), (2 ^ 63 - 1, 2, 5)]

/-- `go n a := if n = 0 then a else go (n - 1) (node r r r).1` with `r := a op f`. -/
def growDs (op : Name) (s f k : Nat) : List (Decl .impure) :=
  [decl goN [72, 73] <| onZero 74 72
    (.let (lt 82 (nat 1)) <| .let (lt 83 (app2 ``Nat.sub 72 82)) <| .let (lt 84 (nat f)) <|
     .let (lt 87 (app2 op 73 84)) <|
     .let (lt 88 (.ctor cNode #[.fvar (v 87), .fvar (v 87), .fvar (v 87)])) <|
     .let (lt 89 (.oproj 1 (v 88))) <| .let (lt 90 (.fap goN #[.fvar (v 83), .fvar (v 89)])) <| go 80 90)
    (go 80 73),
   decl rootN [] (.let (lt 1 (nat s)) <| .let (lt 2 (nat k)) <|
    .let (lt 3 (.fap goN #[.fvar (v 1), .fvar (v 2)])) <| .return (v 3))]

end PureVeirTest.RcFront2
