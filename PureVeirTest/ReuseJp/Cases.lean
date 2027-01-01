import PureVeirTest.ReuseJp.Proto
import PureVeirTest.RcMain.FibProg

/-!
# The pass with tokens across join points, case by case and on random code

`walk c` lists the paths of `c`, a jump followed by the body of its join point, as events: what a path builds, resets and
reuses, in order. The tests run the real pass `RCB.rrCode`.

The cases: (a) a join point that is also reached without a token, (b) a cell built before the jump, (c) a path that
does not reach the join point, (e) nested join points. There is no case (d): the body of a join point of λpure does not
jump to the join point itself.

`safe` on random code, for the new rule and for the old one: on each path a token is reused at most once and after its reset, an
object is reset at most once and is not used afterwards, and without the resets and reuses the path is the one of the source.
`good`: each path has at least as many reuses as with the rule of the paper. These are evaluations, not proofs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC PureVeir.Compiler.RCB
open PureVeirTest.RcMain

namespace PureVeirTest.ReuseJp.Cases

inductive Ev
  | reset (x w : FVarId)
  | reuse (w : FVarId) (tag : Nat) (xs : List FVarId)
  | ctor (tag size : Nat) (xs : List FVarId)
  | use (xs : List FVarId)
  deriving BEq, Repr

partial def walk (K : List (FVarId × Code .impure)) : Code .impure → List (List Ev)
  | .let d k =>
    let e := match d.value with
      | .ctor ci as _ => Ev.ctor ci.cidx ci.size (argsVars as)
      | .fap (.num (.num `_rcb_reuse t) _) as _ => match argsVars as with
        | w :: xs => .reuse w t xs
        | [] => .use []
      | .fap (.num `_rcb_reset _) as _ => .reset ((argsVars as).headD d.fvarId) d.fvarId
      | v => .use (letVars v)
    (walk K k).map (e :: ·)
  | .jp d k => walk ((d.fvarId, d.value) :: K) k
  | .jmp j as => match K.dropWhile (·.1 != j) with
    | (_, b) :: K' => (walk K' b).map (.use (argsVars as) :: ·)
    | [] => []
  | .cases cs => cs.alts.toList.flatMap fun a => (walk K a.getCode).map (.use [cs.discr] :: ·)
  | .return x => [[.use [x]]]
  | _ => [[]]

def reuses (p : List Ev) : Nat := p.countP fun | .reuse .. => true | _ => false

/-- The path without the resets and the reuses. -/
def undo (p : List Ev) : List Ev := p.filterMap fun
  | .reset .. => none
  | .reuse _ t xs => some (.ctor t 2 xs)
  | e => some e

/-- `T`: the tokens at hand; `D`: the objects that were reset. -/
def pathOK (T D : List FVarId) : List Ev → Bool
  | [] => true
  | .reset x w :: p => !D.contains x && pathOK (w :: T) (x :: D) p
  | .reuse w _ xs :: p => T.contains w && xs.all (!D.contains ·) && pathOK (T.erase w) D p
  | .ctor _ _ xs :: p | .use xs :: p => xs.all (!D.contains ·) && pathOK T D p

def cNil : CtorInfo := { name := ``List.nil, cidx := 0, size := 0, usize := 0, ssize := 0 }
def cCons : CtorInfo := { name := ``List.cons, cidx := 1, size := 2, usize := 0, ssize := 0 }
def cSome : CtorInfo := { name := ``Option.some, cidx := 1, size := 1, usize := 0, ssize := 0 }
def onList (x : Nat) (a b : Code .impure) : Code .impure :=
  .cases (.mk `List tobj (v x) #[.ctorAlt cNil a rfl, .ctorAlt cCons b rfl])
def cell (n x y : Nat) (k : Code .impure) : Code .impure := .let (lt n (.ctor cCons #[.fvar (v x), .fvar (v y)])) k
def ret (n : Nat) : Code .impure := .return (v n)

/-- The variables below 10 hold lists, those from 100 on conditions. -/
def isList (x : FVarId) : Bool := (List.range 10).any fun i => v i == x
def pass (jp : Bool) (c : Code .impure) : Code .impure := rrCode false isList (fun _ => []) { d := false, jp } c
def paper (c : Code .impure) : Code .impure := codeR .paper isList (fun _ => []) c

/-- The number of reuses on each path. -/
def counts (c : Code .impure) : List Nat := (walk [] c).map reuses

/-! ## The cases -/

/-- (a) The join point `20` is declared before the `cases`: the empty list has no cell to give. -/
def caseA : Code .impure := jpt 20 21 (cell 22 21 21 (ret 22)) (onList 0 (go 20 30) (go 20 31))
#guard counts (pass true caseA) == [0, 0]
/-- The same join point behind the `cases`, from two places: each path reuses the cell. -/
def caseA' : Code .impure := onList 0 (ret 30) (jpt 20 21 (cell 22 21 21 (ret 22)) (ite' 100 (go 20 30) (go 20 31)))
#guard counts (pass true caseA') == [0, 1, 1]
#guard counts (pass false caseA') == [0, 0, 0]

/-- (b) One path builds a cell before its jump: the body gets the old cell, and the first cell is a new one. -/
def caseB : Code .impure :=
  onList 0 (ret 30) (jpt 20 21 (cell 22 21 21 (ret 22)) (ite' 100 (cell 23 30 30 (go 20 23)) (go 20 31)))
#guard counts (pass true caseB) == [0, 1, 1]

/-- (c) One path does not jump: it takes the cell itself, unlike the paper's rule; the last path builds nothing. -/
def caseC : Code .impure :=
  onList 0 (ret 30) (jpt 20 21 (cell 22 21 21 (ret 22)) (ite' 100 (cell 23 30 30 (ret 23)) (ite' 101 (go 20 31) (ret 30))))
#guard counts (pass true caseC) == [0, 1, 1, 0]
#guard counts (paper caseC) == [0, 0, 1, 0]

/-- (e) The inner join point jumps to the outer one, which builds the cell; one path leaves in between with its own cell. -/
def caseE : Code .impure :=
  onList 0 (ret 30) (jpt 20 21 (cell 22 21 21 (ret 22)) <|
    jpt 24 25 (ite' 100 (go 20 25) (cell 26 25 25 (ret 26))) (ite' 101 (go 24 30) (go 20 31)))
#guard counts (pass true caseE) == [0, 1, 1, 1]

/-- The object is used in the body: the reset is there and on the paths that do not jump. -/
def caseU : Code .impure :=
  onList 0 (ret 30) (jpt 20 21 (cell 22 0 21 (cell 23 21 21 (ret 23))) (ite' 100 (go 20 30) (cell 24 30 30 (ret 24))))
#guard counts (pass true caseU) == [0, 1, 1]
#guard counts (pass false caseU) == [0, 0, 0]

/-! ## Random code -/

structure G where
  seed : Nat
  next : Nat := 200

abbrev Gen := StateM G

def rnd (n : Nat) : Gen Nat := modifyGet fun s =>
  let t := (s.seed * 1103515245 + 12345) % 2147483648
  ((t / 65536) % n, { s with seed := t })
def fresh : Gen Nat := modifyGet fun s => (s.next, { s with next := s.next + 1 })
def pick (l : List Nat) : Gen Nat := do return l.getD (← rnd l.length) 0

/-- `X`: the variables in scope; `J`: the join points in scope; `L`: the lists that have not been taken apart. -/
def gen : Nat → List Nat → List Nat → List Nat → Gen (Code .impure)
  | 0, X, J, _ => do
    if J.isEmpty || (← rnd 4) == 0 then return ret (← pick X) else return go (← pick J) (← pick X)
  | n + 1, X, J, L => do
    match ← rnd 10 with
    | 0 | 1 => do
      let y ← fresh
      return cell y (← pick X) (← pick X) (← gen n (y :: X) J L)
    | 2 => do
      let y ← fresh
      return .let (lt y (.ctor cSome #[.fvar (v (← pick X))])) (← gen n (y :: X) J L)
    | 3 | 4 => do
      return ite' (100 + (← rnd 5)) (← gen n X J L) (← gen n X J L)
    | 5 | 6 | 7 => do
      let j ← fresh; let y ← fresh
      let b ← gen (n / 2) (y :: X) J L
      return jpt j y b (← gen n X (j :: J) L)
    | 8 => match L with
      | x :: L => return onList x (← gen (n / 2) X J L) (← gen n X J L)
      | [] => gen n X J L
    | _ => gen n X J L

/-- Two lists, the first one taken apart. -/
def prog (i : Nat) : Code .impure :=
  onList 0 (ret 1) ((gen 8 [0, 1, 2] [] [1, 2]).run { seed := i * 7919 + 17 }).1

def safe (jp : Bool) (c : Code .impure) : Bool :=
  let q := walk [] (pass jp c)
  q.all (pathOK [] []) && q.map undo == walk [] c

def good (c : Code .impure) : Bool :=
  let p := counts (paper c)
  let q := counts (pass true c)
  p.length == q.length && (p.zip q).all fun (a, b) => a ≤ b

/-- The number of paths, at most `m + 1`. -/
partial def paths (m : Nat) (K : List (FVarId × Code .impure)) : Code .impure → Nat
  | .let _ k => paths m K k
  | .jp d k => paths m ((d.fvarId, d.value) :: K) k
  | .jmp j _ => match K.dropWhile (·.1 != j) with
    | (_, b) :: K' => paths m K' b
    | [] => 0
  | .cases cs => cs.alts.foldl (fun n a => if m < n then n else n + paths m K a.getCode) 0
  | _ => 1

/-- Random programs with at most 300 paths. -/
def progs : List (Code .impure) := ((List.range 1500).map prog).filter fun c => paths 300 [] c ≤ 300

#guard progs.all (safe true)
#guard progs.all (safe false)
#guard progs.all good
/-- The real pass is the one that was measured, for both rules. -/
def asProto (c : Code .impure) : Bool :=
  walk [] (pass true c) == walk [] (codeR .both isList (fun _ => []) c) &&
    walk [] (pass false c) == walk [] (codeR .old isList (fun _ => []) c)
#guard progs.all asProto

/-! The tests are not empty: programs with more reuses than the old rule, than the rule of the paper, and with fewer than the old. -/
def total (l : List Nat) : Nat := l.foldl (· + ·) 0
#guard (progs.length, progs.countP fun c => total (counts (pass false c)) < total (counts (pass true c)),
  progs.countP fun c => total (counts (paper c)) < total (counts (pass true c)),
  progs.countP fun c => total (counts (pass true c)) < total (counts (pass false c))) == (1500, 329, 18, 10)

end PureVeirTest.ReuseJp.Cases
