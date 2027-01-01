import PureVeirTest.ReuseJp.Stock
import PureVeirTest.ReuseJp.Cases
import PureVeirTest.Corpus.CorpusRegress

/-!
# Places where stock Lean reuses memory and we do not

Two places were found, both with scalar fields (`dotT`: 40 allocations, 30 without the second gap, 20 without both):

1. a constructor with scalar fields never takes the memory of a dead object (`rrS` asks for `usize = ssize = 0`, `altObjSize` too);
2. `rrS` and `rrD` stop at the store of a scalar field (`uset`, `sset`), so a constructor without scalar fields behind it is new too.

The rest are searches without a further place:

* `scalar_sites n …`: the reuses that stock Lean's pass puts into the program for constructors with scalar fields; the counts with these
  constructors as new objects (so only gap 2 is repaired), and ours.
* Programs of other shapes that could differ: a structure update, another type of the same size, a tree, nested pairs.
* Stock Lean's pass on the random code of `Cases.lean`: the programs with a path that has more reuses than ours.

These are evaluations, not proofs.
-/

open Lean Meta Elab Command
open Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RCB
open PureVeirTest.VeirCheck PureVeirTest.BorrowRet

namespace PureVeirTest.ReuseJp.Gaps

/-- The `reuse` of constructors with scalar fields. -/
partial def scalarReuse : Code .impure → List Name
  | .let d k => (match d.value with
    | .reuse _ ci _ _ _ => if ci.usize != 0 || ci.ssize != 0 then [ci.name] else []
    | _ => []) ++ scalarReuse k
  | .jp d k => scalarReuse d.value ++ scalarReuse k
  | .cases cs => cs.alts.toList.flatMap fun a => scalarReuse a.getCode
  | .uset _ _ _ k _ | .sset _ _ _ _ _ k _ => scalarReuse k
  | _ => []

elab "scalar_sites " ids:ident* : command => liftTermElabM do
  let mut out : Array String := #[]
  for i in ids do
    let n ← realizeGlobalConstNoOverload i
    let (_, m, _) ← lambdaPureOf n
    let P := progOfMap m
    let mut sites : List (Name × List Name) := []
    for f in reach P [n] do
      if let some d := P.decl? f then
        for d' in ← (stockDecl d).run (phase := .impure) do
          if let .code b := d'.value then
            let l := scalarReuse b
            unless l.isEmpty do sites := (f, l) :: sites
    let show' := match ← pairStock n true with
      | .ok (a, b) => s!"stock, scalar constructors new: {a.show}\n  ours {b.show}"
      | .error e => e
    out := out.push s!"{n}: stock reuses {sites}\n  {show'}"
  logInfo m!"{"\n".intercalate out.toList}"

set_option compiler.extract_closed false

/-! ## Constructors with scalar fields -/

structure Dot where
  x : Nat
  y : Nat
  on : Bool

@[noinline] def dots : Nat → List Dot
  | 0 => []
  | n + 1 => ⟨n, n + 1, n % 2 == 0⟩ :: dots n
@[noinline] def flipD : List Dot → List Dot
  | [] => []
  | ⟨x, y, b⟩ :: l => ⟨y, x, !b⟩ :: flipD l
@[noinline] def sumD : List Dot → Nat
  | [] => 0
  | ⟨x, y, b⟩ :: l => (if b then x else y) + sumD l
/-- Our pass gives no memory to a `Dot`, and it stops at the store of the field `on`: the cell of the list behind it is new too. -/
def dotT : Nat := sumD (flipD (dots 10))

/-! ## The other shapes -/

structure Pt where
  x : Nat
  y : Nat
@[noinline] def movP (p : Pt) : Pt := { p with x := p.x + 1 }
@[noinline] def movN : Nat → Pt → Pt
  | 0, p => p
  | n + 1, p => movN n (movP p)
def updT : Nat := let p := movN 10 ⟨1, 2⟩; p.x + p.y

@[noinline] def upto : Nat → List Nat
  | 0 => []
  | n + 1 => n :: upto n
/-- A cell of a list becomes a pair in a list: another type of the same size. -/
@[noinline] def toPairs : List Nat → Nat → Option (Nat × Nat)
  | [], _ => none
  | x :: l, n => if x == n then some (x, l.length) else toPairs l n
def otherT : Nat := match toPairs (upto 9) 3 with | some (a, b) => a * 10 + b | none => 0

inductive Tree | leaf | node (l : Tree) (x : Nat) (r : Tree)
@[noinline] def ins (y : Nat) : Tree → Tree
  | .leaf => .node .leaf y .leaf
  | .node l x r => if y < x then .node (ins y l) x r else if x < y then .node l x (ins y r) else .node l x r
@[noinline] def sumT : Tree → Nat
  | .leaf => 0
  | .node l x r => sumT l + x + sumT r
def treeT : Nat := sumT ((upto 12).foldl (fun t x => ins (x * 5 % 13) t) .leaf)

@[noinline] def rot : List ((Nat × Nat) × Nat) → List ((Nat × Nat) × Nat)
  | [] => []
  | ((a, b), c) :: l => ((b, c), a) :: rot l
@[noinline] def trips : Nat → List ((Nat × Nat) × Nat)
  | 0 => []
  | n + 1 => ((n, n + 1), n + 2) :: trips n
def nestT : Nat := (rot (trips 8)).foldl (fun s t => s * 2 + t.1.1 + t.1.2 * t.2) 0

/-! ## Random code -/

/-- Whether a join point of the code has no jump to it; random code has many of them. -/
partial def deadJp : Code .impure → Bool
  | .let _ k => deadJp k
  | .jp d k => !jmpsTo [d.fvarId] k || deadJp d.value || deadJp k
  | .cases cs => cs.alts.any fun a => deadJp a.getCode
  | _ => false

open Cases in
/-- The paths of the code after stock Lean's pass, their reuses against ours: the number of programs in which some path has more
reuses in stock Lean, and in which some path has fewer; and the programs that were compared. -/
def randStock (cs : List (Code .impure)) : CoreM (Nat × Nat × Nat) := do
  let mut more := 0
  let mut less := 0
  let mut all := 0
  for c in cs do
    let d := RcMain.decl `randStock [0, 1, 2, 30, 31, 100, 101, 102, 103, 104] c
    for d' in ← (stockDecl d).run (phase := .impure) do
      if let .code b := d'.value then
        if let .ok b := conv false b then
          let p := counts b
          let q := counts (pass true c)
          if p.length == q.length then
            all := all + 1
            if (p.zip q).any fun (a, b) => b < a then
              more := more + 1
            if (p.zip q).any fun (a, b) => a < b then less := less + 1
  return (more, less, all)

end PureVeirTest.ReuseJp.Gaps

open PureVeirTest.ReuseJp PureVeirTest.ReuseJp.Gaps

scalar_sites dotT PureVeirTest.Regress.pure_inductive.PI.swap_t PureVeirTest.Regress.pure_inductive.PI.ex2
stock_counts_of updT otherT treeT nestT

/-! In the 4 programs where stock Lean has more reuses, a join point without a jump to it mentions the object. -/
#eval randStock Cases.progs
#eval randStock (Cases.progs.filter fun c => !deadJp c)
#eval randStock (((List.range 20000).map Cases.prog).filter fun c => !deadJp c && Cases.paths 300 [] c ≤ 300)
