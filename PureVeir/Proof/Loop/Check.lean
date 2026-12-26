module

public import PureVeir.Compiler.LoopTail
public import PureVeir.Proof.InlineDec.Basic

/-!
# The check of a function with loops

`loopOK f`: `loopFn` leaves `f` alone, or the label `start` is new in `f` (`startOK`), no operation is an `alloca` (a loop
would keep the stack objects of every step), and no block reads a name that is not set on every path from
the entry block. The last part is needed because a jump, unlike a call, keeps the names of the step before.

The table of the names set at each block is computed by `availF` and checked by `availB`; the proofs use only
the check.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open PureVeir.Compiler PureVeir.Proof

/-- The operation is an `alloca`. -/
def isAlloca : MOp → Bool
  | .alloca .. => true
  | _ => false

/-- The names set after the operations, or `none` when an operation is an `alloca` or reads a name that is
    not set. -/
def scanO : List String → List MOp → Option (List String)
  | av, [] => some av
  | av, o :: os =>
    if (opReads o).all av.contains && !isAlloca o then scanO ((opWrites o).toList ++ av) os else none

/-- The names set on every path to each block. -/
abbrev Avail := List (String × List String)

/-- The names of the block `l` in the table. -/
def Avail.at (A : Avail) (l : String) : Option (List String) := (A.find? (·.1 == l)).map (·.2)

/-- The block reads names that are set, and each block it jumps to asks for no other names. A block that is
    not in the table is not reached. -/
def blockOK (A : Avail) (b : MBlock) : Bool :=
  match A.at b.label with
  | none => true
  | some av =>
    match scanO (b.args.map (·.1) ++ av) b.ops.toList with
    | none => false
    | some av' => (termReads b.term).all av'.contains &&
        (termTargets b.term).all fun l => match A.at l with
          | none => false
          | some al => al.all av'.contains

/-- One pass over the blocks: each block that is reached passes its names on. -/
def availStep (bs : List MBlock) (A : Avail) : Avail :=
  bs.foldl (init := A) fun A b =>
    match A.at b.label with
    | none => A
    | some av =>
      let out := b.args.map (·.1) ++ av ++ b.ops.toList.flatMap fun o => (opWrites o).toList
      (termTargets b.term).foldl (init := A) fun A l =>
        match A.at l with
        | none => (l, out) :: A
        | some al => if al.all out.contains then A else
            A.map fun p => if p.1 == l then (l, al.filter out.contains) else p

/-- Passes until the table is stable, at most `n`. -/
def availIter (bs : List MBlock) : Nat → Avail → Avail
  | 0, A => A
  | n + 1, A =>
    let A' := availStep bs A
    if A' == A then A else availIter bs n A'

/-- The table of a function: the entry block starts with its arguments only. -/
def availF : List MBlock → Avail
  | [] => []
  | b :: bs => availIter (b :: bs) (bs.length + 2) [(b.label, [])]

/-- The check of the names, on the table `A`. -/
def availB (A : Avail) : List MBlock → Bool
  | [] => true
  | b :: bs => decide (A.at b.label = some []) && (b :: bs).all (blockOK A)

/-- The label `start` is new, and the names of the new entry block are distinct and new. The parser needs the
    last part (it takes no name defined twice), the proofs do not. -/
def startOK : List MBlock → Bool
  | [] => true
  | b :: bs =>
    let ls := (loopArgs b.args).map (·.1)
    decide ls.Nodup && (b :: bs).all fun c =>
      decide (c.label ≠ loopStart) && decide (loopStart ∉ termTargets c.term) &&
        c.args.all (fun a => decide (a.1 ∉ ls)) &&
        c.ops.toList.all fun o => (opWrites o).toList.all fun x => decide (x ∉ ls)

/-- **The check of a function that `loopFn` changes.** -/
def loopOK (f : MFunc) : Bool :=
  decide (loopFn f = f) || (startOK f.blocks && availB (availF f.blocks) f.blocks)

/-- The check of a table, by the flag: the keys are the symbols of the functions. -/
def loopOKT (lp : Bool) (t : List (ByteArray × MFunc)) : Bool :=
  !lp || t.all fun q => decide (q.1 = sym q.2.name) && loopOK q.2

/-- The table with loops, by the flag. -/
def loopT (lp : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  t.map fun q => (q.1, loopFnIf lp q.2)

end PureVeir.Proof.Loop
