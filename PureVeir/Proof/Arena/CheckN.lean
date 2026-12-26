module

public import PureVeir.Proof.Arena.Check

/-!
# The second check on functions, for heaps with number objects

The digits of a number can hold the byte 245 at the place of a tag and any number in the next word. So a cell
with the tag 245 is a closure only if it is no cell of a number. The check `arOK` does not see this difference.
`arN` accepts a function only if it does not need it. There are two modes:

* `ap = true`: the function does not branch on the test for the tag 245, and stores no header in place. So the
  facts about the cell of a register come from its allocation, or from the entry of `pg_apply_1`, and that cell is no
  number cell. The entry of `pg_apply_1` is checked in this mode.
* `ap = false`: the function loads no code address from a closure, copies no closure to a new cell, and stores no
  address in a heap cell. `pg_dec` is of this kind.

So no accepted function stores an address in a number cell: the digits of a number hold no address of a cell.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open PureVeir.Compiler

/-- The condition on a store of the register `v` at the address `p`. -/
def storeN (ap : Bool) (s : ASt) (v p : String) : Bool :=
  if ap then s.pend.isSome || match s.get v with
    | some (.num ..) => false
    | _ => true
  else !s.regAd v || match s.base p with
    | some (b, _) => s.get b == some .sp
    | none => true

/-- The condition on an operation in the state `s`. -/
def opN (ap : Bool) (s : ASt) : MOp → Bool
  | .load _ ty p => ap || avLoad s ty p != some .fn
  | .memcpy d _ _ => ap || s.get d == some .sp
  | .store v _ p => storeN ap s v p
  | _ => true

/-- The condition on the terminator in the state `s`. -/
def termN (ap : Bool) (s : ASt) : MTerm → Bool
  | .condBr c _ _ _ _ => !ap || match s.get c with
    | some (.istag _) => false
    | _ => true
  | _ => true

def opsN (ap : Bool) (sig : Sig) (Comp : ByteArray → Bool) : ASt → List MOp → MTerm → Bool
  | s, [], term => termN ap s term
  | s, o :: os, term => opN ap s o && match stOp sig Comp s o with
    | some s' => opsN ap sig Comp s' os term
    | none => true

def blockN (ap : Bool) (sig : Sig) (Comp : ByteArray → Bool) (A : Ann) (b : MBlock) : Bool :=
  match A.get b.label with
  | none => true
  | some s => opsN ap sig Comp s b.ops.toList b.term

/-- The second check of a function in the mode `ap`, on the annotations that `arOK` checks. -/
def arNm (ap : Bool) (sig : Sig) (Comp : ByteArray → Bool) (k : Entry) (f : MFunc) : Bool :=
  match f.blocks with
  | [] => true
  | b :: _ => f.blocks.all (blockN ap sig Comp (infer sig Comp f.blocks 12 [(b.label, entrySt k b.args)]))

/-- **The second check of a function**: one of the modes, for `pg_apply_1` the first one. -/
def arN (sig : Sig) (Comp : ByteArray → Bool) (k : Entry) (f : MFunc) : Bool :=
  arNm true sig Comp k f || (k != .app && arNm false sig Comp k f)

/-- The second check of a table. -/
def arTableN (C : List ByteArray) (t : List (ByteArray × MFunc)) : Bool :=
  let sig := sigOf t
  let Comp := fun s => decide (s ∈ C)
  t.all fun q => arN sig Comp (if q.1 ∈ C then .comp else if q.1 = sym "pg_apply_1" then .app else .plain) q.2

end PureVeir.Proof.Arena
