import PureVeirTest.RcFree.Model
import PureVeir.Proof.InlineDec.DecFast

/-!
# `pg_dec` of the module on every kind of count

Runs of the model of VeIR of `decFnNLit` (the emitter's `pg_dec` before the inline pass) and of `decFnI` (the `pg_dec` of
the module, with the inline path at its calls of itself) on objects that the test makes. `spec` says what has to come out:
the count 0 of a persistent object stays, a count from 2 on goes down by one, an object with the count 1 is freed and its
children lose one reference each. The children have every kind of count, and there are boxes among them.
-/

open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Proof PureVeirTest.RcMain
open PureVeir.Proof.RcMain.Free (decFnNLit)

namespace PureVeirTest.RcFree.DecMod

/-- A tree of objects: a box, or an object with a count, a flag for a closure, and children. -/
inductive Obj where
  | box
  | obj (clo : Bool) (count : Nat) (kids : List Obj)

/-- What the test sees of an object after the run: a box, a freed object, or a count. -/
inductive Seen where
  | box
  | freed
  | count (c : Nat)
  deriving DecidableEq, Repr

/-- One reference less. The list has the objects in the order of the tree, parents first. -/
partial def same : Obj → List Seen
  | .box => [.box]
  | .obj _ c ks => .count c :: ks.flatMap same

partial def spec : Obj → List Seen
  | .box => [.box]
  | .obj _ 1 ks => .freed :: ks.flatMap spec
  | .obj _ c ks => .count (c - 1) :: ks.flatMap same

def ptrAt (p : Pointer) (k : Nat) : Pointer := ⟨p.address + UInt64.ofNat k⟩

def okOf {α : Type} : Interp α → Option α
  | .ok a => some a
  | _ => none

/-- Makes the tree in the memory. The result has the pointer of the root and all pointers in the order of `spec`. -/
partial def make : Obj → MemoryState → Option (MemoryState × Pointer × List (Option Pointer))
  | .box, m => some (m, ⟨7⟩, [none])
  | .obj clo c ks, m => do
    let off := if clo then 24 else 8
    let (m, v) ← okOf (pgAlloc #[.int 64 (.val (BitVec.ofNat 64 (off + 8 * ks.length)))] m)
    match v with
    | #[.addr (.val p)] =>
      let m ← okOf (m.llvmStore p (.int 32 (.val (BitVec.ofNat 32 c))))
      let hd := if clo then 245 * 2 ^ 24 else ks.length * 2 ^ 16
      let m ← okOf (m.llvmStore (ptrAt p 4) (.int 32 (.val (BitVec.ofNat 32 hd))))
      let m ← if clo then okOf (m.llvmStore (ptrAt p 18) (.int 16 (.val (BitVec.ofNat 16 ks.length)))) else some m
      let (m, _, ps) ← ks.foldlM (fun (m, i, ps) k => do
        let (m, q, qs) ← make k m
        let m ← okOf (m.llvmStore (ptrAt p (off + 8 * i)) (.addr (.val q)))
        some (m, i + 1, ps ++ qs)) (m, 0, [])
      some (m, p, some p :: ps)
    | _ => none

def see (m : MemoryState) : Option Pointer → Seen
  | none => .box
  | some p =>
    if m.objects.any fun o => o.base == p.address && o.live then
      .count ((List.range 4).foldl (fun n j => n + (m.byte (p.address + UInt64.ofNat j)).value.toNat * 256 ^ j) 0)
    else .freed

/-- The outcome of `dec` on the tree, and if it returns its argument. -/
def run (dec : MFunc) (t : Obj) : Option (List Seen) := do
  let (m, p, ps) ← make t MemoryState.empty
  let (m, v) ← okOf (runN dec Ec [] 40 (sym "pg_dec") #[.addr (.val p)] m)
  match v with
  | #[.addr (.val q)] => if q = p then some (ps.map (see m)) else none
  | _ => none

def good (t : Obj) : Bool := decide (run decFnNLit t = some (spec t)) && decide (run decFnI t = some (spec t))

def counts : List Nat := [0, 1, 2, 3, 2 ^ 31 - 1, 2 ^ 31, 2 ^ 32 - 2, 2 ^ 32 - 1]

/-! ## The runs -/

#guard good .box
#guard counts.all fun c => good (.obj false c [])
#guard counts.all fun c => good (.obj true c [])

/-! A child with every kind of count, as the first and as the last child: the last one is the jump to `top`, the others go
through the loop. -/
#guard counts.all fun d => [false, true].all fun clo => [false, true].all fun k =>
  good (.obj clo 1 [.obj k d [], .box, .obj k d [], .obj k d []])
#guard counts.all fun d => [false, true].all fun clo => good (.obj clo 1 [.obj false d []])

/-! Two levels: the child is freed, and its children have every kind of count. -/
#guard counts.all fun d => counts.all fun e => [false, true].all fun clo =>
  good (.obj clo 1 [.obj (!clo) 1 [.obj false d [], .box, .obj true e []], .obj clo d [.obj false e []], .obj false 1 []])

/-! The two functions differ, and the function of the module calls `pg_dec` behind the test only. -/
#guard decide (decFnNLit ≠ decFnI)

/-- The numbers of calls of `pg_dec` in a function. -/
def calls (f : MFunc) : Nat :=
  (f.blocks.flatMap fun b => b.ops.toList).countP fun o => match o with
    | .call _ _ s _ => s == "pg_dec"
    | _ => false

#guard calls decFnNLit = 2
#guard calls decFnI = 2
/- Every call of `pg_dec` in `decFnI` is alone in its block, which is reached from the test for the count 1. -/
#guard decFnI.blocks.all fun b => !(b.ops.any fun o => match o with | .call _ _ s _ => s == "pg_dec" | _ => false) ||
  decide (b.ops.size = 1)

end PureVeirTest.RcFree.DecMod
