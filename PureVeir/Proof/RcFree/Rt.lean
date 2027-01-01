module

public import PureVeir.Proof.Mpn.Runtime
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# A runtime with counted number objects

`pgFreeBigModel` is the model of `pg_free_big`: the number object at the argument and the object that
holds its digits become dead. It fails when one of them is not a live heap object.

`cntRt E` turns a runtime `E` whose number objects have count 0 (`fullRuntime`, the addition development to the full number-runtime development)
into one with the convention of `compileProgRCN`: arguments borrowed, the result owned. It runs `E` with
the counts of the arguments set to 0 and gives them back after the run. Then
* a box is returned as it is;
* a result that is one of the arguments (`a % 0`) gets one reference more, and the run fails when the count would
  reach `2^32`;
* a new number gets the count 1;
and every heap object that `E` made is dead, but the new number and its digits.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-- The `k` bytes at `a`, little-endian. -/
abbrev rd (m : MemoryState) (a k : Nat) : Nat := Mpn.readLE m a k

/-- The object `o` contains the address `x`. -/
def holdsB (o : MemoryObject) (x : Nat) : Bool :=
  decide (o.base.toNat ≤ x) && decide (x < o.base.toNat + o.size)

/-- The model of `pg_free_big`. -/
def pgFreeBigModel (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val p)] =>
    match m.objects.findIdx? fun o => o.base == p.address && o.frame.isNone && o.live && 0 < o.size,
      m.objects.findIdx? fun o => holdsB o (rd m (p.address.toNat + 24) 8) && o.frame.isNone && o.live with
    | some i, some j =>
      .ok ({ m with objects := (m.objects.modify i (fun o => { o with live := false })).modify j
                      (fun o => { o with live := false }) }, #[.addr (.val p)])
    | some _, none => .fail none
    | none, _ => .fail none
  | _ => .fail none

/-- Store the count `c` of the object at `a`. -/
def setCnt (m : MemoryState) (a c : Nat) : Interp MemoryState :=
  m.llvmStore (ptrAt a) (.int 32 (.val (BitVec.ofNat 32 c)))

/-- The heap objects from index `b` on die, but those that contain an address of `ks`. -/
def killNew (b : Nat) (ks : List Nat) (m : MemoryState) : MemoryState :=
  { m with objects := m.objects.mapIdx fun i o =>
      if b ≤ i ∧ o.frame = none ∧ ks.any (holdsB o) = false then { o with live := false } else o }

/-- The addresses among the arguments that are not boxes. -/
def ptrArgs (args : Array RuntimeValue) : List Nat :=
  args.toList.filterMap fun v => match v with
    | .addr (.val p) => if p.address.toNat % 2 = 0 then some p.address.toNat else none
    | _ => none

def setCnts (f : Nat → Nat) : List Nat → MemoryState → Interp MemoryState
  | [], m => .ok m
  | p :: ps, m => setCnt m p (f p) >>= setCnts f ps

/-- **The runtime with counted numbers.** -/
def cntRt (E : CallOracle) : CallOracle := fun s args m => do
  let ps := ptrArgs args
  let b := m.objects.size
  let m1 ← setCnts (fun _ => 0) ps m
  let (m2, rs) ← E s args m1
  let m3 ← setCnts (fun p => rd m p 4) ps m2
  match rs.toList with
  | [.addr (.val q)] =>
    let a := q.address.toNat
    if a % 2 = 1 then .ok (killNew b [] m3, rs)
    else if a ∈ ps then
      -- the `2^32`-th reference stops the run, as in `pg_inc`
      if rd m a 4 + 1 < 2 ^ 32 then do
        let m4 ← setCnt m3 a (rd m a 4 + 1)
        .ok (killNew b [] m4, rs)
      else .fail none
    else do
      let m4 ← setCnt m3 a 1
      .ok (killNew b [a, rd m4 (a + 24) 8] m4, rs)
  | _ => .ok (killNew b [] m3, rs)

end PureVeir.Proof.RcMain.Free
