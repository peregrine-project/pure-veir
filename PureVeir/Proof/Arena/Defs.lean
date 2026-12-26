module

public import PureVeir.Proof.RouteRR.AllocSite
public import PureVeir.Proof.RcBorrow.DecN

/-!
# The arena run and the worlds of the model run

* `raFree T`: the runtime's `pg_free` (`pg_rt_ra.c`, `pg_rt_rcb.c`) as VeIR runs it: the size field of
  the header selects the free list, the block's first word takes the head of the list, the head is the
  block. The allocator is `raAlloc T slow` (`RouteRR/AllocSite.lean`).
* `padObj`, `padMem c Q m`: the model memory with one dead object appended. It has size `0` at address
  `0`, which moves nothing, except at the index `c`, where it covers `Q` bytes from the next free
  address: every later object lies `Q` bytes higher. The memories for all `c` have equal indices.
* `padAlloc c Q`: `pgAlloc` after `padMem`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The address of the head of the free list of the class `k`. -/
def freeSlot (k : Nat) : Nat := allocState + 16 + 8 * k

/-- **The runtime's `pg_free` as VeIR runs it.** A header with size `0` is persistent: nothing is freed. -/
def raFree (T : MTy → TypeAttr) : AllocFn := fun args m =>
  match args.toList with
  | [.addr (.val p)] => do
    let s ← m.llvmLoad ⟨UInt64.ofNat (p.address.toNat + 4)⟩ (T (.i 16))
    match s with
    | .int 16 (.val s) =>
      if s.toNat = 0 then return (m, #[.addr (.val p)])
      else do
        let fq : Pointer := ⟨UInt64.ofNat (freeSlot ((s.toNat + 7) / 8))⟩
        let h ← m.llvmLoad fq (T .ptr)
        let m ← m.llvmStore p h
        let m ← m.llvmStore fq (.addr (.val p))
        return (m, #[.addr (.val p)])
    | .int 16 .poison => .ub none
    | _ => .fail none
  | [.addr .poison] => .ub none
  | _ => .fail none

/-- The slow path of the runtime: the heap is exhausted, the program stops. -/
def slowFail : AllocFn := fun _ _ => .fail none

/-- The dead object that `padMem` appends. A gap that would not fit below `2^64` is not made. -/
def padObj (c Q : Nat) (m : MemoryState) : MemoryObject :=
  if m.objects.size = c ∧ m.nextBase + Q < 2 ^ 64 then { base := UInt64.ofNat m.nextBase, size := Q, live := false }
  else { base := 0, size := 0, live := false }

/-- The model memory with a dead object appended: a gap of `Q` bytes at the index `c`. -/
def padMem (c Q : Nat) (m : MemoryState) : MemoryState :=
  { m with objects := m.objects.push (padObj c Q m) }

/-- The model's allocation after a dead object. -/
def padAlloc (c Q : Nat) : AllocFn := fun a m => pgAlloc a (padMem c Q m)

/-- The memory from which the model run starts: the symbols of `m`, all objects dead, no bytes, and
    the heap limit `lim`. -/
def modelMem (lim : Nat) (m : MemoryState) : MemoryState :=
  { m with bytes := {}, heapLimit := lim,
           objects := m.objects.map fun o => { o with live := false } }

end PureVeir.Proof.Arena
