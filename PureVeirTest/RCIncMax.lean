import PureVeir.Proof.RCLink

/-!
# `pg_inc` at the largest count

Runs of `incFnLit` on a fresh object of 16 bytes, with the model of `pg_alloc`: a count that is not 0 goes up by one, the
count 0 of a persistent object stays, and the count `2^32 - 1` has no successor, so the run fails.
-/

open Veir Veir.Data PureVeir PureVeir.Compiler PureVeir.Proof

namespace PureVeirTest.RCIncMax

/-- The types of the module (`!llvm.ptr`, `iN`). -/
def Tm : MTy → TypeAttr
  | .ptr => ⟨.llvmPointerType default, rfl⟩
  | .i w => ⟨.integerType (IntegerType.signless w), rfl⟩

/-- The call oracle: `pgAlloc` at `@"pg_alloc"`, undefined behaviour elsewhere. -/
def callA : CallOracle := fun s a m => if s = sym "pg_alloc" then pgAlloc a m else .ub none

inductive Out where
  | count (c : Nat)
  | fail
  | ub
  | other (s : String)
  deriving DecidableEq

/-- The four bytes of the count word at `p`. -/
def countAt (m : MemoryState) (p : Pointer) : Nat :=
  (List.range 4).foldl (fun n j => n + (m.byte (p.address + UInt64.ofNat j)).value.toNat * 256 ^ j) 0

/-- The count after a run of `pg_inc` on an object with the count `c`. -/
def runInc (c : Nat) : Out :=
  match pgAlloc #[.int 64 (.val (BitVec.ofNat 64 16))] MemoryState.empty with
  | .ok (m, #[.addr (.val p)]) =>
    match m.llvmStore p (.int 32 (.val (BitVec.ofNat 32 c))) with
    | .ok m1 =>
      match runFuncCFG Tm callA 4 incFnLit #[.addr (.val p)] m1 with
      | .ok (m2, #[.addr (.val q)]) => if q = p then .count (countAt m2 p) else .other "another pointer"
      | .ok _ => .other "no pointer"
      | .fail _ => .fail
      | .ub _ => .ub
    | _ => .other "the store failed"
  | _ => .other "the allocation failed"

#guard runInc 0 = .count 0
#guard runInc 1 = .count 2
#guard runInc 2 = .count 3
#guard runInc 5 = .count 6
#guard runInc (2 ^ 31 - 1) = .count (2 ^ 31)
#guard runInc (2 ^ 31) = .count (2 ^ 31 + 1)
#guard runInc (2 ^ 32 - 2) = .count (2 ^ 32 - 1)
#guard runInc (2 ^ 32 - 1) = .fail

end PureVeirTest.RCIncMax
