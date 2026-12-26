module

public import PureVeir.Proof.SimCfgCases.ModelFuel
public import PureVeir.Proof.SimCfgCases.KnotAlloc
public import PureVeir.Proof.Alloc

/-!
# The model of `pg_apply_1` allocating through the oracle

The Lean-runtime model of `pg_apply_1` (`applyOneBody`, `Apply.lean`) allocates the copy of a closure
with VeIR's `MemoryState.alloc`, while the emitted `pg_apply_1` (`applyFnLit`) calls `pg_alloc`.
`applyOneBodyO call` is the same model with that allocation a call of `pg_alloc` through the
oracle `call` and, as `applyOneBodyP`, the second argument any pointer value;
at an oracle whose `pg_alloc` is VeIR's `pgAlloc` it is `applyOneBodyP` (`applyOneBodyO_eq`). `knotCall2SEA T E A fns` is the knot of the model (`knotCall2SE`) with the
allocator `A` at `pg_alloc` and the model of `pg_apply_1` allocating through the knot, so through
`A`; at `A := pgAlloc` it is `knotCall2SE` (`knotCall2SEA_pgAlloc`). The iterates increase in
the owned-only order as before (`knotCall2SEA_fle`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- A heap allocation of `n` bytes through the oracle's `pg_alloc`. -/
def allocVia (call : CallOracle) (n : Nat) (m : MemoryState) : Interp (MemoryState × Pointer) := do
  let (m, rs) ← call (sym "pg_alloc") #[.int 64 (.val (BitVec.ofNat 64 n))] m
  let [.addr (.val d)] := rs.toList | .fail none
  return (m, d)

theorem allocVia_eq {call : CallOracle} (hA : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (n : Nat) (m : MemoryState) : allocVia call n m = m.alloc (UInt64.ofNat n) none := by
  unfold allocVia
  rw [hA, pgAlloc_eq]
  cases m.alloc (UInt64.ofNat n) none <;> rfl

/-- `pg_apply_1`'s body with the heap allocation of the `partial` branch a call of `pg_alloc`
through `call`. -/
def applyOneBodyO (call : CallOracle) (ty16 tyPtr : TypeAttr) (c : Pointer) (x : LLVM.Ptr)
    (m : MemoryState) :
    Interp (MemoryState × RuntimeValue) := do
  let .int 16 (.val ar) ← m.llvmLoad (ptrAt (c.address.toNat + cloArityOff)) ty16 | .ub none
  let .int 16 (.val nf) ← m.llvmLoad (ptrAt (c.address.toNat + cloNumFixedOff)) ty16 | .ub none
  if nf.toNat + 1 < ar.toNat then
    let (m, d) ← allocVia call (cloObjOff nf.toNat + 8) m
    let m ← m.memcpy d c (cloObjOff nf.toNat)
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloNumFixedOff))
      (.int 16 (.val (BitVec.ofNat 16 (nf.toNat + 1))))
    let m ← m.llvmStore (ptrAt (d.address.toNat + cloObjOff nf.toNat)) (.addr x)
    return (m, .addr (.val d))
  else
    let (m, arr) ← m.alloc (UInt64.ofNat (8 * ar.toNat)) (some m.depth)
    let m ← m.memcpy arr (ptrAt (c.address.toNat + cloObjOff 0)) (8 * nf.toNat)
    let m ← m.llvmStore (ptrAt (arr.address.toNat + 8 * nf.toNat)) (.addr x)
    let .addr (.val fp) ← m.llvmLoad (ptrAt (c.address.toNat + cloFunOff)) tyPtr | .ub none
    let some s := m.globalAt? fp | .ub none
    let (m, rs) ← call s #[.addr (.val arr)] m
    let [r] := rs.toList | .fail none
    return (m, r)

/-- `pg_apply_1` as a function, allocating through the oracle; the second argument is any pointer
value (`applyOneFnP`, the handler development). -/
def applyOneFnO (call : CallOracle) (ty16 tyPtr : TypeAttr) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val c), .addr x] => do
    let (m', r) ← applyOneBodyO call ty16 tyPtr c x { m with depth := m.depth + 1 }
    return (m'.popFrame m.depth, #[r])
  | [.addr .poison, .addr _] => .ub none
  | _ => .fail none

/-- **At an oracle whose `pg_alloc` is VeIR's `pgAlloc`, the model allocating through the oracle
is the repaired model `applyOneBodyP`.** -/
theorem applyOneBodyO_eq {call : CallOracle} (hA : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (ty16 tyPtr : TypeAttr) (c : Pointer) (x : LLVM.Ptr) (m : MemoryState) :
    applyOneBodyO call ty16 tyPtr c x m = RtHandlers.applyOneBodyP call ty16 tyPtr c x m := by
  unfold applyOneBodyO RtHandlers.applyOneBodyP
  simp only [allocVia_eq hA]
  rfl

theorem applyOneFnO_eq {call : CallOracle} (hA : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (ty16 tyPtr : TypeAttr) (a : Array RuntimeValue) (m : MemoryState) :
    applyOneFnO call ty16 tyPtr a m = RtHandlers.applyOneFnP call ty16 tyPtr a m := by
  unfold applyOneFnO RtHandlers.applyOneFnP
  simp only [applyOneBodyO_eq hA]
  rfl

open Classical in
/-- **The knot of the model with the allocator `A`**, `pg_apply_1` allocating through it. -/
noncomputable def knotCall2SEA (T : MTy → TypeAttr) (E : CallOracle)
    (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (fns : List MFunc) : Nat → CallOracle
  | 0 => fun s a m => if s = sym "pg_alloc" then A a m else .fail none
  | k + 1 => fun s a m =>
    if s = sym "pg_alloc" then A a m
    else if s = sym "pg_apply_1" then
      match applyOneFnO (knotCall2SEA T E A fns k) (T (.i 16)) (T .ptr) a m with
      | .ok (m', rs) => if RsConform T .ptr rs then .ok (m', rs) else .fail none
      | x => x
    else match fns.find? (fun fn => sym fn.name == s) with
      | some fn =>
        if GlobalsOK m ∧ ArgsFitM T fn a then
          match runFuncCFG T (knotCall2SEA T E A fns k) k fn a m with
          | .ok (m', rs) => if RsConform T fn.ret rs then .ok (m', rs) else .fail none
          | x => x
        else .fail none
      | none => rtCall T E s a m

theorem knotCall2SEA_alloc (T : MTy → TypeAttr) (E : CallOracle)
    (A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue))
    (fns : List MFunc) : ∀ k a m, knotCall2SEA T E A fns k (sym "pg_alloc") a m = A a m
  | 0, a, m => by simp [knotCall2SEA]
  | k + 1, a, m => by simp [knotCall2SEA]

/-- **At VeIR's allocator the knot is the Lean-runtime model.** -/
theorem knotCall2SEA_pgAlloc (T : MTy → TypeAttr) (E : CallOracle) (fns : List MFunc) :
    ∀ k, knotCall2SEA T E pgAlloc fns k = knotCall2SE T E fns k
  | 0 => by funext s a m; simp [knotCall2SEA, knotCall2SE]
  | k + 1 => by
    funext s a m
    have ih := knotCall2SEA_pgAlloc T E fns k
    have hA : ∀ a m, knotCall2SEA T E pgAlloc fns k (sym "pg_alloc") a m = pgAlloc a m :=
      knotCall2SEA_alloc T E pgAlloc fns k
    simp only [knotCall2SEA, knotCall2SE]
    rw [applyOneFnO_eq hA, ih]
    rfl

end PureVeir.Proof
