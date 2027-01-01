module

public import Lean.Compiler.LCNF.Basic
public import PureVeir.Semantics.WordArr

/-!
# The table of linked primitives on numbers, of any arity

An entry `NatCall` is a primitive that takes `ar` numbers and returns a number, and whose code is one call of
a linked function: the Lean function `name` that it replaces, the number `ar` of arguments, the symbol `sym`
of the linked function and the meaning `f`. The semantics (`natPrims`), the emitter (`builtinSig`,
`compileBuiltin`, `rtExterns`), the contracts of the runtime (`RtModels.calls`, `RtCnt.calls`) and the
simulations read the table `natCalls`; none of them distinguishes arities.

**Ownership.** Every argument is a number in the object representation, and it is borrowed: the linked
function reads it and changes no count that the caller sees; the caller releases it after the call. The
result is owned by the caller. This is the contract of the stub of a kernel (`Proof/Prim/StubCnt.lean`).

The first four entries are functions of Lean's runtime. `Prim.subShift` and `Prim.subMulAddShift` have
three and five arguments; no two arguments of them can be exchanged without a change of the meaning.
`Prim.sha256Absorb` is the block step of SHA-256 on arrays of words as numbers.
-/

@[expose] public section

open Lean

namespace PureVeir

/-- A linked primitive on numbers. -/
structure NatCall where
  /-- The Lean function it replaces. -/
  name : Name
  /-- The number of arguments. -/
  ar : Nat
  /-- The symbol of the linked function. -/
  sym : String
  /-- The meaning, on lists of `ar` numbers. -/
  f : List Nat → Nat

/-- The linked primitives. -/
@[simp] def natCalls : List NatCall :=
  [⟨``Nat.pow, 2, "lean_nat_pow", fun | [a, b] => a ^ b | _ => 0⟩,
   ⟨``Nat.shiftLeft, 2, "lean_nat_shiftl", fun | [a, b] => a <<< b | _ => 0⟩,
   ⟨``Nat.gcd, 2, "lean_nat_gcd", fun | [a, b] => Nat.gcd a b | _ => 0⟩,
   ⟨``Nat.log2, 1, "lean_nat_log2", fun | [a] => Nat.log2 a | _ => 0⟩,
   ⟨`Prim.subShift, 3, "prim_sub_shift", fun | [a, b, s] => (a - b) >>> s | _ => 0⟩,
   ⟨`Prim.subMulAddShift, 5, "prim_sub_mul_add_shift",
     fun | [a, b, c, d, s] => ((a - b) * c + d) >>> s | _ => 0⟩,
   ⟨`Prim.sha256Absorb, 2, "prim_sha256_absorb", shaCall.natF⟩]

/-- The entry of a primitive on arrays of words (`Semantics/WordArr.lean`). -/
def ArrCall.entry (A : ArrCall) : NatCall := ⟨A.name, A.args.length, A.sym, A.natF⟩

/-- The primitives on arrays are entries of the table. -/
theorem arrCalls_mem : ∀ A ∈ arrCalls, A.entry ∈ natCalls := by
  simp [arrCalls, ArrCall.entry, shaCall]

/-- The entries whose symbols are not functions of Lean's runtime (`lean.h`): kernels. No runtime of VeIR
functions in this package defines their symbols; there a call of them fails, which the contracts allow. -/
def natKernels : List NatCall := natCalls.drop 4

/-- The entry of a name. It is a match on the names, so that it computes on a literal name by `rfl`;
`natCall?_spec` and `natCall?_mem` say that it is the lookup in `natCalls`. -/
def natCall? : Name → Option NatCall
  | ``Nat.pow => natCalls[0]?
  | ``Nat.shiftLeft => natCalls[1]?
  | ``Nat.gcd => natCalls[2]?
  | ``Nat.log2 => natCalls[3]?
  | `Prim.subShift => natCalls[4]?
  | `Prim.subMulAddShift => natCalls[5]?
  | `Prim.sha256Absorb => natCalls[6]?
  | _ => none

theorem natCall?_spec {g : Name} {e : NatCall} (h : natCall? g = some e) : e ∈ natCalls ∧ e.name = g := by
  unfold natCall? at h
  split at h <;> first | (cases h; done) | (cases h; exact ⟨by simp, rfl⟩)

theorem natCall?_mem : ∀ e ∈ natCalls, natCall? e.name = some e := by
  simp only [natCalls, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> rfl

end PureVeir
