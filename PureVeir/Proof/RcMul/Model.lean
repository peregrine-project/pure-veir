module

public import PureVeir.Proof.RCOracle
public import PureVeir.Proof.KnotPrimMask
public import PureVeir.Proof.InlineDec.Basic
public import PureVeir.Proof.RcBig.Grow
import all Veir.Interpreter.Memory

/-!
# `lean_nat_overflow_mul` in the counted knot

The emitted `Nat.mul` calls `lean_nat_overflow_mul(x, y)` on two unboxed factors when their product is
`2^63` or more. The runtime multiplies without overflow and returns a box when the product is below
`2^63`, a number object otherwise.

The multiplication development let the knot answer by `ovfMulModel`: the box, with **the same memory**. A linked function
had to agree with it (`OvfMulOK`). That is false for the runtime with counts (`not_ovfMulOK`): it allocates and frees a work array, and a freed object stays in the memory.

Here the knot answers by the linked function itself:

* `OvfRt`: the function, a parameter of the knot.
* `DeadOnly m m'`: the memory only grew, and every new heap object is dead.
* `OvfRes a m r`: a good result for a product below `2^63`: its box, with `DeadOnly`, and the depth of
  before. `ovfRt`: the function `OvfRt.f` with a failure for every other result. The counted heap of these
  chains has no number objects, so a product of `2^63` or more fails.
* `ovfRt_le`: the check only removes results, so a run of the knot is a run of the linked function, and
  no hypothesis on that function is needed.

That the check removes nothing for a runtime with the contract `RtCnt` (field `ovf`) is `ovfRt_of_rtCnt`
in `Proof/RcMul/Cnt.lean`.

`ovfMulModel` is still the function that the evaluated tests link; it has good results
(`ovfRes_model`).
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- **The function linked as `lean_nat_overflow_mul`**, a parameter of the counted knots. -/
class OvfRt where
  f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- `m'` is `m` with new heap objects that are all dead. -/
structure DeadOnly (m m' : MemoryState) : Prop where
  grow : Grow m m'
  dead : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    o.frame = none → o.live = false
  heap : HeapInv m → HeapInv m'

theorem DeadOnly.refl (m : MemoryState) : DeadOnly m m :=
  ⟨.refl m, fun j o hj hs => by have := (Array.getElem?_eq_some_iff.mp hj).1; omega, id⟩

/-- A good result of `lean_nat_overflow_mul`: the box of a product below `2^63`, new objects only dead
    ones, the same depth, and no live frame object above it. -/
structure OvfRes (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue) :
    Prop where
  res : ∃ x y : BitVec 64, a = #[.int 64 (.val x), .int 64 (.val y)] ∧ x.toNat * y.toNat < 2 ^ 63 ∧
    r.2 = #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))]
  mem : DeadOnly m r.1
  depth : r.1.depth = m.depth
  nla : NLA m → NLA r.1

section
variable [OvfRt] {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}

open Classical in
/-- **The knot's answer to `lean_nat_overflow_mul`**: the linked function, with a failure for every result
    that is not good. -/
noncomputable def ovfRt (a : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match OvfRt.f a m with
  | .ok r => if OvfRes a m r then .ok r else .fail none
  | .fail _ => .fail none
  | .ub _ => .fail none

theorem ovfRt_iff : ovfRt a m = .ok r ↔ OvfRt.f a m = .ok r ∧ OvfRes a m r := by
  unfold ovfRt
  cases h : OvfRt.f a m with
  | ok r' =>
    simp only
    split
    · rename_i hg
      exact ⟨fun h => by cases h; exact ⟨rfl, hg⟩, fun h => h.1⟩
    · rename_i hg
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · obtain ⟨h1, h2⟩ := h; cases h1; exact absurd h2 hg
  | fail e => simp
  | ub e => simp

/-- **The check only removes results.** -/
theorem ovfRt_le (h : ovfRt a m = .ok r) : OvfRt.f a m = .ok r := (ovfRt_iff.mp h).1

/-- The answer is a failure or a good result. -/
theorem ovfRt_okOrFail (a : Array RuntimeValue) (m : MemoryState) :
    OkOrFail (ovfRt a m) (OvfRes a m) := by
  cases h : ovfRt a m with
  | ok r => exact .inr ⟨r, rfl, (ovfRt_iff.mp h).2⟩
  | fail e => exact .inl ⟨e, rfl⟩
  | ub e =>
    unfold ovfRt at h
    split at h
    · split at h <;> cases h
    · cases h
    · cases h

/-- A returning run has two arguments and returns a pointer. -/
theorem ovfRt_ok (h : ovfRt a m = .ok r) : a.size = 2 ∧ ∃ p : Pointer, r.2 = #[.addr (.val p)] := by
  obtain ⟨x, y, rfl, -, hr⟩ := (ovfRt_iff.mp h).2.res
  exact ⟨rfl, _, hr⟩

/-- **The check removes nothing** from a function whose result is good. -/
theorem ovfRt_eq (h : OkOrFail (OvfRt.f a m) (OvfRes a m)) :
    (∃ e, OvfRt.f a m = .fail e ∧ ovfRt a m = .fail none) ∨ ovfRt a m = OvfRt.f a m := by
  rcases h with ⟨e, he⟩ | ⟨r, hr, hg⟩
  · exact .inl ⟨e, he, by unfold ovfRt; rw [he]⟩
  · exact .inr (by rw [hr]; exact ovfRt_iff.mpr ⟨hr, hg⟩)

end

/-! ## The model of the multiplication development -/

/-- The box of a product below `2^63`, with the memory unchanged; a failure otherwise. -/
def ovfMulModel (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.int 64 (.val x), .int 64 (.val y)] =>
    if x.toNat * y.toNat < 2 ^ 63 then
      .ok (m, #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))])
    else .fail none
  | _ => .fail none

/-- The model on two factors whose product is small. -/
theorem ovfMulModel_small {x y : BitVec 64} (h : x.toNat * y.toNat < 2 ^ 63) (m : MemoryState) :
    ovfMulModel #[.int 64 (.val x), .int 64 (.val y)] m =
      .ok (m, #[.addr (.val (ptrAt (boxWord (x.toNat * y.toNat))))]) := by
  simp only [ovfMulModel, ite_eq_left h]

/-- The model has good results. -/
theorem ovfRes_model {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : ovfMulModel a m = .ok r) : OvfRes a m r := by
  unfold ovfMulModel at h
  split at h
  · rename_i x y ha
    split at h
    · rename_i hs
      cases h
      exact ⟨⟨x, y, by rw [← Array.toArray_toList (xs := a), ha], hs, rfl⟩, .refl m, rfl, id⟩
    · cases h
  · cases h

/-- The model as the linked function: a local instance of the tests. -/
@[reducible] def OvfRt.model : OvfRt := ⟨ovfMulModel⟩

end PureVeir.Proof
