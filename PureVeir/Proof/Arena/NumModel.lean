module

public import PureVeir.Proof.Arena.Free
public import PureVeir.Proof.RcNumRt.Nat
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The model runtime of the numbers

In the worlds of the arena simulation an entry point of the number runtime is a function on `Nat`: it decodes
the arguments, computes, and returns a box or a new number object. Its objects lie at addresses that are 8
modulo 16 (`Cell.num`); all other objects of the worlds are at multiples of 16.

* `padO w`: the dead object of the world `w` before an allocation (`padW` for one memory). Only the address of the
  next object is read off it.
* `putObj w m n f`: a new object of `n` bytes with the bytes `f`, at that address; `pushO` gives the objects.
* `mNum w n`: the digits of `n`, then the header with count 1. Failure when the heap limit is reached.
* `mRes w n`: the box of a number below `2^63`, otherwise `mNum w n`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (toLimbs argPtr)

/-! ## Bytes -/

/-- The bytes `f 0`, ..., `f (n - 1)` from the address `a`. -/
def putB (m : MemoryState) (a : Nat) (f : Nat → MemoryByte) : Nat → MemoryState
  | 0 => m
  | n + 1 => { putB m a f n with bytes := (putB m a f n).bytes.insert (UInt64.ofNat (a + n)) (f n) }

section
variable (m : MemoryState) (a : Nat) (f : Nat → MemoryByte)

theorem putB_objects : ∀ n, (putB m a f n).objects = m.objects
  | 0 => rfl
  | n + 1 => putB_objects n

theorem putB_globals : ∀ n, (putB m a f n).globals = m.globals
  | 0 => rfl
  | n + 1 => putB_globals n

theorem putB_limit : ∀ n, (putB m a f n).heapLimit = m.heapLimit
  | 0 => rfl
  | n + 1 => putB_limit n

theorem putB_depth : ∀ n, (putB m a f n).depth = m.depth
  | 0 => rfl
  | n + 1 => putB_depth n

theorem putB_other : ∀ n, a + n ≤ 2 ^ 64 → ∀ b, b < 2 ^ 64 → (b < a ∨ a + n ≤ b) →
    (putB m a f n).byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  | 0, _, _, _, _ => rfl
  | n + 1, h, b, hb, hd => by
    rw [← putB_other n (by omega) b hb (by omega)]
    have hne : ¬ UInt64.ofNat (a + n) = UInt64.ofNat b := fun h0 => by
      have := UInt64.ofNat_inj_of_lt (by omega) hb h0; omega
    simp only [putB, MemoryState.byte, Std.ExtHashMap.getD_insert, beq_iff_eq, hne, ite_false]

theorem putB_get : ∀ n, a + n ≤ 2 ^ 64 → ∀ i, i < n → (putB m a f n).byte (UInt64.ofNat (a + i)) = f i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    by_cases he : i = n
    · subst he
      simp [putB, MemoryState.byte, Std.ExtHashMap.getD_insert]
    · rw [← putB_get n (by omega) i (by omega)]
      have hne : ¬ UInt64.ofNat (a + n) = UInt64.ofNat (a + i) := fun h0 => by
        have := UInt64.ofNat_inj_of_lt (by omega) (by omega) h0; omega
      simp only [putB, MemoryState.byte, Std.ExtHashMap.getD_insert, beq_iff_eq, hne, ite_false]

theorem putB_same (n : Nat) (h : a + n ≤ 2 ^ 64) : SameOutside m (putB m a f n) a n :=
  ⟨putB_objects m a f n, putB_globals m a f n, putB_other m a f n h⟩
end

/-! ## Objects -/

/-- The dead object of the world `w` before an allocation. -/
def padO (w : W) (m : MemoryState) : MemoryState := match w with
  | none => m
  | some c => padMem c gapQ m

theorem padO_eq (w : W) (M : W → MemoryState) : padO w (M w) = padW M w := by cases w <;> rfl

/-- The address of the next object of a number. -/
def nAddr (m : MemoryState) : Nat := m.nextBase + 8

/-- The dead object behind an object with the end `e`. -/
def trailO (e : Nat) : MemoryObject := { base := UInt64.ofNat (e + 1), size := 0, live := false }

/-- The objects after a new object of `n` bytes. A world with a gap at the index `c` has two new objects: the gap
    before the object, or a dead object behind it, so that the bases of the new objects are in order. -/
def pushO (w : W) (m : MemoryState) (n : Nat) : Array MemoryObject := match w with
  | none => m.objects.push (nextObjD m n none 8)
  | some c =>
    if m.objects.size = c ∧ m.nextBase + gapQ < 2 ^ 64 then
      (padMem c gapQ m).objects.push (nextObjD (padMem c gapQ m) n none 8)
    else (m.objects.push (nextObjD (padMem c gapQ m) n none 8)).push (trailO (nAddr (padMem c gapQ m) + n))

/-- A new object of a number, with its bytes. -/
def putObj (w : W) (m : MemoryState) (n : Nat) (f : Nat → MemoryByte) : MemoryState :=
  putB { m with objects := pushO w m n } (nAddr (padO w m)) f n

/-- The bytes of the digits. -/
def digB (ls : List Nat) (k : Nat) : MemoryByte := ⟨UInt8.ofNat (ls.getD (k / 8) 0 / 2 ^ (8 * (k % 8))), 0⟩

/-- The bytes of the header of a new number with `l` digits at `d`: count 1, tag 250, sign 0, the length, the
    address of the digits. The bytes behind the sign are not written. -/
def hdrB (d l k : Nat) : MemoryByte :=
  if k = 0 then ⟨1, 0⟩ else if k < 7 then ⟨0, 0⟩ else if k = 7 then ⟨250, 0⟩ else if k = 8 then ⟨0, 0⟩
  else if k < 16 then .poisoned else if k < 24 then ⟨UInt8.ofNat (l / 2 ^ (8 * (k - 16))), 0⟩
  else ⟨UInt8.ofNat (d / 2 ^ (8 * (k - 24))), 0⟩

/-- An object of `n` bytes fits. -/
def Fits (m : MemoryState) (n : Nat) : Prop := nAddr m + n + 1 ≤ m.heapLimit ∧ nAddr m + n + 2 ≤ 2 ^ 64

instance (m : MemoryState) (n : Nat) : Decidable (Fits m n) := by unfold Fits; infer_instance

/-- The memory with the digits of a new number. -/
def digM (w : W) (n : Nat) (m : MemoryState) : MemoryState :=
  putObj w m (8 * (toLimbs n).length) (digB (toLimbs n))

/-- The memory with a new number. -/
def numM (w : W) (n : Nat) (m : MemoryState) : MemoryState :=
  putObj w (digM w n m) 32 (hdrB (nAddr (padO w m)) (toLimbs n).length)

/-- **A new number object of the model**: the digits, then the header. -/
def mNum (w : W) (n : Nat) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  if Fits (padO w m) (8 * (toLimbs n).length) ∧ Fits (padO w (digM w n m)) 32 then
    .ok (numM w n m, #[argPtr (nAddr (padO w (digM w n m)))])
  else .fail none

/-- The result `n` of an entry point. -/
def mRes (w : W) (n : Nat) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  if n < 2 ^ 63 then .ok (m, #[argPtr (boxWord n)]) else mNum w n m

end PureVeir.Proof.Arena
