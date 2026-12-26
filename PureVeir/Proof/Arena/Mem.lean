module

public import PureVeir.Proof.Arena.Bytes
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Byte.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Values and words

* `VClean v u`: the value is equal in all worlds, and in the arena it is equal or the worlds have poison.
* `VHeap H v u`: the value is the base of one heap cell.
* `CleanB`, `CleanW`: the byte, the word of a cell is of the equal kind. `PtrW`: the word holds the base
  of one heap cell.
* `load_int_clean`, `load_ptr_word`: loads through a cell give related values.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The arena value `u` is the value `x`, or `x` is poison of the same type. -/
def VLe (x u : RuntimeValue) : Prop :=
  x = u ∨ (∃ w v, x = .int w .poison ∧ u = .int w v) ∨ ∃ p, x = .addr .poison ∧ u = .addr p

/-- The equal kind. -/
def VClean (v : W → RuntimeValue) (u : RuntimeValue) : Prop := ∃ x, (∀ w, v w = x) ∧ VLe x u

/-- The base of a heap cell. -/
def VHeap (H : List Cell) (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  ∃ c ∈ H, c.fr = none ∧ (∀ w, v w = .addr (.val (ptrAt (c.base w)))) ∧ u = .addr (.val (ptrAt c.y))

/-- A pointer that the program may store: of the equal kind, or the base of a heap cell. -/
def VPtr (H : List Cell) (v : W → RuntimeValue) (u : RuntimeValue) : Prop :=
  (VClean v u ∧ ∃ p, u = .addr p) ∨ VHeap H v u

variable (M : W → MemoryState) (m : MemoryState)

/-- The byte `k` of the cell `c` is of the equal kind. -/
def CleanB (c : Cell) (k : Nat) : Prop :=
  ∃ x : MemoryByte, (∀ w, (M w).byte (UInt64.ofNat (c.base w + k)) = x) ∧
    (x.poison = 0 → m.byte (UInt64.ofNat (c.y + k)) = x)

/-- The word `j` of the cell `c` is of the equal kind. -/
def CleanW (c : Cell) (j : Nat) : Prop := ∀ i, i < 8 → CleanB M m c (8 * j + i)

/-- The word `j` of the cell `c` holds the base of the cell `t`. -/
def PtrTo (c t : Cell) (j : Nat) : Prop :=
  (∀ w i, i < 8 → (M w).byte (UInt64.ofNat (c.base w + (8 * j + i))) =
    ⟨UInt8.ofNat (t.base w / 2 ^ (8 * i)), 0⟩) ∧
  ∀ i, i < 8 → m.byte (UInt64.ofNat (c.y + (8 * j + i))) = ⟨UInt8.ofNat (t.y / 2 ^ (8 * i)), 0⟩

/-- The word `j` of the cell `c` holds the base of a heap cell. -/
def PtrW (H : List Cell) (c : Cell) (j : Nat) : Prop := ∃ t ∈ H, t.fr = none ∧ PtrTo M m c t j

variable {M m}

theorem ptrAt_add' (a i : Nat) : (ptrAt a).address + i.toUInt64 = UInt64.ofNat (a + i) := by
  apply UInt64.toNat_inj.mp
  simp [ptrAt, UInt64.toNat_add]

theorem ptrAt_ne {a : Nat} (h0 : 0 < a) (h : a < 2 ^ 64) : ptrAt a ≠ .null :=
  ptrAt_ne_null h (by omega)

/-- What the lemmas below need of a cell: its bytes are accessible in all worlds and in the arena. -/
structure Acc (M : W → MemoryState) (m : MemoryState) (c : Cell) : Prop where
  posb : ∀ w, 0 < c.base w ∧ c.base w + c.n < 2 ^ 64
  posy : 0 < c.y ∧ c.y + c.n < 2 ^ 64
  model : ∀ w, LiveHolds (M w) (c.base w) c.n
  arena : LiveHolds m c.y c.n

theorem Acc.checkM {c : Cell} (h : Acc M m c) {off k : Nat} (hk : off + k ≤ c.n) (hk' : k < 2 ^ 64)
    (w : W) : (M w).checkAccess (ptrAt (c.base w + off)) (UInt64.ofNat k) = .ok () :=
  LiveHolds.checkAccess ((h.model w).sub (by omega) (by omega)) hk'

theorem Acc.checkA {c : Cell} (h : Acc M m c) {off k : Nat} (hk : off + k ≤ c.n) (hk' : k < 2 ^ 64) :
    m.checkAccess (ptrAt (c.y + off)) (UInt64.ofNat k) = .ok () :=
  LiveHolds.checkAccess (h.arena.sub (by omega) (by omega)) hk'

/-- **An integer load from bytes of the equal kind.** -/
theorem load_int_clean {c : Cell} (hA : Acc M m c) {ty : TypeAttr} {w₀ : Nat}
    {sg : IntegerType.Signedness} (hty : ty.val = .integerType ⟨w₀, sg⟩)
    (hw : w₀ = 8 ∨ w₀ = 16 ∨ w₀ = 32 ∨ w₀ = 64) {off : Nat} (ho : off + w₀ / 8 ≤ c.n)
    (hcl : ∀ i, i < w₀ / 8 → CleanB M m c (off + i)) :
    ∃ x u : LLVM.Int w₀, (∀ w, (M w).llvmLoad (ptrAt (c.base w + off)) ty = .ok (.int w₀ x)) ∧
      m.llvmLoad (ptrAt (c.y + off)) ty = .ok (.int w₀ u) ∧ VLe (.int w₀ x) (.int w₀ u) := by
  have hk : w₀ / 8 < 2 ^ 64 := by omega
  have hnM : ∀ w, ptrAt (c.base w + off) ≠ .null := fun w => by
    have := hA.posb w; exact ptrAt_ne (by omega) (by omega)
  have hnA : ptrAt (c.y + off) ≠ .null := by have := hA.posy; exact ptrAt_ne (by omega) (by omega)
  have hcM := hA.checkM ho hk
  have hcA := hA.checkA ho hk
  obtain ⟨u, hu⟩ := llvmLoad_int_ok hty hw hnA hcA
  by_cases hp : ∃ i, i < w₀ / 8 ∧
      ((M none).byte (UInt64.ofNat (c.base none + off + i))).poison ≠ 0
  · obtain ⟨i, hi, hp⟩ := hp
    refine ⟨.poison, u, fun w => ?_, hu, .inr (.inl ⟨w₀, u, rfl, rfl⟩)⟩
    refine llvmLoad_int_poison hty hw (hnM w) (hcM w) hi ?_
    obtain ⟨x, hx, -⟩ := hcl i hi
    rw [ptrAt_add', Nat.add_assoc, hx w, ← hx none, ← Nat.add_assoc]; exact hp
  · have hall : ∀ w, (M w).llvmLoad (ptrAt (c.base w + off)) ty = .ok (.int w₀ u) := by
      intro w
      rw [← hu]
      refine llvmLoad_shift_int hty hw (hnM w) hnA (hcM w) hcA fun i hi => ?_
      obtain ⟨x, hx, hy⟩ := hcl i hi
      rw [ptrAt_add', ptrAt_add', Nat.add_assoc, Nat.add_assoc, hx w]
      refine (hy (Classical.not_not.1 fun h0 => hp ⟨i, hi, ?_⟩)).symm
      rw [Nat.add_assoc, hx none]; exact h0
    exact ⟨u, u, hall, hu, .inl rfl⟩

/-- A pointer load whose bytes are allowed returns a pointer. -/
theorem llvmLoad_ptr_ok {m : MemoryState} {p : Pointer} {ty : TypeAttr} {pa : LLVM.PointerType}
    (hty : ty.val = .llvmPointerType pa) (hp : p ≠ .null) (hc : m.checkAccess p 8 = .ok ()) :
    ∃ q, m.llvmLoad p ty = .ok (.addr q) := by
  unfold MemoryState.llvmLoad
  simp only [hp, ite_false]
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false,
    MemoryState.loadPoison, MemoryState.load]
  rw [show ((64 / 8 : Nat).toUInt64) = 8 from rfl, hc]
  exact ⟨_, rfl⟩

/-- A pointer load of the 8 bytes of `q`, from any live object. -/
theorem llvmLoad_ptr_bytes {m : MemoryState} {a q : Nat} (hq : q < 2 ^ 64) (ha : 0 < a)
    (hl : LiveHolds m a 8)
    (hb : ∀ i, i < 8 → m.byte (UInt64.ofNat (a + i)) = ⟨UInt8.ofNat (q / 2 ^ (8 * i)), 0⟩)
    {ty : TypeAttr} {pa : LLVM.PointerType} (hty : ty.val = .llvmPointerType pa) :
    m.llvmLoad (ptrAt a) ty = .ok (.addr (.val (ptrAt q))) := by
  refine llvmLoad_ptr_of_live hq ⟨by simpa using hl, fun i hi => ?_⟩ (by omega) hty
  rw [leBytes_getElem]
  exact hb i (by simpa using hi)

/-- **A pointer load from a word that holds the base of a heap cell.** -/
theorem load_ptr_to {c t : Cell} (hA : Acc M m c) {ty : TypeAttr} {pa : LLVM.PointerType}
    (hty : ty.val = .llvmPointerType pa) {j : Nat} (hj : 8 * j + 8 ≤ c.n)
    (htb : ∀ w, t.base w < 2 ^ 64) (hty' : t.y < 2 ^ 64) (h : PtrTo M m c t j) :
    (∀ w, (M w).llvmLoad (ptrAt (c.base w + 8 * j)) ty = .ok (.addr (.val (ptrAt (t.base w))))) ∧
      m.llvmLoad (ptrAt (c.y + 8 * j)) ty = .ok (.addr (.val (ptrAt t.y))) := by
  constructor
  · intro w
    have := hA.posb w
    refine llvmLoad_ptr_bytes (htb w) (by omega) ((hA.model w).sub (by omega) (by omega)) ?_ hty
    intro i hi; rw [Nat.add_assoc]; exact h.1 w i hi
  · have := hA.posy
    refine llvmLoad_ptr_bytes hty' (by omega) (hA.arena.sub (by omega) (by omega)) ?_ hty
    intro i hi; rw [Nat.add_assoc]; exact h.2 i hi

end PureVeir.Proof.Arena
