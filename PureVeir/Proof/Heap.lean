module

public import PureVeir.VeirCompat
public import Veir.Interpreter.Refinement.Basic
public import PureVeir.Compiler.Emit
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Refinement.Basic

/-!
# Heap predicates for the object layout

Predicates over VeIR's `MemoryState` for the layout that `compileProg` emits (design §2.2,
`PureVeir/Compiler/Emit.lean:76`–`:93`):

* `HeapHolds m a n`: a live heap object (frame `none`, as `pg_alloc` makes) holds the `n` bytes
  from the address `a`, and ends below `2^64`;
* `BytesAt m a bs`: the bytes from `a` are `bs`, without poison bit, inside a live heap object;
* `WordAt m a w` (8 bytes, little-endian), `HalfAt m a w` (2 bytes), `ScalarAt m a k w`
  (`k` bytes);
* `HeaderAt m p tag other`: the header word `headerWord tag other`, i.e. `m_rc = 0`,
  `m_cs_sz = 0`, `m_other = other` (byte 6), `m_tag = tag` (byte 7), at an even address (VeIR's
  allocator aligns objects to 16 bytes; the tag test of `cases` reads the low bit, the control-flow simulation development);
* `PtrAt m a q`: the 8 bytes of the pointer `q`;
* `ClosureAt m p sym arity nfixed`: a closure object with code pointer to the start of the
  object of the symbol `sym`, arity and number of fixed arguments (`lean_closure_object`).

Addresses are natural numbers; every predicate reads only bytes without poison of live heap
objects. Heap objects are never written after their initialisation, so the only separation
needed is that a store goes to bytes that no heap object of the earlier memory holds
(`Extends`, `extends_store_fresh`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler

/-! ## Bytes -/

/-- The `k` bytes of `w`, little-endian. -/
def leBytes (k w : Nat) : List UInt8 := (List.range k).map fun i => UInt8.ofNat (w / 2 ^ (8 * i))

@[simp] theorem leBytes_length (k w : Nat) : (leBytes k w).length = k := by simp [leBytes]

theorem leBytes_getElem (k w i : Nat) (h : i < (leBytes k w).length) :
    (leBytes k w)[i] = UInt8.ofNat (w / 2 ^ (8 * i)) := by
  simp [leBytes]

/-- A live heap object holds the `n` bytes from address `a`, and ends below `2^64`. -/
def HeapHolds (m : MemoryState) (a n : Nat) : Prop :=
  ∃ o ∈ m.objects, o.live = true ∧ o.frame = none ∧ o.base.toNat ≤ a ∧
    a + n ≤ o.base.toNat + o.size ∧ o.base.toNat + o.size < 2 ^ 64

/-- The bytes from `a` are `bs`, with no poison bit, inside a live heap object. -/
def BytesAt (m : MemoryState) (a : Nat) (bs : List UInt8) : Prop :=
  HeapHolds m a bs.length ∧
    ∀ i (h : i < bs.length), m.byte (UInt64.ofNat (a + i)) = ⟨bs[i], 0⟩

/-- The `k` bytes from `a` hold the number `w` (little-endian), `w < 2^(8k)`. -/
def ScalarAt (m : MemoryState) (a k w : Nat) : Prop := w < 2 ^ (8 * k) ∧ BytesAt m a (leBytes k w)

/-- An `i64` or pointer word. -/
def WordAt (m : MemoryState) (a w : Nat) : Prop := ScalarAt m a 8 w

/-- An `i16`. -/
def HalfAt (m : MemoryState) (a w : Nat) : Prop := ScalarAt m a 2 w

/-- The pointer `q` (an address) is stored at `a`. -/
def PtrAt (m : MemoryState) (a q : Nat) : Prop := WordAt m a q

/-- The header of an object: `m_rc = 0`, `m_cs_sz = 0`, `m_other = other`, `m_tag = tag`. -/
def HeaderAt (m : MemoryState) (p tag other : Nat) : Prop :=
  tag < 256 ∧ other < 256 ∧ WordAt m p (headerWord tag other) ∧ p % 2 = 0

/-- A closure object at `p` (`lean_closure_object`): header with tag `245` and `m_other = 0`,
    `m_fun` pointing to the start of the object of `sym`, `m_arity`, `m_num_fixed`, and room for
    the `nfixed` captured arguments. The captured values are related by `Rv`. -/
def ClosureAt (m : MemoryState) (p : Nat) (sym : ByteArray) (arity nfixed : Nat) : Prop :=
  HeaderAt m p cloTag 0 ∧
  (∃ fp, PtrAt m (p + cloFunOff) fp ∧ m.globalAt? ⟨UInt64.ofNat fp⟩ = some sym) ∧
  HalfAt m (p + cloArityOff) arity ∧ HalfAt m (p + cloNumFixedOff) nfixed ∧
  HeapHolds m p (cloObjOff nfixed)

/-! ## Extension of the heap -/

/-- Every global symbol names an object of the memory. -/
def GlobalsInRange (m : MemoryState) : Prop :=
  ∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i → i < m.objects.size

/-- The memory invariant the runtime lemmas need: global symbols name objects, every object
    ends below `2^64`, and an object of positive size does not start at address 0 (which
    `MemoryState.alloc` maintains: objects start past the arena). -/
def HeapInv (m : MemoryState) : Prop :=
  GlobalsInRange m ∧ ∀ o ∈ m.objects, o.base.toNat + o.size < 2 ^ 64 ∧ (0 < o.size → 0 < o.base.toNat)

/-- `m'` extends `m`: the heap objects of `m` are objects of `m'` at the same index, the bytes
    that they hold are unchanged, and the function and global symbols resolve as in `m`. -/
structure Extends (m m' : MemoryState) : Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → o.frame = none →
    m'.objects[i]? = some o
  bytes : ∀ a : Nat, HeapHolds m a 1 → m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)
  globalAt : ∀ (p : Pointer) (s : ByteArray), m.globalAt? p = some s → m'.globalAt? p = some s
  /-- The global symbols are those of `m` (no memory operation changes them; the control-flow simulation development). -/
  globals : m'.globals = m.globals

theorem Extends.refl (m : MemoryState) : Extends m m :=
  ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩

theorem HeapHolds.mono {m m' : MemoryState} (he : Extends m m') {a n : Nat}
    (h : HeapHolds m a n) : HeapHolds m' a n := by
  obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have := he.objects i _ (Array.getElem?_eq_getElem hi) hf
  exact ⟨_, Array.mem_of_getElem? this, hl, hf, h1, h2, h3⟩

theorem HeapHolds.sub {m : MemoryState} {a n a' n' : Nat} (h : HeapHolds m a n)
    (h1 : a ≤ a') (h2 : a' + n' ≤ a + n) : HeapHolds m a' n' := by
  obtain ⟨o, ho, hl, hf, h3, h4, h5⟩ := h
  exact ⟨o, ho, hl, hf, by omega, by omega, h5⟩

theorem Extends.trans {m₁ m₂ m₃ : MemoryState} (h₁ : Extends m₁ m₂) (h₂ : Extends m₂ m₃) :
    Extends m₁ m₃ :=
  ⟨fun i o h hf => h₂.objects i o (h₁.objects i o h hf) hf,
   fun a h => (h₂.bytes a (h.mono h₁)).trans (h₁.bytes a h),
   fun p s h => h₂.globalAt p s (h₁.globalAt p s h), h₂.globals.trans h₁.globals⟩

theorem BytesAt.mono {m m' : MemoryState} (he : Extends m m') {a : Nat} {bs : List UInt8}
    (h : BytesAt m a bs) : BytesAt m' a bs := by
  refine ⟨h.1.mono he, fun i hi => ?_⟩
  rw [he.bytes _ (h.1.sub (by omega) (by omega))]
  exact h.2 i hi

theorem ScalarAt.mono {m m' : MemoryState} (he : Extends m m') {a k w : Nat}
    (h : ScalarAt m a k w) : ScalarAt m' a k w := ⟨h.1, h.2.mono he⟩

theorem WordAt.mono {m m' : MemoryState} (he : Extends m m') {a w : Nat}
    (h : WordAt m a w) : WordAt m' a w := ScalarAt.mono he h

theorem HalfAt.mono {m m' : MemoryState} (he : Extends m m') {a w : Nat}
    (h : HalfAt m a w) : HalfAt m' a w := ScalarAt.mono he h

theorem PtrAt.mono {m m' : MemoryState} (he : Extends m m') {a w : Nat}
    (h : PtrAt m a w) : PtrAt m' a w := ScalarAt.mono he h

theorem HeaderAt.mono {m m' : MemoryState} (he : Extends m m') {p t o : Nat}
    (h : HeaderAt m p t o) : HeaderAt m' p t o := ⟨h.1, h.2.1, h.2.2.1.mono he, h.2.2.2⟩

theorem ClosureAt.mono {m m' : MemoryState} (he : Extends m m') {p : Nat} {s : ByteArray}
    {ar nf : Nat} (h : ClosureAt m p s ar nf) : ClosureAt m' p s ar nf := by
  obtain ⟨hh, ⟨fp, hfp, hg⟩, ha, hn, hs⟩ := h
  exact ⟨hh.mono he, ⟨fp, hfp.mono he, he.globalAt _ _ hg⟩, ha.mono he, hn.mono he, hs.mono he⟩

/-! ## Refinement of memories (VeIR's `MemoryState.isRefinedBy`) -/

/-- A byte without poison bit is refined only by itself. -/
theorem memoryByte_refines_clean {v : UInt8} {b : MemoryByte}
    (h : MemoryByte.isRefinedBy ⟨v, 0⟩ b) : b = ⟨v, 0⟩ := by
  unfold MemoryByte.isRefinedBy at h
  obtain ⟨bv, bp⟩ := b
  simp only at h
  have h1 : ∀ j < 8, (bp.toBitVec.getLsbD j = false ∧ bv.toBitVec.getLsbD j = v.toBitVec.getLsbD j) := by
    intro j hj
    have := congrArg (fun x : UInt8 => x.toBitVec.getLsbD j) h
    simp only [UInt8.toBitVec_or, UInt8.toBitVec_and, UInt8.toBitVec_xor, UInt8.toBitVec_not,
      UInt8.toBitVec_zero, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_xor,
      BitVec.getLsbD_not, BitVec.getLsbD_zero, Bool.false_or] at this
    have h255 : (0xff : UInt8).toBitVec.getLsbD j = true := by
      rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h255] at this
    simp only [show j < 8 from hj, decide_true, Bool.true_and] at this
    revert this
    cases bp.toBitVec.getLsbD j <;> cases bv.toBitVec.getLsbD j <;> cases v.toBitVec.getLsbD j <;>
      simp
  have hv : bv = v := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj; exact (h1 j hj).2
  have hp : bp = 0 := by
    apply UInt8.toBitVec_inj.mp; apply BitVec.eq_of_getLsbD_eq; intro j hj
    simp [(h1 j hj).1]
  subst hv hp; rfl

theorem HeapHolds.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a n : Nat}
    (h : HeapHolds m a n) : HeapHolds m' a n := by
  unfold HeapHolds; rw [← hm.1.1]; exact h

theorem BytesAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a : Nat}
    {bs : List UInt8} (h : BytesAt m a bs) : BytesAt m' a bs := by
  refine ⟨h.1.up hm, fun i hi => ?_⟩
  have := hm.1.2 (UInt64.ofNat (a + i))
  rw [h.2 i hi] at this
  exact memoryByte_refines_clean this

theorem ScalarAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {a k w : Nat}
    (h : ScalarAt m a k w) : ScalarAt m' a k w := ⟨h.1, h.2.up hm⟩

theorem HeaderAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {p t o : Nat}
    (h : HeaderAt m p t o) : HeaderAt m' p t o := ⟨h.1, h.2.1, ScalarAt.up hm h.2.2.1, h.2.2.2⟩

/-- `pointerToGlobal` depends only on the symbols and on the bases of their objects. -/
theorem pointerToGlobal_of_bases {m m' : MemoryState} (hg : m'.globals = m.globals)
    (hb : ∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i →
      m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base)) (s : ByteArray) :
    m'.pointerToGlobal s = m.pointerToGlobal s := by
  unfold MemoryState.pointerToGlobal
  rw [hg]
  cases hi : m.globals[s]? with
  | none => rfl
  | some i =>
    have := hb s i hi
    cases h1 : m'.objects[i]? <;> cases h2 : m.objects[i]? <;> simp_all

/-- `globalAt?` depends only on the symbols and on the bases of their objects. -/
theorem globalAt?_of_bases {m m' : MemoryState} (hg : m'.globals = m.globals)
    (hb : ∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i →
      m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base)) (p : Pointer) :
    m'.globalAt? p = m.globalAt? p := by
  unfold MemoryState.globalAt?
  simp only [pointerToGlobal_of_bases hg hb, hg]

theorem globalAt?_up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') (p : Pointer) :
    m'.globalAt? p = m.globalAt? p :=
  globalAt?_of_bases hm.2.1.symm (fun _ i _ => by rw [hm.1.1]) p

theorem ClosureAt.up {m m' : MemoryState} (hm : MemoryState.isRefinedBy m m') {p : Nat}
    {s : ByteArray} {ar nf : Nat} (h : ClosureAt m p s ar nf) : ClosureAt m' p s ar nf := by
  obtain ⟨hh, ⟨fp, hfp, hg⟩, ha, hn, hs⟩ := h
  exact ⟨hh.up hm, ⟨fp, ScalarAt.up hm hfp, by rw [globalAt?_up hm]; exact hg⟩,
    ScalarAt.up hm ha, ScalarAt.up hm hn, hs.up hm⟩

end PureVeir.Proof
