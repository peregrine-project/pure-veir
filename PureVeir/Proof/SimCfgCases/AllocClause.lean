module

public import PureVeir.Proof.SimCfgCases.Sim
public import PureVeir.Proof.InlineAlloc.Spec
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The allocator as a clause of the code-level simulation

The code-level simulation `SimCfgStatement` (`SimCfgCases/Stmt.lean`) takes the allocation as a
clause of its section hypotheses, `CfgHyp.alloc : AllocSpecN (call (sym "pg_alloc"))`
(`GenOps.lean`): a request of `n` bytes fails, or returns a new heap object of `n` bytes placed as
`AllocAt` states (`Store.lean`: appended to the memory, aligned to 8 bytes, above the arena,
disjoint from every live object), at an address of the allocator's choice. The allocation steps of the simulation
(`allocObj_specN`, `sim_ctor_fieldsN`, `sim_papN`, `sim_ctor_initN`, `sim_letValueTN`, with the
initialisation lemmas `alloc_ctor_specAt`, `alloc_pap_specAt`) are proved for every allocator
meeting it; the statements of the run-time model development … the owned-only development with VeIR's allocation (`pgAlloc`) are their
instances at `pgAlloc_specN`.

This file relates the clause to the allocation fast-path development's (`InlineAlloc/Spec.lean`) and gives two more
allocators:

* `allocSpecN_specV`: an allocator meeting `AllocSpecN` meets `AllocSpecV` with no memory of its
  own (`own` empty), and `allocClause_of_specN`: a runtime whose `pg_alloc` meets `AllocSpecN`
  meets `AllocClause`. The converse fails: `AllocSpecV` allows an object revived at the base of a
  dead one (the record of the dead object made live), writes into the allocator's own memory, and
  does not require the new object to be disjoint from the live objects; the simulation's
  post-condition `Extends` keeps every heap object record of the start memory as it was (dead
  ones dead), and its values are read from the bytes of the live objects.
* `padAlloc g`: an allocator that leaves `g` granules of 16 bytes free before each object (a
  different address from VeIR's `pgAlloc` for `g > 0`); `padAlloc_specN : AllocSpecN (padAlloc g)`.
* `reuseAlloc`: an allocator that reuses the memory of dead heap objects (in VeIR's model
  `pg_free` kills the freed object, `pgFreeModel`): it places a new object record at the base of
  the first dead object that can hold it and is disjoint from the live objects, otherwise it
  allocates as VeIR does; `reuseAlloc_specN : AllocSpecN reuseAlloc`. This is the free list's
  reuse of freed memory in the form VeIR's model admits (a new record, no revival);
  `reuseAlloc_reuses`: on a memory with a dead object it returns that object's base, where
  `pgAlloc` returns a fresh address.

Not instances (the allocation fast path): the emitted inline fast path
`inlineAlloc`, which writes into a freed object with ordinary stores (undefined behaviour in VeIR,
`pgFree_store_ub`); and the owned-only counted heap does not take a new entry at the address of a freed one
(`UDisj.not_revive`), so the RC route's simulation keeps VeIR's allocation.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **An allocator of the simulation's clause meets the allocation fast-path specification** with no memory
of its own: the object is new (`j = m.objects.size`), the other objects, the globals and the
bytes are unchanged. -/
theorem allocSpecN_specV {A : Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue)} (h : AllocSpecN A) :
    AllocSpecV (fun _ => False) A := by
  refine ⟨fun n m => ?_⟩
  have hn : BitVec.ofNat 64 n.toNat = n := by simp
  have h1 := h n.toNat m n.isLt
  rw [hn] at h1
  refine h1.mono fun r ⟨m₁, P, hr, hat⟩ => ?_
  obtain ⟨rfl, hlt, -, -, -⟩ := hat
  subst hr
  have hsz : (UInt64.ofNat n.toNat).toNat = n.toNat :=
    UInt64.toNat_ofNat_of_lt' n.isLt
  refine ⟨P, m.objects.size, MemoryObject.mk P.address (UInt64.ofNat n.toNat).toNat true none,
    rfl, by simp, rfl, rfl, rfl, by rw [hsz]; exact Nat.le_refl _, hlt, .inl rfl,
    fun i hi => ?_, rfl, fun _ _ _ _ => rfl⟩
  simp only [Array.getElem?_push]
  split
  · rename_i h; exact absurd h hi
  · rfl

/-- **A runtime whose `pg_alloc` meets the simulation's clause meets the allocation fast-path
`AllocClause`.** -/
theorem allocClause_of_specN {ext : ByteArray → Option (Array RuntimeValue → MemoryState →
    Interp (MemoryState × Array RuntimeValue))}
    {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (he : ext (sym "pg_alloc") = some A) (h : AllocSpecN A) : AllocClause ext :=
  ⟨fun _ => False, A, he, allocSpecN_specV h⟩

/-- An oracle whose `pg_alloc` is an allocator `A` of the clause meets the clause. -/
theorem allocSpecN_of_eqA {call : CallOracle}
    {A : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (hcall : ∀ a m, call (sym "pg_alloc") a m = A a m) (h : AllocSpecN A) :
    AllocSpecN (call (sym "pg_alloc")) := by
  intro n m hn
  rw [hcall]
  exact h n m hn

/-! ## A second allocator -/

/-- **An allocator with gaps**: each object of `n` bytes at `16 * g` bytes past VeIR's next base
(`g` free granules before it), failing when the object and its guard byte would pass `2 ^ 64`
or the heap limit. -/
def padAlloc (g : Nat) (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.int 64 (.val n)] =>
    let base := m.nextBase + 16 * g
    if base + (UInt64.ofBitVec n).toNat + 1 > 2 ^ 64 ∨
        base + (UInt64.ofBitVec n).toNat + 1 > m.heapLimit then .fail none
    else
      let o : MemoryObject := MemoryObject.mk (UInt64.ofNat base) (UInt64.ofBitVec n).toNat true none
      .ok ({ m with objects := m.objects.push o }, #[.addr (.val ⟨UInt64.ofNat base⟩)])
  | _ => .fail none

/-- **The allocator with gaps meets the clause.** -/
theorem padAlloc_specN (g : Nat) : AllocSpecN (padAlloc g) := by
  intro n m hn
  simp only [padAlloc]
  split
  · exact OkOrFail.fail0
  · rename_i hc
    refine OkOrFail.ok ⟨_, ⟨UInt64.ofNat (m.nextBase + 16 * g)⟩, rfl, ?_⟩
    have hlt : m.nextBase + 16 * g < 2 ^ 64 := by omega
    have hb : (UInt64.ofNat (m.nextBase + 16 * g)).toNat = m.nextBase + 16 * g :=
      UInt64.toNat_ofNat_of_lt' hlt
    have hsz : (UInt64.ofBitVec (BitVec.ofNat 64 n)).toNat = (UInt64.ofNat n).toNat := rfl
    refine ⟨by rw [hsz], ?_, fun o ho _ => .inl ?_, ?_, ?_⟩
    · show (UInt64.ofNat (m.nextBase + 16 * g)).toNat + (UInt64.ofNat n).toNat < 2 ^ 64
      rw [hb, ← hsz]; omega
    · have := MemoryState.end_le_nextBase m ho
      show o.base.toNat + o.size ≤ (UInt64.ofNat (m.nextBase + 16 * g)).toNat
      rw [hb]; omega
    · show (UInt64.ofNat (m.nextBase + 16 * g)).toNat % 8 = 0
      rw [hb]; have := MemoryState.nextBase_mod m; omega
    · show 65536 ≤ (UInt64.ofNat (m.nextBase + 16 * g)).toNat
      rw [hb]; have := MemoryState.arena_le_nextBase m
      have h0 : MemoryState.arenaSize.toNat = 65536 := rfl
      omega

/-! ## An allocator that reuses the memory of dead objects -/

/-- The test of `reuseAlloc` on a dead heap object `o` for a new object of `n` bytes at its base:
    `o` is large enough, aligned, above the arena, below `2 ^ 64`, and its first `n` bytes are
    disjoint from every live object of `m`. -/
def reuseFits (m : MemoryState) (n : Nat) (o : MemoryObject) : Bool :=
  !o.live && o.frame.isNone && decide (n ≤ o.size) && decide (o.base.toNat % 16 = 0) &&
    decide (65536 ≤ o.base.toNat) && decide (o.base.toNat + n < 2 ^ 64) &&
    m.objects.toList.all fun o' => !o'.live || decide (o'.base.toNat + o'.size ≤ o.base.toNat) ||
      decide (o.base.toNat + n ≤ o'.base.toNat)

/-- **An allocator that reuses the memory of dead objects** (a free list in VeIR's model, in which
    `pg_free` kills the freed object, `pgFreeModel`): a request of `n` bytes takes the first dead
    heap object that `reuseFits`, and places a new object at its base (a new record; the dead one
    stays dead); otherwise it allocates as VeIR does. -/
def reuseAlloc (args : Array RuntimeValue) (m : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.int 64 (.val n)] =>
    match m.objects.find? (reuseFits m (UInt64.ofBitVec n).toNat) with
    | some o =>
      let o' : MemoryObject := MemoryObject.mk o.base (UInt64.ofBitVec n).toNat true none
      .ok ({ m with objects := m.objects.push o' }, #[.addr (.val ⟨o.base⟩)])
    | none => pgAlloc args m
  | _ => .fail none

/-- **The allocator that reuses dead memory meets the clause.** -/
theorem reuseAlloc_specN : AllocSpecN reuseAlloc := by
  intro n m hn
  simp only [reuseAlloc]
  split
  · rename_i o ho
    have hp := Array.find?_some ho
    simp only [reuseFits, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
      List.all_eq_true, Bool.or_eq_true] at hp
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, h16⟩, harena⟩, hlt⟩, hall⟩ := hp
    have hsz : (UInt64.ofBitVec (BitVec.ofNat 64 n)).toNat = (UInt64.ofNat n).toNat := rfl
    refine OkOrFail.ok ⟨_, ⟨o.base⟩, rfl, ?_⟩
    refine ⟨by rw [hsz], by rw [← hsz]; exact hlt, fun o' ho' hl' => ?_, by show o.base.toNat % 8 = 0; omega, harena⟩
    have h := hall o' (Array.mem_toList_iff.mpr ho')
    rw [← hsz]
    rcases h with (h | h) | h
    · simp [hl'] at h
    · exact .inl h
    · exact .inr h
  · exact pgAlloc_specN n m hn

/-- A memory with a dead heap object of 32 bytes at `0x10000` (the arena's first address). -/
def reuseEx : MemoryState :=
  { bytes := {}, objects := #[{ base := 0, size := 0 }, { base := 65536, size := 32, live := false }] }

/-- **`reuseAlloc` reuses the dead object's memory**: a request of 16 bytes returns its base, where
VeIR's allocation returns the next base past every object. -/
theorem reuseAlloc_reuses :
    (∃ m', reuseAlloc #[.int 64 (.val 16)] reuseEx = .ok (m', #[.addr (.val ⟨65536⟩)])) ∧
      ∃ m', pgAlloc #[.int 64 (.val 16)] reuseEx = .ok (m', #[.addr (.val ⟨65584⟩)]) :=
  ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩

end PureVeir.Proof
