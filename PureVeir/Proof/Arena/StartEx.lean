module

public import PureVeir.Proof.Arena.Start
public import PureVeir.Proof.Mpn.Conv
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# There are start memories

`arStart_init`: a memory with a live object for the arena and one for the allocator's state becomes a start
memory by stores of the pointer, the end and the empty heads. `arStart_exists`: such a memory exists, for an
arena of every length up to `2^45 - 2^20`. So the premise `ArStart` of the theorems can be met.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- One more write inside of the range. -/
theorem step_same {m m₁ m₂ : MemoryState} {A L a k : Nat} (h : SameOutside m m₁ A L)
    (hs : SameOutside m₁ m₂ a k) (h1 : A ≤ a) (h2 : a + k ≤ A + L) : SameOutside m m₂ A L :=
  ⟨hs.objects.trans h.objects, hs.globals.trans h.globals, fun b hb hd =>
    (hs.bytes b hb (by omega)).trans (h.bytes b hb hd)⟩

/-- One store of a word: the objects and the symbols stay, the word is there, the others are kept. -/
theorem poke_word {m : MemoryState} {a q : Nat} (hh : HeapHolds m a 8) (ha : 0 < a) (hq : q < 2 ^ 64) :
    ∃ m', SameOutside m m' a 8 ∧ m'.heapLimit = m.heapLimit ∧ WordAt m' a q := by
  obtain ⟨m', hs⟩ := store_word hh ha q
  exact ⟨m', sameOutside_ptr hs (by have := hh.lt; omega), (MemoryState.llvmStore_objects hs).2.2.1,
    wordAt_store hq hh hs⟩

/-- **The start of the allocator**: the state is written by stores. -/
theorem arStart_init {lo hi : Nat} {m : MemoryState} (al : lo % 8 = 0) (lo0 : 0 < lo) (le : lo ≤ hi)
    (arena : HeapHolds m lo (hi - lo)) (state : HeapHolds m allocState stLen)
    (sep : hi ≤ allocState ∨ allocState + stLen ≤ lo) (top : hi + 2 ^ 16 ≤ 2 ^ 64)
    (noframe : ∀ o ∈ m.objects, o.frame = none) (nb : m.nextBase ≤ 2 ^ 62) (inv : HeapInv m)
    (glob : GlobalsOK m) :
    ∃ m', SameOutside m m' allocState stLen ∧ m'.heapLimit = m.heapLimit ∧ ArStart lo hi m' := by
  have hs0 : (0 : Nat) < allocState := by decide
  have hin : ∀ {m' : MemoryState}, m'.objects = m.objects → ∀ a, allocState ≤ a →
      a + 8 ≤ allocState + stLen → HeapHolds m' a 8 := by
    intro m' ho a h1 h2
    obtain ⟨o, hm, hl, hf, hb, he, ht⟩ := state
    exact ⟨o, by rw [ho]; exact hm, hl, hf, by omega, by omega, ht⟩
  -- the heads
  have key : ∀ N, N ≤ allocClasses → ∃ m', SameOutside m m' allocState stLen ∧ m'.heapLimit = m.heapLimit ∧
      ∀ k, k < N → WordAt m' (freeSlot k) 0 := by
    intro N
    induction N with
    | zero => exact fun _ => ⟨m, ⟨rfl, rfl, fun _ _ _ => rfl⟩, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ N ih =>
      intro hN
      obtain ⟨m1, h1, h2, h3⟩ := ih (by omega)
      have hsl := freeSlot_in (k := N) (by omega)
      obtain ⟨m2, hs, hl, hw⟩ := poke_word (q := 0) (hin h1.objects (freeSlot N) (by omega) (by omega))
        (by omega) (by omega)
      refine ⟨m2, step_same h1 hs (by omega) (by omega), hl.trans h2, fun k hk => ?_⟩
      by_cases hkN : k = N
      · subst hkN; exact hw
      · exact ScalarAt.same hs (h3 k (by omega)) (by simp only [freeSlot]; omega)
  obtain ⟨m1, h1, h2, h3⟩ := key allocClasses (Nat.le_refl _)
  have hst : 16 ≤ stLen := by simp only [stLen]; omega
  obtain ⟨m2, hs2, hl2, hw2⟩ := poke_word (q := lo) (hin h1.objects allocState (by omega) (by omega))
    hs0 (by omega)
  have h12 := step_same h1 hs2 (by omega) (by omega)
  obtain ⟨m3, hs3, hl3, hw3⟩ := poke_word (q := hi) (hin h12.objects (allocState + 8) (by omega) (by omega))
    (by omega) (by omega)
  have h13 := step_same h12 hs3 (by omega) (by omega)
  have ho := h13.objects
  have hg := h13.globals
  refine ⟨m3, h13, hl3.trans (hl2.trans h2), al, lo0, le, ?_, ?_, sep, top, ScalarAt.same hs3 hw2 (by omega),
    hw3, fun k hk => ?_,
    by rw [ho]; exact noframe, ?_, ?_, by unfold GlobalsOK at *; rw [ho, hg]; exact glob⟩
  · unfold HeapHolds; rw [ho]; exact arena
  · unfold HeapHolds; rw [ho]; exact state
  · have hsl := freeSlot_in hk
    exact ScalarAt.same hs3 (ScalarAt.same hs2 (h3 k hk) (by omega)) (by omega)
  · rw [nextBase_eq, ho, ← nextBase_eq]; exact nb
  · unfold HeapInv GlobalsInRange at *
    rw [ho, hg]; exact inv

/-- **A start memory exists**, for an arena of every length `n` that fits below the allocator's state. -/
theorem arStart_exists (n : Nat) (hn : 2 ^ 20 + n ≤ 2 ^ 45) :
    ∃ m, ArStart (2 ^ 20) (2 ^ 20 + n) m := by
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hA : allocState = 2 ^ 45 := by decide
  have hL : stLen = 65552 := by decide
  let a : MemoryObject := { base := UInt64.ofNat (2 ^ 20), size := n }
  let s : MemoryObject := { base := UInt64.ofNat allocState, size := stLen }
  have ea : (UInt64.ofNat (2 ^ 20)).toNat = 2 ^ 20 := UInt64.toNat_ofNat_of_lt' (by omega)
  have es : (UInt64.ofNat allocState).toNat = allocState := UInt64.toNat_ofNat_of_lt' (by omega)
  let m : MemoryState := { MemoryState.empty with objects := #[a, s] }
  have hm : ∀ o ∈ m.objects, o = a ∨ o = s := fun o ho => by simpa [m] using ho
  obtain ⟨m', -, -, h⟩ := arStart_init (lo := 2 ^ 20) (hi := 2 ^ 20 + n) (m := m) (by decide) (by decide)
    (by omega)
    ⟨a, by simp [m], rfl, rfl, by show (UInt64.ofNat (2 ^ 20)).toNat ≤ _; omega,
      by show _ ≤ (UInt64.ofNat (2 ^ 20)).toNat + n; omega,
      by show (UInt64.ofNat (2 ^ 20)).toNat + n < _; omega⟩
    ⟨s, by simp [m], rfl, rfl, by show (UInt64.ofNat allocState).toNat ≤ _; omega,
      by show _ ≤ (UInt64.ofNat allocState).toNat + stLen; omega,
      by show (UInt64.ofNat allocState).toNat + stLen < _; omega⟩
    (by omega) (by omega)
    (fun o ho => by rcases hm o ho with rfl | rfl <;> rfl)
    (by
      rw [nextBase_eq]
      simp only [m, List.foldl_cons, List.foldl_nil]
      show (max (max _ ((UInt64.ofNat (2 ^ 20)).toNat + n + 1)) ((UInt64.ofNat allocState).toNat + stLen + 1) +
        16 - 1) / 16 * 16 ≤ _
      have : MemoryState.arenaSize.toNat ≤ 2 ^ 20 := by decide
      omega)
    ⟨fun t i ht => by simp [m, MemoryState.empty] at ht, fun o ho => by
      rcases hm o ho with rfl | rfl
      · show (UInt64.ofNat (2 ^ 20)).toNat + n < _ ∧ (_ → 0 < (UInt64.ofNat (2 ^ 20)).toNat)
        exact ⟨by omega, fun _ => by omega⟩
      · show (UInt64.ofNat allocState).toNat + stLen < _ ∧ (_ → 0 < (UInt64.ofNat allocState).toNat)
        exact ⟨by omega, fun _ => by omega⟩⟩
    ⟨fun t i ht => by simp [m, MemoryState.empty] at ht,
      fun t i o t' i' o' ht => by simp [m, MemoryState.empty] at ht⟩
  exact ⟨m', h⟩

end PureVeir.Proof.Arena
