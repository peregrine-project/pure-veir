module

public import PureVeir.Proof.Arena.StartEx
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The start memory of a module with an arena

`arStart_module`: the start memory `MemoryState.ofModule M l` of a parsed module, with two more objects, the
arena `[2^20, 2^20 + n)` and the allocator's state, becomes a start memory `ArStart` by stores. The premise is
computed from the module: its symbols end below `2^20`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The memory `m` with the objects of an arena of `n` bytes and of the allocator's state. -/
def withArena (n : Nat) (m : MemoryState) : MemoryState :=
  let a : MemoryObject := { base := UInt64.ofNat (2 ^ 20), size := n }
  let s : MemoryObject := { base := UInt64.ofNat allocState, size := stLen }
  { m with objects := (m.objects.push a).push s }

/-- The address of the first new object behind the allocator's state. -/
def arNext : Nat := (allocState + stLen + 1 + 15) / 16 * 16

theorem withArena_get {n : Nat} {m : MemoryState} {i : Nat} {o : MemoryObject} (h : m.objects[i]? = some o) :
    (withArena n m).objects[i]? = some o := by
  have hi : i < m.objects.size := by
    rcases Nat.lt_or_ge i m.objects.size with h' | h'
    · exact h'
    · rw [Array.getElem?_eq_none h'] at h; cases h
  simp only [withArena, Array.getElem?_push, Array.size_push]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h

theorem withArena_nb {n : Nat} {m : MemoryState} (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : m.nextBase ≤ 2 ^ 20) :
    (withArena n m).nextBase = arNext := by
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hA : allocState = 2 ^ 45 := by decide
  have hL : stLen = 65552 := by decide
  have ea : (UInt64.ofNat (2 ^ 20)).toNat = 2 ^ 20 := UInt64.toNat_ofNat_of_lt' (by omega)
  have es : (UInt64.ofNat allocState).toNat = allocState := UInt64.toNat_ofNat_of_lt' (by omega)
  rw [nextBase_eq] at hb ⊢
  simp only [withArena, Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil, ea, es, arNext]
  generalize m.objects.toList.foldl _ _ = P at hb ⊢
  omega

/-- The start memory of a module has the heap limit that it is given. -/
theorem ofModule_limit {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l : Nat) :
    (MemoryState.ofModule M l).heapLimit = l := by
  have k1 : ∀ (ks : List ByteArray) (m : MemoryState),
      (ks.foldl (fun m s => m.addSymbol s 0) m).heapLimit = m.heapLimit := by
    intro ks
    induction ks with
    | nil => exact fun _ => rfl
    | cons k ks ih => exact fun m => (ih _).trans rfl
  have k2 : ∀ (gs : List (ByteArray × ByteArray)) (m : MemoryState),
      (gs.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes m.nextBase.toUInt64 g.2)
        m).heapLimit = m.heapLimit := by
    intro gs
    induction gs with
    | nil => exact fun _ => rfl
    | cons g gs ih => exact fun m => (ih _).trans rfl
  exact (k2 M.globals _).trans (k1 M.functions.keys _)

/-- **The start memory of a module with an arena**: outside of the allocator's state it is the memory of the
    module with two more objects. -/
theorem arStart_module {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l n : Nat) (hn : 2 ^ 20 + n ≤ 2 ^ 45)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ m.nextBase = arNext ∧
      ArStart (2 ^ 20) (2 ^ 20 + n) m := by
  have hU : UInt64.size = 2 ^ 64 := rfl
  have hA : allocState = 2 ^ 45 := by decide
  have hL : stLen = 65552 := by decide
  have ea : (UInt64.ofNat (2 ^ 20)).toNat = 2 ^ 20 := UInt64.toNat_ofNat_of_lt' (by omega)
  have es : (UInt64.ofNat allocState).toNat = allocState := UInt64.toNat_ofNat_of_lt' (by omega)
  have hb' : (MemoryState.ofModule M l).nextBase < 2 ^ 64 := Nat.lt_of_le_of_lt hb (by decide)
  obtain ⟨hinv, hgl⟩ := ofModule_ok M l hb'
  have hfr := (symInv_ofModule M l hb').1
  have hnb := withArena_nb hn hb
  have hlim := ofModule_limit M l
  generalize MemoryState.ofModule M l = m₀ at hinv hgl hfr hnb hlim ⊢
  have hm : ∀ o ∈ (withArena n m₀).objects, o ∈ m₀.objects ∨
      o = { base := UInt64.ofNat (2 ^ 20), size := n } ∨ o = { base := UInt64.ofNat allocState, size := stLen } := by
    intro o ho
    rcases Array.mem_push.mp ho with ho | ho
    · rcases Array.mem_push.mp ho with ho | ho
      · exact .inl ho
      · exact .inr (.inl ho)
    · exact .inr (.inr ho)
  obtain ⟨m, h1, h2, h3⟩ := arStart_init (lo := 2 ^ 20) (hi := 2 ^ 20 + n) (m := withArena n m₀) (by decide)
    (by decide) (by omega)
    ⟨{ base := UInt64.ofNat (2 ^ 20), size := n }, by simp [withArena], rfl, rfl, by simp only [ea]; omega,
      by simp only [ea]; omega, by simp only [ea]; omega⟩
    ⟨{ base := UInt64.ofNat allocState, size := stLen }, by simp [withArena], rfl, rfl,
      by simp only [es]; omega, by simp only [es]; omega, by simp only [es]; omega⟩
    (by omega) (by omega)
    (fun o ho => by
      rcases hm o ho with ho | rfl | rfl
      · obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho; exact hfr i o hi
      · rfl
      · rfl)
    (by rw [hnb]; simp only [arNext]; omega)
    ⟨fun t i ht => by
        have := hinv.1 t i ht
        simp only [withArena, Array.size_push]; omega,
      fun o ho => by
        rcases hm o ho with ho | rfl | rfl
        · exact hinv.2 o ho
        · simp only [ea]; omega
        · simp only [es]; omega⟩
    ⟨fun t i ht => by
        obtain ⟨o, ho, hf⟩ := hgl.1 t i ht
        exact ⟨o, withArena_get ho, hf⟩,
      fun t i o t' i' o' ht ho ht' ho' hbs => by
        obtain ⟨p, hp, -⟩ := hgl.1 t i ht
        obtain ⟨p', hp', -⟩ := hgl.1 t' i' ht'
        rw [withArena_get hp] at ho; rw [withArena_get hp'] at ho'
        cases ho; cases ho'
        exact hgl.2 t i _ t' i' _ ht hp ht' hp' hbs⟩
  exact ⟨m, h1, h2.trans hlim, by rw [nextBase_eq, h1.objects, ← nextBase_eq]; exact hnb, h3⟩

end PureVeir.Proof.Arena
