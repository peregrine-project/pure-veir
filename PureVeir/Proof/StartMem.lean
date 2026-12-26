module

public import PureVeir.Proof.PapMemOK
public import Veir.Dialects.LLVM.Module
import all Veir.Interpreter.Memory
import all Veir.Dialects.LLVM.Module

/-!
# The start memory of a module

`MemoryState.ofModule M l`, the memory VeIR's harness starts from, satisfies the hypotheses of the
main theorem on the start memory (`HeapInv`, `GlobalsOK`) when its objects lie below `2^64`:
`(MemoryState.ofModule M l).nextBase < 2 ^ 64`, a property computed from the module (the number of
its functions and the sizes of its globals). Objects are placed at increasing addresses past the
arena (`nextBase`), so the symbols' objects have distinct bases.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir

theorem foldl_max_ge_init (l : List MemoryObject) (init : Nat) :
    init ≤ l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) init := by
  induction l generalizing init with
  | nil => exact Nat.le_refl _
  | cons o l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldl_max_ge_mem (l : List MemoryObject) (init : Nat) {o : MemoryObject} (ho : o ∈ l) :
    o.base.toNat + o.size + 1 ≤ l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) init := by
  induction l generalizing init with
  | nil => cases ho
  | cons o' l ih =>
    rcases List.mem_cons.mp ho with rfl | ho
    · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init l _)
    · exact ih _ ho

theorem roundUp_ge (p : Nat) : p ≤ (p + 16 - 1) / 16 * 16 := by omega

theorem nextBase_eq (m : MemoryState) : m.nextBase =
    (m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
      MemoryState.arenaSize.toNat + 16 - 1) / 16 * 16 := by
  simp [MemoryState.nextBase, MemoryState.objectAlignment, ← Array.foldl_toList]

theorem nextBase_gt {m : MemoryState} {o : MemoryObject} (ho : o ∈ m.objects) :
    o.base.toNat + o.size < m.nextBase := by
  rw [nextBase_eq]
  have := foldl_max_ge_mem m.objects.toList MemoryState.arenaSize.toNat (Array.mem_toList_iff.mpr ho)
  have := roundUp_ge (m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
    MemoryState.arenaSize.toNat)
  omega

theorem arena_le_nextBase (m : MemoryState) : MemoryState.arenaSize.toNat ≤ m.nextBase := by
  rw [nextBase_eq]
  have := foldl_max_ge_init m.objects.toList MemoryState.arenaSize.toNat
  have := roundUp_ge (m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
    MemoryState.arenaSize.toNat)
  omega

theorem nextBase_push (m : MemoryState) (o : MemoryObject) :
    m.nextBase ≤ ({ m with objects := m.objects.push o } : MemoryState).nextBase := by
  rw [nextBase_eq, nextBase_eq]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have : ∀ p q : Nat, p ≤ q → (p + 16 - 1) / 16 * 16 ≤ (q + 16 - 1) / 16 * 16 := by
    intro p q h
    exact Nat.mul_le_mul_right _ (Nat.div_le_div_right (by omega))
  exact this _ _ (Nat.le_max_left _ _)

theorem nextBase_addSymbol (m : MemoryState) (s : ByteArray) (size : Nat) :
    m.nextBase ≤ (m.addSymbol s size).nextBase := nextBase_push m _

theorem nextBase_fillBytes (m : MemoryState) (base : UInt64) (init : ByteArray) :
    (m.fillBytes base init).nextBase = m.nextBase := by
  rw [nextBase_eq, nextBase_eq]; rfl

/-- The invariant of the memory of a module during its construction. -/
def SymInv (m : MemoryState) : Prop :=
  (∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → o.frame = none) ∧
  m.objects[0]? = some { base := 0, size := 0 } ∧
  (∀ (i : Nat) (o : MemoryObject), 1 ≤ i → m.objects[i]? = some o →
    MemoryState.arenaSize.toNat ≤ o.base.toNat) ∧
  (∀ (i j : Nat) (oi oj : MemoryObject), 1 ≤ i → i < j → m.objects[i]? = some oi →
    m.objects[j]? = some oj →
    oi.base.toNat + oi.size < oj.base.toNat) ∧
  (∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i → 1 ≤ i ∧ i < m.objects.size) ∧
  (∀ (s s' : ByteArray) (i : Nat), m.globals[s]? = some i → m.globals[s']? = some i → s = s')

theorem symInv_empty (l : Nat) : SymInv { MemoryState.empty with heapLimit := l } := by
  refine ⟨fun i o h => ?_, by simp [MemoryState.empty], fun i o hi h => ?_, fun i j oi oj hi hij h1 h2 => ?_,
    fun s i h => by simp [MemoryState.empty] at h, fun s s' i h => by simp [MemoryState.empty] at h⟩
  · simp only [MemoryState.empty] at h
    match i, h with
    | 0, h => simp at h; subst h; rfl
  · simp only [MemoryState.empty] at h
    match i, h with
    | 0, _ => omega
  · simp only [MemoryState.empty] at h2
    match j, h2 with
    | 0, _ => omega

theorem symInv_addSymbol {m : MemoryState} (h : SymInv m) (hb : m.nextBase < 2 ^ 64) (s : ByteArray)
    (size : Nat) : SymInv (m.addSymbol s size) := by
  obtain ⟨hfr, h0, har, hord, hgl, hinj⟩ := h
  have hsz : 1 ≤ m.objects.size := by
    rcases Array.getElem?_eq_some_iff.mp h0 with ⟨hlt, _⟩; omega
  have hbase : (m.nextBase.toUInt64).toNat = m.nextBase := by
    simp [Nat.toUInt64, UInt64.toNat_ofNat_of_lt' hb]
  simp only [SymInv, MemoryState.addSymbol]
  refine ⟨fun i o hi => ?_, ?_, fun i o h1 hi => ?_, fun i j oi oj h1 hij hi hj => ?_, fun s' i hs => ?_,
    fun s1 s2 i h1 h2 => ?_⟩
  · rw [Array.getElem?_push] at hi
    split at hi
    · cases hi; rfl
    · exact hfr i o hi
  · rw [Array.getElem?_push, if_neg (by omega)]; exact h0
  · rw [Array.getElem?_push] at hi
    split at hi
    · cases hi; simp only; rw [hbase]; exact arena_le_nextBase m
    · exact har i o h1 hi
  · rw [Array.getElem?_push] at hi hj
    split at hj
    · cases hj
      split at hi
      · omega
      · simp only; rw [hbase]
        exact nextBase_gt (Array.mem_of_getElem? hi)
    · split at hi
      · rename_i hj' hi'
        have := (Array.getElem?_eq_some_iff.mp hj).1; omega
      · exact hord i j oi oj h1 hij hi hj
  · rw [Std.HashMap.getElem?_insert] at hs
    split at hs
    · cases hs; simp; omega
    · obtain ⟨h1, h2⟩ := hgl s' i hs; simp; omega
  · rw [Std.HashMap.getElem?_insert] at h1 h2
    split at h1 <;> split at h2
    · rename_i e1 e2; simp at e1 e2; rw [← e1, ← e2]
    · rename_i e1 e2; cases h1; have := (hgl s2 _ h2).2; omega
    · rename_i e1 e2; cases h2; have := (hgl s1 _ h1).2; omega
    · exact hinj s1 s2 i h1 h2

theorem symInv_fillBytes {m : MemoryState} (h : SymInv m) (base : UInt64) (init : ByteArray) :
    SymInv (m.fillBytes base init) := by
  unfold SymInv MemoryState.fillBytes; exact h

theorem foldl_keys_nextBase (ks : List ByteArray) (m : MemoryState) :
    m.nextBase ≤ (ks.foldl (fun m s => m.addSymbol s 0) m).nextBase := by
  induction ks generalizing m with
  | nil => exact Nat.le_refl _
  | cons k ks ih => exact Nat.le_trans (nextBase_addSymbol m k 0) (ih _)

theorem foldl_keys_symInv (ks : List ByteArray) (m : MemoryState) (h : SymInv m)
    (hb : (ks.foldl (fun m s => m.addSymbol s 0) m).nextBase < 2 ^ 64) :
    SymInv (ks.foldl (fun m s => m.addSymbol s 0) m) := by
  induction ks generalizing m with
  | nil => exact h
  | cons k ks ih =>
    simp only [List.foldl_cons] at hb ⊢
    have h1 := foldl_keys_nextBase ks (m.addSymbol k 0)
    have h2 := nextBase_addSymbol m k 0
    exact ih _ (symInv_addSymbol h (by omega) k 0) hb

theorem foldl_globals_nextBase (gs : List (ByteArray × ByteArray)) (m : MemoryState) :
    m.nextBase ≤ (gs.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes
      m.nextBase.toUInt64 g.2) m).nextBase := by
  induction gs generalizing m with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    simp only [List.foldl_cons]
    exact Nat.le_trans (by rw [nextBase_fillBytes]; exact nextBase_addSymbol m _ _) (ih _)

theorem foldl_globals_symInv (gs : List (ByteArray × ByteArray)) (m : MemoryState) (h : SymInv m)
    (hb : (gs.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes
      m.nextBase.toUInt64 g.2) m).nextBase < 2 ^ 64) :
    SymInv (gs.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes
      m.nextBase.toUInt64 g.2) m) := by
  induction gs generalizing m with
  | nil => exact h
  | cons g gs ih =>
    simp only [List.foldl_cons] at hb ⊢
    have h1 := foldl_globals_nextBase gs ((m.addSymbol g.1 g.2.size).fillBytes
      m.nextBase.toUInt64 g.2)
    have h2 := nextBase_addSymbol m g.1 g.2.size
    rw [nextBase_fillBytes] at h1
    exact ih _ (symInv_fillBytes (symInv_addSymbol h (by omega) _ _) _ _) hb

theorem symInv_ofModule {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) : SymInv (MemoryState.ofModule M l) := by
  have key : ∀ m₀ : MemoryState, SymInv m₀ →
      (M.globals.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes m.nextBase.toUInt64 g.2)
        (M.functions.keys.foldl (fun m s => m.addSymbol s 0) m₀)).nextBase < 2 ^ 64 →
      SymInv (M.globals.foldl (fun m g => (m.addSymbol g.1 g.2.size).fillBytes
        m.nextBase.toUInt64 g.2) (M.functions.keys.foldl (fun m s => m.addSymbol s 0) m₀)) :=
    fun m₀ h hb => foldl_globals_symInv _ _ (foldl_keys_symInv _ _ h
      (Nat.lt_of_le_of_lt (foldl_globals_nextBase _ _) hb)) hb
  exact key _ (symInv_empty l) hb

/-- **The start memory**: `MemoryState.ofModule M l` satisfies `HeapInv` and `GlobalsOK` when its
    objects lie below `2^64`. -/
theorem ofModule_ok {ctx : WfIRContext OpCode} (M : ModuleEnv ctx) (l : Nat)
    (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    HeapInv (MemoryState.ofModule M l) ∧ GlobalsOK (MemoryState.ofModule M l) := by
  obtain ⟨hfr, h0, har, hord, hgl, hinj⟩ := symInv_ofModule M l hb
  generalize MemoryState.ofModule M l = m at hb hfr h0 har hord hgl hinj
  have harena : 0 < MemoryState.arenaSize.toNat := by decide
  refine ⟨⟨fun s i hs => (hgl s i hs).2, fun o ho => ⟨?_, fun hs => ?_⟩⟩, ⟨fun s i hs => ?_, ?_⟩⟩
  · have := nextBase_gt ho; omega
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [Array.getElem?_eq_getElem hi] at h0
      have h0' := Option.some.inj h0
      rw [h0'] at hs; simp at hs
    · have := har i _ hi1 (Array.getElem?_eq_getElem hi); omega
  · have ⟨h1, h2⟩ := hgl s i hs
    exact ⟨_, Array.getElem?_eq_getElem h2, hfr i _ (Array.getElem?_eq_getElem h2)⟩
  · intro s i o s' i' o' hs ho hs' ho' hb'
    have hii : i = i' := by
      have h1 := (hgl s i hs).1
      have h2 := (hgl s' i' hs').1
      rcases Nat.lt_trichotomy i i' with hlt | heq | hgt
      · have := hord i i' o o' h1 hlt ho ho'; rw [hb'] at this; omega
      · exact heq
      · have := hord i' i o' o h2 hgt ho' ho; rw [hb'] at this; omega
    subst hii
    exact hinj s s' i hs hs'

end PureVeir.Proof

namespace PureVeir.Proof
open Veir

/-- `GlobalsOK` holds in every extension: the symbols and their (permanent) objects are kept. -/
theorem GlobalsOK.mono {m m' : MemoryState} (h : GlobalsOK m) (he : Extends m m') : GlobalsOK m' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun s i hs => ?_, fun s i o s' i' o' hs ho hs' ho' hb => ?_⟩
  · rw [he.globals] at hs
    obtain ⟨o, ho, hf⟩ := h1 s i hs
    exact ⟨o, he.objects i o ho hf, hf⟩
  · rw [he.globals] at hs hs'
    obtain ⟨p, hp, hpf⟩ := h1 s i hs
    obtain ⟨p', hp', hpf'⟩ := h1 s' i' hs'
    have e1 := he.objects i p hp hpf
    have e2 := he.objects i' p' hp' hpf'
    rw [ho] at e1; rw [ho'] at e2
    cases e1; cases e2
    exact h2 s i o s' i' o' hs hp hs' hp' hb

end PureVeir.Proof
