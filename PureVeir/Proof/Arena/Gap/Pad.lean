module

public import PureVeir.Proof.Arena.Defs
public import PureVeir.Proof.RcLive.Mem
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# A gap keeps the predicates of the counting theorems

`padMem c Q m` is `m` with one dead object behind all others. The view (`CountViewD`), the invariant of
the view (`HeapInv`), the counted heap (`CHeap`) and the bindings (`Extends`, `GlobalsOK`) are kept. The
counting theorems of the leak-freedom development and the borrow-check development are used with these lemmas for the worlds with a
gap: only the rules with a `pg_alloc` and the entry of `pg_apply_1` change.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.RcMain.Live

variable {c Q : Nat} {m m₀ : MemoryState}

/-- The gap of the current world, a parameter of the rules. -/
class PadC where
  c : Nat
  q : Nat

/-- The memory with the gap of the current world. -/
abbrev pad [PadC] (m : MemoryState) : MemoryState := padMem PadC.c PadC.q m

theorem padObj_dead (c Q : Nat) (m : MemoryState) : (padObj c Q m).live = false := by
  unfold padObj; split <;> rfl

/-- The gap is empty, or it lies behind all objects. -/
theorem padObj_cases (c Q : Nat) (m : MemoryState) :
    (padObj c Q m).size = 0 ∧ (padObj c Q m).base.toNat = 0 ∨
    (∀ o ∈ m.objects, o.base.toNat + o.size < (padObj c Q m).base.toNat) ∧
      (padObj c Q m).base.toNat + (padObj c Q m).size < 2 ^ 64 ∧ 0 < (padObj c Q m).base.toNat := by
  unfold padObj
  split
  · rename_i h
    right
    have hb : (UInt64.ofNat m.nextBase).toNat = m.nextBase :=
      UInt64.toNat_ofNat_of_lt' (show m.nextBase < 2 ^ 64 by omega)
    simp only [hb]
    have : 65536 ≤ m.nextBase := arena_le_nextBase m
    refine ⟨fun o ho => ?_, h.2, by omega⟩
    exact nextBase_gt ho
  · exact .inl ⟨rfl, rfl⟩

theorem padObj_view {C D : List Nat} (hv : CountViewD C D m₀ m) : padObj c Q m₀ = padObj c Q m := by
  unfold padObj; rw [hv.nextBase, hv.size]

theorem padMem_get_lt {i : Nat} (h : i < m.objects.size) : (padMem c Q m).objects[i]? = m.objects[i]? := by
  simp only [padMem]
  rw [Array.getElem?_push_lt h, Array.getElem?_eq_getElem h]

theorem padMem_get_of {i : Nat} {o : MemoryObject} (h : m.objects[i]? = some o) :
    (padMem c Q m).objects[i]? = some o := by
  rw [padMem_get_lt (Array.getElem?_eq_some_iff.mp h).1]; exact h

theorem padMem_get_cases {i : Nat} {o : MemoryObject} (h : (padMem c Q m).objects[i]? = some o) :
    m.objects[i]? = some o ∨ o = padObj c Q m := by
  simp only [padMem, Array.getElem?_push] at h
  split at h
  · cases h; exact .inr rfl
  · exact .inl h

theorem viewPad {C D : List Nat} (hv : CountViewD C D m₀ m) :
    CountViewD C (D.filter (· < m₀.objects.size)) (padMem c Q m₀) (padMem c Q m) := by
  unfold padMem
  rw [padObj_view hv]
  exact hv.push _

theorem heapInvPad (h : HeapInv m) : HeapInv (padMem c Q m) := by
  refine ⟨fun s i hi => ?_, fun o ho => ?_⟩
  · have := h.1 s i hi
    simp only [padMem, Array.size_push]; omega
  · simp only [padMem, Array.mem_push] at ho
    rcases ho with ho | rfl
    · exact h.2 o ho
    · rcases padObj_cases c Q m with ⟨h1, h2⟩ | ⟨-, h2, h3⟩
      · exact ⟨by omega, fun h => by omega⟩
      · exact ⟨h2, fun _ => h3⟩

theorem extendsPad (h : HeapInv m) : Extends m (padMem c Q m) := by
  refine ⟨fun i o hi _ => padMem_get_of hi, fun _ _ => rfl, fun p s hs => ?_, rfl⟩
  rw [globalAt?_congr (m := m) (m' := padMem c Q m) h.1 rfl fun i hi => padMem_get_lt hi]; exact hs

theorem globalsOKPad (h : GlobalsOK m) : GlobalsOK (padMem c Q m) := by
  refine ⟨fun s i hi => ?_, fun s i o s' i' o' h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨o, ho, hf⟩ := h.1 s i hi
    exact ⟨o, padMem_get_of ho, hf⟩
  · obtain ⟨x, hx, -⟩ := h.1 s i h1
    obtain ⟨x', hx', -⟩ := h.1 s' i' h3
    rw [padMem_get_of hx] at h2; cases h2
    rw [padMem_get_of hx'] at h4; cases h4
    exact h.2 s i _ s' i' _ h1 hx h3 hx' h5

theorem bytesValPad {b k v : Nat} (h : BytesVal m b k v) : BytesVal (padMem c Q m) b k v := h

theorem objAtPad {i a s : Nat} (h : ObjAt m i a s) : ObjAt (padMem c Q m) i a s := by
  obtain ⟨o, ho, h1⟩ := h
  exact ⟨o, padMem_get_of ho, h1⟩

theorem objUniqPad {i a : Nat} (h : ObjUniq m i a) : ObjUniq (padMem c Q m) i a := by
  intro j o hj hb hf hl hs
  rcases padMem_get_cases hj with hj | rfl
  · exact h j o hj hb hf hl hs
  · rw [padObj_dead] at hl; cases hl

theorem exclPad {e : CEnt} (hobj : ObjAt m e.i e.a e.s) (h : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat) : ∀ (j : Nat) (o : MemoryObject),
    (padMem c Q m).objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat := by
  intro j o hj hne hs
  rcases padMem_get_cases hj with hj | rfl
  · exact h j o hj hne hs
  · rcases padObj_cases c Q m with ⟨h1, -⟩ | ⟨h1, -⟩
    · omega
    · obtain ⟨o, ho, -, -, hb, hs, -⟩ := hobj
      have := h1 o (Array.mem_of_getElem? ho)
      exact .inr (by omega)

theorem cAnyPad {e : CEnt} {n : Nat} (h : CAny m e n) : CAny (padMem c Q m) e n := by
  rcases h with h | h
  · exact .inl ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.other,
      h.fields, exclPad h.obj h.excl⟩
  · exact .inr ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.nfix,
      h.fields, exclPad h.obj h.excl⟩

theorem persOutPad {U : List CEnt} {p : Nat} (h : PersOut U m p) : PersOut U (padMem c Q m) p := by
  obtain ⟨h1, h2, h3, j, b, s, h4, h5⟩ := h
  exact ⟨h1, h2, h3, j, b, s, objAtPad h4, h5⟩

theorem cHeapPad0 {U G : List CEnt} {T : List Nat} (h : PureVeir.Proof.CHeap U m G T) :
    PureVeir.Proof.CHeap U (padMem c Q m) G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => cAnyPad (h.obj e he), fun p hp => ?_, fun e he => ?_⟩
  · exact (h.valid p hp).imp id (Or.imp id persOutPad)
  · obtain ⟨o, ho, h1⟩ := h.uobj e he
    exact ⟨o, padMem_get_of ho, h1⟩

theorem cHeapPad [LiveB] {X : List Nat} {U G : List CEnt} {T : List Nat} (h : CHeapX X U m G T) :
    CHeapX X U (padMem c Q m) G T := by
  refine ⟨cHeapPad0 h.toCHeap, fun hon => ?_⟩
  have h1 := h.live hon
  refine ⟨fun i o hi hb hf hl hX => ?_, h1.pos, h1.ord, fun e he => ?_⟩
  · rcases padMem_get_cases hi with hi | rfl
    · exact h1.all i o hi hb hf hl hX
    · rw [padObj_dead] at hl; cases hl
  · have := h1.bound e he
    simp only [padMem, Array.size_push]; omega

end PureVeir.Proof.Arena
