module

public import PureVeir.Proof.RcMul.Model
public import PureVeir.Proof.RcBig.RtView
public import PureVeir.Proof.RCCtorRule
import all Veir.Interpreter.Memory

/-!
# The counted heap and its view when a call leaves only dead objects

A builtin of the counted chains enters a frame, may call `lean_nat_overflow_mul`, and leaves the frame.
`DeadOnly` is the change of the memory between the two.

* `CHeap.grow`: the counted heap of the owned-only development is kept when the memory grows.
* `CHeap.primFrame`: it is kept by the whole call.
* `primView`: a view of the memory after the call that extends the view before.
-/

@[expose] public section

namespace PureVeir.Proof

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The memory in which a call runs. -/
abbrev enterM (m : MemoryState) : MemoryState := { m with depth := m.depth + 1 }

variable {U G : List CEnt} {m m' : MemoryState} {T : List Nat}

/-- A counted constructor object when the memory grows. -/
theorem _root_.PureVeir.Proof.RcBig.Grow.cObj (h : Grow m m') {e : CEnt} {n : Nat} (c : CObj m e n) :
    CObj m' e n := by
  have hs := c.size
  have ho := c.obj
  obtain ⟨t, ht, htv⟩ := c.tag
  exact ⟨c.even, c.ne0, c.lt, c.len, c.size, h.objAt ho, h.objUniq ho c.uniq,
    h.byteVal ho c.count (by omega) (by omega), ⟨t, ht, h.byteVal ho htv (by omega) (by omega)⟩,
    h.byteVal ho c.other (by omega) (by omega),
    fun k hk => h.byteVal ho (c.fields k hk) (by omega) (by omega), h.excl ho c.excl⟩

/-- **The counted heap when the memory grows** by objects that are not counted. -/
theorem CHeap.grow (h : CHeap U m G T) (hg : Grow m m') : CHeap U m' G T := by
  refine ⟨h.udisj, h.sub, h.nodup, fun e he => hg.cAny (h.obj e he), fun p hp => ?_, fun e he => ?_⟩
  · rcases h.valid p hp with h1 | h1 | ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr ⟨h2, h0, hg.byteVal ho hb h3 h4, j, b, s, hg.objAt ho, h3, h4, hU⟩)
  · obtain ⟨o, ho, hr⟩ := h.uobj e he
    exact ⟨o, hg.objs _ o ho, hr⟩

theorem CHeap.ulim (h : CHeap U m G T) (hinv : HeapInv m) : ∀ c ∈ U.map CEnt.a, c + 6 ≤ 2 ^ 64 := by
  intro c hc
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
  obtain ⟨o, ho, hb, hs⟩ := h.uobj e he
  have := (hinv.2 o (Array.mem_of_getElem? ho)).1
  have := h.udisj.size e he; omega

/-- The counted heap after a call that leaves only dead objects. -/
theorem CHeap.primFrame (h : CHeap U m G T) (hq : DeadOnly (enterM m) m') (d : Nat) :
    CHeap U (m'.popFrame d) G T :=
  ((h.frame (DFrame.depth [] m _) (by simp) (by simp)).grow hq.grow).frame (DFrame.popFrame [] m' _)
    (by simp) (by simp)

/-- **The view after a call that leaves only dead objects** extends the view before. -/
theorem primView {D : List Nat} {m₀ : MemoryState} (h : CHeap U m G T)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hq : DeadOnly (enterM m) m') (d : Nat) :
    ∃ m₀' D', CountViewD (U.map CEnt.a) D' m₀' (m'.popFrame d) ∧ HeapInv m₀' ∧ Extends m₀ m₀' := by
  have hm := hv.heapInv hinv
  obtain ⟨m₁, D', hv', hinv', hext⟩ :=
    (hv.depth (m.depth + 1)).grow hinv (hq.heap (heapInv_depth hm _)) (h.ulim hm) hq.grow
  exact ⟨m₁.popFrame d, D', hv'.popFrame _, heapInv_popFrame hinv' _, hext.trans (extends_popFrame _ _)⟩

/-- An object of the memory after such a call that is live and has no frame was there before. -/
theorem DeadOnly.live_old (hq : DeadOnly (enterM m) m') {d i : Nat} {o : MemoryObject}
    (hi : (m'.popFrame d).objects[i]? = some o) (hf : o.frame = none) (hl : o.live = true) :
    m.objects[i]? = some o := by
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨o', ho', he⟩ := hi
  have he' : o' = o := by
    split at he
    · subst he; simp at hl
    · exact he
  subst he'
  by_cases hs : i < m.objects.size
  · have h1 : (enterM m).objects[i]? = some m.objects[i] := Array.getElem?_eq_getElem hs
    have h2 := hq.grow.objs i _ h1
    rw [ho'] at h2; cases h2; exact h1
  · rw [hq.dead i _ ho' (by show m.objects.size ≤ i; omega) hf] at hl; cases hl

theorem DeadOnly.size_le (hq : DeadOnly (enterM m) m') (d : Nat) :
    m.objects.size ≤ (m'.popFrame d).objects.size := by
  have := hq.grow.size
  simpa [MemoryState.popFrame] using this

end PureVeir.Proof
