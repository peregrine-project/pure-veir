module

public import PureVeir.Proof.Arena.Gap.Pad
public import PureVeir.Proof.RcReuse.ReuseD
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# A gap keeps the counted heap with tokens

The lemmas of `Gap/Pad.lean` for the heap of `RcReuse/Heap.lean`, whose tokens are live objects with count
one outside of the counted objects, and for `Keep`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu.Gap

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF PureVeir.Proof.Arena

variable {c Q : Nat} {m m₀ : MemoryState}

theorem cObjPad {e : CEnt} {n : Nat} (h : CObj m e n) : CObj (padMem c Q m) e n :=
  ⟨h.even, h.ne0, h.lt, h.len, h.size, objAtPad h.obj, objUniqPad h.uniq, h.count, h.tag, h.other,
    h.fields, exclPad h.obj h.excl⟩

theorem cHeapPad [LiveB] {K : List CEnt} {X : List Nat} {U G : List CEnt} {T : List Nat}
    (h : CHeapX K X U m G T) : CHeapX K X U (padMem c Q m) G T := by
  refine ⟨cHeapPad0 h.toCHeap, fun g hg => ?_, h.tnd, fun hon => ?_⟩
  · have h1 := h.toks g hg
    exact ⟨h1.mem, h1.ws, h1.notG, h1.notX, cObjPad h1.obj⟩
  · have h1 := h.live hon
    refine ⟨fun i o hi hb hf hl hX => ?_, h1.pos, h1.rank⟩
    rcases padMem_get_cases hi with hi | rfl
    · exact h1.all i o hi hb hf hl hX
    · rw [padObj_dead] at hl; cases hl

theorem keepPad {G : List CEnt} {T : List Nat} (h : HeapInv m₀) : Keep G T m₀ G (padMem c Q m₀) :=
  ⟨fun _ _ h1 _ => padMem_get_of h1, (extendsPad h).globalAt, rfl, fun _ h _ => h, fun _ _ _ _ _ _ => rfl⟩

/-- The result of a reuse in the memory with the gap is one for the memory without it. -/
theorem newResPad [LiveB] {R : RtCtx} {K G : List CEnt} {Lf Tk : List Nat} {w : IVal} {p : Nat}
    {m' : MemoryState} (hi : HeapInv m₀) (h : NewRes R K G Lf Tk (padMem c Q m₀) w p m') :
    NewRes R K G Lf Tk m₀ w p m' := by
  obtain ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  exact ⟨hp, U', m₀', D', e, h1, h2, h3, h4, h5, h6, (keepPad hi).trans h7 (fun _ h => h), h8⟩

end PureVeir.Proof.RcMain.Live.Reu.Gap
