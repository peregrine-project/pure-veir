module

public import PureVeir.Proof.RcFree.Mem
public import PureVeir.Proof.RcBorrow.Held
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# References held by the caller, with number objects

The text of `RcBorrow/Held.lean` over the heap of `RcFree/Heap.lean`. `Held`, `BorB`, `objAt_view` and the
relation of the variables (`VarState`, `VS`) do not mention the heap and are those of the borrow-check development. New: an object keeps its fields also when it is a number
object (`same_ws`): the header of the number keeps the address of the digits, so their object is the same.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

export PureVeir.Proof.RcMain.Live.Bor (Held objAt_view VarState varState_letY varState_let VS)

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## An object keeps its fields -/

/-- The index of an object that is live in an earlier state, by a common address with an object that nothing
    else overlaps. -/
theorem same_idx {C D : List Nat} {M m₀ m : MemoryState} {i j a s b t x : Nat}
    (hv : CountViewD C D m₀ m) (hx : Extends M m₀) (ho : ObjAt M i a s)
    (hu : ∀ (j' : Nat) (o : MemoryObject), m.objects[j']? = some o → j' ≠ j → 0 < o.size →
      o.base.toNat + o.size ≤ b ∨ b + t ≤ o.base.toNat)
    (h1 : a ≤ x) (h2 : x < a + s) (h3 : b ≤ x) (h4 : x < b + t) : i = j := by
  obtain ⟨o, hoi, hol, hof, hob, hos, holt⟩ := ho
  have hoi' := hx.objects _ _ hoi hof
  by_cases hne : i = j
  · exact hne
  · exfalso
    have hi : i < m₀.objects.size := (Array.getElem?_eq_some_iff.mp hoi').1
    have h1 := hv.objects i hi
    have h2 : m₀.objects[i] = o := by
      rw [Array.getElem?_eq_getElem hi, Option.some.injEq] at hoi'; exact hoi'
    have hb : (killIf D i m₀.objects[i]).base = o.base := by
      unfold killIf; split <;> simp [h2]
    have hs : (killIf D i m₀.objects[i]).size = o.size := by
      unfold killIf; split <;> simp [h2]
    have := hu i _ h1 hne (by rw [hs]; omega)
    rw [hb, hs, hob, hos] at this
    omega

/-- The fields of a counted object are those of the object at the same address in an earlier state
    whose view the current view extends. -/
theorem same_ws [NumM] {U₀ U : List CEnt} {D₀ D : List Nat} {M ms m₀ m : MemoryState} {e g : CEnt} {n₀ n : Nat}
    (hv₀ : CountViewD (U₀.map CEnt.a) D₀ M ms) (hU₀ : UDisj U₀) (he : e ∈ U₀) (hce : CAny ms e n₀)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (hg : g ∈ U) (hcg : CAny m g n)
    (hx : Extends M m₀) (ha : e.a = g.a) : e.ws = g.ws := by
  have hoM := objAt_view hv₀ hce.obj
  have h8 := hce.size
  have h8' := hcg.size
  -- the object of `g` is the object of `e`
  have hidx : e.i = g.i := same_idx (x := e.a) hv hx hoM hcg.excl (by omega) (by omega) (by omega) (by omega)
  obtain ⟨o, hoi, hol, hof, hob, hos, holt⟩ := hoM
  have hoi' := hx.objects _ _ hoi hof
  have hsz : e.s = g.s := by
    obtain ⟨o', ho'i, -, -, -, ho's, -⟩ := objAt_view hv hcg.obj
    rw [← hidx, hoi'] at ho'i
    cases ho'i
    omega
  have hbyte : ∀ b, e.a + 6 ≤ b → b < e.a + e.s →
      ms.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
    intro b h1 h2
    have e1 := hv₀.bytes b (by omega) fun c hc => by
      have := hU₀.rcAvoid he (b := b) (k := 1) h1 (by omega) c hc; omega
    have e2 := hx.bytes b ⟨o, Array.mem_of_getElem? hoi, hol, hof, by omega, by omega, by omega⟩
    have e3 := hv.bytes b (by omega) fun c hc => by
      have := hU.rcAvoid hg (b := b) (k := 1) (by omega) (by omega) c hc; omega
    rw [← e1, ← e2, e3]
  have hval : ∀ {b k v : Nat}, BytesVal ms b k v → e.a + 6 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v := by
    intro b k v h h1 h2
    refine ⟨h.1, fun j hj => ?_⟩
    have hjk : j < k := by simpa using hj
    rw [← hbyte (b + j) (by omega) (by omega)]
    exact h.2 j hj
  have htag : ∀ {t t' : Nat}, BytesVal ms (e.a + 7) 1 t → BytesVal m (g.a + 7) 1 t' → t = t' := fun h h' =>
    (hval h (by omega) (by omega)).byte_unique (ha ▸ h')
  rcases hce with c | c | ⟨kc, c, -⟩ | ⟨-, c⟩ <;> rcases hcg with c' | c' | ⟨kc', c', -⟩ | ⟨-, c'⟩
  rotate_left 12
  · obtain ⟨t, ht, htv⟩ := c'.tag; obtain ⟨s, hs, hsv⟩ := c.tag; have := htag hsv htv; omega
  · obtain ⟨s, hs, hsv⟩ := c.tag; have := htag hsv c'.tag; omega
  · obtain ⟨s, hs, hsv⟩ := c.tag; have := htag hsv c'.tag; omega
  · rcases c with c | c <;> rcases c' with c' | c'
    rotate_left
    · have := htag c.tag c'.tag; omega
    · have := htag c.tag c'.tag; omega
    · rw [c.ws, c'.ws]
    -- two arrays: the size and the slots are the same
    have hcs := c.size
    have hc's := c'.size
    have h1 := hval (BytesVal.of_scalarAt c.arr.2.2.2.1) (by omega) (by omega)
    rw [ha] at h1
    have h2 : WordAt m (g.a + 8) e.ws.length := c'.obj.scalarAt (by omega) (by omega) h1
    have hl : e.ws.length = g.ws.length := PtrAt.unique h2 c'.arr.2.2.2.1
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have hf := hval (BytesVal.of_scalarAt (c.fields k h1)) (by omega) (by omega)
    rw [ha] at hf
    have p1 : PtrAt m (g.a + 24 + 8 * k) e.ws[k] := c'.obj.scalarAt (by omega) (by omega) hf
    exact p1.unique (c'.fields k h2)
  · have hl := (hval c.other (by omega) (by omega)).byte_unique (ha ▸ c'.other)
    have hcs := c.size
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have hf := hval (c.fields k h1) (by omega) (by omega)
    have hf' := c'.fields k h2
    have hc's := c'.size
    rw [ha] at hf
    have p1 : PtrAt m (g.a + 8 + 8 * k) e.ws[k] := c'.obj.scalarAt (by omega) (by omega) hf
    have p2 : PtrAt m (g.a + 8 + 8 * k) g.ws[k] := c'.obj.scalarAt (by omega) (by omega) hf'
    exact p1.unique p2
  · obtain ⟨t, ht, htv⟩ := c.tag
    have := (hval htv (by omega) (by omega)).byte_unique (ha ▸ c'.tag)
    omega
  · obtain ⟨t, ht, htv⟩ := c.tag
    have := (hval htv (by omega) (by omega)).byte_unique (ha ▸ c'.tag)
    omega
  · obtain ⟨t, ht, htv⟩ := c.tag; obtain ⟨s, hs, hsv⟩ := c'.tag; have := htag htv hsv; omega
  · obtain ⟨t, ht, htv⟩ := c'.tag
    have := (hval c.tag (by omega) (by omega)).byte_unique (ha ▸ htv)
    omega
  · have hcs := c.size
    have hl := (hval c.nfix (by unfold cloNumFixedOff; omega) (by unfold cloNumFixedOff; omega)).unique2 (ha ▸ c'.nfix)
    refine List.ext_getElem hl fun k h1 h2 => ?_
    have hf := hval (c.fields k h1) (by unfold cloObjOff; omega) (by unfold cloObjOff; omega)
    have hf' := c'.fields k h2
    have hc's := c'.size
    rw [ha] at hf
    have p1 : PtrAt m (g.a + cloObjOff k) e.ws[k] :=
      c'.obj.scalarAt (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) hf
    have p2 : PtrAt m (g.a + cloObjOff k) g.ws[k] :=
      c'.obj.scalarAt (by unfold cloObjOff; omega) (by unfold cloObjOff; omega) hf'
    exact p1.unique p2
  · have := (hval c.tag (by omega) (by omega)).byte_unique (ha ▸ c'.tag)
    omega
  · obtain ⟨s, hs, hsv⟩ := c'.tag; have := htag c.tag hsv; omega
  · obtain ⟨t, ht, htv⟩ := c'.tag
    have := (hval c.tag (by omega) (by omega)).byte_unique (ha ▸ htv)
    omega
  · have := (hval c.tag (by omega) (by omega)).byte_unique (ha ▸ c'.tag)
    omega
  · -- two number objects: the address of the digits is the same
    have hcs := c.size
    have hc's := c'.size
    obtain ⟨j, b, s, d, l, hw, -, hoj, -, h24, ⟨hl1, hbd, hds⟩, -⟩ := c.arr
    obtain ⟨j', b', s', d', l', hw', -, hoj', -, h24', ⟨hl1', hbd', hds'⟩, hx'⟩ := c'.arr
    have hf := hval h24 (by omega) (by omega)
    rw [ha] at hf
    have p1 : PtrAt m (g.a + 24) d := c'.obj.scalarAt (by omega) (by omega) hf
    have p2 : PtrAt m (g.a + 24) d' := c'.obj.scalarAt (by omega) (by omega) h24'
    have hd : d = d' := p1.unique p2
    have : j = j' := same_idx (x := d) hv hx (objAt_view hv₀ hoj) hx' (by omega) (by omega) (by omega) (by omega)
    rw [hw, hw', this]
  · obtain ⟨s, hs, hsv⟩ := c'.tag; have := htag c.tag hsv; omega

/-! ## The entry state of a function -/

/-- `M` is the view of a state with the counted objects `G₀`, in which every address held from `T₀`
    is a box or an object of `G₀`. -/
def EntryOK [NumM] (M : MemoryState) (G₀ : List CEnt) (T₀ : List Nat) : Prop :=
  ∃ (U : List CEnt) (D : List Nat) (ms : MemoryState) (T : List Nat),
    CountViewD (U.map CEnt.a) D M ms ∧ UDisj U ∧ (∀ e ∈ G₀, e ∈ U) ∧
    (∀ e ∈ G₀, ∃ n, CAny ms e n) ∧ CClosed G₀ T ∧ ∀ a ∈ T₀, a ∈ T

variable [NumM]

theorem EntryOK.of_cHeap [LiveB] {U G : List CEnt} {D T T₀ : List Nat} {M ms : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D M ms) (hch : CHeap U ms G T) (hcl : CClosed G T)
    (hT : ∀ a ∈ T₀, a ∈ T) : EntryOK M G T₀ :=
  ⟨U, D, ms, T, hv, hch.udisj, hch.sub, fun e he => ⟨_, hch.obj e he⟩, hcl, hT⟩

/-- **What was held at the entry is held now**, from any part `T'` of the references that contains
    the caller's references. -/
theorem _root_.PureVeir.Proof.RcMain.Live.Bor.Held.currentF [LiveB] {M m₀ m : MemoryState}
    {G₀ U G : List CEnt} {T₀ D T T' : List Nat}
    (hE : EntryOK M G₀ T₀) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hx : Extends M m₀)
    (hch : CHeap U m G T) (hcl : CClosed G T) (hT : ∀ a ∈ T₀, a ∈ T') (hT' : ∀ a ∈ T', a ∈ T) {a : Nat}
    (h : Held G₀ T₀ a) : Held G T' a := by
  obtain ⟨U₀, D₀, ms, -, hv₀, hU₀, hsub, hobj, -, -⟩ := hE
  induction h with
  | odd a h => exact .odd a h
  | root a h => exact .root a (hT a h)
  | field e w he _ hw ih =>
    obtain ⟨n₀, hce⟩ := hobj e he
    have hmem : e.a ∈ G.map CEnt.a := by
      have h2 := hce.even
      rcases (ih.mono_T hT').ref with h | h
      · omega
      · rcases hcl _ h with h | h
        · omega
        · exact h
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hmem
    have := same_ws hv₀ hU₀ (hsub e he) hce hv hch.udisj (hch.sub g hg) (hch.obj g hg) hx hga.symm
    exact .field g w hg (hga ▸ ih) (this ▸ hw)

/-- **A field of a held object is held**: read in the current heap, held at the entry. -/
theorem _root_.PureVeir.Proof.RcMain.Live.Bor.Held.projF [LiveB] {M m₀ m : MemoryState}
    {G₀ U G : List CEnt} {T₀ D T : List Nat}
    (hE : EntryOK M G₀ T₀) (hv : CountViewD (U.map CEnt.a) D m₀ m) (hx : Extends M m₀)
    (hch : CHeap U m G T) {g : CEnt} (hg : g ∈ G) (h : Held G₀ T₀ g.a) {w : Nat} (hw : w ∈ g.ws) :
    Held G₀ T₀ w := by
  obtain ⟨U₀, D₀, ms, T₁, hv₀, hU₀, hsub, hobj, hcl, hT⟩ := hE
  have h2 := (hch.obj g hg).even
  have hmem : g.a ∈ G₀.map CEnt.a := by
    rcases (h.mono_T hT).ref with h | h
    · omega
    · rcases hcl _ h with h | h
      · omega
      · exact h
  obtain ⟨e, he, hea⟩ := List.mem_map.mp hmem
  obtain ⟨n₀, hce⟩ := hobj e he
  have := same_ws hv₀ hU₀ (hsub e he) hce hv hch.udisj (hch.sub g hg) (hch.obj g hg) hx hea
  exact .field e w he (hea ▸ h) (this ▸ hw)

end PureVeir.Proof.RcMain.Free.Bor
