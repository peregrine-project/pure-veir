module

public import PureVeir.Proof.EmitReal.Shared
public import PureVeir.Proof.RCView
public import PureVeir.Proof.RCCode
public import PureVeir.Proof.EmitReal.Frame

/-!
# The counted heap with array objects

The owned-only counted heap `CHeap` holds constructor objects (`CObj`) and closures (`CClo`). Here the
array object of Lean's runtime is a third kind of entry, and the cover of `Frame.lean` is derived
from the counted heap instead of being a hypothesis:

* `CArr m e n`: the counted array object `e` with count `n` (header tag 246, the element words
  `e.ws`, its heap object, disjoint from the others);
* `CHeapX U m G T`: `CHeap` with entries `CObj`, `CClo` (with `m_other = 0`, as the emitter's
  closures and Lean's runtime's) or `CArr`; `cheapX_of_cheap`: the owned-only `CHeap` is one when its
  closures have `m_other = 0`;
* `coverX_of_cheapX`: **on a view of the counted memory** (the owned-only `CountView`: the six count
  bytes of the counted headers zeroed), the entries cover the addresses reachable from `T`
  (`CoverX R I m₀ G (CReach G T)`), for references without persistent objects (`CClosed`) and an
  integer representation without objects;
* `unreached_of_cheapX`: **`Unreached` from the counts**: an entry with one reference, held by
  the running code, is unreached from the callers' references `T` on the view
  (`unreached_of_counts` with the derived cover).

Deviation: `CHeapX` is a structure of its own beside the owned-only `CHeap` (whose proofs split
`CAny = CObj ∨ CClo` in two), not a change of `CHeap`; its closure entries carry `m_other = 0`,
which the owned-only `CClo` leaves free.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The entries -/

/-- **A counted array object**: address `e.a`, element words `e.ws`, index `i` and size `s` of
    its heap object, count `n`. -/
structure CArr (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  ne0 : e.a ≠ 0
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  arr : ArrObjAt m e.a e.ws
  /-- The array object lies inside the heap object `e.i`. -/
  inside : ∀ cap, WordAt m (e.a + 16) cap → arrDataOff cap ≤ e.s
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat

/-- A counted closure whose `m_other` byte is `0`. -/
def CCloX (m : MemoryState) (e : CEnt) (n : Nat) : Prop := CClo m e n ∧ BytesVal m (e.a + 6) 1 0

/-- A counted object of the three kinds. -/
def CAnyX (m : MemoryState) (e : CEnt) (n : Nat) : Prop := CObj m e n ∨ CCloX m e n ∨ CArr m e n

/-- **The counted heap with array objects**: `CHeap` with the entries `CAnyX`. -/
structure CHeapX (U : List CEnt) (m : MemoryState) (G : List CEnt) (T : List Nat) : Prop where
  udisj : UDisj U
  sub : ∀ e ∈ G, e ∈ U
  nodup : (G.map CEnt.a).Nodup
  obj : ∀ e ∈ G, CAnyX m e (refs G T e.a)
  valid : ∀ p ∈ T ++ G.flatMap CEnt.ws, URef U G m p
  uobj : ∀ e ∈ U, ∃ o : MemoryObject, m.objects[e.i]? = some o ∧ o.base.toNat = e.a ∧ o.size = e.s

/-- The empty counted heap (no reference held) is a `CHeapX` of every memory. -/
theorem cheapX_nil (m : MemoryState) : CHeapX [] m [] [] :=
  ⟨⟨by simp, by simp, by simp⟩, by simp, by simp, by simp, by simp, by simp⟩

/-- **The owned-only counted heap is a counted heap with array objects** (without array entries), when
    its closures have `m_other = 0`. -/
theorem cheapX_of_cheap {U : List CEnt} {m : MemoryState} {G : List CEnt} {T : List Nat}
    (H : CHeap U m G T)
    (hclo : ∀ e ∈ G, CClo m e (refs G T e.a) → BytesVal m (e.a + 6) 1 0) : CHeapX U m G T where
  udisj := H.udisj
  sub := H.sub
  nodup := H.nodup
  obj e he := by
    rcases H.obj e he with c | c
    · exact .inl c
    · exact .inr (.inl ⟨c, hclo e he c⟩)
  valid := H.valid
  uobj := H.uobj

/-! ## Reads -/

theorem BytesVal.unique_le4 {m : MemoryState} {a k w w' : Nat} (hk : k ≤ 4)
    (h : BytesVal m a k w) (h' : BytesVal m a k w') : w = w' := by
  have hb : ∀ i, i < k → (w / 2 ^ (8 * i)) % 256 = (w' / 2 ^ (8 * i)) % 256 := by
    intro i hi
    have e1 := h.2 i (by simpa using hi)
    have e2 := h'.2 i (by simpa using hi)
    rw [e1] at e2
    simp only [leBytes_getElem] at e2
    injection e2 with e3
    have := congrArg UInt8.toNat e3
    simpa [UInt8.toNat_ofNat] using this
  have h1 := h.1
  have h2 := h'.1
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
  · simp at h1 h2; omega
  · have := hb 0 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega); have := hb 2 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega
  · have := hb 0 (by omega); have := hb 1 (by omega); have := hb 2 (by omega)
    have := hb 3 (by omega)
    simp only [Nat.reducePow, Nat.reduceMul, Nat.pow_zero, Nat.div_one, Nat.mul_zero] at *; omega

/-- The word read by a `PtrAt` and a `BytesVal` of eight bytes is the same. -/
theorem PtrAt.eq_bytesVal {m : MemoryState} {a q q' : Nat} (h : PtrAt m a q)
    (h' : BytesVal m a 8 q') : q = q' :=
  PtrAt.unique h ⟨h'.1, h.2.1, h'.2⟩

/-- The tag byte of a header. -/
theorem HeaderAt.tag_bytesVal {m : MemoryState} {p t o : Nat} (h : HeaderAt m p t o) :
    BytesVal m (p + 7) 1 t :=
  ⟨by have := h.1; simpa using this, fun j hj => by
    simp at hj; subst hj; simpa [leBytes] using h.tag_byte⟩

/-- The `m_other` byte of a header. -/
theorem HeaderAt.other_bytesVal {m : MemoryState} {p t o : Nat} (h : HeaderAt m p t o) :
    BytesVal m (p + 6) 1 o :=
  ⟨by have := h.2.1; simpa using this, fun j hj => by
    simp at hj; subst hj; simpa [leBytes] using h.other_byte⟩

/-! ## The view of the counted memory -/

section
variable {U : List CEnt} {m m₀ : MemoryState} {G : List CEnt} {T : List Nat}

/-- A byte of an entry's object past the six count bytes is the same in the view. -/
theorem CHeapX.view_byte (H : CHeapX U m G T) (hv : CountView (G.map CEnt.a) m₀ m) {e : CEnt}
    (he : e ∈ G) {b : Nat} (hb1 : e.a + 6 ≤ b) (hb2 : b < e.a + e.s) (hb : b < 2 ^ 64) :
    m₀.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
  refine hv.bytes b hb fun c hc => ?_
  obtain ⟨e', he', rfl⟩ := List.mem_map.mp hc
  by_cases hea : e.a = e'.a
  · omega
  · have := (H.udisj.disj e (H.sub e he) e' (H.sub e' he') hea).2
    have h6 := H.udisj.size e' (H.sub e' he')
    omega

theorem CHeapX.view_bytesVal (H : CHeapX U m G T) (hv : CountView (G.map CEnt.a) m₀ m)
    {e : CEnt} (he : e ∈ G) {b k w : Nat} (hb1 : e.a + 6 ≤ b) (hb2 : b + k ≤ e.a + e.s)
    (hlt : e.a + e.s < 2 ^ 64) (h : BytesVal m b k w) : BytesVal m₀ b k w :=
  ⟨h.1, fun j hj => by
    simp only [leBytes_length] at hj
    rw [H.view_byte hv he (by omega) (by omega) (by omega)]
    exact h.2 j (by simpa using hj)⟩

/-- A read in the view of an entry's bytes past its count bytes is a read of the memory. -/
theorem CHeapX.bytesVal_of_view (H : CHeapX U m G T) (hv : CountView (G.map CEnt.a) m₀ m)
    {e : CEnt} (he : e ∈ G) {b k w : Nat} (hb1 : e.a + 6 ≤ b) (hb2 : b + k ≤ e.a + e.s)
    (hlt : e.a + e.s < 2 ^ 64) (h : BytesVal m₀ b k w) : BytesVal m b k w :=
  ⟨h.1, fun j hj => by
    simp only [leBytes_length] at hj
    rw [← H.view_byte hv he (by omega) (by omega) (by omega)]
    exact h.2 j (by simpa using hj)⟩

end

/-! ## The cover -/

section
variable {R : RtCtx} {I : IntRep} {U : List CEnt} {m m₀ : MemoryState} {G : List CEnt}
  {T : List Nat}

theorem CAnyX.obj {e : CEnt} {n : Nat} (h : CAnyX m e n) : ObjAt m e.i e.a e.s := by
  rcases h with c | ⟨c, -⟩ | c
  · exact c.obj
  · exact c.obj
  · exact c.obj

theorem CAnyX.excl {e : CEnt} {n : Nat} (h : CAnyX m e n) :
    ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat := by
  rcases h with c | ⟨c, -⟩ | c
  · exact c.excl
  · exact c.excl
  · exact c.excl

/-- The tag byte of an entry: below 245 (constructor), 245 (closure) or 246 (array). -/
theorem CAnyX.tag {e : CEnt} {n : Nat} (h : CAnyX m e n) :
    (∃ t, t < 245 ∧ BytesVal m (e.a + 7) 1 t ∧ CObj m e n) ∨
      (BytesVal m (e.a + 7) 1 245 ∧ CCloX m e n) ∨ (BytesVal m (e.a + 7) 1 246 ∧ CArr m e n) := by
  rcases h with c | c | c
  · obtain ⟨t, ht, hb⟩ := c.tag
    exact .inl ⟨t, ht, hb, c⟩
  · exact .inr (.inl ⟨c.1.tag, c⟩)
  · exact .inr (.inr ⟨BytesVal.of_scalarAt c.arr.2.1, c⟩)

theorem CAnyX.size8 {e : CEnt} {n : Nat} (h : CAnyX m e n) : 8 ≤ e.s := by
  rcases h with c | ⟨c, -⟩ | c
  · have := c.size; omega
  · have := c.size; omega
  · obtain ⟨-, -, -, -, cap, -, hcap, -, -⟩ := c.arr
    have := c.inside cap hcap
    unfold arrDataOff at this; omega

/-- **The cover from the counted heap, on a view**: the entries of a counted heap with array
    objects cover, in a view `m₀` of the counted memory, the addresses reachable from `T`, when
    the references reach no persistent object (`CClosed`) and integers have no objects. -/
theorem coverX_of_cheapX (H : CHeapX U m G T) (hv : CountView (G.map CEnt.a) m₀ m)
    (hcl : CClosed G T) (hI : ∀ m b z, ¬ I.At m b z) :
    CoverX R I m₀ G (CReach G T) where
  valid a h := CReach.valid hcl (fun _ h => h) h
  ws e he hPa q hq := .field he hPa hq
  obj e he := by
    have hc := H.obj e he
    obtain ⟨o, ho, -, -, hb, hs, -⟩ := hc.obj
    exact ⟨by have := hc.size8; omega, o, by rw [hv.objects]; exact ho, hb, hs⟩
  excl e he j o hj hji hpos := (H.obj e he).excl j o (by rw [← hv.objects]; exact hj) hji hpos
  ctorWs e he c n j q hhd hj hq := by
    have hc := H.obj e he
    obtain ⟨o, -, -, -, hb, hs, hlt⟩ := hc.obj
    have h8 := hc.size8
    have htag := H.bytesVal_of_view hv he (by omega) (by omega) (by omega) hhd.tag_bytesVal
    have hoth := H.bytesVal_of_view hv he (by omega) (by omega) (by omega) hhd.other_bytesVal
    rcases hc.tag with ⟨t, ht, hbt, c⟩ | ⟨hbt, c⟩ | ⟨hbt, c⟩
    · have hn : n = e.ws.length := BytesVal.unique_le4 (by omega) hoth c.other
      subst hn
      have hf := c.fields j hj
      have hlt' := c.size
      have hf0 := H.view_bytesVal hv he (by omega) (by omega) (by omega) hf
      exact (PtrAt.eq_bytesVal hq hf0) ▸ List.getElem_mem hj
    · have h0 : n = 0 := BytesVal.unique_le4 (by omega) hoth c.2
      omega
    · have h0 : n = 0 := BytesVal.unique_le4 (by omega) hoth (BytesVal.of_scalarAt c.arr.2.2.1)
      omega
  cloWs e he nf j q hhd hnf hj hq := by
    have hc := H.obj e he
    obtain ⟨o, -, -, -, hb, hs, hlt⟩ := hc.obj
    have h8 := hc.size8
    have htag := H.bytesVal_of_view hv he (by omega) (by omega) (by omega) hhd.tag_bytesVal
    rcases hc.tag with ⟨t, ht, hbt, c⟩ | ⟨hbt, c, -⟩ | ⟨hbt, c⟩
    · have := BytesVal.unique_le4 (by omega) htag hbt; simp only [cloTag] at this; omega
    · have hsz := c.size
      have hn : nf = e.ws.length := BytesVal.unique_le4 (by omega)
        (H.bytesVal_of_view hv he (by unfold cloNumFixedOff; omega)
          (by unfold cloNumFixedOff; omega) (by omega) (BytesVal.of_scalarAt hnf)) c.nfix
      subst hn
      have hf0 := H.view_bytesVal hv he (by unfold cloObjOff; omega)
        (by unfold cloObjOff; omega) (by omega) (c.fields j hj)
      unfold cloObjOff at hf0
      rw [show e.a + (24 + 8 * j) = e.a + 24 + 8 * j by omega] at hf0
      exact (PtrAt.eq_bytesVal hq hf0) ▸ List.getElem_mem hj
    · have := BytesVal.unique_le4 (by omega) htag hbt; simp [cloTag] at this
  arrWs e he ps hobj p hp := by
    have hc := H.obj e he
    obtain ⟨o, -, -, -, hb, hs, hlt⟩ := hc.obj
    have h8 := hc.size8
    have htag := H.bytesVal_of_view hv he (by omega) (by omega) (by omega)
      (BytesVal.of_scalarAt hobj.2.1)
    rcases hc.tag with ⟨t, ht, hbt, c⟩ | ⟨hbt, c, -⟩ | ⟨hbt, c⟩
    · have := BytesVal.unique_le4 (by omega) htag hbt; simp [arrTag] at this; omega
    · have := BytesVal.unique_le4 (by omega) htag hbt; simp [arrTag] at this
    · -- the element words of the view are those of the memory
      obtain ⟨-, -, -, hsz, cap, hcap, hcw, -, hel⟩ := hobj
      obtain ⟨-, -, -, hsz', cap', hcap', hcw', -, hel'⟩ := c.arr
      have hin := c.inside cap' hcw'
      unfold arrDataOff at hin
      have hsz0 := H.bytesVal_of_view hv he (by omega) (by omega) (by omega)
        (BytesVal.of_scalarAt hsz)
      have hl : ps.length = e.ws.length := (PtrAt.eq_bytesVal hsz' hsz0).symm
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hp
      have hk' : k < e.ws.length := hl ▸ hk
      have hw0 := H.bytesVal_of_view hv he (by unfold arrDataOff; omega)
        (by unfold arrDataOff; omega) (by omega) (BytesVal.of_scalarAt (hel k hk))
      exact (PtrAt.eq_bytesVal (hel' k hk') hw0) ▸ List.getElem_mem hk'
  natLocal e he n m' _ _ _ hn := by
    have hc := H.obj e he
    obtain ⟨o, -, -, -, hb, hs, hlt⟩ := hc.obj
    have h8 := hc.size8
    have htag := H.bytesVal_of_view hv he (by omega) (by omega) (by omega)
      (BytesVal.of_scalarAt (R.nat.tag hn).2.2)
    rcases hc.tag with ⟨t, ht, hbt, c⟩ | ⟨hbt, c, -⟩ | ⟨hbt, c⟩
    · have := BytesVal.unique_le4 (by omega) htag hbt; omega
    · have := BytesVal.unique_le4 (by omega) htag hbt; omega
    · have := BytesVal.unique_le4 (by omega) htag hbt; omega
  intLocal a z _ h := absurd h (hI _ _ _)

/-- **`Unreached` from the reference counts of the counted heap with array objects**: on a view
    of the counted memory, an entry `g` with one reference (`refs G (L ++ T) g.a = 1`), held by
    the running code (`g.a ∈ L`), is unreached from the callers' references `T`. -/
theorem unreached_of_cheapX {E : REnc} {L : List Nat} {g : CEnt}
    (H : CHeapX U m G T) (hv : CountView (G.map CEnt.a) m₀ m) (hcl : CClosed G T)
    (hI : ∀ m b z, ¬ I.At m b z) (hinv : HeapInv m₀)
    (hE : ∀ v xs, E.arr v = some xs → XVal R v → XVals R xs)
    (h1 : refs G (L ++ T) g.a = 1) (hL : g.a ∈ L) :
    Unreached R E I T m₀ g.a :=
  unreached_of_counts (coverX_of_cheapX H hv hcl hI) hinv hE h1 hL

end

end PureVeir.Proof
