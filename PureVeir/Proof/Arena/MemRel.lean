module

public import PureVeir.Proof.Arena.Model
public import PureVeir.Proof.Arena.Alloc
public import PureVeir.Proof.PapMemOK
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The relation between the worlds and the arena

`MR lo hi Comp H L M m pd`: the memories `M` of the worlds and the memory `m` of the arena run, with the
cells `L` (live) and `H` (all). `pd` is the cell that is being initialised; every other heap cell has a
complete header (`HdrOK`). `Comp` are the symbols of the companion functions.

`MR.write`: a write inside one cell, in all worlds and in the arena, keeps the relation if the words that
it touches are again of the equal kind or bases of heap cells, and the header is complete.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The bytes `[8, 24)` of a closure, as far as they are in the cell: a companion's address or poison, and
    the arities. The digits of a number can hold the tag of a closure and any address, so `fn` does not speak
    of number cells. -/
structure CloW (Comp : ByteArray → Prop) (M : W → MemoryState) (m : MemoryState) (c : Cell) : Prop where
  w1 : 16 ≤ c.n → CleanW M m c 1
  w2 : 24 ≤ c.n → CleanW M m c 2
  fn : c.num = false → 16 ≤ c.n → (∃ i, i < 8 ∧ ∀ w, ((M w).byte (UInt64.ofNat (c.base w + (8 + i)))).poison ≠ 0) ∨
    ∃ s q, Comp s ∧ m.pointerToGlobal s = some q ∧ ∀ i, i < 8 → ∀ w,
      (M w).byte (UInt64.ofNat (c.base w + (8 + i))) = ⟨UInt8.ofNat (q.address.toNat / 2 ^ (8 * i)), 0⟩

/-- The header of a heap cell is complete: the size field is positive and at most the size of the cell,
    and a cell with tag 245 is a closure. A number cell has no size field. -/
structure HdrOK (Comp : ByteArray → Prop) (M : W → MemoryState) (m : MemoryState) (c : Cell) : Prop where
  size : c.num = false → ∃ s, 0 < s ∧ s ≤ c.n ∧ s < 65536 ∧ ∀ i, i < 2 → ∀ w,
    (M w).byte (UInt64.ofNat (c.base w + (4 + i))) = ⟨UInt8.ofNat (s / 2 ^ (8 * i)), 0⟩
  clo : (∀ w, (M w).byte (UInt64.ofNat (c.base w + 7)) = ⟨245, 0⟩) → CloW Comp M m c

/-- The word `j` of a number cell. The words of the digits (`c.ex = 0`) are of the equal kind; the word 3 of a header
    (`c.ex ≠ 0`) may be the base of digits. So the digits have the same value in all worlds and in the arena. -/
def DigW (M : W → MemoryState) (m : MemoryState) (H : List Cell) (c : Cell) (j : Nat) : Prop :=
  CleanW M m c j ∨ (c.ex ≠ 0 ∧ j = 3 ∧ ∃ t ∈ H, t.fr = none ∧ t.num = true ∧ t.ex = 0 ∧ PtrTo M m c t j)

variable [NumB]

/-- **The relation on memories.** -/
structure MR (lo hi : Nat) (Comp : ByteArray → Prop) (H L : List Cell) (M : W → MemoryState)
    (m : MemoryState) (pd : Option Cell) : Prop where
  st : MSt H L M
  ar : ArInv lo hi L m
  dep : ∀ w, (M w).depth = m.depth
  glob : ∀ w, (M w).globals = m.globals
  gbase : ∀ (w : W) (s : ByteArray) (i : Nat), m.globals[s]? = some i → i < m.objects.size ∧ i < (M w).objects.size ∧
    (M w).objects[i]?.map (·.base) = m.objects[i]?.map (·.base)
  wr : ∀ c ∈ L, ∀ j, 8 * j + 8 ≤ c.n → CleanW M m c j ∨ PtrW M m H c j
  w0 : ∀ c ∈ L, c.fr = none → CleanW M m c 0
  hd : ∀ c ∈ L, c.fr = none → pd ≠ some c → HdrOK Comp M m c
  small : ∀ c ∈ L, c.fr = none → 8 ≤ c.n ∧ (c.num = false → c.n ≤ 65528)
  dig : ∀ c ∈ L, c.fr = none → c.num = true → ∀ j, 8 * j + 8 ≤ c.n → DigW M m H c j

variable {lo hi : Nat} {Comp : ByteArray → Prop} {H L : List Cell} {M M' : W → MemoryState}
  {m m' : MemoryState} {pd pd' : Option Cell}

theorem pairwise_ne {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => by cases ha
  | x :: l, h, a, ha, b, hb, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with e | ha1 <;> rcases List.mem_cons.1 hb with e' | hb1
    · exact absurd (e.trans e'.symm) hne
    · rw [e]; exact h1 b hb1
    · rw [e']; exact hs _ _ (h1 a ha1)
    · exact pairwise_ne hs h2 a ha1 b hb1 hne

/-- Two live cells do not overlap in the arena. -/
theorem ArInv.disj (h : ArInv lo hi L m) {c c' : Cell} (hc : c ∈ L) (hc' : c' ∈ L)
    (hne : c ≠ c') : c.y + c.n ≤ c'.y ∨ c'.y + c'.n ≤ c.y := by
  obtain ⟨p, B, F, h⟩ := h
  have hle := h.le
  cases hf : c.af with
  | none =>
    have h1 := h.cells c hc hf
    have h1' := h.heap_in hc hf
    cases hf' : c'.af with
    | none =>
      have h2 := h.cells c' hc' hf'
      have h3 := (List.pairwise_append.1 h.pairwise).1
      unfold heapB at h3
      rw [List.pairwise_map] at h3
      have := pairwise_ne (fun a b h => BDisj.symm h) h3 c (List.mem_filter.2 ⟨hc, by simp [hf]⟩) c'
        (List.mem_filter.2 ⟨hc', by simp [hf']⟩) hne
      simp only [BDisj] at this
      omega
    | some d => have := h.stack c' hc' d hf'; omega
  | some d =>
    cases hf' : c'.af with
    | none =>
      have h2 := h.cells c' hc' hf'
      have h2' := h.heap_in hc' hf'
      have := h.stack c hc d hf; omega
    | some d' => exact h.stackD c hc c' hc' hne (by simp [hf]) (by simp [hf'])

theorem MR.acc (h : MR lo hi Comp H L M m pd) {c : Cell} (hc : c ∈ L) : Acc M m c := by
  obtain ⟨p, B, F, ha⟩ := h.ar
  obtain ⟨h1, h2, h3⟩ := ha.live hc
  exact ⟨fun w => (h.st.liveHolds hc w).2, ⟨h2, h3⟩, fun w => (h.st.liveHolds hc w).1, h1⟩

/-- The bytes of `c` at `k` are the same in both pairs of memories. -/
def SameB (M M' : W → MemoryState) (m m' : MemoryState) (c : Cell) (k : Nat) : Prop :=
  (∀ w, (M' w).byte (UInt64.ofNat (c.base w + k)) = (M w).byte (UInt64.ofNat (c.base w + k))) ∧
    m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k))

theorem CleanB.same {c : Cell} {k : Nat} (hs : SameB M M' m m' c k) (h : CleanB M m c k) :
    CleanB M' m' c k := by
  obtain ⟨x, h1, h2⟩ := h
  exact ⟨x, fun w => by rw [hs.1 w]; exact h1 w, fun h0 => by rw [hs.2]; exact h2 h0⟩

theorem CleanW.same {c : Cell} {j : Nat} (hs : ∀ i, i < 8 → SameB M M' m m' c (8 * j + i))
    (h : CleanW M m c j) : CleanW M' m' c j := fun i hi => (h i hi).same (hs i hi)

theorem PtrW.same {c : Cell} {j : Nat} (hs : ∀ i, i < 8 → SameB M M' m m' c (8 * j + i))
    (h : PtrW M m H c j) : PtrW M' m' H c j := by
  obtain ⟨t, ht, hf, h1, h2⟩ := h
  exact ⟨t, ht, hf, fun w i hi => by rw [(hs i hi).1 w]; exact h1 w i hi,
    fun i hi => by rw [(hs i hi).2]; exact h2 i hi⟩

theorem DigW.same {c : Cell} {j : Nat} (hs : ∀ i, i < 8 → SameB M M' m m' c (8 * j + i))
    (h : DigW M m H c j) : DigW M' m' H c j := by
  rcases h with h | ⟨h0, h3, t, ht, hf, hn, he, h1, h2⟩
  · exact .inl (h.same hs)
  · exact .inr ⟨h0, h3, t, ht, hf, hn, he, fun w i hi => by rw [(hs i hi).1 w]; exact h1 w i hi,
      fun i hi => by rw [(hs i hi).2]; exact h2 i hi⟩

theorem DigW.mono {H' : List Cell} (hH : ∀ c ∈ H, c ∈ H') {c : Cell} {j : Nat} (h : DigW M m H c j) :
    DigW M m H' c j :=
  h.imp id fun ⟨h0, h3, t, ht, h⟩ => ⟨h0, h3, t, hH t ht, h⟩

theorem CloW.same {c : Cell} (hs : ∀ k, 8 ≤ k → k < c.n → k < 24 → SameB M M' m m' c k)
    (hg : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s) (h : CloW Comp M m c) : CloW Comp M' m' c := by
  refine ⟨fun hn => (h.w1 hn).same fun i hi => hs _ (by omega) (by omega) (by omega),
    fun hn => (h.w2 hn).same fun i hi => hs _ (by omega) (by omega) (by omega), fun hN hn => ?_⟩
  rcases h.fn hN hn with ⟨i, hi, h1⟩ | ⟨s, q, h1, h2, h3⟩
  · exact .inl ⟨i, hi, fun w => by rw [(hs (8 + i) (by omega) (by omega) (by omega)).1 w]; exact h1 w⟩
  · exact .inr ⟨s, q, h1, by rw [hg]; exact h2, fun i hi w => by
      rw [(hs (8 + i) (by omega) (by omega) (by omega)).1 w]; exact h3 i hi w⟩

theorem HdrOK.same {c : Cell} (hn : 8 ≤ c.n) (hs : ∀ k, k < c.n → k < 24 → SameB M M' m m' c k)
    (hg : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s) (h : HdrOK Comp M m c) :
    HdrOK Comp M' m' c := by
  refine ⟨fun hN => ?_, fun htag => ?_⟩
  · obtain ⟨s, h1, h2, h3, h4⟩ := h.size hN
    exact ⟨s, h1, h2, h3, fun i hi w => by rw [(hs (4 + i) (by omega) (by omega)).1 w]; exact h4 i hi w⟩
  · exact (h.clo fun w => by rw [← (hs 7 (by omega) (by omega)).1 w]; exact htag w).same
      (fun k _ h1 h2 => hs k h1 h2) hg

theorem pointerToGlobal_congr (hg : m'.globals = m.globals)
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

theorem globalAt?_congr' (hg : m'.globals = m.globals)
    (hb : ∀ (s : ByteArray) (i : Nat), m.globals[s]? = some i →
      m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base)) (p : Pointer) :
    m'.globalAt? p = m.globalAt? p :=
  globalAt?_of_bases hg hb p

/-- A symbol has the same address in the worlds and in the arena. -/
theorem MR.ptrG (h : MR lo hi Comp H L M m pd) (w : W) (s : ByteArray) :
    (M w).pointerToGlobal s = m.pointerToGlobal s :=
  pointerToGlobal_congr (h.glob w) (fun s i hi => (h.gbase w s i hi).2.2) s

/-- An address names the same symbol in the worlds and in the arena. -/
theorem MR.globAt (h : MR lo hi Comp H L M m pd) (w : W) (p : Pointer) :
    (M w).globalAt? p = m.globalAt? p :=
  globalAt?_congr' (h.glob w) (fun s i hi => (h.gbase w s i hi).2.2) p

/-- **A write inside one cell.** -/
theorem MR.write (h : MR lo hi Comp H L M m pd) {c : Cell} (hc : c ∈ L) {off k : Nat}
    (hk : off + k ≤ c.n) (hsM : ∀ w, SameOutside (M w) (M' w) (c.base w + off) k)
    (hlim : ∀ w, (M' w).heapLimit = (M w).heapLimit) (hdM : ∀ w, (M' w).depth = (M w).depth)
    (hsA : SameOutside m m' (c.y + off) k) (hdA : m'.depth = m.depth)
    (hw : ∀ j, 8 * j + 8 ≤ c.n → off < 8 * j + 8 → 8 * j < off + k →
      CleanW M' m' c j ∨ PtrW M' m' H c j)
    (h0 : c.fr = none → off < 8 → 0 < k → CleanW M' m' c 0)
    (hh : c.fr = none → pd' ≠ some c → HdrOK Comp M' m' c)
    (hpd : ∀ c', c' ≠ c → pd' ≠ some c' → pd ≠ some c')
    (hnw : c.fr = none → c.num = true → ∀ j, 8 * j + 8 ≤ c.n → off < 8 * j + 8 → 8 * j < off + k → DigW M' m' H c j) :
    MR lo hi Comp H L M' m' pd' := by
  have hcA := h.acc hc
  have hother : ∀ c' ∈ L, c' ≠ c → ∀ i, i < c'.n → SameB M M' m m' c' i := by
    intro c' hc' hne i hi
    have hA' := h.acc hc'
    refine ⟨fun w => (hsM w).bytes _ ?_ ?_, hsA.bytes _ ?_ ?_⟩
    · have := (hA'.posb w).2; omega
    · have := base_disj h.st.geo (h.st.sub c' hc') (h.st.sub c hc) hne w; omega
    · have := hA'.posy.2; omega
    · have := h.ar.disj hc' hc hne; omega
  have hself : ∀ i, i < c.n → i < off ∨ off + k ≤ i → SameB M M' m m' c i := by
    intro i hi hd
    refine ⟨fun w => (hsM w).bytes _ ?_ (by omega), hsA.bytes _ ?_ (by omega)⟩
    · have := (hcA.posb w).2; omega
    · have := hcA.posy.2; omega
  have hgl : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s :=
    pointerToGlobal_congr hsA.globals fun s i _ => by rw [hsA.objects]
  refine ⟨h.st.write hc hk hsM hlim, ?_, fun w => by rw [hdM, hdA]; exact h.dep w,
    fun w => by rw [(hsM w).globals, hsA.globals]; exact h.glob w, ?_, ?_, ?_, ?_, h.small, ?_⟩
  · obtain ⟨p, B, F, ha⟩ := h.ar
    exact ⟨p, B, F, ha.write hc hsA (by omega) (by omega)⟩
  · intro w s i hi
    rw [hsA.globals] at hi
    rw [hsA.objects, (hsM w).objects]; exact h.gbase w s i hi
  · intro c' hc' j hj
    by_cases he : c' = c
    · subst he
      by_cases ht : off < 8 * j + 8 ∧ 8 * j < off + k
      · exact hw j hj ht.1 ht.2
      · have hs : ∀ i, i < 8 → SameB M M' m m' c' (8 * j + i) := fun i hi =>
          hself _ (by omega) (by omega)
        exact (h.wr c' hc' j hj).imp (CleanW.same hs) (PtrW.same hs)
    · have hs : ∀ i, i < 8 → SameB M M' m m' c' (8 * j + i) := fun i hi =>
        hother c' hc' he _ (by omega)
      exact (h.wr c' hc' j hj).imp (CleanW.same hs) (PtrW.same hs)
  · intro c' hc' hf
    have h8 := (h.small c' hc' hf).1
    by_cases he : c' = c
    · subst he
      by_cases ht : off < 8 ∧ 0 < k
      · exact h0 hf ht.1 ht.2
      · exact (h.w0 c' hc' hf).same fun i hi => hself _ (by omega) (by omega)
    · exact (h.w0 c' hc' hf).same fun i hi => hother c' hc' he _ (by omega)
  · intro c' hc' hf hp
    by_cases he : c' = c
    · subst he; exact hh hf hp
    · exact (h.hd c' hc' hf (hpd c' he hp)).same (h.small c' hc' hf).1
        (fun i hi _ => hother c' hc' he i hi) hgl
  · intro c' hc' hf hN j hj
    by_cases he : c' = c
    · subst he
      by_cases ht : off < 8 * j + 8 ∧ 8 * j < off + k
      · exact hnw hf hN j hj ht.1 ht.2
      · exact (h.dig c' hc' hf hN j hj).same fun i hi => hself _ (by omega) (by omega)
    · exact (h.dig c' hc' hf hN j hj).same fun i hi => hother c' hc' he _ (by omega)

end PureVeir.Proof.Arena
