module

public import PureVeir.Proof.Arena.MemRel
public import PureVeir.Compiler.EmitRC
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Allocation, free and frames under the relation

`MR.pad`, `MR.allocHeap`, `MR.allocStack`, `MR.free`, `MR.pop`, `MR.push`: the operations that make and
remove cells keep the relation `MR`. `pgFree_hit`: a free that every world allows frees a cell.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {lo hi : Nat} {Comp : ByteArray → Prop} {H L : List Cell} {M M' : W → MemoryState}
  {m m' : MemoryState} {pd pd' : Option Cell} {T : MTy → TypeAttr}

variable [NumB]

/-- The arena's invariant depends on the bytes, the permanent objects, the stack objects and the objects of the
    numbers. -/
theorem ArInvW.chg {p : Nat} {B : List (Nat × Nat)} {F : List Node} (h : ArInvW lo hi L m p B F)
    {L' : List Cell} (hb : ∀ a, m'.byte a = m.byte a)
    (hh : ∀ a n, HeapHolds m a n → HeapHolds m' a n) (hheap : heapB L' = heapB L)
    (hcells : ∀ c ∈ L', c.af = none → 0 < c.n ∧ c.n ≤ c.ex)
    (hstack : ∀ c ∈ L', ∀ d, c.af = some d → hi ≤ c.y ∧ allocState + stLen ≤ c.y ∧
      ∃ o ∈ m'.objects, o.live = true ∧ o.frame = c.fr ∧ o.base.toNat = c.y ∧ c.n ≤ o.size ∧
        c.y + o.size < 2 ^ 64)
    (hD : ∀ c ∈ L', ∀ c' ∈ L', c ≠ c' → c.af ≠ none → c'.af ≠ none →
      c.y + c.n ≤ c'.y ∨ c'.y + c'.n ≤ c.y)
    (hown : OwnW L' m') :
    ArInvW lo hi L' m' p B F := by
  have hw : ∀ a v, WordAt m a v → WordAt m' a v := fun a v hw =>
    ⟨hw.1, hh _ _ hw.2.1, fun i hi => by rw [hb]; exact hw.2.2 i hi⟩
  refine ⟨h.al, h.lo0, hh _ _ h.arena, hh _ _ h.state, h.sep, h.top, hw _ _ h.ptr, hw _ _ h.lim, h.le,
    h.tiles, by rw [hheap]; exact h.perm, h.node, fun k hk => ?_, hcells, hstack, hD, hown⟩
  obtain ⟨a, h1, h2⟩ := h.slots k hk
  exact ⟨a, hw _ _ h1, h2.congr fun x _ v hv => hw _ _ hv⟩

/-! ## Pads -/

theorem padW_byte (w : W) (a : UInt64) : (padW M w).byte a = (M w).byte a := by cases w <;> rfl

/-- The relation when only the objects of the worlds change and the cells stay. -/
theorem MR.pad (h : MR lo hi Comp H L M m pd) :
    MR lo hi Comp H L (padW M) m pd ∧ Armed H (padW M) := by
  have hs : ∀ c k, SameB M (padW M) m m c k := fun c k => ⟨fun w => padW_byte w _, rfl⟩
  refine ⟨⟨h.st.pad.1, h.ar, ?_, ?_, ?_, ?_, ?_, ?_, h.small,
    fun c hc hf hN j hj => (h.dig c hc hf hN j hj).same fun i _ => hs c _⟩, h.st.pad.2⟩
  · intro w; cases w <;> exact h.dep _
  · intro w; cases w <;> exact h.glob _
  · intro w s i hi
    have := h.gbase w s i hi
    cases w with
    | none => exact this
    | some c =>
      refine ⟨this.1, ?_, ?_⟩
      · simp only [padW, padMem, Array.size_push]; omega
      · simp only [padW, padMem]
        rw [Array.getElem?_push_lt this.2.1, ← Array.getElem?_eq_getElem this.2.1]; exact this.2.2
  · intro c hc j hj
    exact (h.wr c hc j hj).imp (CleanW.same fun i _ => hs c _) (PtrW.same fun i _ => hs c _)
  · intro c hc hf; exact (h.w0 c hc hf).same fun i _ => hs c _
  · intro c hc hf hp
    exact (h.hd c hc hf hp).same (h.small c hc hf).1 (fun i _ _ => hs c i) fun _ => rfl

/-! ## New cells -/

theorem PtrW.mono {H' : List Cell} (hH : ∀ c ∈ H, c ∈ H') {c : Cell} {j : Nat} (h : PtrW M m H c j) :
    PtrW M m H' c j := by
  obtain ⟨t, ht, h1, h2⟩ := h; exact ⟨t, hH t ht, h1, h2⟩

/-- The common part of the allocations, at the next free address or (`δ = 8`, a number) 8 bytes behind it. -/
theorem MR.allocAuxD (h : MR lo hi Comp H L M m none) (ha : Armed H M) {n δ : Nat} (hδ : δ = 0 ∨ δ = 8)
    (hN : δ = 8 → NumB.k ≠ none)
    (hn : (M none).nextBase + δ + n + 1 ≤ 2 ^ 62) (hn8 : n % 8 = 0) (fr : Option Nat) {y : Nat}
    (hy : y % 8 = 0) (ex : Nat) (hs : fr = none → 8 ≤ n ∧ (δ = 0 → n ≤ 65528))
    (har : ArInv lo hi (L ++ [newCellD M n fr δ y ex]) m') (hdep : m'.depth = m.depth)
    (hglob : m'.globals = m.globals)
    (hobj : ∀ i : Nat, i < m.objects.size → m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base))
    (hbytes : ∀ c ∈ L, ∀ k, k < c.n → m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k))) :
    MR lo hi Comp (newCellD M n fr δ y ex :: H) (L ++ [newCellD M n fr δ y ex]) (pushWD M n fr δ) m'
      (some (newCellD M n fr δ y ex)) ∧
    ∀ k, k < n → ∀ w, (pushWD M n fr δ w).byte (UInt64.ofNat ((newCellD M n fr δ y ex).base w + k)) =
      .poisoned := by
  have hst := h.st.allocD ha hδ hN hn hn8 fr hy ex
  have hbase := newCellD_base h.st n fr δ y ex
  have hpois : ∀ k, k < n → ∀ w,
      (pushWD M n fr δ w).byte (UInt64.ofNat ((newCellD M n fr δ y ex).base w + k)) = .poisoned := by
    intro k hk w
    rw [hbase]
    refine h.st.fresh w _ (by omega) ?_
    have := h.st.nb w; simp only [shD] at this; omega
  have hcn : (newCellD M n fr δ y ex).n = n := rfl
  have hcf : (newCellD M n fr δ y ex).fr = fr := rfl
  have hcnum : (newCellD M n fr δ y ex).num = false → δ = 0 := by
    intro h0
    rcases hδ with h1 | h1
    · exact h1
    · have := MemoryState.nextBase_mod (M none)
      simp only [Cell.num, newCellD, h1, decide_eq_false_iff_not] at h0
      omega
  generalize newCellD M n fr δ y ex = c at hst har hpois hcn hcf hcnum ⊢
  have hclean : ∀ j, 8 * j + 8 ≤ n → CleanW (pushWD M n fr δ) m' c j := by
    intro j hj i hi
    exact ⟨.poisoned, fun w => hpois _ (by omega) w, fun h0 => absurd h0 (by decide)⟩
  have hsame : ∀ c' ∈ L, ∀ k, k < c'.n → SameB M (pushWD M n fr δ) m m' c' k :=
    fun c' hc' k hk => ⟨fun w => rfl, hbytes c' hc' k hk⟩
  have hgl : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s :=
    pointerToGlobal_congr hglob fun s i hi => hobj i (h.gbase none s i hi).1
  refine ⟨⟨hst, har, fun w => by rw [hdep]; exact h.dep w, fun w => by rw [hglob]; exact h.glob w,
    ?_, ?_, ?_, ?_, ?_, ?_⟩, hpois⟩
  · intro w s i hi
    rw [hglob] at hi
    obtain ⟨h1, h2, h3⟩ := h.gbase w s i hi
    have h4 := hobj i h1
    refine ⟨?_, ?_, ?_⟩
    · rcases Nat.lt_or_ge i m'.objects.size with h5 | h5
      · exact h5
      · rw [Array.getElem?_eq_none h5, Array.getElem?_eq_getElem h1] at h4; cases h4
    · simp only [pushWD, Array.size_push]; omega
    · simp only [pushWD]
      rw [Array.getElem?_push_lt h2, ← Array.getElem?_eq_getElem h2, h4]; exact h3
  · intro c' hc' j hj
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (h.wr c' hc' j hj).imp (CleanW.same fun i _ => hsame c' hc' _ (by omega))
        fun h0 => (h0.same fun i _ => hsame c' hc' _ (by omega)).mono fun _ => List.mem_cons_of_mem _
    · simp only [List.mem_singleton] at hc'; subst hc'
      exact .inl (hclean j (by omega))
  · intro c' hc' hf
    rcases List.mem_append.1 hc' with hc' | hc'
    · have := (h.small c' hc' hf).1
      exact (h.w0 c' hc' hf).same fun i _ => hsame c' hc' _ (by omega)
    · simp only [List.mem_singleton] at hc'; subst hc'
      exact hclean 0 (by have := (hs (hcf ▸ hf)).1; omega)
  · intro c' hc' hf hp
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact (h.hd c' hc' hf (by simp)).same (h.small c' hc' hf).1 (fun i hi _ => hsame c' hc' _ hi) hgl
    · simp only [List.mem_singleton] at hc'; subst hc'; exact absurd rfl hp
  · intro c' hc' hf
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact h.small c' hc' hf
    · simp only [List.mem_singleton] at hc'; subst hc'; rw [hcn]
      exact ⟨(hs (hcf ▸ hf)).1, fun h0 => (hs (hcf ▸ hf)).2 (hcnum h0)⟩
  · intro c' hc' hf hN j hj
    rcases List.mem_append.1 hc' with hc' | hc'
    · exact ((h.dig c' hc' hf hN j hj).same fun i _ => hsame c' hc' _ (by omega)).mono fun _ => List.mem_cons_of_mem _
    · simp only [List.mem_singleton] at hc'; subst hc'
      exact .inl (hclean j (by omega))

/-- The common part of the two allocations of the emitted code. -/
theorem MR.allocAux (h : MR lo hi Comp H L M m none) (ha : Armed H M) {n : Nat}
    (hn : (M none).nextBase + n + 1 ≤ 2 ^ 62) (hn8 : n % 8 = 0) (fr : Option Nat) {y : Nat}
    (hy : y % 8 = 0) (ex : Nat) (hs : fr = none → 8 ≤ n ∧ n ≤ 65528)
    (har : ArInv lo hi (L ++ [newCell M n fr y ex]) m') (hdep : m'.depth = m.depth)
    (hglob : m'.globals = m.globals)
    (hobj : ∀ i, i < m.objects.size → m'.objects[i]? = m.objects[i]?)
    (hbytes : ∀ c ∈ L, ∀ k, k < c.n → m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k))) :
    MR lo hi Comp (newCell M n fr y ex :: H) (L ++ [newCell M n fr y ex]) (pushW M n fr) m'
      (some (newCell M n fr y ex)) ∧
    ∀ k, k < n → ∀ w, (pushW M n fr w).byte (UInt64.ofNat ((newCell M n fr y ex).base w + k)) =
      .poisoned :=
  h.allocAuxD ha (δ := 0) (.inl rfl) (fun h => by cases h) hn hn8 fr hy ex
    (fun h => ⟨(hs h).1, fun _ => (hs h).2⟩) har hdep hglob (fun i hi => by rw [hobj i hi]) hbytes

/-- The bytes of the cells lie outside the allocator's state. -/
theorem ArInv.cell_state (h : ArInv lo hi L m) {c : Cell} (hc : c ∈ L) :
    c.y + c.n ≤ allocState ∨ allocState + stLen ≤ c.y := by
  obtain ⟨p, B, F, h⟩ := h
  cases hf : c.af with
  | none =>
    have h1 := h.heap_in hc hf; have h2 := h.cells c hc hf; have h3 := h.le; have h4 := h.sep; omega
  | some d => have := h.stack c hc d hf; omega

/-- **An allocation of the runtime.** -/
theorem MR.allocHeap (h : MR lo hi Comp H L M m none) (ha : Armed H M) {n : Nat}
    (hn : (M none).nextBase + n + 1 ≤ 2 ^ 62) (hn8 : n % 8 = 0) {r : MemoryState × Array RuntimeValue}
    {y ex : Nat} (hr : AllocRes lo hi L m n r y ex) :
    MR lo hi Comp (newCell M n none y ex :: H) (L ++ [newCell M n none y ex]) (pushW M n none) r.1
      (some (newCell M n none y ex)) ∧
    ∀ k, k < n → ∀ w, (pushW M n none w).byte (UInt64.ofNat ((newCell M n none y ex).base w + k)) =
      .poisoned := by
  obtain ⟨a, hso, ha1, ha2⟩ := hr.mem
  have hinv := hr.inv (M none).nextBase (fun w => decide ((M w).nextBase ≠ (M none).nextBase))
    (MemoryState.nextBase_mod _)
  have hsz := hr.size
  have hy : y % 8 = 0 := by
    obtain ⟨p, B, F, h1⟩ := hinv
    exact (h1.heap_in (List.mem_append_right _ (List.mem_singleton.2 rfl))
      (Cell.af_none.2 ⟨rfl, Cell.num_false (MemoryState.nextBase_mod _)⟩)).2.2
  refine h.allocAux ha hn hn8 none hy ex (fun _ => ⟨by omega, hsz.2⟩) hinv hr.depth hso.globals
    (fun i _ => by rw [hso.objects]) fun c hc k hk => hso.bytes _ ?_ ?_
  · have := (h.acc hc).posy.2; omega
  · have := h.ar.cell_state hc; omega

/-- **An `alloca`.** -/
theorem MR.allocStack (h : MR lo hi Comp H L M m none) (ha : Armed H M) {n : UInt64}
    (hn : (M none).nextBase + n.toNat + 1 ≤ 2 ^ 62) (hn8 : n.toNat % 8 = 0) {d : Nat} {p : Pointer}
    (hr : m.alloc n (some d) = .ok (m', p)) :
    MR lo hi Comp (newCell M n.toNat (some d) p.address.toNat 0 :: H)
      (L ++ [newCell M n.toNat (some d) p.address.toNat 0]) (pushW M n.toNat (some d)) m' none := by
  obtain ⟨hm', hlt, hpast, hal, -⟩ := alloc_ok hr
  have hhold : ∀ a k, HeapHolds m a k → HeapHolds m' a k ∧ a + k < p.address.toNat := by
    intro a k ⟨o, ho, h1, h2, h3, h4, h5⟩
    refine ⟨⟨o, by rw [hm']; exact Array.mem_push_of_mem _ ho, h1, h2, h3, h4, h5⟩, ?_⟩
    have := hpast o ho; omega
  have haf : (newCell M n.toNat (some d) p.address.toNat 0).af = some d :=
    Cell.af_eq (Cell.num_false (MemoryState.nextBase_mod _))
  have hinv : ArInv lo hi (L ++ [newCell M n.toNat (some d) p.address.toNat 0]) m' := by
    obtain ⟨q, B, F, har⟩ := h.ar
    refine ⟨q, B, F, har.chg (fun a => by rw [hm']; rfl) (fun a k hk => (hhold a k hk).1) ?_ ?_ ?_ ?_ ?_⟩
    · simp [heapB, haf]
    · intro c hc hf
      rcases List.mem_append.1 hc with hc | hc
      · exact har.cells c hc hf
      · simp only [List.mem_singleton] at hc; subst hc; rw [haf] at hf; cases hf
    · intro c hc e hf
      rcases List.mem_append.1 hc with hc | hc
      · obtain ⟨h1, h2, o, ho, h3⟩ := har.stack c hc e hf
        exact ⟨h1, h2, o, by rw [hm']; exact Array.mem_push_of_mem _ ho, h3⟩
      · simp only [List.mem_singleton] at hc; subst hc
        have h1 := (hhold _ _ har.arena).2
        have h2 := (hhold _ _ har.state).2
        have h3 := har.tiles.le
        have h4 := har.le
        exact ⟨by simp only [newCell]; omega, by simp only [newCell]; omega, _,
          by rw [hm']; exact Array.mem_push_self, rfl, rfl, rfl, by exact Nat.le_refl _,
          by exact hlt⟩
    · intro c hc c' hc' hne hf hf'
      have key : ∀ x ∈ L, x.af ≠ none → x.y + x.n < p.address.toNat := by
        intro x hx hxf
        cases hfx : x.af with
        | none => exact absurd hfx hxf
        | some e =>
          obtain ⟨-, -, o, ho, -, -, h5, h6, -⟩ := har.stack x hx e hfx
          have := hpast o ho; omega
      rcases List.mem_append.1 hc with hc1 | hc1 <;> rcases List.mem_append.1 hc' with hc1' | hc1'
      · exact har.stackD c hc1 c' hc1' hne hf hf'
      · simp only [List.mem_singleton] at hc1'; subst hc1'
        exact .inl (Nat.le_of_lt (key c hc1 hf))
      · simp only [List.mem_singleton] at hc1; subst hc1
        exact .inr (Nat.le_of_lt (key c' hc1' hf'))
      · simp only [List.mem_singleton] at hc1 hc1'; exact absurd (hc1.trans hc1'.symm) hne
    · intro K hK
      obtain ⟨w0, w1, w2⟩ := har.own K hK
      refine ⟨by rw [hm']; simp only [Array.size_push]; omega, fun i o ho hi hl hf => ?_, fun c hc hf hN => ?_⟩
      · rw [hm'] at ho
        simp only [Array.getElem?_push] at ho
        split at ho
        · cases ho; cases hf
        · obtain ⟨c, hc, h1⟩ := w1 i o ho hi hl hf
          exact ⟨c, List.mem_append_left _ hc, h1⟩
      · rcases List.mem_append.1 hc with hc | hc
        · obtain ⟨i, s, h1, ⟨o, h2, h3⟩, h4⟩ := w2 c hc hf hN
          refine ⟨i, s, h1, ⟨o, ?_, h3⟩, h4⟩
          have := (Array.getElem?_eq_some_iff.mp h2).1
          rw [hm']; simp only [Array.getElem?_push]
          rw [ite_eq_right (by omega)]; exact h2
        · simp only [List.mem_singleton] at hc; subst hc; cases hf
  have := (h.allocAux ha hn hn8 (some d) (y := p.address.toNat) (by omega) 0 (fun h0 => by cases h0) hinv
    (by rw [hm']) (by rw [hm']) (fun i hi => by
      rw [hm']; simp only [Array.getElem?_push_lt hi, Array.getElem?_eq_getElem hi])
    fun c _ k _ => by rw [hm']; rfl).1
  refine ⟨this.st, this.ar, this.dep, this.glob, this.gbase, this.wr, this.w0, fun c hc hf _ => ?_,
    this.small, this.dig⟩
  exact this.hd c hc hf fun he => by cases he; cases hf

/-! ## Fewer cells -/

/-- The relation for a subset of the cells: the worlds' bytes stay, and so do the arena's bytes of the
    remaining cells. -/
theorem MR.shrink (h : MR lo hi Comp H L M m none) {L' : List Cell} (hsub : L'.Sublist L)
    (hst : MSt H L' M') (hbM : ∀ w, (M' w).bytes = (M w).bytes) (hgM : ∀ w, (M' w).globals = (M w).globals)
    (hoM : ∀ (w : W) (i : Nat), (M' w).objects[i]?.map (·.base) = (M w).objects[i]?.map (·.base))
    (har : ArInv lo hi L' m') (hdep : ∀ w, (M' w).depth = m'.depth) (hg : m'.globals = m.globals)
    (ho : ∀ i : Nat, i < m.objects.size → m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base))
    (hb : ∀ c ∈ L', ∀ k, k < c.n → m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k))) :
    MR lo hi Comp H L' M' m' none := by
  have hs : ∀ c ∈ L', ∀ k, k < c.n → SameB M M' m m' c k := fun c hc k hk =>
    ⟨fun w => by unfold MemoryState.byte; rw [hbM], hb c hc k hk⟩
  have hlt : ∀ {a b : Array MemoryObject} {i : Nat}, a[i]?.map (·.base) = b[i]?.map (·.base) →
      i < b.size → i < a.size := by
    intro a b i h1 h2
    rcases Nat.lt_or_ge i a.size with h3 | h3
    · exact h3
    · rw [Array.getElem?_eq_none h3, Array.getElem?_eq_getElem h2] at h1; cases h1
  have hgl : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s :=
    pointerToGlobal_congr hg fun s i hi => ho i (h.gbase none s i hi).1
  refine ⟨hst, har, hdep, fun w => by rw [hgM, hg]; exact h.glob w, ?_, ?_, ?_, ?_, ?_,
    fun c hc hf hN j hj => (h.dig c (hsub.subset hc) hf hN j hj).same fun i _ => hs c hc _ (by omega)⟩
  · intro w s i hi
    rw [hg] at hi
    obtain ⟨h1, h2, h3⟩ := h.gbase w s i hi
    exact ⟨hlt (ho i h1) h1, hlt (hoM w i) h2, by rw [hoM, ho i h1]; exact h3⟩
  · intro c hc j hj
    exact (h.wr c (hsub.subset hc) j hj).imp (CleanW.same fun i _ => hs c hc _ (by omega))
      (PtrW.same fun i _ => hs c hc _ (by omega))
  · intro c hc hf
    have := (h.small c (hsub.subset hc) hf).1
    exact (h.w0 c (hsub.subset hc) hf).same fun i _ => hs c hc _ (by omega)
  · intro c hc hf _
    exact (h.hd c (hsub.subset hc) hf (by simp)).same (h.small c (hsub.subset hc) hf).1
      (fun i hi _ => hs c hc _ hi) hgl
  · intro c hc hf; exact h.small c (hsub.subset hc) hf

omit [NumB] in
theorem nextBase_congr {a b : MemoryState} (h : a.objects.toList.map (fun o => (o.base, o.size)) =
    b.objects.toList.map (fun o => (o.base, o.size))) : a.nextBase = b.nextBase := by
  rw [nextBase_eq, nextBase_eq]
  have key : ∀ (l : List MemoryObject) (i : Nat),
      l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) i =
        (l.map fun o => (o.base, o.size)).foldl (fun past x => max past (x.1.toNat + x.2 + 1)) i := by
    intro l i; rw [List.foldl_map]
  rw [key, key, h]

/-- **The return of a function**: the cells of its frame die. -/
theorem MR.pop (h : MR lo hi Comp H L M m none) (d : Nat) :
    MR lo hi Comp H (L.filter fun c => !decide (c.fr = some (d + 1))) (fun w => (M w).popFrame d)
      (m.popFrame d) none := by
  have hsub : (L.filter fun c => !decide (c.fr = some (d + 1))).Sublist L := List.filter_sublist
  have hbase : ∀ (a : MemoryState) (i : Nat),
      (a.popFrame d).objects[i]?.map (·.base) = a.objects[i]?.map (·.base) := by
    intro a i
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_map]
    congr 1; funext o; simp only [Function.comp]; split <;> rfl
  have hkeep : ∀ o ∈ m.objects, o.frame ≠ some (d + 1) → o ∈ (m.popFrame d).objects := by
    intro o ho hf
    simp only [MemoryState.popFrame, Array.mem_map]
    exact ⟨o, ho, by simp [hf]⟩
  refine h.shrink hsub ?_ (fun w => rfl) (fun w => rfl) (fun w i => hbase _ i) ?_ (fun w => rfl) rfl
    (fun i _ => hbase m i) fun c hc k hk => rfl
  · refine h.st.kill hsub ?_ (fun w => rfl) (fun w => rfl) (fun w => by simp [MemoryState.popFrame])
      fun w => nextBase_congr ?_
    · intro w
      have h1 := h.st.live w
      unfold LiveIs at h1 ⊢
      simp only [MemoryState.popFrame, Array.toList_map, List.filter_map]
      have e1 : (L.filter fun c => !decide (c.fr = some (d + 1))).map (·.obj w) =
          (L.map (·.obj w)).filter fun o => !decide (o.frame = some (d + 1)) := by
        rw [List.filter_map]; rfl
      rw [e1, ← h1, List.filter_filter]
      have e2 : (M w).objects.toList.filter ((fun o : MemoryObject => o.live) ∘ fun o =>
          if o.frame = some (d + 1) then { o with live := false } else o) =
          (M w).objects.toList.filter fun o => !decide (o.frame = some (d + 1)) && o.live := by
        apply List.filter_congr
        intro o _
        by_cases hf : o.frame = some (d + 1) <;> simp [hf]
      rw [e2]
      conv => rhs; rw [← List.map_id ((M w).objects.toList.filter _)]
      apply List.map_congr_left
      intro o ho
      have := (List.mem_filter.1 ho).2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
      simp [this.1]
    · simp only [MemoryState.popFrame, Array.toList_map, List.map_map]
      apply List.map_congr_left
      intro o _
      simp only [Function.comp]; split <;> rfl
  · obtain ⟨p, B, F, har⟩ := h.ar
    refine ⟨p, B, F, har.chg (fun a => rfl) ?_ ?_ (fun c hc => har.cells c (hsub.subset hc)) ?_
      (fun c hc c' hc' => har.stackD c (hsub.subset hc) c' (hsub.subset hc')) ?_⟩
    · intro a k ⟨o, ho, h1, h2, h3⟩
      exact ⟨o, hkeep o ho (by simp [h2]), h1, h2, h3⟩
    · unfold heapB
      rw [List.filter_filter]
      congr 1
      apply List.filter_congr
      intro c _
      cases hf : c.af with
      | none => simp [(Cell.af_none.1 hf).1]
      | some e => simp
    · intro c hc e hf
      obtain ⟨h1, h2, o, ho, h3, h4, h5⟩ := har.stack c (hsub.subset hc) e hf
      have : c.fr ≠ some (d + 1) := by simpa using (List.mem_filter.1 hc).2
      exact ⟨h1, h2, o, hkeep o ho (by rw [h4]; exact this), h3, h4, h5⟩
    · intro K hK
      obtain ⟨w0, w1, w2⟩ := har.own K hK
      refine ⟨by simpa [MemoryState.popFrame] using w0, fun i o ho hi hl hf => ?_, fun c hc hf hN => ?_⟩
      · simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at ho
        obtain ⟨o₀, h0, h1⟩ := ho
        split at h1
        · subst h1; cases hl
        · subst h1
          obtain ⟨c, hc, h2, h3⟩ := w1 i o₀ h0 hi hl hf
          exact ⟨c, List.mem_filter.2 ⟨hc, by simp [h2]⟩, h2, h3⟩
      · obtain ⟨i, s, h1, ⟨o, h2, h3, h4, h5⟩, h6⟩ := w2 c (hsub.subset hc) hf hN
        exact ⟨i, s, h1, ⟨o, by simp [MemoryState.popFrame, h2, h4], h3, h4, h5⟩, h6⟩

/-- **The entry of a function**: the depth grows. -/
theorem MR.push (h : MR lo hi Comp H L M m pd) :
    MR lo hi Comp H L (fun w => { M w with depth := (M w).depth + 1 }) { m with depth := m.depth + 1 }
      pd := by
  have hs : ∀ c k, SameB M (fun w => { M w with depth := (M w).depth + 1 }) m
    { m with depth := m.depth + 1 } c k := fun c k => ⟨fun w => rfl, rfl⟩
  refine ⟨⟨h.st.geo, h.st.sub, h.st.nd, h.st.live, h.st.nb, h.st.nbB, h.st.idx, h.st.shG, h.st.sz,
    h.st.past, h.st.lim0, h.st.lim, h.st.fresh⟩, ?_, fun w => by simp only [h.dep w], h.glob, h.gbase,
    fun c hc j hj => (h.wr c hc j hj).imp (CleanW.same fun i _ => hs c _) (PtrW.same fun i _ => hs c _),
    fun c hc hf => (h.w0 c hc hf).same fun i _ => hs c _,
    fun c hc hf hp => (h.hd c hc hf hp).same (h.small c hc hf).1 (fun i _ _ => hs c i) fun _ => rfl, h.small,
    fun c hc hf hN j hj => (h.dig c hc hf hN j hj).same fun i _ => hs c _⟩
  obtain ⟨p, B, F, har⟩ := h.ar
  exact ⟨p, B, F, har.chg (fun _ => rfl) (fun _ _ h => h) rfl har.cells har.stack har.stackD har.own⟩

end PureVeir.Proof.Arena
