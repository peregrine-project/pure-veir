module

public import PureVeir.Proof.Arena.Mem
public import PureVeir.Proof.ScalarStore
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The invariant of the arena

`ArInv lo hi L m`: the arena `[lo, hi)` is one live object and the allocator's state another. The used
region `[lo, ptr)` is tiled by blocks (`Tiles`); each block is a heap cell of `L` or a node of exactly one
free list; a node of the list `k` has at least `8 k` bytes; the words of the state hold `ptr`, `hi` and
the heads of the lists. The stack cells of `L` are objects behind both.

`ArInv.all_free`: **without a heap cell every block of the used region is on a free list.**
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The blocks `B` (address, length) tile `[a, p)`. -/
def Tiles : Nat → List (Nat × Nat) → Nat → Prop
  | a, [], p => a = p
  | a, (b, e) :: B, p => b = a ∧ 0 < e ∧ e % 8 = 0 ∧ Tiles (a + e) B p

/-- The free list from the address `a`: its nodes are `l`. -/
def Linked (m : MemoryState) : Nat → List (Nat × Nat) → Prop
  | a, [] => a = 0
  | a, (x, _) :: l => a = x ∧ ∃ a', WordAt m x a' ∧ Linked m a' l

/-- Two blocks do not overlap. -/
def BDisj (x y : Nat × Nat) : Prop := x.1 + x.2 ≤ y.1 ∨ y.1 + y.2 ≤ x.1

theorem BDisj.symm {x y : Nat × Nat} (h : BDisj x y) : BDisj y x := Or.symm h

theorem Tiles.le : ∀ {B : List (Nat × Nat)} {a p : Nat}, Tiles a B p → a ≤ p
  | [], _, _, h => Nat.le_of_eq h
  | (_, _) :: _, _, _, h => by have := h.2.2.2.le; omega

theorem Tiles.mem : ∀ {B : List (Nat × Nat)} {a p : Nat}, Tiles a B p → a % 8 = 0 → ∀ x ∈ B,
    a ≤ x.1 ∧ x.1 + x.2 ≤ p ∧ 0 < x.2 ∧ x.1 % 8 = 0 ∧ x.2 % 8 = 0
  | [], _, _, _, _, _, hx => by cases hx
  | (b, e) :: B, a, p, ⟨h1, h2, h3, h4⟩, h8, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · have := h4.le; dsimp only; omega
    · have := h4.mem (by omega) x hx; omega

theorem Tiles.pairwise : ∀ {B : List (Nat × Nat)} {a p : Nat}, Tiles a B p → a % 8 = 0 →
    B.Pairwise BDisj
  | [], _, _, _, _ => .nil
  | (b, e) :: B, a, p, ⟨h1, h2, h3, h4⟩, h8 => by
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, h4.pairwise (by omega)⟩
    have := h4.mem (by omega) y hy
    left; dsimp only; omega

theorem Tiles.push : ∀ {B : List (Nat × Nat)} {a p : Nat}, Tiles a B p → ∀ {e : Nat}, 0 < e → e % 8 = 0 →
    Tiles a (B ++ [(p, e)]) (p + e)
  | [], _, _, h, _, h1, h2 => by cases h; exact ⟨rfl, h1, h2, rfl⟩
  | (_, _) :: _, _, _, ⟨h1, h2, h3, h4⟩, _, h5, h6 => ⟨h1, h2, h3, h4.push h5 h6⟩

/-- The heap cells of the arena as blocks. -/
def heapB (L : List Cell) : List (Nat × Nat) := (L.filter (·.af.isNone)).map fun c => (c.y, c.ex)

/-- A node of a free list: its class, its address, the length of its block. -/
abbrev Node := Nat × Nat × Nat

/-- The number of bytes of the allocator's state. -/
def stLen : Nat := 16 + 8 * allocClasses

variable [NumB]

/-- With number objects: every live heap object that the run made is the object of a number cell, and every number
    cell is such an object. -/
def OwnW (L : List Cell) (m : MemoryState) : Prop := ∀ K, NumB.k = some K → K ≤ m.objects.size ∧
  (∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → K ≤ i → o.live = true → o.frame = none →
    ∃ c ∈ L, c.fr = none ∧ c.num = true ∧ c.y = o.base.toNat) ∧
  ∀ c ∈ L, c.fr = none → c.num = true → ∃ i s, K ≤ i ∧ ObjAt m i c.y s ∧ c.n ≤ s

theorem OwnW.objects {L : List Cell} {m m' : MemoryState} (h : OwnW L m) (ho : m'.objects = m.objects) :
    OwnW L m' := by
  intro K hK; unfold ObjAt; rw [ho]; exact h K hK

/-- Other cells that are no numbers. -/
theorem OwnW.cells {L L' : List Cell} {m : MemoryState} (h : OwnW L m) (h1 : ∀ c ∈ L, c.num = true → c ∈ L')
    (h2 : ∀ c ∈ L', c.num = true → c.fr = none → c ∈ L) : OwnW L' m := by
  intro K hK
  obtain ⟨h0, h3, h4⟩ := h K hK
  refine ⟨h0, fun i o ho hi hl hf => ?_, fun c hc hf hN => h4 c (h2 c hc hN hf) hf hN⟩
  obtain ⟨c, hc, h5, h6, h7⟩ := h3 i o ho hi hl hf
  exact ⟨c, h1 c hc h6, h5, h6, h7⟩

/-- **The invariant of the arena**, with the end `p` of the used region, the blocks and the nodes. The cells with
    `af ≠ none` are objects outside of the arena: stack cells and number cells. -/
structure ArInvW (lo hi : Nat) (L : List Cell) (m : MemoryState) (p : Nat) (B : List (Nat × Nat))
    (F : List Node) : Prop where
  al : lo % 8 = 0
  lo0 : 0 < lo
  arena : HeapHolds m lo (hi - lo)
  state : HeapHolds m allocState stLen
  sep : hi ≤ allocState ∨ allocState + stLen ≤ lo
  /-- The addition of the bump step does not wrap. -/
  top : hi + 2 ^ 16 ≤ 2 ^ 64
  ptr : WordAt m allocState p
  lim : WordAt m (allocState + 8) hi
  le : p ≤ hi
  tiles : Tiles lo B p
  perm : B.Perm (heapB L ++ F.map (·.2))
  node : ∀ x ∈ F, 0 < x.1 ∧ 8 * x.1 ≤ x.2.2 ∧ x.1 < allocClasses
  slots : ∀ k, k < allocClasses → ∃ a, WordAt m (freeSlot k) a ∧
    Linked m a ((F.filter (·.1 = k)).map (·.2))
  cells : ∀ c ∈ L, c.af = none → 0 < c.n ∧ c.n ≤ c.ex
  stack : ∀ c ∈ L, ∀ d, c.af = some d → hi ≤ c.y ∧ allocState + stLen ≤ c.y ∧
    ∃ o ∈ m.objects, o.live = true ∧ o.frame = c.fr ∧ o.base.toNat = c.y ∧ c.n ≤ o.size ∧
      c.y + o.size < 2 ^ 64
  stackD : ∀ c ∈ L, ∀ c' ∈ L, c ≠ c' → c.af ≠ none → c'.af ≠ none →
    c.y + c.n ≤ c'.y ∨ c'.y + c'.n ≤ c.y
  own : OwnW L m

/-- The invariant of the arena. -/
def ArInv (lo hi : Nat) (L : List Cell) (m : MemoryState) : Prop := ∃ p B F, ArInvW lo hi L m p B F

section
variable {lo hi : Nat} {L : List Cell} {m : MemoryState} {p : Nat} {B : List (Nat × Nat)} {F : List Node}

/-- Heap cells and nodes do not overlap. -/
theorem ArInvW.pairwise (h : ArInvW lo hi L m p B F) :
    (heapB L ++ F.map (·.2)).Pairwise BDisj :=
  (h.perm.pairwise_iff fun h => BDisj.symm h).1 (h.tiles.pairwise h.al)

theorem ArInvW.mem_heap {c : Cell} (hc : c ∈ L) (hf : c.af = none) : (c.y, c.ex) ∈ heapB L :=
  List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, by simp [hf]⟩, rfl⟩

/-- A heap cell lies in the used region. -/
theorem ArInvW.heap_in (h : ArInvW lo hi L m p B F) {c : Cell} (hc : c ∈ L) (hf : c.af = none) :
    lo ≤ c.y ∧ c.y + c.ex ≤ p ∧ c.y % 8 = 0 := by
  have := h.tiles.mem h.al _ (h.perm.mem_iff.2 (List.mem_append_left _ (ArInvW.mem_heap hc hf)))
  exact ⟨this.1, this.2.1, this.2.2.2.1⟩

theorem ArInvW.node_in (h : ArInvW lo hi L m p B F) {x : Node} (hx : x ∈ F) :
    lo ≤ x.2.1 ∧ x.2.1 + x.2.2 ≤ p ∧ x.2.1 % 8 = 0 ∧ 8 ≤ x.2.2 := by
  have h1 := h.tiles.mem h.al _ (h.perm.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hx)))
  have := (h.node x hx).2.1
  have := (h.node x hx).1
  exact ⟨h1.1, h1.2.1, h1.2.2.2.1, by omega⟩

/-- A heap cell and a node do not overlap. -/
theorem ArInvW.heap_node (h : ArInvW lo hi L m p B F) {c : Cell} (hc : c ∈ L) (hf : c.af = none)
    {x : Node} (hx : x ∈ F) : c.y + c.ex ≤ x.2.1 ∨ x.2.1 + x.2.2 ≤ c.y :=
  (List.pairwise_append.1 h.pairwise).2.2 _ (ArInvW.mem_heap hc hf) _ (List.mem_map_of_mem hx)

/-- The bytes of a cell are accessible in the arena. -/
theorem ArInvW.live (h : ArInvW lo hi L m p B F) {c : Cell} (hc : c ∈ L) :
    LiveHolds m c.y c.n ∧ 0 < c.y ∧ c.y + c.n < 2 ^ 64 := by
  cases hf : c.af with
  | none =>
    have h1 := h.heap_in hc hf
    have h2 := h.cells c hc hf
    have h3 := h.le
    have h4 := h.lo0
    have h5 := h.arena.lt
    exact ⟨(LiveHolds.of_heapHolds h.arena).sub (by omega) (by omega), by omega, by omega⟩
  | some d =>
    obtain ⟨h1, h2, o, ho, hl, -, hb, hs, hlt⟩ := h.stack c hc d hf
    refine ⟨⟨o, ho, hl, by omega, by omega, by omega⟩, ?_, by omega⟩
    simp only [allocState] at h2; omega

/-- **All memory freed**: without a heap cell the blocks that tile the used region are the nodes of the
    free lists. -/
theorem ArInvW.all_free (h : ArInvW lo hi L m p B F) (hL : ∀ c ∈ L, c.af ≠ none) :
    B.Perm (F.map (·.2)) := by
  have : heapB L = [] := by
    unfold heapB
    rw [List.filter_eq_nil_iff.2]; · rfl
    intro c hc; have := hL c hc
    cases hf : c.af with
    | none => exact absurd hf this
    | some d => simp
  have h1 := h.perm
  rwa [this, List.nil_append] at h1
end

theorem Linked.congr {m m' : MemoryState} : ∀ {l : List (Nat × Nat)} {a : Nat}, Linked m a l →
    (∀ x ∈ l, ∀ v, WordAt m x.1 v → WordAt m' x.1 v) → Linked m' a l
  | [], _, h, _ => h
  | (x, e) :: l, a, ⟨h1, a', h2, h3⟩, h => ⟨h1, a', h (x, e) (by simp) a' h2,
      h3.congr fun y hy => h y (by simp [hy])⟩

/-- **A write inside one cell** keeps the invariant. -/
theorem ArInvW.write {lo hi : Nat} {L : List Cell} {m m' : MemoryState} {p : Nat} {B : List (Nat × Nat)}
    {F : List Node} (h : ArInvW lo hi L m p B F) {c : Cell} (hc : c ∈ L) {a len : Nat}
    (hs : SameOutside m m' a len) (h1 : c.y ≤ a) (h2 : a + len ≤ c.y + c.n) :
    ArInvW lo hi L m' p B F := by
  have hst : a + len ≤ allocState ∨ allocState + stLen ≤ a := by
    cases hf : c.af with
    | none =>
      have h3 := h.heap_in hc hf
      have h4 := h.cells c hc hf
      have h5 := h.le
      have h6 := h.sep
      have h7 := h.tiles.le
      omega
    | some d => have := h.stack c hc d hf; omega
  have hstw : ∀ b v, allocState ≤ b → b + 8 ≤ allocState + stLen → WordAt m b v → WordAt m' b v :=
    fun b v h3 h4 hw => ScalarAt.same hs hw (by omega)
  have hnode : ∀ x ∈ F, ∀ v, WordAt m x.2.1 v → WordAt m' x.2.1 v := by
    intro x hx v hw
    refine ScalarAt.same hs hw ?_
    have h3 := h.node_in hx
    have h5 := h.le
    cases hf : c.af with
    | none =>
      have h4 := h.cells c hc hf
      have := h.heap_node hc hf hx
      omega
    | some d => have := h.stack c hc d hf; omega
  have ho := hs.objects
  refine ⟨h.al, h.lo0, h.arena.same hs, h.state.same hs, h.sep, h.top, hstw _ _ (Nat.le_refl _) (by
    simp only [stLen]; omega) h.ptr, hstw _ _ (by omega) (by simp only [stLen]; omega) h.lim, h.le, h.tiles,
    h.perm, h.node, fun k hk => ?_, h.cells, fun c hc d hd => ?_, h.stackD, h.own.objects ho⟩
  · obtain ⟨b, hb, hl⟩ := h.slots k hk
    refine ⟨b, hstw _ _ (by simp only [freeSlot]; omega) (by simp only [freeSlot, stLen]; omega) hb,
      hl.congr fun x hx v hv => ?_⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hnode y (List.mem_filter.1 hy).1 v hv
  · rw [ho]; exact h.stack c hc d hd

end PureVeir.Proof.Arena
