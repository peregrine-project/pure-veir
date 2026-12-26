module

public import PureVeir.Proof.Arena.PtrLoad
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The model side of the relation: all worlds at once

`MSt H L M`: the memories `M w` of the worlds. Their live objects are the cells `L`; `H` are all cells
that ever existed; the next free address of a world is that of the world `none`, or `shD` bytes higher;
bytes from the next free address on were never written.

* `MSt.pad`: a dead object is appended in every world with a gap. After it the next cell is separated
  from all earlier cells (`Armed`).
* `MSt.alloc`: an allocation in all worlds makes one cell.
* `MSt.kill`: the live objects of a subset of the cells remain (`pg_free`, the return of a function).
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

theorem nextBase_push_eq (m : MemoryState) (o : MemoryObject) :
    ({ m with objects := m.objects.push o } : MemoryState).nextBase =
      max m.nextBase ((o.base.toNat + o.size + 1 + 16 - 1) / 16 * 16) := by
  rw [nextBase_eq, nextBase_eq]
  simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize m.objects.toList.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1))
    MemoryState.arenaSize.toNat = a
  omega

theorem arena_nb (m : MemoryState) : 65536 ≤ m.nextBase := arena_le_nextBase m

variable [NumB]

/-- The state of the worlds. -/
structure MSt (H L : List Cell) (M : W → MemoryState) : Prop where
  geo : Geo H
  sub : ∀ c ∈ L, c ∈ H
  nd : L.Nodup
  live : ∀ w, LiveIs L w (M w)
  nb : ∀ w, (M w).nextBase = (M none).nextBase ∨ (M w).nextBase = (M none).nextBase + shD
  nbB : (M none).nextBase ≤ 2 ^ 62
  /-- A world has its gap only after the object of its index. -/
  idx : ∀ c, (M (some c)).nextBase ≠ (M none).nextBase → c < (M (some c)).objects.size
  /-- A cell behind the gap was made after the gap. -/
  shG : ∀ h ∈ H, ∀ w, h.sh w = true → (M w).nextBase ≠ (M none).nextBase
  sz : ∀ c c', (M (some c)).objects.size = (M (some c')).objects.size
  past : ∀ h ∈ H, h.b + h.n < (M none).nextBase
  lim0 : (M none).heapLimit = 2 ^ 62
  lim : ∀ c, (M (some c)).heapLimit = 2 ^ 64
  fresh : ∀ w a, (M w).nextBase ≤ a → a < 2 ^ 64 → (M w).byte (UInt64.ofNat a) = .poisoned

/-- Some world has a gap that no cell is behind. -/
def Armed (H : List Cell) (M : W → MemoryState) : Prop :=
  ∃ w, (M w).nextBase ≠ (M none).nextBase ∧ ∀ h ∈ H, h.sh w = false

variable {H L : List Cell} {M : W → MemoryState}

/-- The memories after a pad. -/
def padW (M : W → MemoryState) : W → MemoryState
  | none => M none
  | some c => padMem c gapQ (M (some c))

theorem padMem_nb_other {c : Nat} {m : MemoryState} (h : m.objects.size ≠ c) :
    (padMem c gapQ m).nextBase = m.nextBase := by
  unfold padMem
  rw [nextBase_push_eq]
  have := arena_nb m
  simp only [padObj, h, false_and, ite_false]
  show max m.nextBase ((0 + 0 + 1 + 16 - 1) / 16 * 16) = _
  omega

theorem padMem_nb_at {c : Nat} {m : MemoryState} (h : m.objects.size = c) (hb : m.nextBase ≤ 2 ^ 62) :
    (padMem c gapQ m).nextBase = m.nextBase + shD := by
  unfold padMem
  rw [nextBase_push_eq]
  have := MemoryState.nextBase_mod m
  have hq : m.nextBase + 2 ^ 62 < 2 ^ 64 := by omega
  simp only [padObj, h, true_and, gapQ, shD, hq, ite_true]
  rw [UInt64.toNat_ofNat_of_lt' (show m.nextBase < 2 ^ 64 by omega)]
  omega

/-- **A pad** keeps the state and separates the next cell. -/
theorem MSt.pad (h : MSt H L M) : MSt H L (padW M) ∧ Armed H (padW M) := by
  have hnb : ∀ c, (padMem c gapQ (M (some c))).nextBase = (M (some c)).nextBase ∨
      ((M (some c)).objects.size = c ∧ (M (some c)).nextBase = (M none).nextBase ∧
        (padMem c gapQ (M (some c))).nextBase = (M none).nextBase + shD) := by
    intro c
    by_cases hc : (M (some c)).objects.size = c
    · right
      have h1 : (M (some c)).nextBase = (M none).nextBase :=
        Classical.not_not.1 fun h0 => by have := h.idx c h0; omega
      exact ⟨hc, h1, by rw [padMem_nb_at hc (by rw [h1]; exact h.nbB), h1]⟩
    · exact .inl (padMem_nb_other hc)
  have hle : ∀ w, (M w).nextBase ≤ (padW M w).nextBase := by
    intro w
    cases w with
    | none => exact Nat.le_refl _
    | some c => rcases hnb c with h1 | ⟨-, h1, h2⟩ <;> simp only [padW] <;> omega
  have hsD : shD ≠ 0 := by decide
  refine ⟨⟨h.geo, h.sub, h.nd, ?_, ?_, h.nbB, ?_, ?_, ?_, h.past, h.lim0, h.lim, ?_⟩, ?_⟩
  · intro w
    cases w with
    | none => exact h.live none
    | some c =>
      have h1 := h.live (some c)
      unfold LiveIs at h1 ⊢
      simp only [padW, padMem, Array.toList_push, List.filter_append, h1]
      have : (padObj c gapQ (M (some c))).live = false := by unfold padObj; split <;> rfl
      simp [this]
  · intro w
    cases w with
    | none => exact .inl rfl
    | some c =>
      rcases hnb c with h1 | ⟨-, -, h1⟩
      · simp only [padW, h1]; exact h.nb (some c)
      · exact .inr h1
  · intro c hc
    simp only [padW] at hc ⊢
    have hs : (padMem c gapQ (M (some c))).objects.size = (M (some c)).objects.size + 1 := by
      simp [padMem]
    rcases hnb c with h1 | ⟨h1, -, -⟩
    · rw [h1] at hc; have := h.idx c hc; omega
    · omega
  · intro x hx w hw
    have h1 := h.shG x hx w hw
    have h2 := hle w
    rcases h.nb w with h3 | h3
    · exact absurd h3 h1
    · show (padW M w).nextBase ≠ (M none).nextBase
      simp only [shD] at h3; omega
  · intro c c'
    simp only [padW, padMem, Array.size_push, h.sz c c']
  · intro w a ha hlt
    have h1 := h.fresh w a (Nat.le_trans (hle w) ha) hlt
    cases w with
    | none => exact h1
    | some c => exact h1
  · generalize hN : (M (some 0)).objects.size = N
    have hN' : (M (some N)).objects.size = N := by rw [← hN]; exact h.sz _ _
    refine ⟨some N, ?_, fun x hx => ?_⟩
    · show (padMem N gapQ (M (some N))).nextBase ≠ (M none).nextBase
      rcases hnb N with h1 | ⟨-, -, h1⟩
      · have h2 : (M (some N)).nextBase = (M none).nextBase :=
          Classical.not_not.1 fun h0 => by have := h.idx N h0; omega
        rw [padMem_nb_at hN' (by rw [h2]; exact h.nbB), h2]; omega
      · rw [h1]; omega
    · cases hs : x.sh (some N) with
      | false => rfl
      | true => have := h.idx N (h.shG x hx _ hs); omega

/-- The object that an allocation of `n` bytes makes. -/
def nextObj (m : MemoryState) (n : Nat) (fr : Option Nat) : MemoryObject :=
  { base := UInt64.ofNat m.nextBase, size := n, live := true, frame := fr }

/-- The memories after an allocation of `n` bytes. -/
def pushW (M : W → MemoryState) (n : Nat) (fr : Option Nat) (w : W) : MemoryState :=
  { M w with objects := (M w).objects.push (nextObj (M w) n fr) }

/-- The new cell. -/
def newCell (M : W → MemoryState) (n : Nat) (fr : Option Nat) (y ex : Nat) : Cell :=
  { n := n, fr := fr, b := (M none).nextBase,
    sh := fun w => decide ((M w).nextBase ≠ (M none).nextBase), y := y, ex := ex }

theorem newCell_base (h : MSt H L M) (n : Nat) (fr : Option Nat) (y ex : Nat) (w : W) :
    (newCell M n fr y ex).base w = (M w).nextBase := by
  simp only [Cell.base, newCell]
  rcases h.nb w with h1 | h1
  · simp [h1]
  · have hD : shD ≠ 0 := by decide
    simp [h1, hD]

/-- An allocation fails in the world `none`, or succeeds in every world. -/
theorem MSt.alloc_cases (h : MSt H L M) (n : UInt64) (fr : Option Nat) :
    (M none).alloc n fr = .fail none ∨
      ((M none).nextBase + n.toNat + 1 ≤ 2 ^ 62 ∧
        ∀ w, (M w).alloc n fr = .ok (pushW M n.toNat fr w, ptrAt (M w).nextBase)) := by
  by_cases hf : (M none).nextBase + n.toNat + 1 ≤ 2 ^ 62
  · right
    refine ⟨hf, fun w => ?_⟩
    unfold MemoryState.alloc
    have hl : ¬ ((M w).nextBase + n.toNat + 1 > 2 ^ 64 ∨
        (M w).nextBase + n.toNat + 1 > (M w).heapLimit) := by
      have h1 := h.nb w
      simp only [shD] at h1
      cases w with
      | none => rw [h.lim0]; omega
      | some c => rw [h.lim c]; omega
    simp only [hl, ite_false]
    rfl
  · left
    unfold MemoryState.alloc
    have hl : (M none).nextBase + n.toNat + 1 > 2 ^ 64 ∨
        (M none).nextBase + n.toNat + 1 > (M none).heapLimit := by rw [h.lim0]; omega
    simp only [hl, ite_true]

/-- The object of an allocation of `n` bytes, `δ` bytes behind the next free address. -/
def nextObjD (m : MemoryState) (n : Nat) (fr : Option Nat) (δ : Nat) : MemoryObject :=
  { base := UInt64.ofNat (m.nextBase + δ), size := n, live := true, frame := fr }

/-- The memories after an allocation of `n` bytes, `δ` bytes behind the next free address. With `δ = 8` the
    object is one of the numbers (`Cell.num`). -/
def pushWD (M : W → MemoryState) (n : Nat) (fr : Option Nat) (δ : Nat) (w : W) : MemoryState :=
  { M w with objects := (M w).objects.push (nextObjD (M w) n fr δ) }

/-- The new cell, `δ` bytes behind the next free address. -/
def newCellD (M : W → MemoryState) (n : Nat) (fr : Option Nat) (δ y ex : Nat) : Cell :=
  { n := n, fr := fr, b := (M none).nextBase + δ,
    sh := fun w => decide ((M w).nextBase ≠ (M none).nextBase), y := y, ex := ex }

theorem newCellD_base (h : MSt H L M) (n : Nat) (fr : Option Nat) (δ y ex : Nat) (w : W) :
    (newCellD M n fr δ y ex).base w = (M w).nextBase + δ := by
  rw [← newCell_base h n fr y ex w]
  exact Nat.add_right_comm _ _ _

/-- **An allocation in all worlds makes one cell**, at the next free address or 8 bytes behind it. -/
theorem MSt.allocD (h : MSt H L M) (ha : Armed H M) {n : Nat} {δ : Nat} (hδ : δ = 0 ∨ δ = 8)
    (hN : δ = 8 → NumB.k ≠ none) (hn : (M none).nextBase + δ + n + 1 ≤ 2 ^ 62)
    (hn8 : n % 8 = 0) (fr : Option Nat) {y : Nat} (hy : y % 8 = 0) (ex : Nat) :
    MSt (newCellD M n fr δ y ex :: H) (L ++ [newCellD M n fr δ y ex]) (pushWD M n fr δ) := by
  have hbase := newCellD_base h n fr δ y ex
  generalize hc : newCellD M n fr δ y ex = c at hbase ⊢
  have hcb : c.b = (M none).nextBase + δ := by rw [← hc]; rfl
  have hcn : c.n = n := by rw [← hc]; rfl
  have hcy : c.y = y := by rw [← hc]; rfl
  have hcsh : ∀ w, c.sh w = true ↔ (M w).nextBase ≠ (M none).nextBase := by
    intro w; rw [← hc]; simp [newCellD]
  have hnlt : ∀ w, (M w).nextBase + δ < 2 ^ 64 := by
    intro w; have := h.nb w; have := h.nbB; simp only [shD] at *; omega
  have hpush : ∀ w, (pushWD M n fr δ w).nextBase =
      max (M w).nextBase (((M w).nextBase + δ + n + 1 + 16 - 1) / 16 * 16) := by
    intro w
    unfold pushWD
    rw [nextBase_push_eq]
    simp only [nextObjD]
    rw [UInt64.toNat_ofNat_of_lt' (hnlt w)]
  have hmod := fun w => MemoryState.nextBase_mod (M w)
  have hnotin : c ∉ H := by
    intro h0; have := h.past c h0; omega
  have harena := arena_nb (M none)
  obtain ⟨wa, hwa, hwa'⟩ := ha
  have hiff : ∀ w, (pushWD M n fr δ w).nextBase ≠ (pushWD M n fr δ none).nextBase ↔
      (M w).nextBase ≠ (M none).nextBase := by
    intro w
    have h1 := h.nb w; have h2 := hmod w; have h3 := hmod none
    simp only [hpush, shD] at *
    omega
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · simp only [gapQ]; omega
      · exact h.geo.bound x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · exact h.geo.pos x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · cases hs : x.sh none with
        | false => rfl
        | true => exact absurd rfl ((hcsh none).1 hs)
      · exact h.geo.sh0 x hx
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨wa, (hcsh wa).2 hwa⟩
      · exact h.geo.shft x hx
    · intro x hx x' hx' hne
      rcases List.mem_cons.1 hx with e | hx1 <;> rcases List.mem_cons.1 hx' with e' | hx1'
      · exact absurd (e.trans e'.symm) hne
      · exact ⟨wa, by rw [e, (hcsh wa).2 hwa, hwa' x' hx1']; simp⟩
      · exact ⟨wa, by rw [e', (hcsh wa).2 hwa, hwa' x hx1]; simp⟩
      · exact h.geo.sep x hx1 x' hx1' hne
    · intro x hx x' hx' hne
      rcases List.mem_cons.1 hx with e | hx1 <;> rcases List.mem_cons.1 hx' with e' | hx1'
      · exact absurd (e.trans e'.symm) hne
      · right; rw [e, hcb]; exact Nat.lt_of_lt_of_le (h.past x' hx1') (Nat.le_add_right _ _)
      · left; rw [e', hcb]; exact Nat.lt_of_lt_of_le (h.past x hx1) (Nat.le_add_right _ _)
      · exact h.geo.disj x hx1 x' hx1' hne
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by rw [hcb]; have := hmod none; omega, by rw [hcy]; exact hy, by rw [hcn]; exact hn8⟩
      · exact h.geo.al x hx
    · intro hk x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · refine Cell.num_false ?_
        rw [hcb]; have := hmod none
        rcases hδ with rfl | rfl
        · omega
        · exact absurd hk (hN rfl)
      · exact h.geo.old hk x hx
  · intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact List.mem_cons_of_mem _ (h.sub x hx)
    · simp only [List.mem_singleton] at hx; subst hx; exact List.mem_cons_self
  · refine List.nodup_append.2 ⟨h.nd, by simp, ?_⟩
    intro x hx x' hx' he
    simp only [List.mem_singleton] at hx'
    exact hnotin (hx' ▸ he ▸ h.sub x hx)
  · intro w
    have h1 := h.live w
    unfold LiveIs at h1 ⊢
    simp only [pushWD, Array.toList_push, List.filter_append, h1, List.map_append]
    congr 1
    simp only [nextObjD, List.filter_cons, ite_true, List.filter_nil, List.map_cons, List.map_nil,
      Cell.obj, hbase, hcn]
    rw [← hc]; rfl
  · intro w
    have h1 := h.nb w; have h2 := hmod w; have h3 := hmod none
    simp only [hpush, shD] at *
    omega
  · rw [hpush]; have := hmod none; omega
  · intro i hi
    have := h.idx i ((hiff _).1 hi)
    simp only [pushWD, Array.size_push]; omega
  · intro x hx w hw
    rw [hiff]
    rcases List.mem_cons.1 hx with rfl | hx
    · exact (hcsh w).1 hw
    · exact h.shG x hx w hw
  · intro i j; simp only [pushWD, Array.size_push, h.sz i j]
  · intro x hx
    rw [hpush]
    rcases List.mem_cons.1 hx with rfl | hx
    · omega
    · have := h.past x hx; omega
  · exact h.lim0
  · exact h.lim
  · intro w a ha hlt
    rw [hpush] at ha
    exact h.fresh w a (by omega) hlt

/-- **An allocation in all worlds makes one cell.** -/
theorem MSt.alloc (h : MSt H L M) (ha : Armed H M) {n : Nat} (hn : (M none).nextBase + n + 1 ≤ 2 ^ 62)
    (hn8 : n % 8 = 0) (fr : Option Nat) {y : Nat} (hy : y % 8 = 0) (ex : Nat) :
    MSt (newCell M n fr y ex :: H) (L ++ [newCell M n fr y ex]) (pushW M n fr) :=
  h.allocD ha (δ := 0) (.inl rfl) (fun h => by cases h) hn hn8 fr hy ex

/-- **Fewer live objects**: the bytes, bases and sizes stay and the live objects are the cells of a
    sublist. -/
theorem MSt.kill (h : MSt H L M) {M' : W → MemoryState} {L' : List Cell} (hsub : L'.Sublist L)
    (hlive : ∀ w, LiveIs L' w (M' w))
    (hbytes : ∀ w, (M' w).bytes = (M w).bytes) (hlim : ∀ w, (M' w).heapLimit = (M w).heapLimit)
    (hsize : ∀ w, (M' w).objects.size = (M w).objects.size)
    (hnb : ∀ w, (M' w).nextBase = (M w).nextBase) : MSt H L' M' := by
  refine ⟨h.geo, fun c hc => h.sub c (hsub.subset hc), h.nd.sublist hsub, hlive, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_⟩
  · intro w; rw [hnb, hnb]; exact h.nb w
  · rw [hnb]; exact h.nbB
  · intro c hc; rw [hnb, hnb] at hc; rw [hsize]; exact h.idx c hc
  · intro x hx w hw; rw [hnb, hnb]; exact h.shG x hx w hw
  · intro c c'; rw [hsize, hsize]; exact h.sz c c'
  · intro x hx; rw [hnb]; exact h.past x hx
  · rw [hlim]; exact h.lim0
  · intro c; rw [hlim]; exact h.lim c
  · intro w a ha hlt
    rw [hnb] at ha
    have := h.fresh w a ha hlt
    unfold MemoryState.byte at this ⊢
    rw [hbytes]; exact this

/-- **A write inside the cells** of all worlds keeps the state. -/
theorem MSt.write (h : MSt H L M) {M' : W → MemoryState} {c : Cell} (hc : c ∈ L) {off k : Nat}
    (hk : off + k ≤ c.n) (hs : ∀ w, SameOutside (M w) (M' w) (c.base w + off) k)
    (hlim : ∀ w, (M' w).heapLimit = (M w).heapLimit) : MSt H L M' := by
  have hnb : ∀ w, (M' w).nextBase = (M w).nextBase := by
    intro w; rw [nextBase_eq, nextBase_eq, (hs w).objects]
  refine ⟨h.geo, h.sub, h.nd, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w; unfold LiveIs; rw [(hs w).objects]; exact h.live w
  · intro w; rw [hnb, hnb]; exact h.nb w
  · rw [hnb]; exact h.nbB
  · intro i hi; rw [hnb, hnb] at hi; rw [(hs _).objects]; exact h.idx i hi
  · intro x hx w hw; rw [hnb, hnb]; exact h.shG x hx w hw
  · intro i j; rw [(hs _).objects, (hs _).objects]; exact h.sz i j
  · intro x hx; rw [hnb]; exact h.past x hx
  · rw [hlim]; exact h.lim0
  · intro i; rw [hlim]; exact h.lim i
  · intro w a ha hlt
    rw [hnb] at ha
    rw [(hs w).bytes a hlt ?_]
    · exact h.fresh w a ha hlt
    · have h1 := h.past c (h.sub c hc)
      have h2 : c.base w + c.n < (M w).nextBase := by
        cases hsh : c.sh w with
        | false =>
          have := h.nb w
          simp only [Cell.base, hsh, Bool.false_eq_true, ite_false]; omega
        | true =>
          have h3 := h.shG c (h.sub c hc) w hsh
          have := h.nb w
          simp only [Cell.base, hsh, ite_true]; omega
      omega

/-- The cells are accessible in the worlds. -/
theorem MSt.liveHolds (h : MSt H L M) {c : Cell} (hc : c ∈ L) (w : W) :
    LiveHolds (M w) (c.base w) c.n ∧ 0 < c.base w ∧ c.base w + c.n < 2 ^ 64 := by
  have h1 := Cell.base_lt h.geo (h.sub c hc) w
  have h2 := h.geo.pos c (h.sub c hc)
  have : c.obj w ∈ (M w).objects.toList.filter (·.live) := by
    have := h.live w; unfold LiveIs at this
    rw [this]; exact List.mem_map_of_mem hc
  have h3 := (List.mem_filter.1 this).1
  have h4 : (c.obj w).base.toNat = c.base w :=
    UInt64.toNat_ofNat_of_lt' (show c.base w < 2 ^ 64 by omega)
  refine ⟨⟨c.obj w, Array.mem_toList_iff.1 h3, rfl, by omega, ?_, ?_⟩, ?_, h1⟩
  · rw [h4]; exact Nat.le_refl _
  · rw [h4]; exact h1
  · simp only [Cell.base]; omega

/-- Two cells do not overlap in any world. -/
theorem base_disj (hG : Geo H) {c c' : Cell} (hc : c ∈ H) (hc' : c' ∈ H) (hne : c ≠ c') (w : W) :
    c.base w + c.n < c'.base w ∨ c'.base w + c'.n < c.base w := by
  have h1 := hG.disj c hc c' hc' hne
  have h2 := hG.bound c hc
  have h3 := hG.bound c' hc'
  simp only [Cell.base, gapQ, shD] at *
  cases c.sh w <;> cases c'.sh w <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

end PureVeir.Proof.Arena
