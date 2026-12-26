module

public import PureVeir.Proof.Arena.Knot
public import PureVeir.Proof.Arena.Gap.Pad
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The start of the runs, and what "all memory freed" says

`ArStart lo hi m`: the memory `m` at the start of a run with the allocator of the arena: the arena
`[lo, hi)` and the allocator's state are live objects, `ptr = lo`, `end = hi`, every free list is empty.
The worlds start from `modelMem lim m`: the symbols of `m`, no live object, no bytes. `mr_start`: the
relation holds. `ArFreed lo hi m`: **every block of the used region is on a free list**.
`run_arena`: a run of a function without parameters that returns an address, from the start: if the model run
does not fail and no world has undefined behaviour, the arena run fails or returns the value of the model run;
if moreover no heap object of the model is live at the end, every block is on a free list.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof.RcMain

/-- **The start memory of a run with the arena.** -/
structure ArStart (lo hi : Nat) (m : MemoryState) : Prop where
  al : lo % 8 = 0
  lo0 : 0 < lo
  le : lo ≤ hi
  arena : HeapHolds m lo (hi - lo)
  state : HeapHolds m allocState stLen
  sep : hi ≤ allocState ∨ allocState + stLen ≤ lo
  top : hi + 2 ^ 16 ≤ 2 ^ 64
  ptr : WordAt m allocState lo
  lim : WordAt m (allocState + 8) hi
  slots : ∀ k, k < allocClasses → WordAt m (freeSlot k) 0
  /-- No object belongs to a frame. -/
  noframe : ∀ o ∈ m.objects, o.frame = none
  /-- The model run needs addresses behind the objects of the start. -/
  nb : m.nextBase ≤ 2 ^ 62
  inv : HeapInv m
  glob : GlobalsOK m

/-- **All memory freed**: the used region `[lo, p)` is tiled by the blocks `B`, and the blocks are the nodes
    `F` (class, address, length) of the free lists: the list of the class `k`, from its head in the
    allocator's state, has exactly the nodes of class `k` and ends with 0.

    The length of a node is bounded from below only (`8 * x.1 ≤ x.2.2`): the block has at least the bytes that
    the allocator will give out again. A block that is longer than its class is not excluded, so `ArFreed`
    does not say that every byte of `[lo, p)` can be given out again. An equality needs that the size field of
    a header is the size of its cell, which the check `arOK` does not see at a header that is replaced in
    place. -/
def ArFreed (lo hi : Nat) (m : MemoryState) : Prop :=
  ∃ (p : Nat) (B : List (Nat × Nat)) (F : List Node), p ≤ hi ∧ WordAt m allocState p ∧ Tiles lo B p ∧
    B.Perm (F.map (·.2)) ∧ (∀ x ∈ F, 0 < x.1 ∧ 8 * x.1 ≤ x.2.2 ∧ x.1 < allocClasses) ∧
    ∀ k, k < allocClasses → ∃ a, WordAt m (freeSlot k) a ∧ Linked m a ((F.filter (·.1 = k)).map (·.2))

/-- The start memory of a world. -/
def startW (m : MemoryState) : W → MemoryState
  | none => modelMem (2 ^ 62) m
  | some _ => modelMem (2 ^ 64) m

section
variable {m : MemoryState} {l lo hi : Nat}

theorem modelMem_get {i : Nat} : (modelMem l m).objects[i]? =
    m.objects[i]?.map fun o => { o with live := false } := by
  simp only [modelMem, Array.getElem?_map]

theorem modelMem_nb : (modelMem l m).nextBase = m.nextBase := by
  rw [nextBase_eq, nextBase_eq]
  simp only [modelMem, Array.toList_map, List.foldl_map]

theorem modelMem_dead {o : MemoryObject} (ho : o ∈ (modelMem l m).objects) : o.live = false := by
  simp only [modelMem, Array.mem_map] at ho
  obtain ⟨o', -, rfl⟩ := ho; rfl

theorem modelMem_inv (h : HeapInv m) : HeapInv (modelMem l m) := by
  refine ⟨fun s i hi => ?_, fun o ho => ?_⟩
  · have := h.1 s i hi
    simpa [modelMem] using this
  · simp only [modelMem, Array.mem_map] at ho
    obtain ⟨o', ho', rfl⟩ := ho
    exact h.2 o' ho'

theorem modelMem_glob (h : GlobalsOK m) : GlobalsOK (modelMem l m) := by
  refine ⟨fun s i hi => ?_, fun s i o s' i' o' h1 h2 h3 h4 h5 => ?_⟩
  · obtain ⟨o, ho, hf⟩ := h.1 s i hi
    exact ⟨{ o with live := false }, by rw [modelMem_get, ho]; rfl, hf⟩
  · rw [modelMem_get] at h2 h4
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h2
    obtain ⟨x', hx', rfl⟩ := Option.map_eq_some_iff.1 h4
    exact h.2 s i x s' i' x' h1 hx h3 hx' h5

theorem startW_cases (w : W) : ∃ l, startW m w = modelMem l m := by
  cases w <;> exact ⟨_, rfl⟩

/-- **The relation holds at the start**, without cells; number objects are the objects of the run. -/
theorem mr_startK [NumB] {Comp : ByteArray → Bool} (h : ArStart lo hi m)
    (hN : ∀ K, NumB.k = some K → K = m.objects.size) : MS lo hi Comp [] [] (startW m) m := by
  have hnb : ∀ w, (startW m w).nextBase = m.nextBase := fun w => by
    obtain ⟨l, hl⟩ := startW_cases (m := m) w; rw [hl, modelMem_nb]
  refine ⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ c hc => absurd hc List.not_mem_nil⟩, ?_, List.nodup_nil, fun w => ?_, fun w => .inl ?_, ?_, fun c hc => ?_,
    ?_, fun c c' => rfl, ?_, rfl, fun _ => rfl, fun w a _ _ => ?_⟩, ?_, fun w => ?_, fun w => ?_, fun w s i hi => ?_,
    ?_, ?_, ?_, ?_, ?_⟩, fun s q hq => globalAt_of_globalsOK h.glob hq⟩
  all_goals first | (intro c hc; exact absurd hc List.not_mem_nil) | skip
  · obtain ⟨l, hl⟩ := startW_cases (m := m) w
    rw [hl]
    show List.filter _ _ = []
    rw [List.filter_eq_nil_iff]
    intro o ho
    rw [modelMem_dead (Array.mem_toList_iff.1 ho)]
    exact Bool.false_ne_true
  · rw [hnb, hnb]
  · rw [hnb]; exact h.nb
  · rw [hnb, hnb] at hc; exact absurd rfl hc
  · obtain ⟨l, hl⟩ := startW_cases (m := m) w
    rw [hl]
    simp [MemoryState.byte, modelMem]
  · refine ⟨lo, [], [], h.al, h.lo0, h.arena, h.state, h.sep, h.top, h.ptr, h.lim, h.le, rfl, ?_, ?_,
      fun k hk => ⟨0, h.slots k hk, rfl⟩, ?_, ?_, ?_, fun K hK => ⟨Nat.le_of_eq (hN K hK), fun i o ho hi => by
        have h1 := (Array.getElem?_eq_some_iff.mp ho).1
        have h2 := hN K hK
        omega, fun c hc => absurd hc List.not_mem_nil⟩⟩
    · exact List.Perm.refl _
    all_goals intro c hc; exact absurd hc List.not_mem_nil
  · obtain ⟨l, hl⟩ := startW_cases (m := m) w; rw [hl]; rfl
  · obtain ⟨l, hl⟩ := startW_cases (m := m) w; rw [hl]; rfl
  · obtain ⟨l, hl⟩ := startW_cases (m := m) w
    have h1 := h.inv.1 s i hi
    rw [hl]
    refine ⟨h1, by simpa [modelMem] using h1, ?_⟩
    rw [modelMem_get, Option.map_map]; rfl

/-- **The relation holds at the start**, without cells. -/
theorem mr_start {Comp : ByteArray → Bool} (h : ArStart lo hi m) : MS lo hi Comp [] [] (startW m) m :=
  mr_startK h fun K hK => by cases hK

theorem ArInv.freed {L : List Cell} (h : ArInv lo hi L m) (hL : ∀ c ∈ L, c.fr ≠ none) : ArFreed lo hi m := by
  obtain ⟨p, B, F, h⟩ := h
  exact ⟨p, B, F, h.le, h.ptr, h.tiles, h.all_free fun c hc h => hL c hc (Cell.af_none.1 h).1, h.node, h.slots⟩

end

variable {T : MTy → TypeAttr}

/-- The model's answer is an address that is no base of a heap cell (an odd address). -/
theorem HV.odd {H : List Cell} {M : W → MemoryState} {L : List Cell} (hg : MSt H L M) {v : W → RuntimeValue}
    {u : RuntimeValue} (h : HV H v u) {j : Nat} (hj : 2 * j + 1 < 2 ^ 64)
    (hv : v none = .addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩)) :
    u = .addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩) := by
  rcases h with ⟨x, y, h1, h2, h3⟩ | ⟨c, hc, -, h1, -⟩
  · rw [h1] at hv; cases hv
    rcases h3 with h3 | rfl
    · cases h3
    · exact h2
  · rw [h1] at hv
    have hb := hg.geo.bound c hc
    have ha := (hg.geo.al c hc).1
    have h0 : c.base none = c.b := Cell.base_none hg.geo hc
    rw [h0] at hv
    injection hv with hv
    injection hv with hv
    have h4 := congrArg (fun p : Pointer => p.address.toNat) hv
    simp only [ptrAt] at h4
    unfold gapQ at hb
    rw [UInt64.toNat_ofNat_of_lt' (show c.b < 2 ^ 64 by omega),
      UInt64.toNat_ofNat_of_lt' (show 2 * j + 1 < 2 ^ 64 from hj)] at h4
    omega

/-- **The run theorem for one function.** -/
theorem run_arena [OvfRt] {t : List (ByteArray × MFunc)} {C : List ByteArray} {fi fuel n lo hi : Nat} (hT : TyOK T)
    (hs : arTable C (rtTab t) = true) (hC : compsOK C t = true) {f : ByteArray}
    (hf : sigOf (rtTab t) f = some ([], .ptr)) (hfC : f ∉ C) (h1 : f ≠ sym "pg_alloc") (h2 : f ≠ sym "pg_free")
    {m : MemoryState} (h : ArStart lo hi m) {j : Nat} (hj : 2 * j + 1 < 2 ^ 64)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) ≠ .fail e)
    (hm : OkOrFail (@knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m)) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩)] ∧
      ∀ o ∈ r.1.objects, o.frame = none → o.live = false)
    (hub : ∀ c e, knotW T fi (fueled fuel t) n (some c) f #[] (modelMem (2 ^ 64) m) ≠ .ub e) :
    OkOrFail (knotA T fi (fueled fuel t) n f #[] m) fun r =>
      r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩)] ∧ ArFreed lo hi r.1 := by
  have hO := knot_sound (lo := lo) (hi := hi) (fi := fi) hT hs hC fuel n
  have hc : decide (f ∈ C) = false := by simpa using hfC
  have hk : knotW T fi (fueled fuel t) n none = @knotRC OvfRt.model T fi (fueled fuel t) n := @knotG_model T fi OvfRt.model _ n
  rcases hO.fn f [] .ptr hf hc h1 h2 [] [] _ m (mr_start h) (fun _ => []) [] .nil with
    ⟨e, he⟩ | ⟨e, he⟩ | ⟨w, e, he⟩ | ⟨a, b, ha, hb, hP⟩
  · exact .inl ⟨e, he⟩
  · exact absurd (by rw [← hk]; exact he) (hnf e)
  · cases w with
    | none =>
      have he' : @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) = .ub e := by rw [← hk]; exact he
      rw [he'] at hm
      rcases hm with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    | some c => exact absurd he (hub c e)
  · obtain ⟨H', L', M', m', v, u, -, hMS, -, -, h3, h4, h5⟩ := hP
    have ha0 : @knotRC OvfRt.model T fi (fueled fuel t) n f #[] (modelMem (2 ^ 62) m) = .ok (a none) := by
      rw [← hk]; exact ha none
    rw [ha0] at hm
    rcases hm with ⟨_, h⟩ | ⟨r, hr, hr2, hd⟩
    · cases h
    cases hr
    rw [h3 none] at hr2 hd
    refine .inr ⟨b, hb, ?_, ?_⟩
    · rw [h4]
      have hv : v none = .addr (.val ⟨UInt64.ofNat (2 * j + 1)⟩) := by
        have := congrArg (fun a : Array RuntimeValue => a[0]?) hr2
        simpa using this
      rw [HV.odd hMS.mr.st h5 hj hv]
    · rw [h4]
      refine hMS.mr.ar.freed fun c hc hfr => ?_
      have hl := hMS.mr.st.live none
      have hmem : c.obj none ∈ (M' none).objects.toList.filter (·.live) := by
        rw [hl]; exact List.mem_map_of_mem hc
      obtain ⟨h6, h7⟩ := List.mem_filter.1 hmem
      have := hd (c.obj none) (Array.mem_toList_iff.1 h6) hfr
      rw [this] at h7; cases h7

end PureVeir.Proof.Arena
