module

public import PureVeir.Proof.Arena.Events
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Freeing a cell in all worlds and in the arena

* `pgFree_hit`: a call of the model's `pg_free` that succeeds in a world frees a heap cell.
* `pgFree_cell`: the model's `pg_free` of a heap cell succeeds, and the live objects are the other cells.
* `MR.free`: with the runtime's `raFree` in the arena the relation holds without the cell.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {lo hi : Nat} {Comp : ByteArray → Prop} {H L : List Cell} {M M' : W → MemoryState}
  {m m' : MemoryState} {pd : Option Cell} {T : MTy → TypeAttr}

/-- The first argument is no address that is not a multiple of 16. -/
def al16 (a : Array RuntimeValue) : Bool := match a.toList with
  | .addr (.val p) :: _ => p.address.toNat % 16 == 0
  | _ => true

/-- **The worlds' `pg_free`.** Without number objects it is the model's function. With them it has undefined behaviour
    at an address that is not a multiple of 16, that is, at a number cell: numbers are freed by `pg_free_big`. -/
def wFree [NumB] : AllocFn := fun a m => match NumB.k with
  | none => pgFreeModel a m
  | some _ => if al16 a then pgFreeModel a m else .ub none

/-- The test of `pgFreeModel`. -/
def freeP (p : Pointer) (o : MemoryObject) : Bool :=
  o.base == p.address && o.frame.isNone && o.live && decide (0 < o.size)

/-- The memory after the object `i` is killed. -/
def killAt (m : MemoryState) (i : Nat) : MemoryState :=
  { m with objects := m.objects.modify i fun o => { o with live := false } }

theorem pgFree_eq (m : MemoryState) (p : Pointer) :
    pgFreeModel #[.addr (.val p)] m = match m.objects.findIdx? (freeP p) with
      | some i => .ok (killAt m i, #[.addr (.val p)])
      | none => .fail none := rfl

variable [NumB]

/-- **A free that succeeds frees a heap cell.** -/
theorem pgFree_hit (h : MSt H L M) {w : W} {p : Pointer} {r : MemoryState × Array RuntimeValue}
    (hr : pgFreeModel #[.addr (.val p)] (M w) = .ok r) :
    ∃ c ∈ L, c.fr = none ∧ 0 < c.n ∧ c.base w = p.address.toNat := by
  rw [pgFree_eq] at hr
  cases hi : (M w).objects.findIdx? (freeP p) with
  | none => rw [hi] at hr; cases hr
  | some i =>
    obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    simp only [freeP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
    have h3 : (M w).objects[i] ∈ L.map (·.obj w) := by
      have := h.live w; unfold LiveIs at this
      rw [← this]
      exact List.mem_filter.2 ⟨Array.mem_toList_iff.2 (Array.getElem_mem h1), h2.1.2⟩
    obtain ⟨c, hc, he⟩ := List.mem_map.1 h3
    refine ⟨c, hc, ?_, ?_, ?_⟩
    · have := h2.1.1.2; rw [← he] at this; simpa [Cell.obj] using this
    · have := h2.2; rw [← he] at this; exact this
    · have := h2.1.1.1
      rw [← he] at this
      rw [← this]
      have hlt := Cell.base_lt h.geo (h.sub c hc) w
      exact (UInt64.toNat_ofNat_of_lt' (show c.base w < 2 ^ 64 by omega)).symm

theorem filter_live_kill : ∀ (l : List MemoryObject) (i : Nat) (hi : i < l.length), l[i].live = true →
    ∃ A B, l.filter (·.live) = A ++ l[i] :: B ∧
      (l.modify i fun o => { o with live := false }).filter (·.live) = A ++ B
  | [], i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | o :: l, 0, _, h => by
    refine ⟨[], l.filter (·.live), ?_, ?_⟩
    · simp only [List.getElem_cons_zero] at h ⊢; simp [h]
    · simp
  | o :: l, i + 1, hi, h => by
    simp only [List.getElem_cons_succ] at h ⊢
    obtain ⟨A, B, h1, h2⟩ := filter_live_kill l i (by simpa using hi) h
    cases ho : o.live with
    | true => exact ⟨o :: A, B, by simp [ho, h1], by simp [ho, h2]⟩
    | false => exact ⟨A, B, by simp [ho, h1], by simp [ho, h2]⟩

theorem nodup_split {α : Type} {c : α} : ∀ {A B A' B' : List α}, (A ++ c :: B).Nodup →
    A ++ c :: B = A' ++ c :: B' → A = A' ∧ B = B'
  | [], B, [], B', _, h => by simpa using h
  | [], B, a :: A', B', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | a :: A, B, [], B', hn, h => by
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp at hn
  | a :: A, B, a' :: A', B', hn, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h1, h2⟩ := nodup_split (List.nodup_cons.1 hn).2 h
    exact ⟨by rw [h1], h2⟩

/-- **The model's free of a heap cell.** -/
theorem pgFree_cell (h : MSt H (L1 ++ c :: L2) M) (hf : c.fr = none) (hn : 0 < c.n) (w : W) :
    ∃ i, pgFreeModel #[.addr (.val (ptrAt (c.base w)))] (M w) =
        .ok (killAt (M w) i, #[.addr (.val (ptrAt (c.base w)))]) ∧
      LiveIs (L1 ++ L2) w (killAt (M w) i) := by
  have hcL : c ∈ L1 ++ c :: L2 := by simp
  have hlt := Cell.base_lt h.geo (h.sub c hcL) w
  have hl := h.live w
  unfold LiveIs at hl
  have hex : ∃ i, (M w).objects.findIdx? (freeP (ptrAt (c.base w))) = some i := by
    cases hi : (M w).objects.findIdx? (freeP (ptrAt (c.base w))) with
    | some i => exact ⟨i, rfl⟩
    | none =>
      exfalso
      rw [Array.findIdx?_eq_none_iff] at hi
      have h1 : c.obj w ∈ (M w).objects.toList.filter (·.live) := by
        rw [hl]; exact List.mem_map_of_mem hcL
      have := hi _ (Array.mem_toList_iff.1 (List.mem_filter.1 h1).1)
      simp [freeP, Cell.obj, ptrAt, hf, hn] at this
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, by rw [pgFree_eq, hi], ?_⟩
  obtain ⟨h1, h2, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
  simp only [freeP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  obtain ⟨A, B, h3, h4⟩ := filter_live_kill (M w).objects.toList i (by simpa using h1) (by simpa using h2.1.2)
  rw [hl] at h3
  obtain ⟨A', B0, h5, h6, h7⟩ := List.map_eq_append_iff.1 h3
  obtain ⟨c', B', rfl, h8, h9⟩ := List.map_eq_cons_iff.1 h7
  have hc' : c' = c := by
    refine Classical.not_not.1 fun hne => ?_
    have hc'L : c' ∈ L1 ++ c :: L2 := by rw [h5]; simp
    have hlt' := Cell.base_lt h.geo (h.sub c' hc'L) w
    have hb : c'.base w = c.base w := by
      have := h2.1.1.1
      rw [Array.getElem_toList] at h8
      rw [← h8] at this
      exact UInt64.ofNat_inj_of_lt (by omega) (by omega) this
    have := base_disj h.geo (h.sub c' hc'L) (h.sub c hcL) hne w
    omega
  subst hc'
  obtain ⟨rfl, rfl⟩ := nodup_split h.nd h5
  unfold LiveIs killAt
  rw [Array.toList_modify, h4, ← h6, ← h9, List.map_append]

theorem killAt_base (m : MemoryState) (i j : Nat) :
    (killAt m i).objects[j]?.map (·.base) = m.objects[j]?.map (·.base) := by
  simp only [killAt, Array.getElem?_modify]
  split
  · cases m.objects[j]? <;> rfl
  · rfl

theorem killAt_nb (m : MemoryState) (i : Nat) : (killAt m i).nextBase = m.nextBase := by
  apply nextBase_congr
  simp only [killAt, Array.toList_modify]
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_modify]
  split <;> cases m.objects.toList[j]? <;> rfl

/-- The size field of a complete header, in the arena. -/
theorem HdrOK.sizeA (h0 : CleanW M m c 0) (hh : HdrOK Comp M m c) (hN : c.num = false)
    (hold : HeapHolds m (c.y + 4) 2) : ∃ s, 0 < s ∧ s ≤ c.n ∧ s < 65536 ∧ ScalarAt m (c.y + 4) 2 s := by
  obtain ⟨s, h1, h2, h3, h4⟩ := hh.size hN
  refine ⟨s, h1, h2, h3, by omega, by simpa using hold, fun i hi => ?_⟩
  have hi2 : i < 2 := by simpa using hi
  obtain ⟨x, hx, hx'⟩ := h0 (4 + i) (by omega)
  have e : x = ⟨UInt8.ofNat (s / 2 ^ (8 * i)), 0⟩ := by
    rw [← hx none, ← h4 i hi2 none]; congr 2; omega
  have := hx' (by rw [e])
  rw [leBytes_getElem, ← e, ← this]
  congr 2; omega

/-- **Free**: in all worlds the model's function, in the arena the runtime's. -/
theorem MR.free (hTp : ∃ pa, (T .ptr).val = .llvmPointerType pa)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (h : MR lo hi Comp H (L1 ++ c :: L2) M m none) (hf : c.fr = none) (hN : c.num = false) :
    ∃ M' m', (∀ w, pgFreeModel #[.addr (.val (ptrAt (c.base w)))] (M w) =
        .ok (M' w, #[.addr (.val (ptrAt (c.base w)))])) ∧
      raFree T #[.addr (.val (ptrAt c.y))] m = .ok (m', #[.addr (.val (ptrAt c.y))]) ∧
      MR lo hi Comp H (L1 ++ L2) M' m' none := by
  have hcL : c ∈ L1 ++ c :: L2 := by simp
  have hsm := h.small c hcL hf
  have hsz' := hsm.2 hN
  have hsm8 := hsm.1
  have haf : c.af = none := Cell.af_none.2 ⟨hf, hN⟩
  have hhold : HeapHolds m (c.y + 4) 2 := by
    obtain ⟨p, B, F, har⟩ := h.ar
    have h1 := har.heap_in hcL haf
    have h2 := har.cells c hcL haf
    have h3 := har.le
    exact har.arena.sub (by omega) (by omega)
  obtain ⟨s, hs0, hsn, hs6, hsz⟩ := (h.hd c hcL hf (by simp)).sizeA (h.w0 c hcL hf) hN hhold
  obtain ⟨m', hr, har, ho, hg, hd, hb⟩ :=
    raFree_spec hTp hT16 h.ar haf hs0 hsn (by omega) hsm.1 hsz
  have hsub : (L1 ++ L2).Sublist (L1 ++ c :: L2) :=
    List.Sublist.append (List.Sublist.refl _) (List.sublist_cons_self _ _)
  have hfree := pgFree_cell h.st hf (by omega)
  refine ⟨fun w => killAt (M w) (Classical.choose (hfree w)), m',
    fun w => (Classical.choose_spec (hfree w)).1, hr, ?_⟩
  refine h.shrink hsub (h.st.kill hsub (fun w => (Classical.choose_spec (hfree w)).2) (fun w => rfl)
    (fun w => rfl) (fun w => by simp [killAt]) fun w => killAt_nb _ _) (fun w => rfl) (fun w => rfl)
    (fun w i => killAt_base _ _ _) har (fun w => by rw [hd]; exact h.dep w) hg (fun i _ => by rw [ho]) ?_
  intro d hdL k hk
  have hdL' := hsub.subset hdL
  have hne : d ≠ c := by
    intro e; subst e
    have := h.st.nd
    rw [List.nodup_append] at this
    rcases List.mem_append.1 hdL with h1 | h1
    · exact this.2.2 d h1 d (by simp) rfl
    · exact (List.nodup_cons.1 this.2.1).1 h1
  refine hb _ ?_ ?_ ?_
  · have := (h.acc hdL').posy.2; omega
  · have := h.ar.disj hdL' hcL hne; omega
  · have := h.ar.cell_state hdL'; omega

end PureVeir.Proof.Arena
