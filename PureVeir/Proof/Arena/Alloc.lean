module

public import PureVeir.Proof.Arena.Inv
public import PureVeir.Proof.Arena.PtrLoad
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Byte.Basic

/-!
# The runtime's allocator and free function on the arena

* `raAlloc_spec`: on a memory with `ArInv`, `raAlloc T slowFail` fails or returns a block that overlaps no
  cell, writes only the allocator's state, and keeps `ArInv` with the new heap cell.
* `raFree_spec`: `raFree T` of a heap cell whose header has a size field between `1` and the size of the
  cell returns, writes only the first word of the cell and the allocator's state, and keeps `ArInv`
  without the cell.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

variable {T : MTy → TypeAttr} {m m' : MemoryState}

/-! ## Words -/

theorem ptrFromInt_nat (m : MemoryState) (a : Nat) :
    m.ptrFromInt (.val (BitVec.ofInt 64 (a : Int))) = .val (ptrAt a) := by
  simp only [MemoryState.ptrFromInt, MemoryState.decode, ptrAt]
  congr 2

theorem sameOutside_ptr {a : Nat} {q : LLVM.Ptr} (hs : m.llvmStore (ptrAt a) (.addr q) = .ok m')
    (ha : a + 8 ≤ 2 ^ 64) : SameOutside m m' a 8 := by
  obtain ⟨h1, h2, -, -⟩ := MemoryState.llvmStore_objects hs
  have e : (ptrAt a).address.toNat = a := ptrAt_address (by omega)
  exact ⟨h1, h2, fun b hb hd => llvmStore_byte_other hs hb (by rw [e]; exact ha) (by rw [e]; exact hd)⟩

theorem wordAt_store {a q : Nat} (hq : q < 2 ^ 64) (hh : HeapHolds m a 8)
    (hs : m.llvmStore (ptrAt a) (.addr (.val (ptrAt q))) = .ok m') : WordAt m' a q := by
  refine ⟨by simpa using hq, ?_, fun i hi => ?_⟩
  · rw [leBytes_length]; exact HeapHolds.of_llvmStore hs hh
  · rw [leBytes_getElem, ← ptrAt_add', llvmStore_ptr_bytes hs (by simpa using hi), ptrAt_address hq]

theorem word_hold {a q : Nat} (h : WordAt m a q) : HeapHolds m a 8 := by
  have := h.2.1; rwa [leBytes_length] at this

theorem word_lt {a q : Nat} (h : WordAt m a q) : q < 2 ^ 64 := by simpa using h.1

theorem load_word (hTp : ∃ pa, (T .ptr).val = .llvmPointerType pa) {a q : Nat} (h : WordAt m a q)
    (ha : 0 < a) : m.llvmLoad (ptrAt a) (T .ptr) = .ok (.addr (.val (ptrAt q))) := by
  obtain ⟨pa, hTp⟩ := hTp
  exact llvmLoad_ptr_of_wordAt h (by omega) hTp

theorem store_word {a : Nat} (hh : HeapHolds m a 8) (ha : 0 < a) (q : Nat) :
    ∃ m', m.llvmStore (ptrAt a) (.addr (.val (ptrAt q))) = .ok m' :=
  llvmStore_ptr_ok (LiveHolds.of_heapHolds hh) (by omega) _

theorem toInt_ptrAt (a : Nat) : (LLVM.Ptr.val (ptrAt a)).toInt = .val (BitVec.ofNat 64 a) := by
  simp only [LLVM.Ptr.toInt, ptrAt]
  congr 1

theorem icmp_eq_zero {a : Nat} (ha : a < 2 ^ 64) :
    LLVM.Int.icmp (LLVM.Ptr.val (ptrAt a)).toInt (.val (BitVec.ofInt 64 0)) .eq =
      .val (if a = 0 then 1 else 0) := by
  rw [toInt_ptrAt]
  simp only [LLVM.Int.icmp, Id.run]
  by_cases h : a = 0
  · subst h; simp [LLVM.IntPred.eval]
  · have : BitVec.ofNat 64 a ≠ 0#64 := by
      intro h0
      have := congrArg BitVec.toNat h0
      simp only [BitVec.toNat_ofNat, Nat.zero_mod] at this
      rw [Nat.mod_eq_of_lt ha] at this
      exact h this
    have h0 : (BitVec.ofNat 64 a == 0#64) = false := beq_eq_false_iff_ne.2 this
    simp [LLVM.IntPred.eval, h, h0]

theorem icmp_ule {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    LLVM.Int.icmp (.val (BitVec.ofNat 64 a)) (.val (BitVec.ofNat 64 b)) .ule =
      .val (if a ≤ b then 1 else 0) := by
  simp only [LLVM.Int.icmp, Id.run]
  by_cases h : a ≤ b <;>
    simp [LLVM.IntPred.eval, BitVec.ule, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, h]

/-! ## A write to one head of a list -/

section
variable [NumB] {lo hi : Nat} {L L' : List Cell} {p : Nat} {B : List (Nat × Nat)} {F F' : List Node}

theorem freeSlot_in {k : Nat} (hk : k < allocClasses) :
    allocState + 16 ≤ freeSlot k ∧ freeSlot k + 8 ≤ allocState + stLen := by
  simp only [freeSlot, stLen]; omega

/-- A write to the head of the list `k`, with new cells and nodes on the same blocks. -/
theorem ArInvW.setSlot (h : ArInvW lo hi L m p B F) {k : Nat} (hk : k < allocClasses)
    (hs : SameOutside m m' (freeSlot k) 8)
    (hperm : B.Perm (heapB L' ++ F'.map (·.2)))
    (hnode : ∀ x ∈ F', 0 < x.1 ∧ 8 * x.1 ≤ x.2.2 ∧ x.1 < allocClasses)
    (hcells : ∀ c ∈ L', c.af = none → 0 < c.n ∧ c.n ≤ c.ex)
    (hstack : ∀ c ∈ L', c.af ≠ none → c ∈ L) (hnum : ∀ c ∈ L, c.num = true → c ∈ L')
    (hslot : ∃ a, WordAt m' (freeSlot k) a ∧ Linked m a ((F'.filter (·.1 = k)).map (·.2)))
    (hother : ∀ j, j ≠ k → F'.filter (·.1 = j) = F.filter (·.1 = j)) :
    ArInvW lo hi L' m' p B F' := by
  have hst := freeSlot_in hk
  have hle := h.le
  have hsep := h.sep
  have hnodeW : ∀ x ∈ F', ∀ v, WordAt m x.2.1 v → WordAt m' x.2.1 v := by
    intro x hx v hw
    have h1 := h.tiles.mem h.al _ (hperm.mem_iff.2 (List.mem_append_right _ (List.mem_map_of_mem hx)))
    have h2 := hnode x hx
    exact ScalarAt.same hs hw (by omega)
  have hlk : ∀ j a, Linked m a ((F'.filter (·.1 = j)).map (·.2)) →
      Linked m' a ((F'.filter (·.1 = j)).map (·.2)) := by
    intro j a hl
    refine hl.congr fun x hx v hv => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    exact hnodeW y (List.mem_filter.1 hy).1 v hv
  refine ⟨h.al, h.lo0, h.arena.same hs, h.state.same hs, h.sep, h.top,
    ScalarAt.same hs h.ptr (by omega), ScalarAt.same hs h.lim (by omega), h.le, h.tiles, hperm, hnode,
    fun j hj => ?_, hcells, fun c hc d hd => ?_, fun c hc c' hc' hne h1 h2 =>
      h.stackD c (hstack c hc h1) c' (hstack c' hc' h2) hne h1 h2,
      (h.own.cells hnum fun c hc hN _ => hstack c hc (by simp [Cell.af, hN])).objects hs.objects⟩
  · by_cases hjk : j = k
    · subst hjk
      obtain ⟨a, h1, h2⟩ := hslot
      exact ⟨a, h1, hlk _ _ h2⟩
    · obtain ⟨a, h1, h2⟩ := h.slots j hj
      refine ⟨a, ScalarAt.same hs h1 (by simp only [freeSlot]; omega), ?_⟩
      rw [← hother j hjk] at h2
      exact hlk _ _ h2
  · rw [hs.objects]; exact h.stack c (hstack c hc (by simp [hd])) d hd
end

/-! ## The allocator -/

theorem heapB_append (L : List Cell) (c : Cell) (hf : c.af = none) :
    heapB (L ++ [c]) = heapB L ++ [(c.y, c.ex)] := by
  simp [heapB, hf]

variable [NumB]

/-- What an allocation does: the block `(y, ex)` for `n` bytes. -/
structure AllocRes (lo hi : Nat) (L : List Cell) (m : MemoryState) (n : Nat)
    (r : MemoryState × Array RuntimeValue) (y ex : Nat) : Prop where
  val : r.2 = #[.addr (.val (ptrAt y))]
  size : 0 < n ∧ n ≤ 65528
  mem : ∃ a, SameOutside m r.1 a 8 ∧ allocState ≤ a ∧ a + 8 ≤ allocState + stLen
  depth : r.1.depth = m.depth
  inv : ∀ b sh, b % 16 = 0 → ArInv lo hi (L ++ [⟨n, none, b, sh, y, ex⟩]) r.1

/-- **The runtime's allocator on the arena.** -/
theorem raAlloc_spec (hTp : ∃ pa, (T .ptr).val = .llvmPointerType pa) {lo hi : Nat} {L : List Cell}
    (h : ArInv lo hi L m) (nb : BitVec 64) :
    raAlloc T slowFail #[.int 64 (.val nb)] m = .fail none ∨
      ∃ r y ex, raAlloc T slowFail #[.int 64 (.val nb)] m = .ok r ∧ AllocRes lo hi L m nb.toNat r y ex := by
  obtain ⟨p, B, F, h⟩ := h
  unfold raAlloc
  simp only
  rcases Classical.em (0 < nb.toNat ∧ (nb.toNat + 7) / 8 < allocClasses) with hn | hn
  case inr => left; rw [if_neg hn]; rfl
  rw [if_pos hn]
  obtain ⟨hn0, hcls⟩ := hn
  generalize hk : (nb.toNat + 7) / 8 = k at hcls
  have hst := freeSlot_in hcls
  have hs0 : (0 : Nat) < allocState := by decide
  have hstl : allocState + stLen < 2 ^ 64 := h.state.lt
  obtain ⟨a, ha, hl⟩ := h.slots k hcls
  have hslotE : m.ptrFromInt (.val (BitVec.ofInt 64 ((allocState : Int) + 16 +
      8 * (((nb.toNat + 7) / 8 : Nat) : Int)))) = .val (ptrAt (freeSlot k)) := by
    rw [hk, ← ptrFromInt_nat m]
    congr 3
  unfold raFast
  rw [hslotE]
  simp only [load_word hTp ha (by omega), Interp.bind_ok, icmp_eq_zero (word_lt ha)]
  have hsz : nb.toNat ≤ 65528 := by simp only [allocClasses] at hcls; omega
  by_cases ha0 : a = 0
  · -- the bump step
    subst ha0
    simp only [ite_true]
    unfold raBump
    have e1 : m.ptrFromInt (.val (BitVec.ofInt 64 (allocState : Int))) = .val (ptrAt allocState) :=
      ptrFromInt_nat m _
    have e2 : m.ptrFromInt (.val (BitVec.ofInt 64 ((allocState : Int) + 8))) =
        .val (ptrAt (allocState + 8)) := by rw [← ptrFromInt_nat m]; congr 3
    rw [e1]
    simp only [load_word hTp h.ptr hs0, Interp.bind_ok]
    rw [e2]
    simp only [load_word hTp h.lim (by omega), Interp.bind_ok]
    have hpl := h.le
    have htop := h.top
    have e3 : LLVM.Int.add (LLVM.Ptr.val (ptrAt p)).toInt
        (.val (BitVec.ofInt 64 (((nb.toNat + 7) / 8 * 8 : Nat) : Int))) =
          .val (BitVec.ofNat 64 (p + 8 * k)) := by
      rw [toInt_ptrAt, hk]
      simp only [LLVM.Int.add, Id.run]
      simp only [Bool.false_eq_true, false_and, ite_false]
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, bv_ofInt_toNat_of_lt (by simp only [allocClasses] at hcls; omega)]
      simp only [BitVec.toNat_ofNat]
      omega
    have hk8 : 8 * k < 2 ^ 16 := by simp only [allocClasses] at hcls; omega
    rw [e3, toInt_ptrAt, icmp_ule (by omega) (by omega)]
    rcases Classical.em (p + 8 * k ≤ hi) with hfit | hfit
    case inr => left; simp only [hfit, ite_false]; rfl
    right
    simp only [hfit, ite_true]
    have e4 : m.ptrFromInt (.val (BitVec.ofNat 64 (p + 8 * k))) = .val (ptrAt (p + 8 * k)) := by
      rw [← ptrFromInt_nat m]; congr 2
    rw [e4]
    have hh : HeapHolds m allocState 8 := word_hold h.ptr
    obtain ⟨m1, hs⟩ := store_word hh hs0 (p + 8 * k)
    rw [hs]
    have hso := sameOutside_ptr hs (by omega)
    refine ⟨_, p, 8 * k, rfl, rfl, ⟨hn0, hsz⟩, ⟨allocState, hso, Nat.le_refl _, by
      simp only [stLen]; omega⟩, (MemoryState.llvmStore_objects hs).2.2.2, fun b sh hb => ?_⟩
    have haf : Cell.af ⟨nb.toNat, none, b, sh, p, 8 * k⟩ = none := Cell.af_none.2 ⟨rfl, Cell.num_false hb⟩
    have hk0 : 0 < k := by omega
    have hsep := h.sep
    refine ⟨p + 8 * k, B ++ [(p, 8 * k)], F, h.al, h.lo0, h.arena.same hso, h.state.same hso, h.sep, h.top,
      wordAt_store (by omega) hh hs, ScalarAt.same hso h.lim (by omega), hfit,
      h.tiles.push (by omega) (by omega), ?_, h.node, fun j hj => ?_, ?_, ?_, ?_, ?_⟩
    · rw [heapB_append _ _ haf]
      refine (h.perm.append_right _).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    · obtain ⟨a, h1, h2⟩ := h.slots j hj
      refine ⟨a, ScalarAt.same hso h1 (by simp only [freeSlot]; omega), h2.congr fun x hx v hv => ?_⟩
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have h3 := h.node_in (List.mem_filter.1 hy).1
      exact ScalarAt.same hso hv (by omega)
    · intro c hc hf
      rcases List.mem_append.1 hc with hc | hc
      · exact h.cells c hc hf
      · simp only [List.mem_singleton] at hc; subst hc
        exact ⟨hn0, by dsimp only; omega⟩
    · intro c hc d hd
      rcases List.mem_append.1 hc with hc | hc
      · rw [hso.objects]; exact h.stack c hc d hd
      · simp only [List.mem_singleton] at hc; subst hc; rw [haf] at hd; cases hd
    · intro c hc c' hc' hne h1 h2
      rcases List.mem_append.1 hc with hc | hc
      · rcases List.mem_append.1 hc' with hc' | hc'
        · exact h.stackD c hc c' hc' hne h1 h2
        · simp only [List.mem_singleton] at hc'; subst hc'; exact absurd haf h2
      · simp only [List.mem_singleton] at hc; subst hc; exact absurd haf h1
    · refine (h.own.cells (fun c hc _ => List.mem_append_left _ hc) fun c hc hN _ => ?_).objects hso.objects
      rcases List.mem_append.1 hc with hc | hc
      · exact hc
      · simp only [List.mem_singleton] at hc; subst hc; simp [Cell.af, hN] at haf
  · -- the head of the free list
    right
    simp only [ha0, ite_false, show ((0 : BitVec 1) = 1) = False by decide]
    cases hF : (F.filter (·.1 = k)) with
    | nil => rw [hF] at hl; exact absurd hl ha0
    | cons x rest =>
      rw [hF] at hl
      obtain ⟨F1, F2, rfl, hF1, hxk, hF2⟩ := List.filter_eq_cons_iff.1 hF
      obtain ⟨hax, a', hw, hl'⟩ := hl
      have hxF : x ∈ F1 ++ x :: F2 := by simp
      have hxin := h.node_in hxF
      have hxn := h.node x hxF
      have hlo := h.lo0
      have hxk' : x.1 = k := by simpa using hxk
      unfold raPop
      simp only
      have hw' : WordAt m a a' := hax ▸ hw
      rw [load_word hTp hw' (by omega)]
      simp only [Interp.bind_ok]
      obtain ⟨m1, hs⟩ := store_word (word_hold ha) (by omega) a'
      rw [hs]
      have hso := sameOutside_ptr hs (by omega)
      refine ⟨_, a, x.2.2, rfl, rfl, ⟨hn0, hsz⟩, ⟨freeSlot k, hso, by omega, by omega⟩,
        (MemoryState.llvmStore_objects hs).2.2.2, fun b sh hb => ⟨p, B, F1 ++ F2, ?_⟩⟩
      have haf : Cell.af ⟨nb.toNat, none, b, sh, a, x.2.2⟩ = none :=
        Cell.af_none.2 ⟨rfl, Cell.num_false hb⟩
      refine h.setSlot hcls hso ?_ ?_ ?_ ?_ (fun c hc _ => List.mem_append_left _ hc)
        ⟨a', wordAt_store (word_lt hw) (word_hold ha) hs, ?_⟩ ?_
      · rw [heapB_append _ _ haf]
        refine h.perm.trans ?_
        rw [List.append_assoc]
        refine List.Perm.append_left _ ?_
        rw [hax]
        simp only [List.map_append, List.map_cons, List.singleton_append]
        exact List.perm_middle
      · intro z hz
        apply h.node z
        rcases List.mem_append.1 hz with hz | hz <;> simp [hz]
      · intro c hc hf
        rcases List.mem_append.1 hc with hc | hc
        · exact h.cells c hc hf
        · simp only [List.mem_singleton] at hc; subst hc
          exact ⟨hn0, by dsimp only; omega⟩
      · intro c hc hf
        rcases List.mem_append.1 hc with hc | hc
        · exact hc
        · simp only [List.mem_singleton] at hc; subst hc; exact absurd haf hf
      · have : (F1 ++ F2).filter (·.1 = k) = rest := by
          rw [List.filter_append, hF2, List.filter_eq_nil_iff.2 hF1, List.nil_append]
        rw [this]; exact hl'
      · intro j hj
        have : ¬ (x.1 = j) := fun e => hj (e.symm.trans hxk')
        simp [List.filter_append, List.filter_cons, this]

/-! ## The free function -/

/-- **The runtime's free function on the arena**, for the heap cell `c` with the size field `s`. -/
theorem raFree_spec (hTp : ∃ pa, (T .ptr).val = .llvmPointerType pa)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {lo hi : Nat}
    {L1 L2 : List Cell} {c : Cell} (h : ArInv lo hi (L1 ++ c :: L2) m) (hf : c.af = none) {s : Nat}
    (hs0 : 0 < s) (hsn : s ≤ c.n) (hsz : s ≤ 65528) (hn8 : 8 ≤ c.n)
    (hsize : ScalarAt m (c.y + 4) 2 s) :
    ∃ m', raFree T #[.addr (.val (ptrAt c.y))] m = .ok (m', #[.addr (.val (ptrAt c.y))]) ∧
      ArInv lo hi (L1 ++ L2) m' ∧ m'.objects = m.objects ∧ m'.globals = m.globals ∧
      m'.depth = m.depth ∧
      ∀ b, b < 2 ^ 64 → (b < c.y ∨ c.y + 8 ≤ b) → (b < allocState ∨ allocState + stLen ≤ b) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
  obtain ⟨p, B, F, h⟩ := h
  have hcL : c ∈ L1 ++ c :: L2 := by simp
  have hin := h.heap_in hcL hf
  have hcn := h.cells c hcL hf
  -- the length of the block is a multiple of 8, so the class of the size field fits
  have hex8 : c.ex % 8 = 0 := (h.tiles.mem h.al _
    (h.perm.mem_iff.2 (List.mem_append_left _ (ArInvW.mem_heap hcL hf)))).2.2.2.2
  have hlo := h.lo0
  have hle := h.le
  have hlt := h.arena.lt
  have hcy : (ptrAt c.y).address.toNat = c.y := ptrAt_address (by omega)
  generalize hk : (s + 7) / 8 = k
  have hk0 : 0 < k := by omega
  have hkc : k < allocClasses := by simp only [allocClasses]; omega
  have hst := freeSlot_in hkc
  have hstl : allocState + stLen < 2 ^ 64 := h.state.lt
  have hs0' : (0 : Nat) < allocState := by decide
  have hload : m.llvmLoad (ptrAt (c.y + 4)) (T (.i 16)) = .ok (.int 16 (.val (BitVec.ofNat 16 s))) :=
    llvmLoad_i16_of_halfAt hsize (by omega) hT16
  have hsN : (BitVec.ofNat 16 s).toNat = s := by rw [BitVec.toNat_ofNat]; omega
  obtain ⟨a, ha, hl⟩ := h.slots k hkc
  have hhold : HeapHolds m c.y 8 := h.arena.sub (by omega) (by omega)
  obtain ⟨m1, hw1⟩ := store_word hhold (by omega) a
  have hso1 := sameOutside_ptr hw1 (by omega)
  have h1 : ArInvW lo hi (L1 ++ c :: L2) m1 p B F :=
    h.write hcL hso1 (Nat.le_refl _) (by omega)
  have hW1 : WordAt m1 c.y a := wordAt_store (word_lt ha) hhold hw1
  have hslot1 : HeapHolds m1 (freeSlot k) 8 := h1.state.sub (by omega) (by omega)
  obtain ⟨m2, hw2⟩ := store_word hslot1 (by omega) c.y
  have hso2 := sameOutside_ptr hw2 (by omega)
  have hsep := h.sep
  refine ⟨m2, ?_, ⟨p, B, (k, c.y, c.ex) :: F, ?_⟩, hso2.objects.trans hso1.objects,
    hso2.globals.trans hso1.globals, ?_, ?_⟩
  · unfold raFree
    simp only
    rw [hcy]
    rw [show (⟨UInt64.ofNat (c.y + 4)⟩ : Pointer) = ptrAt (c.y + 4) from rfl, hload]
    simp only [Interp.bind_ok, hsN, show ¬ s = 0 by omega, ite_false, hk]
    rw [show (⟨UInt64.ofNat (freeSlot k)⟩ : Pointer) = ptrAt (freeSlot k) from rfl,
      load_word hTp ha (by omega)]
    simp only [Interp.bind_ok, hw1, hw2]
    rfl
  · obtain ⟨a₁, ha₁, hl₁⟩ := h1.slots k hkc
    have haa : a₁ = a := by
      have e1 := load_word hTp ha₁ (by omega)
      have e2 := load_word (T := T) hTp (ScalarAt.same hso1 ha (by omega)) (by omega)
      rw [e1] at e2
      simp only [Interp.ok.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq] at e2
      have := congrArg (fun q : Pointer => q.address.toNat) e2
      rwa [ptrAt_address (word_lt ha₁), ptrAt_address (word_lt ha)] at this
    subst haa
    refine h1.setSlot hkc hso2 ?_ ?_ ?_ ?_ (fun d hd hdn => ?_) ⟨c.y, wordAt_store (by omega) hslot1 hw2, ?_⟩ ?_
    · refine h.perm.trans ?_
      have e : heapB (L1 ++ c :: L2) = heapB L1 ++ (c.y, c.ex) :: heapB L2 := by
        simp [heapB, hf]
      have e' : heapB (L1 ++ L2) = heapB L1 ++ heapB L2 := by simp [heapB]
      rw [e, e', List.map_cons]
      exact ((List.perm_middle).append_right _).trans List.perm_middle.symm
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨hk0, by dsimp only; omega, hkc⟩
      · exact h.node x hx
    · intro d hd hf'
      exact h.cells d (by rcases List.mem_append.1 hd with hd | hd <;> simp [hd]) hf'
    · intro d hd _
      rcases List.mem_append.1 hd with hd | hd <;> simp [hd]
    · have hne : d ≠ c := fun e => by
        have := (Cell.af_none.1 hf).2
        rw [← e, hdn] at this; cases this
      simpa [hne] using hd
    · simp only [List.filter_cons, decide_true, ite_true, List.map_cons]
      exact ⟨rfl, a₁, hW1, hl₁⟩
    · intro j hj
      simp [List.filter_cons, Ne.symm hj]
  · exact ((MemoryState.llvmStore_objects hw2).2.2.2).trans (MemoryState.llvmStore_objects hw1).2.2.2
  · intro b hb h3 h4
    rw [hso2.bytes b hb (by omega), hso1.bytes b hb h3]

end PureVeir.Proof.Arena
