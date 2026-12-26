module

public import PureVeir.Proof.RcEval.Bytes
public import PureVeir.Proof.RcNumRt.Own
public import PureVeir.Proof.ScalarStore
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The memory of the evaluator and the memory of VeIR

`MR n₀ d₀ B k m`: the evaluator's memory `k` describes the memory `m`. The objects from the index `n₀` on are those of the
run, all on the heap; `k.live` has exactly the live ones. Nothing is said about the bytes that the run did not write, so
a run needs no knowledge of the start memory but `nextBase` and the heap limit (`mr_start`). `B` bounds the limit of the
evaluator, so that a kernel is called only in memories with `nextBase ≤ B`.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn
open PureVeir.Proof.Mpn.Cnt (kill kill_get kill_size kill_shape kill_heapInv)

/-- The bytes of a memory. -/
def bytesOf (m : MemoryState) : Nat → MemoryByte := fun b => m.byte (UInt64.ofNat b)

structure MR (n₀ d₀ B : Nat) (k : KM) (m : MemoryState) : Prop where
  inv : HeapInv m
  next : m.nextBase = k.next
  lim : k.lim ≤ 2 ^ 64 ∧ k.lim ≤ m.heapLimit ∧ k.lim ≤ B
  size : n₀ ≤ m.objects.size
  /-- The objects of a frame above `d₀` are dead. -/
  dead : ∀ o ∈ m.objects, ∀ f, o.frame = some f → d₀ < f → o.live = false
  heap : ∀ (i : Nat) (o : MemoryObject), n₀ ≤ i → m.objects[i]? = some o → o.frame = none
  sep : ∀ (i j : Nat) (o o' : MemoryObject), i < j → n₀ ≤ j → m.objects[i]? = some o → m.objects[j]? = some o' →
    o.base.toNat + o.size < o'.base.toNat
  live : ∀ b s, (b, s) ∈ k.live ↔ ∃ i, n₀ ≤ i ∧ ObjAt m i b s
  low : ∀ b s, (b, s) ∈ k.live → 65536 ≤ b ∧ 0 < s
  bytes : BR k.base k.mem (bytesOf m)

variable {n₀ d₀ B : Nat} {k k' : KM} {m m' : MemoryState}

/-- The relation at the start of a run. -/
theorem mr_start {base lim : Nat} (hinv : HeapInv m) (hn : m.nextBase = base) (h1 : lim ≤ 2 ^ 64)
    (h2 : lim ≤ m.heapLimit) (hnla : NLA m) : MR m.objects.size m.depth lim ⟨base, base, lim, 0, []⟩ m where
  inv := hinv
  next := hn
  lim := ⟨h1, h2, Nat.le_refl _⟩
  size := Nat.le_refl _
  dead := hnla
  heap := fun i o hi ho => by rw [Array.getElem?_eq_none hi] at ho; cases ho
  sep := fun i j o o' _ hj _ ho => by rw [Array.getElem?_eq_none hj] at ho; cases ho
  live := fun b s => by
    constructor
    · intro h; cases h
    · rintro ⟨i, hi, o, ho, -⟩
      rw [Array.getElem?_eq_none hi] at ho; cases ho
  low := fun _ _ h => by cases h
  bytes := br_zero _ _

theorem MR.depth (h : MR n₀ d₀ B k m) (d : Nat) : MR n₀ d₀ B k { m with depth := d } :=
  ⟨h.inv, h.next, h.lim, h.size, h.dead, h.heap, h.sep, h.live, h.low, h.bytes⟩

/-- The return to a depth from `d₀` on kills nothing. -/
theorem MR.popFrame (h : MR n₀ d₀ B k m) {d : Nat} (hd : d₀ ≤ d) : MR n₀ d₀ B k (m.popFrame d) := by
  have e : m.popFrame d = { m with depth := d } := by
    unfold MemoryState.popFrame
    congr 1
    apply Array.ext
    · simp
    · intro i h1 h2
      simp only [Array.getElem_map]
      split
      · rename_i hf
        have := h.dead _ (Array.getElem_mem h2) _ hf (by omega)
        cases ho : m.objects[i] with
        | mk b s l f => rw [ho] at this; simp only at this; subst this; rfl
      · rfl
  rw [e]; exact h.depth d

/-! ## Accesses -/

theorem MR.holds (h : MR n₀ d₀ B k m) {a s : Nat} (hk : k.ok a s = true) : HeapHolds m a s ∧ a ≠ 0 := by
  unfold KM.ok at hk
  obtain ⟨⟨b, t⟩, hm, hc⟩ := List.any_eq_true.mp hk
  simp only [Bool.and_eq_true, Nat.ble_eq] at hc
  obtain ⟨i, -, o, ho, h1, h2, h3, h4, h5⟩ := (h.live b t).mp hm
  have := (h.low b t hm).1
  exact ⟨⟨o, Array.mem_of_getElem? ho, h1, h2, by omega, by omega, by omega⟩, by omega⟩

theorem MR.load (h : MR n₀ d₀ B k m) {a s n : Nat} (hl : k.load a s = some n) : ScalarAt m a s n ∧ a ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := load_br h.bytes hl
  obtain ⟨h4, h5⟩ := h.holds h1
  exact ⟨⟨h2, by simpa using h4, fun i hi => by
    rw [leBytes_getElem]; exact h3 i (by simpa using hi)⟩, h5⟩

/-- A write into bytes keeps the objects. -/
theorem MR.writes (h : MR n₀ d₀ B k m) {a len M : Nat} (hw : Writes m m' a len)
    (hb : BR k.base M (bytesOf m')) : MR n₀ d₀ B { k with mem := M } m' where
  inv := hw.heapInv h.inv
  next := by unfold MemoryState.nextBase; rw [hw.objects]; exact h.next
  lim := by rw [hw.heapLimit]; exact h.lim
  size := by rw [hw.objects]; exact h.size
  dead := by rw [hw.objects]; exact h.dead
  heap := by rw [hw.objects]; exact h.heap
  sep := by rw [hw.objects]; exact h.sep
  live := by unfold ObjAt; rw [hw.objects]; exact h.live
  low := h.low
  bytes := hb

/-- A store of the interpreter that writes the bytes of `v`. -/
theorem MR.store (h : MR n₀ d₀ B k m) {a s v : Nat} {rv : RuntimeValue} (hs : k.store a s v = some k')
    (hv : v < 2 ^ (8 * s)) (hsz : storeBytes rv = s) (hok : k.ok a s = true → ∃ m', m.llvmStore (ptrAt a) rv = .ok m')
    (hb : ∀ m', m.llvmStore (ptrAt a) rv = .ok m' → ∀ j, j < s → bytesOf m' (a + j) = byteOf v j) :
    ∃ m', m.llvmStore (ptrAt a) rv = .ok m' ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  have hk : k.ok a s = true := by
    unfold KM.store at hs
    simp only at hs
    split at hs
    · rename_i hc; simp only [Bool.and_eq_true] at hc; exact hc.2
    · cases hs
  have hlt := (LiveHolds.of_heapHolds (h.holds hk).1).lt
  obtain ⟨m', hm⟩ := hok hk
  have hw := writes_llvmStore hm (by omega) (by omega)
  rw [hsz] at hw
  obtain ⟨-, ⟨M, rfl⟩, h2⟩ := store_br (g := bytesOf m') h.bytes hs hv (by omega)
    (fun b hb hd => hw.bytes b hb hd) (hb m' hm)
  exact ⟨m', hm, h.writes hw h2, hw.depth⟩

theorem szOf_cases {w s : Nat} (h : szOf w = some s) :
    (w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64) ∧ w = 8 * s ∧ s = w / 8 := by
  unfold szOf at h
  split at h <;> cases h <;> decide

theorem MR.storeInt (h : MR n₀ d₀ B k m) {a w s v : Nat} (hw : szOf w = some s) (hs : k.store a s v = some k')
    (hv : v < 2 ^ w) (ha : a < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt a) (.int w (.val (BitVec.ofNat w v))) = .ok m' ∧ MR n₀ d₀ B k' m' ∧
      m'.depth = m.depth := by
  obtain ⟨h1, h2, h3⟩ := szOf_cases hw
  refine h.store hs (by rw [← h2]; exact hv) (by simp only [storeBytes]; omega) (fun hk => ?_) fun m' hm j hj => ?_
  · obtain ⟨h4, h5⟩ := h.holds hk
    rw [h3] at h4
    exact llvmStore_int_ok h1 (LiveHolds.of_heapHolds h4) h5 _
  · have := llvmStore_int_bytes h1 hm (i := j) (by omega)
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv] at this
    rw [UInt64.ofNat_add_toUInt64, ptrAt_address ha] at this
    exact this

theorem MR.storePtr (h : MR n₀ d₀ B k m) {a v : Nat} (hs : k.store a 8 v = some k') (hv : v < 2 ^ 64)
    (ha : a < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt a) (.addr (.val (ptrAt v))) = .ok m' ∧ MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  refine h.store hs hv rfl (fun hk => ?_) fun m' hm j hj => ?_
  · obtain ⟨h4, h5⟩ := h.holds hk
    exact llvmStore_ptr_ok (LiveHolds.of_heapHolds h4) h5 _
  · have := llvmStore_ptr_bytes hm hj
    rw [ptrAt_address hv] at this
    rw [UInt64.ofNat_add_toUInt64, ptrAt_address ha] at this
    exact this

/-! ## Allocation and freeing -/

theorem MR.alloc (h : MR n₀ d₀ B k m) {s a : Nat} (ha : k.alloc s = some (k', a)) (hs : s < 2 ^ 64) :
    a < 2 ^ 64 ∧ ∃ m', pgAlloc #[.int 64 (.val (BitVec.ofNat 64 s))] m = .ok (m', #[.addr (.val (ptrAt a))]) ∧
      MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold KM.alloc at ha
  split at ha
  · rename_i hc
    simp only [Bool.and_eq_true, Nat.ble_eq] at hc
    rw [force_eq] at ha
    cases ha
    have hl := h.lim
    have hn := h.next
    have harena : 65536 ≤ m.nextBase := arena_le_nextBase m
    have e : UInt64.ofBitVec (BitVec.ofNat 64 s) = UInt64.ofNat s := rfl
    have es : (UInt64.ofNat s).toNat = s := UInt64.toNat_ofNat_of_lt' hs
    have hal : m.alloc (UInt64.ofNat s) none =
        .ok ({ m with objects := m.objects.push { base := UInt64.ofNat k.next, size := s, frame := none } },
          ptrAt k.next) := by
      unfold MemoryState.alloc
      simp only [es, hn]
      rw [ite_eq_right (by omega)]
      rfl
    have eb : (UInt64.ofNat k.next).toNat = k.next := UInt64.toNat_ofNat_of_lt' (by show k.next < 2 ^ 64; omega)
    refine ⟨by omega, { m with objects := m.objects.push { base := UInt64.ofNat k.next, size := s, frame := none } },
      by rw [pgAlloc_eq, hal]; rfl, ?_, rfl⟩
    have hget : ∀ (i : Nat) (o : MemoryObject),
        (m.objects.push { base := UInt64.ofNat k.next, size := s, frame := none })[i]? = some o →
        m.objects[i]? = some o ∨ (i = m.objects.size ∧ o = { base := UInt64.ofNat k.next, size := s, frame := none }) := by
      intro i o ho
      rw [Array.getElem?_push] at ho
      split at ho
      · rename_i hi; cases ho; exact .inr ⟨hi, rfl⟩
      · exact .inl ho
    have hlt : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → i < m.objects.size := by
      intro i o ho
      rcases Nat.lt_or_ge i m.objects.size with h' | h'
      · exact h'
      · rw [Array.getElem?_eq_none h'] at ho; cases ho
    refine ⟨⟨fun t i hi => ?_, fun o ho => ?_⟩, ?_, hl, ?_, ?_, ?_, ?_, ?_, ?_, h.bytes⟩
    · simp only [Array.size_push]; exact Nat.lt_succ_of_lt (h.inv.1 t i hi)
    · rcases Array.mem_push.mp ho with ho | rfl
      · exact h.inv.2 o ho
      · simp only [eb]; omega
    · rw [nextBase_eq] at hn ⊢
      simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil, eb]
      generalize m.objects.toList.foldl _ _ = P at hn ⊢
      rw [Nat.max_eq_right (by omega)]
      rfl
    · simp only [Array.size_push]; have := h.size; omega
    · intro o ho f hf hd
      rcases Array.mem_push.mp ho with ho | rfl
      · exact h.dead o ho f hf hd
      · cases hf
    · intro i o hi ho
      rcases hget i o ho with ho | ⟨-, rfl⟩
      · exact h.heap i o hi ho
      · rfl
    · intro i j o o' hij hj ho ho'
      rcases hget j o' ho' with ho' | ⟨rfl, rfl⟩
      · rcases hget i o ho with ho | ⟨rfl, rfl⟩
        · exact h.sep i j o o' hij hj ho ho'
        · have := hlt j o' ho'; omega
      · rcases hget i o ho with ho | ⟨rfl, rfl⟩
        · have := nextBase_gt (Array.mem_of_getElem? ho)
          simp only [eb]; omega
        · omega
    · intro b t
      simp only [List.mem_cons, Prod.mk.injEq]
      constructor
      · rintro (⟨rfl, rfl⟩ | hm)
        · exact ⟨m.objects.size, h.size, _, Array.getElem?_push_size, rfl, rfl, eb, rfl, by omega⟩
        · obtain ⟨i, hi, o, ho, hr⟩ := (h.live b t).mp hm
          refine ⟨i, hi, o, ?_, hr⟩
          have := hlt i o ho
          simp only [Array.getElem?_push]
          rw [ite_eq_right (by omega)]; exact ho
      · rintro ⟨i, hi, o, ho, h1, h2, h3, h4, h5⟩
        rcases hget i o ho with ho | ⟨-, rfl⟩
        · exact .inr ((h.live b t).mpr ⟨i, hi, o, ho, h1, h2, h3, h4, h5⟩)
        · simp only [eb] at h3; exact .inl ⟨h3.symm, h4.symm⟩
    · intro b t ht
      rcases List.mem_cons.mp ht with ht | ht
      · cases ht; omega
      · exact h.low b t ht
  · cases ha

theorem MR.free (h : MR n₀ d₀ B k m) {a : Nat} (ha : k.free a = some k') :
    ∃ m', pgFreeModel #[.addr (.val (ptrAt a))] m = .ok (m', #[.addr (.val (ptrAt a))]) ∧
      MR n₀ d₀ B k' m' ∧ m'.depth = m.depth := by
  unfold KM.free at ha
  split at ha
  · rename_i hc
    cases ha
    obtain ⟨⟨b, s⟩, hm, hb⟩ := List.any_eq_true.mp hc
    obtain rfl : b = a := Nat.eq_of_beq_eq_true hb
    obtain ⟨-, hs⟩ := h.low b s hm
    obtain ⟨i, hi, hobj⟩ := (h.live b s).mp hm
    obtain ⟨o, ho, -, -, ho3, -, -⟩ := id hobj
    -- another object has another base
    have huniq : ∀ (j : Nat) (o' : MemoryObject), m.objects[j]? = some o' → o'.base.toNat = b → j = i := by
      intro j o' ho' hb'
      rcases Nat.lt_trichotomy j i with hji | hji | hji
      · have := h.sep j i o' o hji hi ho' ho; omega
      · exact hji
      · have := h.sep i j o o' hji (by omega) ho ho'; omega
    refine ⟨kill i m, pgFree_at hobj hs fun j o' h1 h2 _ _ _ => huniq j o' h1 h2, ?_, rfl⟩
    refine ⟨kill_heapInv h.inv, ?_, h.lim, by rw [kill_size]; exact h.size, ?_, ?_, ?_, ?_, ?_, h.bytes⟩
    · rw [← h.next, nextBase_eq, nextBase_eq]
      have : ∀ (l l' : List MemoryObject) (x : Nat), l.map (fun o => (o.base, o.size)) = l'.map (fun o => (o.base, o.size)) →
          l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) x =
            l'.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) x := by
        intro l
        induction l with
        | nil => intro l' x hl; cases l' with
          | nil => rfl
          | cons => cases hl
        | cons y l ih => intro l' x hl; cases l' with
          | nil => cases hl
          | cons z l' =>
            simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hl
            simp only [List.foldl_cons, hl.1.1, hl.1.2]
            exact ih _ _ hl.2
      rw [this (kill i m).objects.toList m.objects.toList]
      apply List.ext_getElem?
      intro j
      simp only [List.getElem?_map, Array.getElem?_toList, kill_get]
      split
      · cases m.objects[j]? <;> rfl
      · rfl
    · intro o' ho' f hf hd
      obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ho'
      obtain ⟨o₁, h1, -, -, h4, h5⟩ := kill_shape (Array.getElem?_eq_getElem hj)
      have := h.dead o₁ (Array.mem_of_getElem? h1) f (by rw [← h4]; exact hf) hd
      cases hl : ((kill i m).objects[j]).live with
      | false => rfl
      | true => rw [(h5 hl).1] at this; cases this
    · intro j o' hj ho'
      obtain ⟨o₁, h1, -, -, h4, -⟩ := kill_shape ho'
      rw [h4]; exact h.heap j o₁ hj h1
    · intro j l o' o'' hjl hl ho' ho''
      obtain ⟨o₁, h1, h2, h3, -, -⟩ := kill_shape ho'
      obtain ⟨o₂, g1, g2, -, -, -⟩ := kill_shape ho''
      rw [h2, h3, g2]; exact h.sep j l o₁ o₂ hjl hl h1 g1
    · intro b' t
      simp only [List.mem_filter, Bool.not_eq_true']
      constructor
      · rintro ⟨hm', hne⟩
        obtain ⟨j, hj, o', ho', hr⟩ := (h.live b' t).mp hm'
        refine ⟨j, hj, o', ?_, hr⟩
        rw [kill_get, ite_eq_right]
        · exact ho'
        · rintro rfl
          rw [ho] at ho'; cases ho'
          have hbb : b' = b := by rw [← hr.2.2.1, ho3]
          rw [hbb, Nat.beq_refl] at hne; cases hne
      · rintro ⟨j, hj, o', ho', h1, h2, h3, h4, h5⟩
        obtain ⟨o₁, g1, g2, g3, g4, g5⟩ := kill_shape ho'
        obtain ⟨g6, g7⟩ := g5 h1
        refine ⟨(h.live b' t).mpr ⟨j, hj, o₁, g1, g6, by rw [← g4]; exact h2, by rw [← g2]; exact h3,
          by rw [← g3]; exact h4, h5⟩, ?_⟩
        cases hbb : Nat.beq b' b with
        | false => rfl
        | true =>
          have := Nat.eq_of_beq_eq_true hbb
          exact absurd (huniq j o₁ g1 (by rw [← g2, h3, this])).symm g7
    · intro b' t ht
      exact h.low b' t (List.mem_filter.mp ht).1
  · cases ha

end PureVeir.Proof.RcEval
