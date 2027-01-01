module

public import PureVeir.Proof.RcNumAlloc.Eval
public import PureVeir.Proof.Arena.LinkA
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The memories of the evaluator and the memory of VeIR

`RR p k m`: the three memories `k` describe `m`: `MR` for the objects of the second allocator, `Reg` for
the part of the arena and for the first words of its state. All other bytes below the second allocator are those of
the start memory `p.m₀`, and the objects of the start do not change.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.RcLink PureVeir.Proof.RcEval
open PureVeir.Proof.Mpn.Cnt (kill kill_get)

/-- The bytes `f` in the window `[base, base + len)`; other bytes are not used. -/
def win (base len : Nat) (f : Nat → MemoryByte) : Nat → MemoryByte :=
  fun b => if base ≤ b ∧ b < base + len then f b else ⟨0, 0⟩

theorem win_in {base len b : Nat} {f : Nat → MemoryByte} (h1 : base ≤ b) (h2 : b < base + len) :
    win base len f b = f b := ite_eq_left ⟨h1, h2⟩

/-- The evaluator's memory `k` describes the window `[base, base + len)` inside one of the first `n₀` objects. -/
structure Reg (n₀ base len : Nat) (k : KM) (m : MemoryState) : Prop where
  start : k.base = base
  live : k.live = [(base, len)]
  obj : ∃ i, i < n₀ ∧ ∃ o, m.objects[i]? = some o ∧ o.live = true ∧ o.frame = none ∧ o.base.toNat ≤ base ∧
    base + len ≤ o.base.toNat + o.size ∧ o.base.toNat + o.size < 2 ^ 64
  pos : base ≠ 0
  bytes : BR base k.mem (win base len (bytesOf m))

/-- The first `n₀` objects and the bytes below `nb` are the same. -/
def Low (n₀ nb : Nat) (m m' : MemoryState) : Prop :=
  (∀ i, i < n₀ → m'.objects[i]? = m.objects[i]?) ∧ ∀ b, b < nb → b < 2 ^ 64 → bytesOf m' b = bytesOf m b

/-- The fixed data of a run. -/
structure Par where
  n₀ : Nat
  d₀ : Nat
  B : Nat
  lo : Nat
  len : Nat
  w : Nat
  nb : Nat
  m₀ : MemoryState

structure RR (p : Par) (k : KS) (m : MemoryState) : Prop where
  num : MR p.n₀ p.d₀ p.B k.n m
  nbase : k.n.base = p.nb
  ar : Reg p.n₀ p.lo p.len k.a m
  st : Reg p.n₀ allocState p.w k.s m
  sep : p.lo + p.len ≤ allocState ∧ allocState + p.w ≤ p.nb ∧ p.nb < 2 ^ 64
  objs : ∀ i, i < p.n₀ → m.objects[i]? = p.m₀.objects[i]?
  rest : ∀ b, b < p.nb → (b < p.lo ∨ p.lo + p.len ≤ b) → (b < allocState ∨ allocState + p.w ≤ b) →
    bytesOf m b = bytesOf p.m₀ b

variable {n₀ d₀ B base len : Nat} {q q' : KM} {p : Par} {k k' : KS} {m m' : MemoryState}

theorem Reg.frame (h : Reg n₀ base len q m) (ho : ∀ i, i < n₀ → m'.objects[i]? = m.objects[i]?)
    (hb : ∀ b, base ≤ b → b < base + len → bytesOf m' b = bytesOf m b) : Reg n₀ base len q m' := by
  have e : win base len (bytesOf m') = win base len (bytesOf m) := by
    funext b
    unfold win
    split
    · rename_i hc; exact hb b hc.1 hc.2
    · rfl
  obtain ⟨i, hi, o, h1, h2⟩ := h.obj
  exact ⟨h.start, h.live, ⟨i, hi, o, (ho i hi).trans h1, h2⟩, h.pos, by rw [e]; exact h.bytes⟩

theorem Reg.range (h : Reg n₀ base len q m) {a s : Nat} (hk : q.ok a s = true) :
    base ≤ a ∧ a + s ≤ base + len := by
  unfold KM.ok at hk
  rw [h.live] at hk
  simpa [Nat.ble_eq] using hk

theorem Reg.holds (h : Reg n₀ base len q m) {a s : Nat} (hk : q.ok a s = true) : HeapHolds m a s ∧ a ≠ 0 := by
  obtain ⟨h1, h2⟩ := h.range hk
  obtain ⟨i, -, o, h3, h4, h5, h6, h7, h8⟩ := h.obj
  have := h.pos
  exact ⟨⟨o, Array.mem_of_getElem? h3, h4, h5, by omega, by omega, h8⟩, by omega⟩

theorem Reg.load (h : Reg n₀ base len q m) {a s n : Nat} (hl : q.load a s = some n) :
    ScalarAt m a s n ∧ a ≠ 0 := by
  obtain ⟨h1, h2, h3⟩ := load_br (f := win base len (bytesOf m)) (by rw [h.start]; exact h.bytes) hl
  obtain ⟨h4, h5⟩ := h.holds h1
  obtain ⟨h6, h7⟩ := h.range h1
  refine ⟨⟨h2, by simpa using h4, fun i hi => ?_⟩, h5⟩
  have hi' : i < s := by simpa using hi
  rw [leBytes_getElem]
  have := h3 i hi'
  rwa [win_in (by omega) (by omega)] at this

theorem store_ok {a s v : Nat} (hs : q.store a s v = some q') : q.ok a s = true ∧ q.base ≤ a := by
  unfold KM.store at hs
  simp only at hs
  split at hs
  · rename_i hc; simp only [Bool.and_eq_true, Nat.ble_eq] at hc; exact ⟨hc.2, hc.1.1⟩
  · cases hs

theorem Reg.put (h : Reg n₀ base len q m) {a s v : Nat} (hs : q.store a s v = some q') (hv : v < 2 ^ (8 * s))
    (hw : Writes m m' a s) (hb : ∀ j, j < s → bytesOf m' (a + j) = byteOf v j) : Reg n₀ base len q' m' := by
  obtain ⟨h1, h2⟩ := h.range (store_ok hs).1
  have h3 := (LiveHolds.of_heapHolds (h.holds (store_ok hs).1).1).lt
  obtain ⟨-, ⟨M, rfl⟩, h4⟩ := store_br (f := win base len (bytesOf m)) (g := win base len (bytesOf m'))
    (by rw [h.start]; exact h.bytes) hs hv (by omega)
    (fun b hb hd => by
      unfold win
      split
      · exact hw.bytes b hb hd
      · rfl)
    (fun j hj => by rw [win_in (by omega) (by omega)]; exact hb j hj)
  obtain ⟨i, hi, o, ho, h5⟩ := h.obj
  exact ⟨h.start, h.live, ⟨i, hi, o, by rw [hw.objects]; exact ho, h5⟩, h.pos, by
    have hbase := h.start
    simp only at h4 ⊢
    rw [← hbase]; rw [← hbase] at h4; exact h4⟩

theorem br_frame {M : Nat} {f g : Nat → MemoryByte} (h : BR base M f)
    (hg : ∀ b, base ≤ b → b < 2 ^ 64 → g b = f b) : BR base M g := by
  intro i v hv
  obtain ⟨h1, h2, h3⟩ := h i v hv
  exact ⟨h1, h2, fun j hj => (hg _ (by omega) (by omega)).trans (h3 j hj)⟩

/-- A change of the second allocator's memory. -/
theorem RR.low (h : RR p k m) (hn : MR p.n₀ p.d₀ p.B q' m') (hb : q'.base = k.n.base)
    (hl : Low p.n₀ k.n.base m m') : RR p { k with n := q' } m' := by
  obtain ⟨h1, h2⟩ := hl
  rw [h.nbase] at h2 hb
  obtain ⟨s1, s2, s3⟩ := h.sep
  exact ⟨hn, hb, h.ar.frame h1 fun b _ hb => h2 b (by omega) (by omega),
    h.st.frame h1 fun b _ hb => h2 b (by omega) (by omega), h.sep, fun i hi => (h1 i hi).trans (h.objs i hi),
    fun b hb ha hs => (h2 b hb (by omega)).trans (h.rest b hb ha hs)⟩

theorem RR.depth (h : RR p k m) (d : Nat) : RR p k { m with depth := d } :=
  ⟨h.num.depth d, h.nbase, h.ar.frame (fun _ _ => rfl) fun _ _ _ => rfl, h.st.frame (fun _ _ => rfl) fun _ _ _ => rfl,
    h.sep, h.objs, h.rest⟩

theorem popFrame_eq (h : MR n₀ d₀ B q m) {d : Nat} (hd : d₀ ≤ d) : m.popFrame d = { m with depth := d } := by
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

theorem RR.popFrame (h : RR p k m) {d : Nat} (hd : p.d₀ ≤ d) : RR p k (m.popFrame d) := by
  rw [popFrame_eq h.num hd]; exact h.depth d

theorem RR.load (h : RR p k m) {a s n : Nat} (hl : k.load a s = some n) : ScalarAt m a s n ∧ a ≠ 0 := by
  unfold KS.load at hl
  split at hl
  · exact h.num.load hl
  · split at hl
    · exact h.st.load hl
    · exact h.ar.load hl

theorem RR.holds (h : RR p k m) {a s v : Nat} (hs : k.store a s v = some k') : HeapHolds m a s ∧ a ≠ 0 := by
  unfold KS.store at hs
  split at hs
  · split at hs
    · rename_i hs'; exact h.num.holds (store_ok hs').1
    · cases hs
  · split at hs
    · split at hs
      · rename_i hs'; exact h.st.holds (store_ok hs').1
      · cases hs
    · split at hs
      · rename_i hs'; exact h.ar.holds (store_ok hs').1
      · cases hs

/-- **A write of the interpreter that the evaluator makes.** -/
theorem RR.put (h : RR p k m) {a s v : Nat} (hs : k.store a s v = some k') (hv : v < 2 ^ (8 * s))
    (hw : Writes m m' a s) (hb : ∀ j, j < s → bytesOf m' (a + j) = byteOf v j) : RR p k' m' := by
  have hlt := (LiveHolds.of_heapHolds (h.holds hs).1).lt
  obtain ⟨s1, s2, s3⟩ := h.sep
  have hnb := h.nbase
  have ho : ∀ i, i < p.n₀ → m'.objects[i]? = m.objects[i]? := fun i _ => by rw [hw.objects]
  unfold KS.store at hs
  split at hs
  · rename_i hc
    rw [Nat.ble_eq] at hc
    split at hs
    · rename_i n' hs'
      cases hs
      obtain ⟨-, ⟨M, rfl⟩, h2⟩ := store_br (g := bytesOf m') h.num.bytes hs' hv (by omega)
        (fun b hb hd => hw.bytes b hb hd) hb
      exact h.low (h.num.writes hw h2) rfl ⟨ho, fun b hb1 hb2 => hw.bytes b hb2 (.inl (by omega))⟩
    · cases hs
  · have hnum : ∀ {b₀ l₀ : Nat} {q₀ : KM}, Reg p.n₀ b₀ l₀ q₀ m → q₀.ok a s = true → b₀ + l₀ ≤ p.nb →
        MR p.n₀ p.d₀ p.B k.n m' := by
      intro b₀ l₀ q₀ hr hk hle
      have := hr.range hk
      exact h.num.writes (M := k.n.mem) hw (br_frame h.num.bytes fun b h1 h2 => hw.bytes b h2 (.inr (by omega)))
    split at hs
    · split at hs
      · rename_i q' hs'
        cases hs
        have hr := h.st.range (store_ok hs').1
        exact ⟨hnum h.st (store_ok hs').1 s2, h.nbase,
          h.ar.frame ho fun b h1 h2 => hw.bytes b (by omega) (.inl (by omega)),
          h.st.put hs' hv hw hb, h.sep, fun i hi => (ho i hi).trans (h.objs i hi),
          fun b h1 h2 h3 => (hw.bytes b (by omega) (by omega)).trans (h.rest b h1 h2 h3)⟩
      · cases hs
    · split at hs
      · rename_i q' hs'
        cases hs
        have hr := h.ar.range (store_ok hs').1
        exact ⟨hnum h.ar (store_ok hs').1 (by omega), h.nbase, h.ar.put hs' hv hw hb,
          h.st.frame ho fun b h1 h2 => hw.bytes b (by omega) (.inr (by omega)),
          h.sep, fun i hi => (ho i hi).trans (h.objs i hi),
          fun b h1 h2 h3 => (hw.bytes b (by omega) (by omega)).trans (h.rest b h1 h2 h3)⟩
      · cases hs

theorem RR.storeInt (h : RR p k m) {a w s v : Nat} (hw : szOf w = some s) (hs : k.store a s v = some k')
    (hv : v < 2 ^ w) (ha : a < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt a) (.int w (.val (BitVec.ofNat w v))) = .ok m' ∧ RR p k' m' ∧ m'.depth = m.depth := by
  obtain ⟨h1, h2, h3⟩ := szOf_cases hw
  obtain ⟨h4, h5⟩ := h.holds hs
  have hlt := (LiveHolds.of_heapHolds h4).lt
  rw [h3] at h4
  obtain ⟨m', hm⟩ := llvmStore_int_ok h1 (LiveHolds.of_heapHolds h4) h5 (BitVec.ofNat w v)
  have hwr := writes_llvmStore hm ha (by simp only [storeBytes]; omega)
  have hsz : storeBytes (.int w (.val (BitVec.ofNat w v))) = s := by simp only [storeBytes]; omega
  rw [hsz] at hwr
  exact ⟨m', hm, h.put hs (by rw [← h2]; exact hv) hwr fun j hj => llvmStore_int_bytes' h1 hv ha hm (by omega),
    hwr.depth⟩

theorem RR.storePtr (h : RR p k m) {a v : Nat} (hs : k.store a 8 v = some k') (hv : v < 2 ^ 64) (ha : a < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt a) (.addr (.val (ptrAt v))) = .ok m' ∧ RR p k' m' ∧ m'.depth = m.depth := by
  obtain ⟨h4, h5⟩ := h.holds hs
  have hlt := (LiveHolds.of_heapHolds h4).lt
  obtain ⟨m', hm⟩ := llvmStore_ptr_ok (LiveHolds.of_heapHolds h4) h5 (ptrAt v)
  have hwr : Writes m m' a 8 := writes_llvmStore hm ha (by simp only [storeBytes]; omega)
  refine ⟨m', hm, h.put hs hv hwr fun j hj => ?_, hwr.depth⟩
  have := llvmStore_ptr_bytes hm hj
  rw [ptrAt_address hv] at this
  rw [UInt64.ofNat_add_toUInt64, ptrAt_address ha] at this
  exact this

/-! ## The second allocator -/

theorem RR.alloc (h : RR p k m) {s a : Nat} (ha : k.n.alloc s = some (q', a)) (hs : s < 2 ^ 64) :
    a < 2 ^ 64 ∧ ∃ m', pgAlloc #[.int 64 (.val (BitVec.ofNat 64 s))] m = .ok (m', #[.addr (.val (ptrAt a))]) ∧
      RR p { k with n := q' } m' ∧ m'.depth = m.depth := by
  obtain ⟨h1, m', h2, h3, h4⟩ := h.num.alloc ha hs
  refine ⟨h1, m', h2, h.low h3 ?_ ?_, h4⟩
  · unfold KM.alloc at ha
    split at ha
    · rw [force_eq] at ha; cases ha; rfl
    · cases ha
  · rw [pgAlloc_eq] at h2
    unfold MemoryState.alloc at h2
    simp only at h2
    split at h2
    · cases h2
    · injection h2 with h2
      obtain ⟨rfl, -⟩ := Prod.mk.inj h2
      refine ⟨fun i hi => ?_, fun _ _ _ => rfl⟩
      have := h.num.size
      simp only [Array.getElem?_push]
      rw [ite_eq_right (by omega)]

theorem RR.free (h : RR p k m) {a : Nat} (ha : k.n.free a = some q') :
    ∃ m', pgFreeModel #[.addr (.val (ptrAt a))] m = .ok (m', #[.addr (.val (ptrAt a))]) ∧
      RR p { k with n := q' } m' ∧ m'.depth = m.depth := by
  obtain ⟨m', h2, h3, h4⟩ := h.num.free ha
  unfold KM.free at ha
  split at ha
  · rename_i hc
    cases ha
    obtain ⟨⟨b, s⟩, hm, hb⟩ := List.any_eq_true.mp hc
    obtain rfl : b = a := Nat.eq_of_beq_eq_true hb
    obtain ⟨-, hs⟩ := h.num.low b s hm
    obtain ⟨i, hi, hobj⟩ := (h.num.live b s).mp hm
    obtain ⟨o, ho, -, -, ho3, -, -⟩ := id hobj
    have e := pgFree_at hobj hs fun j o' h1 h2 _ _ _ => h.num.base_inj hi ho h1 (h2.trans ho3.symm)
    have e' := h2.symm.trans e
    cases e'
    refine ⟨_, h2, h.low h3 rfl ⟨fun j hj => ?_, fun _ _ _ => rfl⟩, h4⟩
    exact (kill_get i j m).trans (ite_eq_right (by omega))
  · cases ha

/-! ## The arena's `pg_free` -/

variable {T : MTy → TypeAttr}

theorem RR.loadInt (hT : TOK T) (h : RR p k m) {a w s n : Nat} (hs : szOf w = some s) (hl : k.load a s = some n) :
    n < 2 ^ w ∧ m.llvmLoad (ptrAt a) (T (.i w)) = .ok (.int w (iv w n)) := by
  obtain ⟨h1, h2, h3⟩ := szOf_cases hs
  obtain ⟨h4, h5⟩ := h.load hl
  refine ⟨by rw [h2]; exact h4.1, ?_⟩
  obtain ⟨sg, hi⟩ := hT.int w
  subst h3
  rcases h1 with rfl | rfl | rfl | rfl
  · exact llvmLoad_i8_of_scalarAt h4 h5 hi
  · exact llvmLoad_i16_of_halfAt h4 h5 hi
  · exact llvmLoad_i32_of_scalarAt h4 h5 hi
  · exact llvmLoad_i64_of_wordAt h4 h5 hi

theorem RR.loadPtr (hT : TOK T) (h : RR p k m) {a n : Nat} (hl : k.load a 8 = some n) :
    n < 2 ^ 64 ∧ m.llvmLoad (ptrAt a) (T .ptr) = .ok (.addr (.val (ptrAt n))) := by
  obtain ⟨h4, h5⟩ := h.load hl
  obtain ⟨pa, hp⟩ := hT.ptr
  exact ⟨h4.1, llvmLoad_ptr_of_wordAt h4 h5 hp⟩

theorem evalFreeA_sound (hT : TOK T) {args : List KV} {v : KV} {rvs : List RuntimeValue}
    (he : evalFreeA args k = some (v, k')) (h : RR p k m) (hv : VRs args rvs) :
    ∃ m' rv, Arena.raFree T rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth := by
  unfold evalFreeA at he
  split at he
  · rename_i a
    obtain ⟨_, _, rfl, ⟨ha, rfl⟩, hv1⟩ := hv.cons
    obtain rfl := hv1.nil
    split at he
    · rename_i s hs
      obtain ⟨hs1, hs2⟩ := h.loadInt hT (w := 16) rfl hs
      have ea : (ptrAt a).address.toNat = a := ptrAt_address ha
      have es : (BitVec.ofNat 16 s).toNat = s := ofNat_toNat_lt hs1
      split at he
      · rename_i h0
        cases he
        refine ⟨m, _, ?_, ⟨ha, rfl⟩, h, rfl⟩
        simp only [Arena.raFree, ea]
        rw [show (⟨UInt64.ofNat (a + 4)⟩ : Pointer) = ptrAt (a + 4) from rfl, hs2]
        simp only [Interp.bind_ok, h0]
        rfl
      · rename_i h0
        split at he
        · rename_i hd hh
          obtain ⟨hh1, hh2⟩ := h.loadPtr hT hh
          split at he
          · rename_i k1 hk1
            obtain ⟨m1, g1, g2, g3⟩ := h.storePtr hk1 hh1 ha
            split at he
            · rename_i k2 hk2
              cases he
              have hf : Arena.freeSlot ((s + 7) / 8) < 2 ^ 64 := by
                unfold Arena.freeSlot allocState; omega
              obtain ⟨m2, g4, g5, g6⟩ := g2.storePtr hk2 ha hf
              refine ⟨m2, _, ?_, ⟨ha, rfl⟩, g5, g6.trans g3⟩
              simp only [Arena.raFree, ea]
              rw [show (⟨UInt64.ofNat (a + 4)⟩ : Pointer) = ptrAt (a + 4) from rfl, hs2]
              simp only [Interp.bind_ok, es, h0, ite_false]
              rw [show (⟨UInt64.ofNat (Arena.freeSlot ((s + 7) / 8))⟩ : Pointer) =
                ptrAt (Arena.freeSlot ((s + 7) / 8)) from rfl, hh2]
              simp only [Interp.bind_ok, g1, g4]
              rfl
            · cases he
          · cases he
        · cases he
    · cases he
  · cases he

/-! ## The kernels -/

theorem putWords_base : ∀ {ws : List Nat} {q q' : KM} {a : Nat}, q.putWords a ws = some q' →
    q'.base = q.base ∧ (ws ≠ [] → q.base ≤ a)
  | [], _, _, _, h => by cases h; exact ⟨rfl, fun h => absurd rfl h⟩
  | w :: ws, q, q', a, h => by
    simp only [KM.putWords] at h
    split at h
    · rename_i q1 hq
      have h1 : q1.base = q.base := by
        unfold KM.store at hq
        simp only [force_eq] at hq
        split at hq
        · split at hq
          · cases hq; rfl
          · split at hq
            · cases hq
            · cases hq; rfl
        · cases hq
      exact ⟨(putWords_base h).1.trans h1, fun _ => (store_ok hq).2⟩
    · cases h

theorem low_putWords {ws : List Nat} {r : Nat} (hp : q.putWords r ws = some q')
    (hw : Writes m m' r (8 * ws.length)) : q'.base = q.base ∧ Low n₀ q.base m m' := by
  obtain ⟨h1, h2⟩ := putWords_base hp
  refine ⟨h1, fun i _ => by rw [hw.objects], fun b hb hb' => hw.bytes b hb' ?_⟩
  cases ws with
  | nil => simp only [List.length_nil]; omega
  | cons w ws => have := h2 (by simp); omega

/-- The result of a kernel on the second allocator. -/
def KernOk (n₀ d₀ B : Nat) (q q' : KM) (m : MemoryState) (v : KV) (x : Interp (MemoryState × Array RuntimeValue)) :
    Prop :=
  ∃ m' rv, x = .ok (m', #[rv]) ∧ VR v rv ∧ MR n₀ d₀ B q' m' ∧ m'.depth = m.depth ∧ q'.base = q.base ∧
    Low n₀ q.base m m'

theorem evalLin_low {g : Nat → List Nat → List Nat → List Nat × KV} {f : Ext} (hf : LinOk B g f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalLin g args q = some (v, q'))
    (h : MR n₀ d₀ B q m) (hv : VRs args rvs) : KernOk n₀ d₀ B q q' m v (f rvs.toArray m) := by
  unfold evalLin at he
  split at he
  · rename_i r a b n
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain rfl := hv4.nil
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      split at he
      · rename_i as bs ha hb
        obtain ⟨la, wa⟩ := h.wordsAt h4 ha
        obtain ⟨lb, wb⟩ := h.wordsAt h5 hb
        obtain ⟨m', rv, e1, e2, e3, e4, e5⟩ := hf m r a b as bs n (h.nextBase_le h6)
          ⟨h.inv, la, lb, wa, wb, LiveHolds.of_heapHolds (h.holds h3).1, h1, h2⟩
        split at he
        · rename_i k1 hp
          cases he
          exact ⟨m', rv, e1, e2, h.putWords hp (by rw [e3]; exact e4) e5, e4.depth,
            low_putWords hp (by rw [e3]; exact e4)⟩
        · cases he
      · cases he
    · cases he
  · cases he

theorem evalMul_low {f : Ext} (hf : MulRun f) (hr : MulReturns B f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalMul args q = some (v, q'))
    (h : MR n₀ d₀ B q m) (hv : VRs args rvs) : KernOk n₀ d₀ B q q' m v (f rvs.toArray m) := by
  unfold evalMul at he
  split at he
  · rename_i r a b un vn
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv5⟩ := hv4.cons
    obtain rfl := hv5.nil
    simp only at he
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      split at he
      · rename_i us vs zs ha hb hz
        split at he
        · rename_i hzs
          subst hzs
          obtain ⟨rfl, wa⟩ := h.wordsAt h4 ha
          obtain ⟨rfl, wb⟩ := h.wordsAt h5 hb
          obtain ⟨-, wz⟩ := h.wordsAt h3 hz
          have hpre : MulPre m r a b us vs := ⟨h.inv, wa, wb, wz, h1, h2⟩
          obtain ⟨m', x, e1⟩ := hr m r a b us vs (h.nextBase_le h6) hpre
          obtain ⟨r', e0, -, -, e2, e4⟩ := RcEval.okOrFail_ok (hf m r a b us vs hpre) ⟨_, e1⟩
          rw [e1] at e0; cases e0
          have hlt := mul_lt wa.2.1 wb.2.1
          have e3 : kMul us vs = toWords (us.length + vs.length) (lval us * lval vs) ++ [0] := by
            refine lval_inj (limbs_toWords _ _) (limbs_append.mpr ⟨limbs_toWords _ _, limbs_replicate_zero 1⟩)
              (by simp [kMul]) ?_
            unfold kMul
            rw [lval_append, lval_toWords_of_lt hlt, lval_toWords_of_lt]
            · simp
            · exact Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega))
          rw [e3] at e4
          split at he
          · rename_i k1 hp
            cases he
            exact ⟨m', _, e1, ⟨x, rfl⟩, h.putWords hp (by simpa using e2) e4, e2.depth,
              low_putWords hp (by simpa using e2)⟩
          · cases he
        · cases he
      · cases he
    · cases he
  · cases he

theorem evalShift_low {f : Ext} (hf : ShiftRun f) (hr : ShiftReturns B f)
    {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalShift args q = some (v, q'))
    (h : MR n₀ d₀ B q m) (hv : VRs args rvs) : KernOk n₀ d₀ B q q' m v (f rvs.toArray m) := by
  unfold evalShift at he
  split at he
  · rename_i r a n sh
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv1⟩ := hv.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv2⟩ := hv1.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv3⟩ := hv2.cons
    obtain ⟨_, _, rfl, ⟨-, rfl⟩, hv4⟩ := hv3.cons
    obtain rfl := hv4.nil
    split at he
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq] at hc
      obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := hc
      split at he
      · rename_i us lo hu hlo
        split at he
        · rename_i hl
          rw [Nat.ble_eq] at hl
          obtain ⟨rfl, wu⟩ := h.wordsAt h3 hu
          have hlo' : q.words r 1 = some [lo] := by simp only [KM.words, hlo]
          have hk1 : q.ok r (8 * 1) = true := (load_br h.bytes hlo).1
          obtain ⟨-, wr⟩ := h.wordsAt hk1 hlo'
          have hpre : ShiftPre m r a us sh lo :=
            ⟨h.inv, wu, LiveHolds.of_heapHolds (h.holds h2).1, wr, h4, h5, hl, h1⟩
          obtain ⟨m', x, e1⟩ := hr m r a us sh lo (h.nextBase_le h6) hpre
          obtain ⟨r', e0, -, -, e2, e4⟩ := RcEval.okOrFail_ok (hf m r a us sh lo hpre) ⟨_, e1⟩
          rw [e1] at e0; cases e0
          split at he
          · rename_i k1 hp
            cases he
            exact ⟨m', _, e1, ⟨x, rfl⟩, h.putWords hp (by simpa using e2) e4, e2.depth,
              low_putWords hp (by simpa using e2)⟩
          · cases he
        · cases he
      · cases he
    · cases he
  · cases he

/-! ## The externals -/

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

theorem onN_sound {x : Option (KV × KM)} {v : KV} {y : Interp (MemoryState × Array RuntimeValue)}
    (he : onN k x = some (v, k')) (h : RR p k m)
    (hx : ∀ q', x = some (v, q') → KernOk p.n₀ p.d₀ p.B k.n q' m v y) :
    ∃ m' rv, y = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth := by
  unfold onN at he
  split at he
  · cases he
    obtain ⟨m', rv, h1, h2, h3, h4, h5, h6⟩ := hx _ rfl
    exact ⟨m', rv, h1, h2, h.low h3 h5 h6, h4⟩
  · cases he

/-- **A handler of the evaluator that returns is the handler of the interpreter.** -/
theorem evalExtS_sound (hT : TOK T) (hM : Arena.ArHandlers M T) (hN : NumHandlers M) (hK : EvalKernels M p.B)
    {f : String} {args : List KV} {v : KV} {rvs : List RuntimeValue} (he : evalExtS f args k = some (v, k'))
    (h : RR p k m) (hv : VRs args rvs) :
    ∃ m' rv, interpretSym M (sym f) rvs.toArray m = .ok (m', #[rv]) ∧ VR v rv ∧ RR p k' m' ∧ m'.depth = m.depth := by
  unfold evalExtS at he
  split at he
  · rename_i hf; subst hf
    split at he
    · rename_i s
      obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
      obtain rfl := hv1.nil
      split at he
      · rename_i k1 a ha
        cases he
        obtain ⟨h1, m', h2, h3, h4⟩ := h.alloc ha hs
        exact ⟨m', _, (hN.alloc _ _).trans h2, ⟨h1, rfl⟩, h3, h4⟩
      · cases he
    · cases he
  split at he
  · rename_i hf; subst hf
    split at he
    · rename_i a
      obtain ⟨_, _, rfl, ⟨hs, rfl⟩, hv1⟩ := hv.cons
      obtain rfl := hv1.nil
      split at he
      · rename_i k1 ha
        cases he
        obtain ⟨m', h2, h3, h4⟩ := h.free ha
        exact ⟨m', _, (hN.free _ _).trans h2, ⟨hs, rfl⟩, h3, h4⟩
      · cases he
    · cases he
  split at he
  · rename_i hf; subst hf
    rw [hM.free]
    exact evalFreeA_sound hT he h hv
  split at he
  · rename_i hf; subst hf
    exact onN_sound he h fun q' hq => evalLin_low (linOk_add hK.runs.add hK.add) hq h.num hv
  split at he
  · rename_i hf; subst hf
    exact onN_sound he h fun q' hq => evalLin_low (linOk_sub hK.runs.sub hK.sub) hq h.num hv
  split at he
  · rename_i hf; subst hf
    exact onN_sound he h fun q' hq => evalMul_low hK.runs.mul hK.mul hq h.num hv
  split at he
  · rename_i hf; subst hf
    exact onN_sound he h fun q' hq => evalShift_low hK.runs.shift hK.shift hq h.num hv
  · cases he

end PureVeir.Proof.NumAlloc
