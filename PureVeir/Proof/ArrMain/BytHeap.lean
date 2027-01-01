module

public import PureVeir.Proof.ArrMain.Contract
public import PureVeir.Proof.ArrMain.Run
public import PureVeir.Proof.ArrFront.BytSem
public import PureVeir.Proof.Arena.Copy
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all PureVeir.Semantics.Builtins

/-!
# Byte arrays on the main heap: cells and changes in place

A byte array owns no reference, so a change of its bytes changes neither the entries of the heap nor the references.

* `Both C D q len m₀ m m₀' m'`: one change of the bytes `[q, q + len)`, on the memory and on its view; `both_word`,
  `both_byte`, `both_cpy` are the three changes that the code makes;
* `Cell.both`, `Cell.headerB`, `Cell.enterB`: a new byte array is a cell until its bytes are written;
* **`StA.both`**: a change in place of a byte array of count 1, past its count word;
* `StA.byt`: a byte array value at a reference is a byte object of the heap.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Arr

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free.Reu (rankAny Held Keep SVal SVals SVals_iff CntR)

attribute [local instance] rankAny

/-! ## One change on the memory and on its view -/

/-- The change of the bytes `[q, q + len)`. -/
structure Both (C D : List Nat) (q len : Nat) (m₀ m m₀' m' : MemoryState) : Prop where
  so : SameOutside m m' q len
  so₀ : SameOutside m₀ m₀' q len
  view : CountViewD C D m₀' m'
  inv : HeapInv m₀'

section
variable {C D : List Nat} {q len a b n : Nat} {m₀ m m₀' m' : MemoryState}

theorem both_mk (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀) (s : SameOutside m m' q len)
    (s₀ : SameOutside m₀ m₀' q len)
    (hin : ∀ i, i < len → m₀'.byte (UInt64.ofNat (q + i)) = m'.byte (UInt64.ofNat (q + i))) :
    Both C D q len m₀ m m₀' m' := by
  refine ⟨s, s₀, ⟨by rw [s.objects, s₀.objects, hv.size], fun i hi => ?_, by rw [s.globals, s₀.globals, hv.globals],
    fun b hb hC => ?_⟩, by unfold HeapInv GlobalsInRange; rw [s₀.objects, s₀.globals]; exact hinv⟩
  · have hi' : i < m₀.objects.size := by rw [← s₀.objects]; exact hi
    have := hv.objects i hi'
    simp only [s.objects, s₀.objects]
    exact this
  · by_cases hr : q ≤ b ∧ b < q + len
    · have := hin (b - q) (by omega)
      rwa [show q + (b - q) = b by omega] at this
    · rw [s.bytes b hb (by omega), s₀.bytes b hb (by omega)]; exact hv.bytes b hb hC

/-- A byte value moves with the byte. -/
theorem bytesVal1_of {v p p' : Nat} (h : BytesVal m p 1 v) (hb : m'.byte (UInt64.ofNat p') = m.byte (UInt64.ofNat p)) :
    BytesVal m' p' 1 v := by
  refine ⟨h.1, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  obtain rfl : j = 0 := by omega
  rw [Nat.add_zero, hb]; exact h.2 0 hj

/-- The store of a word. -/
theorem both_word (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀) {v : RuntimeValue} (hw : IsWord v n)
    (hl : LiveHolds m b 8) (hl₀ : LiveHolds m₀ b 8) (h0 : b ≠ 0) :
    ∃ m' m₀', m.llvmStore (ptrAt b) v = .ok m' ∧ BytesVal m' b 8 n ∧ BytesVal m₀' b 8 n ∧ Both C D b 8 m₀ m m₀' m' := by
  have hlt := hl.lt
  obtain ⟨m', hs⟩ := hw.ok hl h0
  obtain ⟨m₀', hs₀⟩ := hw.ok hl₀ h0
  obtain ⟨hb, hso⟩ := hw.val (by omega) hs
  obtain ⟨hb₀, hso₀⟩ := hw.val (by omega) hs₀
  exact ⟨m', m₀', hs, hb, hb₀, both_mk hv hinv hso hso₀ fun i hi => by
    rw [hb.2 i (by simpa using hi), hb₀.2 i (by simpa using hi)]⟩

/-- The byte `n` as a machine value. -/
def w8 (n : Nat) : RuntimeValue := .int 8 (.val (BitVec.ofNat 8 n))

theorem store8_val (hn : n < 256) (ha : a < 2 ^ 64) (hs : m.llvmStore (ptrAt a) (w8 n) = .ok m') :
    BytesVal m' a 1 n ∧ SameOutside m m' a 1 := by
  obtain ⟨h1, h2, -, -⟩ := MemoryState.llvmStore_objects hs
  have hpa : (ptrAt a).address.toNat = a := ptrAt_address ha
  have hsb : storeBytes (w8 n) = 1 := rfl
  refine ⟨⟨by simpa using hn, fun j hj => ?_⟩, h1, h2, fun b hb hd => ?_⟩
  · simp only [leBytes_length] at hj
    rw [leBytes_getElem]
    exact llvmStore_int_bytes' (w := 8) (by simp) (by simpa using hn) ha hs (by omega)
  · exact llvmStore_byte_other hs hb (by rw [hpa, hsb]; omega) (by rw [hpa, hsb]; exact hd)

/-- The store of a byte. -/
theorem both_byte (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀) (hn : n < 256)
    (hl : LiveHolds m b 1) (hl₀ : LiveHolds m₀ b 1) (h0 : b ≠ 0) :
    ∃ m' m₀', m.llvmStore (ptrAt b) (w8 n) = .ok m' ∧ BytesVal m' b 1 n ∧ BytesVal m₀' b 1 n ∧
      Both C D b 1 m₀ m m₀' m' := by
  have hlt := hl.lt
  obtain ⟨m', hs⟩ := llvmStore_int_ok (w := 8) (by simp) hl h0 (BitVec.ofNat 8 n)
  obtain ⟨m₀', hs₀⟩ := llvmStore_int_ok (w := 8) (by simp) hl₀ h0 (BitVec.ofNat 8 n)
  obtain ⟨hb, hso⟩ := store8_val hn (by omega) hs
  obtain ⟨hb₀, hso₀⟩ := store8_val hn (by omega) hs₀
  exact ⟨m', m₀', hs, hb, hb₀, both_mk hv hinv hso hso₀ fun i hi => by
    rw [hb.2 i (by simpa using hi), hb₀.2 i (by simpa using hi)]⟩

/-- **The copy of the bytes `xs`** from `a` to `b`. -/
theorem both_cpy (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀) {xs : List Nat}
    (ha : LiveHolds m a xs.length) (ha₀ : LiveHolds m₀ a xs.length) (hb : LiveHolds m b xs.length)
    (hb₀ : LiveHolds m₀ b xs.length) (h1 : a ≠ 0) (h2 : b ≠ 0) (hd : a + xs.length ≤ b ∨ b + xs.length ≤ a)
    (hs : ∀ i (hi : i < xs.length), BytesVal m (a + i) 1 xs[i])
    (hs₀ : ∀ i (hi : i < xs.length), BytesVal m₀ (a + i) 1 xs[i]) :
    ∃ m' m₀', m.memcpy (ptrAt b) (ptrAt a) xs.length = .ok m' ∧
      (∀ i (hi : i < xs.length), BytesVal m' (b + i) 1 xs[i]) ∧
      (∀ i (hi : i < xs.length), BytesVal m₀' (b + i) 1 xs[i]) ∧ Both C D b xs.length m₀ m m₀' m' := by
  have key : ∀ {n : MemoryState}, LiveHolds n a xs.length → LiveHolds n b xs.length →
      (∀ i (hi : i < xs.length), BytesVal n (a + i) 1 xs[i]) →
      ∃ n', n.memcpy (ptrAt b) (ptrAt a) xs.length = .ok n' ∧ SameOutside n n' b xs.length ∧
        ∀ i (hi : i < xs.length), BytesVal n' (b + i) 1 xs[i] := by
    intro n ha hb hs
    have := ha.lt
    have := hb.lt
    obtain ⟨n', e, so, -, -, hc⟩ := PureVeir.Proof.Arena.copy_one (o := 0) (len := xs.length) ha hb ⟨by omega, by omega⟩
      ⟨by omega, by omega⟩ (by omega) (Nat.le_refl _) (.inr hd)
    refine ⟨n', e, so, fun i hi => bytesVal1_of (hs i hi) ?_⟩
    have h3 := (hs i hi).2 0 (by simp)
    rw [Nat.add_zero] at h3
    rw [hc i hi, Nat.zero_add]
    exact PureVeir.Proof.Arena.cpB_clean (by rw [h3])
  obtain ⟨m', e, so, h3⟩ := key ha hb hs
  obtain ⟨m₀', e₀, so₀, h4⟩ := key ha₀ hb₀ hs₀
  refine ⟨m', m₀', e, h3, h4, both_mk hv hinv so so₀ fun i hi => ?_⟩
  have h5 := (h3 i hi).2 0 (by simp)
  have h6 := (h4 i hi).2 0 (by simp)
  rw [Nat.add_zero] at h5 h6
  rw [h5, h6]
end

/-! ## A byte object across one change -/

section
variable {n n' : MemoryState} {a q len cap b k : Nat} {bs : List Nat}

/-- A change past the bytes that are in use, or of the bytes and the length as given. -/
theorem byteObj_upd {bs' : List Nat} (h : ByteObjAt n a bs) (hcw : WordAt n (a + 16) cap) (so : SameOutside n n' q len)
    (h1 : a + 8 ≤ q) (h2 : q + len ≤ a + 16 ∨ a + 24 ≤ q) (hle : bs'.length ≤ cap)
    (hsz : BytesVal n' (a + 8) 8 bs'.length) (hel : ∀ k (hk : k < bs'.length), BytesVal n' (a + 24 + k) 1 bs'[k]) :
    ByteObjAt n' a bs' ∧ WordAt n' (a + 16) cap := by
  obtain ⟨hev, h7, h6, -, cap', hcap, hcw', hhh, -⟩ := h
  have := PtrAt.unique hcw' hcw
  subst this
  have hlt := hhh.lt
  have hh' : HeapHolds n' a (24 + cap') := HeapHolds.of_objects so.objects hhh
  have hc : WordAt n' (a + 16) cap' := ScalarAt.same so hcw (by omega)
  exact ⟨⟨hev, ScalarAt.same so h7 (by omega), ScalarAt.same so h6 (by omega),
    ⟨hsz.1, hh'.sub (by omega) (by simp only [leBytes_length]; omega), hsz.2⟩, cap', ⟨hle, hcap.2⟩, hc, hh',
    fun k hk => ⟨(hel k hk).1, hh'.sub (by omega) (by simp only [leBytes_length]; omega), (hel k hk).2⟩⟩, hc⟩

theorem _root_.PureVeir.Proof.ByteObjAt.el (h : ByteObjAt n a bs) (hk : k < bs.length) : BytesVal n (a + 24 + k) 1 bs[k] := by
  obtain ⟨-, -, -, -, _, -, -, -, h⟩ := h; exact BytesVal.of_scalarAt (h k hk)

theorem _root_.PureVeir.Proof.ByteObjAt.sz (h : ByteObjAt n a bs) : BytesVal n (a + 8) 8 bs.length := BytesVal.of_scalarAt h.2.2.2.1

theorem _root_.PureVeir.Proof.ByteObjAt.capa (h : ByteObjAt n a bs) : ∃ cap, bs.length ≤ cap ∧ cap ≤ 2 ^ 32 ∧ WordAt n (a + 16) cap ∧
    HeapHolds n a (24 + cap) := by
  obtain ⟨-, -, -, -, cap, h1, h2, h3, -⟩ := h; exact ⟨cap, h1.1, h1.2, h2, h3⟩

/-- **One byte is replaced.** -/
theorem byteObj_set (h : ByteObjAt n a bs) (hcw : WordAt n (a + 16) cap) (so : SameOutside n n' (a + 24 + k) 1)
    (hk : k < bs.length) (hb : BytesVal n' (a + 24 + k) 1 b) : ByteObjAt n' a (bs.set k b) ∧ WordAt n' (a + 16) cap := by
  obtain ⟨cap', h1, h2, h3, h4⟩ := h.capa
  have := PtrAt.unique h3 hcw
  subst this
  have hlt := h4.lt
  refine byteObj_upd h hcw so (by omega) (by omega) (by simpa using h1) ?_ fun j hj => ?_
  · rw [List.length_set]; exact h.sz.of_sameOutside so (by omega) (by omega)
  · simp only [List.length_set] at hj
    by_cases hjk : j = k
    · subst hjk; simpa only [List.getElem_set_self] using hb
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      exact (h.el hj).of_sameOutside so (by omega) (by omega)

/-- A change past the bytes in use. -/
theorem byteObj_past (h : ByteObjAt n a bs) (hcw : WordAt n (a + 16) cap) (so : SameOutside n n' (a + 24 + bs.length) len)
    : ByteObjAt n' a bs ∧ WordAt n' (a + 16) cap := by
  obtain ⟨cap', h1, h2, h3, h4⟩ := h.capa
  have := PtrAt.unique h3 hcw
  subst this
  have hlt := h4.lt
  exact byteObj_upd h hcw so (by omega) (by omega) h1 (h.sz.of_sameOutside so (by omega) (by omega))
    fun j hj => (h.el hj).of_sameOutside so (by omega) (by omega)

/-- **The new length** takes in the bytes `cs` past those in use. -/
theorem byteObj_size {cs : List Nat} (h : ByteObjAt n a bs) (hcw : WordAt n (a + 16) cap) (so : SameOutside n n' (a + 8) 8)
    (hle : bs.length + cs.length ≤ cap) (hsz : BytesVal n' (a + 8) 8 (bs.length + cs.length))
    (hcs : ∀ j (hj : j < cs.length), BytesVal n (a + 24 + bs.length + j) 1 cs[j]) :
    ByteObjAt n' a (bs ++ cs) ∧ WordAt n' (a + 16) cap := by
  obtain ⟨cap', h1, h2, h3, h4⟩ := h.capa
  have := PtrAt.unique h3 hcw
  subst this
  have hlt := h4.lt
  refine byteObj_upd h hcw so (by omega) (by omega) (by simpa using hle) (by simpa using hsz) fun j hj => ?_
  simp only [List.length_append] at hj
  by_cases hjk : j < bs.length
  · rw [List.getElem_append_left hjk]
    exact (h.el hjk).of_sameOutside so (by omega) (by omega)
  · rw [List.getElem_append_right (by omega)]
    have := hcs (j - bs.length) (by omega)
    rw [show a + 24 + bs.length + (j - bs.length) = a + 24 + j by omega] at this
    exact this.of_sameOutside so (by omega) (by omega)
end

variable [NumM] [LiveB] {R : RtCtx} {K U G : List CEnt} {X D T Tk : List Nat} {m₀ m m₀' m' : MemoryState} {e g : CEnt}
  {q len : Nat}

/-! ## A cell -/

/-- The bytes of a cell are live, on the memory and on the view. -/
theorem Cell.live2 (h : Cell K X U D m₀ m G T e) {b k : Nat} (h1 : e.a ≤ b) (h2 : b + k ≤ e.a + e.s) :
    LiveHolds m b k ∧ LiveHolds m₀ b k := by
  have key : ∀ {n : MemoryState}, ObjAt n e.i e.a e.s → LiveHolds n b k := fun ⟨o, hoi, hl, _, hb, hs, _⟩ =>
    ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  exact ⟨key h.obj, key (Live.Bor.objAt_view h.view h.obj)⟩

/-- **A change inside the cell.** -/
theorem Cell.both (h : Cell K X U D m₀ m G T e) (hb : Both (U.map CEnt.a) D q len m₀ m m₀' m') (h1 : e.a ≤ q)
    (h2 : q + len ≤ e.a + e.s) : Cell K X U D m₀' m' G T e ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  obtain ⟨o, hoi, ho⟩ := h.obj
  refine ⟨⟨hb.view, hb.inv, h.heap.frameIn h.mem h.out h.outK hb.so h1 h2, h.closed, h.mem, h.out, h.even, h.ne0,
    ⟨o, by rw [hb.so.objects]; exact hoi, ho⟩, fun j o hj => h.uniq j o (by rw [← hb.so.objects]; exact hj),
    fun j o hj => h.excl j o (by rw [← hb.so.objects]; exact hj)⟩, ?_⟩
  exact (Keep.refl G _ m₀).write h.view h.heap.toCHeapX h.mem (h.heap.out_held h.mem h.even h.out) (fun _ he _ => he)
    hb.so₀.objects hb.so₀.globals fun b hb' hd => hb.so₀.bytes b hb' (by omega)

/-- The header of a new byte array: count 1, tag 248, the length `n` and the capacity `cap`. -/
structure HdrB (m : MemoryState) (e : CEnt) (n cap : Nat) : Prop where
  count : BytesVal m e.a 4 1
  other : BytesVal m (e.a + 6) 1 0
  tag : BytesVal m (e.a + 7) 1 248
  size : BytesVal m (e.a + 8) 8 n
  capa : BytesVal m (e.a + 16) 8 cap
  len : e.s = 24 + cap

omit [NumM] [LiveB] in
theorem hdrB_bytes {a : Nat} (h : BytesVal m a 8 bytHdr1) :
    BytesVal m a 4 1 ∧ BytesVal m (a + 6) 1 0 ∧ BytesVal m (a + 7) 1 248 := by
  have hb : ∀ j, j < 8 → m.byte (UInt64.ofNat (a + j)) = ⟨UInt8.ofNat (bytHdr1 / 2 ^ (8 * j)), 0⟩ := fun j hj => by
    have := h.2 j (by simpa using hj)
    rwa [leBytes_getElem] at this
  refine ⟨⟨by decide, fun j hj => ?_⟩, ⟨by decide, fun j hj => ?_⟩, ⟨by decide, fun j hj => ?_⟩⟩ <;>
    simp only [leBytes_length] at hj <;> rw [leBytes_getElem]
  · rw [hb j (by omega)]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  · obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hb 6 (by omega)]; rfl
  · obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hb 7 (by omega)]; rfl

/-- The three stores of the header. -/
theorem Cell.headerB (h : Cell K X U D m₀ m G T e) {n cap : Nat} (hn : n < 2 ^ 64) (hcap : cap < 2 ^ 64)
    (hs : e.s = 24 + cap) :
    ∃ m1 m2 m3, m.llvmStore (ptrAt e.a) (w64 bytHdr1) = .ok m1 ∧ m1.llvmStore (ptrAt (e.a + 8)) (w64 n) = .ok m2 ∧
      m2.llvmStore (ptrAt (e.a + 16)) (w64 cap) = .ok m3 ∧ HdrB m3 e n cap ∧ InObj e m m3 ∧
      ∃ m₀', Cell K X U D m₀' m3 G T e ∧ Keep G (T ++ G.map CEnt.a) m₀ G m₀' := by
  have hlt := h.lt
  obtain ⟨m1, e1, b1, s1, n1, c1, k1⟩ := h.store (d := 0) (isWord_64 (n := bytHdr1) (by decide)) (by omega)
  obtain ⟨m2, e2, b2, s2, n2, c2, k2⟩ := c1.store (d := 8) (isWord_64 hn) (by omega)
  obtain ⟨m3, e3, b3, s3, n3, c3, k3⟩ := c2.store (d := 16) (isWord_64 hcap) (by omega)
  have b1' := (b1.of_sameOutside s2 (by omega) (by omega)).of_sameOutside s3 (by omega) (by omega)
  obtain ⟨h1, h2, h3⟩ := hdrB_bytes b1'
  exact ⟨m1, m2, m3, e1, e2, e3, ⟨h1, h2, h3, b2.of_sameOutside s3 (by omega) (by omega), b3, hs⟩,
    ⟨s3.objects.trans (s2.objects.trans s1.objects), s3.globals.trans (s2.globals.trans s1.globals), fun b hb hd =>
      (s3.bytes b hb (by omega)).trans ((s2.bytes b hb (by omega)).trans (s1.bytes b hb (by omega)))⟩, n3, c3,
    (k1.trans k2 fun _ h => h).trans k3 fun _ h => h⟩

/-- **The cell with its bytes enters the heap** as a byte array of count 1. -/
theorem Cell.enterB [HasArr] {cap : Nat} {bs : List Nat} (h : Cell K X U D m₀ m G Tk e) (hws : e.ws = [])
    (hh : HdrB m e bs.length cap) (hl : bs.length ≤ cap) (hc : cap ≤ 2 ^ 32)
    (hs : ∀ k (hk : k < bs.length), BytesVal m (e.a + 24 + k) 1 bs[k]) :
    Reu.CHeapX K X U m (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧ CByt m e 1 ∧ ByteObjAt m₀ e.a bs ∧
      WordAt m₀ (e.a + 16) cap ∧ total (e :: G) (e.a :: Tk) = total G Tk + 1 := by
  have hlt := h.lt
  have hlen : e.s = 24 + cap := hh.len
  have mk : ∀ {n : MemoryState}, ObjAt n e.i e.a e.s → (∀ b k v, e.a + 6 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v →
      ScalarAt n b k v) → ByteObjAt n e.a bs := fun ho hv =>
    ⟨h.even, hv _ _ _ (by omega) (by omega) hh.tag, hv _ _ _ (by omega) (by omega) hh.other,
      hv _ _ _ (by omega) (by omega) hh.size, cap, ⟨hl, hc⟩, hv _ _ _ (by omega) (by omega) hh.capa,
      ho.heapHolds (Nat.le_refl _) (by omega), fun k hk => hv _ _ _ (by omega) (by omega) (hs k hk)⟩
  have ha := mk h.obj fun b k v h1 h2 hb => h.obj.scalarAt (by omega) h2 hb
  have ha₀ := mk (Live.Bor.objAt_view h.view h.obj) fun b k v h1 h2 hb => h.viewVal h1 h2 hb
  have hcb : CByt m e 1 := ⟨h.ne0, h.obj, h.uniq, hh.count, hws, ⟨bs, ha⟩, fun cap' h' => by
    have := PtrAt.unique h' (h.obj.scalarAt (by omega) (by omega) hh.capa)
    subst this; omega, h.excl⟩
  have hh' : Free.CHeapX (e.i :: (X ++ K.map CEnt.i)) U m G ([] ++ Tk) := h.heap.toCHeapX
  obtain ⟨h1, h2⟩ := CHeapX.enterA (e := e) (U' := U) (m' := m) hh' h.closed hws (cByt_any hcb) h.heap.udisj
    h.mem h.heap.sub (fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact h.out g hg hga)
    (fun _ _ _ c => c) h.heap.uobj h.heap.uidx (fun _ _ hi _ => hi)
  have hni : arrI e = none := arrI_none (by rw [hws]; simp)
  refine ⟨⟨h1, fun k hk => ?_, h.heap.tnd⟩, h2, hcb, ha₀, h.viewVal (by omega) (by omega) hh.capa,
    total_new G [] Tk e hws hni⟩
  have ht := h.heap.toks k hk
  refine ⟨ht.mem, ht.ws, fun g hg => ?_, fun hm => ht.notX (List.mem_cons_of_mem _ hm), ht.obj⟩
  rcases List.mem_cons.mp hg with rfl | hg
  · exact (h.outK k hk).symm
  · exact ht.notG g hg

/-! ## A change in place -/

/-- **A change of a byte array of count 1 in place.** The entries of the heap and the references stay as they are. -/
theorem StA.both [HasArr] {bs' : List Nat} {cap : Nat} (h : StA K U D m₀ m G (g.a :: T)) (hg : g ∈ G)
    (h1 : refs G (g.a :: T) g.a = 1) (hB : CByt m g 1) (hcw : WordAt m (g.a + 16) cap)
    (hb : Both (U.map CEnt.a) D q len m₀ m m₀' m') (hq : g.a + 8 ≤ q) (hql : q + len ≤ g.a + g.s)
    (hO : ByteObjAt m' g.a bs') (hcw' : WordAt m' (g.a + 16) cap) :
    StA K U D m₀' m' G (g.a :: T) ∧ CByt m' g 1 ∧ Keep G T m₀ G m₀' := by
  have hgU := h.heap.sub g hg
  have hlt := hB.lt
  have hs := hb.so
  obtain ⟨o, hoi, ho⟩ := hB.obj
  have hB' : CByt m' g 1 := ⟨hB.ne0, ⟨o, by rw [hs.objects]; exact hoi, ho⟩,
    fun j o hj => hB.uniq j o (by rw [← hs.objects]; exact hj), hB.count.of_sameOutside hs (by omega) (by omega), hB.ws,
    ⟨bs', hO⟩, fun cap' h' => PtrAt.unique h' hcw' ▸ hB.inside cap hcw,
    fun j o hj => hB.excl j o (by rw [← hs.objects]; exact hj)⟩
  have hK : Keep G T m₀ G m₀' := (Keep.refl G T m₀).write h.view h.heap.toCHeapX hgU
    (Live.Reu.Held.ne_unique hB.even h1) (fun _ he _ => he) hb.so₀.objects hb.so₀.globals
    fun b hb' hd => hb.so₀.bytes b hb' (by omega)
  have hH := h.heap
  refine ⟨⟨hb.view, hb.inv, ⟨⟨hH.udisj, hH.sub, hH.nodup, fun e he => ?_, fun p hp => ?_,
    fun e he => by rw [hs.objects]; exact hH.uobj e he, fun e he => by rw [hs.objects]; exact hH.uidx e he,
    fun hon => ⟨fun i o hi => (hH.live hon).all i o (by rw [← hs.objects]; exact hi), (hH.live hon).pos,
      (hH.live hon).ord⟩⟩, fun k hk => ?_, hH.tnd⟩, h.closed⟩, hB', hK⟩
  · by_cases hea : e.a = g.a
    · obtain rfl := hH.udisj.eq_of_a (hH.sub e he) hgU hea
      rw [h1]; exact cByt_any hB'
    · have hd := (hH.udisj.disj e (hH.sub e he) g hgU hea).2
      exact (hH.obj e he).of_sameOutside hs (by omega)
  · rcases hH.valid p hp with h1 | h1 | ⟨h2, h0, hb, j, b, s, ho, h3, h4, hU⟩
    · exact .inl h1
    · exact .inr (.inl h1)
    · have hd := (hU g hgU).2
      have hlt := objAt_lt ho
      obtain ⟨o, h5, h6⟩ := ho
      exact .inr (.inr ⟨h2, h0, hb.congr fun j hj => hs.bytes _ (by omega) (by omega), j, b, s,
        ⟨o, by rw [hs.objects]; exact h5, h6⟩, h3, h4, hU⟩)
  · have hk' := hH.toks k hk
    have hd := (hH.udisj.disj k hk'.mem g hgU (hk'.notG g hg).symm).2
    exact ⟨hk'.mem, hk'.ws, hk'.notG, hk'.notX, hk'.obj.of_sameOutside hs (by omega)⟩

/-- The bytes of a byte array entry are live, on the memory and on the view. -/
theorem StA.live2B {n b k : Nat} (h : StA K U D m₀ m G T) (hB : CByt m g n) (h1 : g.a ≤ b)
    (h2 : b + k ≤ g.a + g.s) : LiveHolds m b k ∧ LiveHolds m₀ b k := by
  have key : ∀ {n : MemoryState}, ObjAt n g.i g.a g.s → LiveHolds n b k := fun ⟨o, hoi, hl, _, hb, hs, _⟩ =>
    ⟨o, Array.mem_of_getElem? hoi, hl, by omega, by omega, by omega⟩
  exact ⟨key hB.obj, key (Live.Bor.objAt_view h.view hB.obj)⟩

/-! ## Values -/

omit [NumM] [LiveB] in
theorem arrOfI?_byt {v : IVal} {bs : List Nat} (h : bytesOfI? v = some bs) : arrOfI? v = none := by
  unfold bytesOfI? at h
  split at h
  · rename_i i os sc
    split at h
    · rename_i hn
      have hn := eq_of_beq hn
      unfold arrOfI?
      split
      · rename_i i' l sc' he
        cases he
        simp [hn]
      · rfl
    · cases h
  · cases h

/-- **A byte array value at a reference**: its object is a byte array of the heap. -/
theorem StA.byt (h : StA K U D m₀ m G Tk) {va : IVal} {bs : List Nat} {a : Nat} (hx : bytesOfI? va = some bs)
    (hr : RObj R.arrs m₀ va a) (hp : a % 2 = 1 ∨ a ∈ Tk ++ G.flatMap CEnt.ws) :
    ∃ g ∈ G, g.a = a ∧ ByteObjAt m₀ g.a bs ∧ ByteObjAt m g.a bs ∧ CByt m g (refs G Tk g.a) := by
  have ho : ByteObjAt m₀ a bs := rx_byt_inv (E := encL) hx (arrs_iff.mp hr) (arrOfI?_byt hx) rfl
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ((h.closed a (hp.resolve_left (by have := ho.1; omega))).resolve_left
    (by have := ho.1; omega))
  obtain ⟨hB, ho'⟩ := cByt_view h.view h.heap.udisj (h.heap.sub g hg) (h.heap.obj g hg) ho
  exact ⟨g, hg, rfl, ho, ho', hB⟩

omit [NumM] [LiveB] in
/-- A byte object is related to the canonical value of its bytes. -/
theorem robj_byt {bs : List Nat} {a : Nat} (h : ByteObjAt m a bs) : RObj R.arrs m (Impure.bytesI bs) a :=
  arrs_iff.mpr (.byt (arrOfI?_byt (ArrF.bytesOfI?_bytesI bs)) rfl (ArrF.bytesOfI?_bytesI bs) h)

end PureVeir.Proof.RcMain.Free.Arr
