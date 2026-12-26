module

public import PureVeir.Proof.Arena.NumRel
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Number arguments under the relation of the arena simulation

`MArg m a n`: the argument `a` is the number `n` for the model runtime: a box, or a number object at an address
that is 8 modulo 16. `arg_rel`: an argument that is a number in every world is the same number in all worlds and in
the arena; an object is the base of a live number cell.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr Norm lval scalarAt_unique LimbsAt Limbs)
open PureVeir.Proof.RcMain.Free (cntRep CntObj)

variable [NumB] {lo hi : Nat} {H L : List Cell} {M : W → MemoryState} {m : MemoryState}

/-- The argument `a` is the number `n` for the model runtime. -/
def MArg (m : MemoryState) (a n : Nat) : Prop := NatObj cntRep m a n ∧ (2 ^ 63 ≤ n → a % 16 = 8)

omit [NumB] in
theorem MArg.unique {a n n' : Nat} (h : MArg m a n) (h' : MArg m a n') : n = n' :=
  PureVeir.Proof.RcMain.Free.natObj_cntRep_unique h.1 h'.1

theorem inW_of_heapHolds {w : W} (hs : MSt H L M) {a k : Nat} (hk : 0 < k)
    (h : HeapHolds (M w) a k) : InW L w a k := by
  have hlt := h.lt
  have h1 := LiveHolds.checkAccess (LiveHolds.of_heapHolds h) (by omega)
  have h2 := inW_of_check hs.geo hs.sub (hs.live w) (p := ptrAt a) (k := UInt64.ofNat k) (fun h0 => by
    have := congrArg UInt64.toNat h0
    rw [UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega)] at this
    simp at this; omega) h1
  rwa [UInt64.toNat_ofNat_of_lt' (show k < 2 ^ 64 by omega), ptrAt_address (show a < 2 ^ 64 by omega)] at h2

omit [NumB] in
theorem bytesVal_unique {a k v v' : Nat} (h : BytesVal m a k v) (h' : BytesVal m a k v') : v = v' :=
  (PureVeir.Proof.RcMain.Free.rd_of_bytesVal h).symm.trans (PureVeir.Proof.RcMain.Free.rd_of_bytesVal h')

omit [NumB] in
theorem _root_.PureVeir.Proof.BytesVal.byte {a k v : Nat} (h : BytesVal m a k v) {i : Nat} (hi : i < k) :
    m.byte (UInt64.ofNat (a + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩ := by
  rw [h.2 i (by simpa using hi), leBytes_getElem]

omit [NumB] in
theorem _root_.PureVeir.Proof.BytesVal.mk' {a k v : Nat} (hv : v < 2 ^ (8 * k))
    (h : ∀ i, i < k → m.byte (UInt64.ofNat (a + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩) : BytesVal m a k v :=
  ⟨hv, fun i hi => by rw [leBytes_getElem]; exact h i (by simpa using hi)⟩

omit [NumB] in
/-- A value in bytes of the equal kind is the same in all worlds and in the arena. -/
theorem clean_val {c : Cell} {off k v : Nat} {w₀ : W} (hcl : ∀ i, i < k → CleanB M m c (off + i))
    (h : BytesVal (M w₀) (c.base w₀ + off) k v) :
    (∀ w, BytesVal (M w) (c.base w + off) k v) ∧ BytesVal m (c.y + off) k v := by
  have key : ∀ i, i < k → (∀ w, (M w).byte (UInt64.ofNat (c.base w + off + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩) ∧
      m.byte (UInt64.ofNat (c.y + off + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩ := by
    intro i hi
    obtain ⟨x, h1, h2⟩ := hcl i hi
    have h3 : x = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩ := by
      rw [← h1 w₀, ← Nat.add_assoc]; exact BytesVal.byte h hi
    refine ⟨fun w => by rw [Nat.add_assoc, h1 w, h3], ?_⟩
    rw [Nat.add_assoc, h2 (by rw [h3]), h3]
  exact ⟨fun w => .mk' h.1 fun i hi => (key i hi).1 w, .mk' h.1 fun i hi => (key i hi).2⟩

omit [NumB] in
/-- A word of a cell at an offset inside it. -/
theorem CleanW.sub {c : Cell} {j off k : Nat} (h : CleanW M m c j) (h1 : 8 * j ≤ off) (h2 : off + k ≤ 8 * j + 8) :
    ∀ i, i < k → CleanB M m c (off + i) := fun i hi => by
  have := h (off + i - 8 * j) (by omega)
  rwa [show 8 * j + (off + i - 8 * j) = off + i by omega] at this

/-- A live number cell is a live heap object of the arena run. -/
theorem MR.numHolds {Comp : ByteArray → Prop} (h : MR lo hi Comp H L M m none) {c : Cell} (hc : c ∈ L)
    (hf : c.fr = none) (hN : c.num = true) : HeapHolds m c.y c.n ∧ 65536 ≤ c.y := by
  obtain ⟨p, B, F, ha⟩ := h.ar
  obtain ⟨-, h2, o, ho, h3, h4, h5, h6, h7⟩ := ha.stack c hc 0 (by simp [Cell.af, hN])
  refine ⟨⟨o, ho, h3, h4.trans hf, by omega, by omega, by omega⟩, ?_⟩
  simp only [allocState] at h2; omega

/-- The object of a number argument: the base of a live number cell. -/
structure NumCell (H L : List Cell) (M : W → MemoryState) (m : MemoryState) (c : Cell) (n : Nat) : Prop where
  memH : c ∈ H
  memL : c ∈ L
  fr : c.fr = none
  num : c.num = true
  size : 32 ≤ c.n
  val : cntRep.At m c.y n
  valW : ∀ w, cntRep.At (M w) (c.base w) n
  /-- The digits are a live number cell of their own. -/
  digs : ∃ t ∈ L, t ≠ c ∧ t.fr = none ∧ t.num = true ∧ WordAt m (c.y + 24) t.y ∧
    ∀ w, BytesVal (M w) (c.base w + 24) 8 (t.base w)

/-- **A cell that is a number in every world** is the same number in the arena. -/
theorem cell_num {Comp : ByteArray → Prop} (h : MR lo hi Comp H L M m none) {c : Cell} (hcH : c ∈ H) (hf : c.fr = none)
    {a : W → Nat} (ha : ∀ w, cntRep.At (M w) (c.base w) (a w)) (hN : c.num = true) :
    ∃ n, (∀ w, a w = n) ∧ NumCell H L M m c n := by
  have hs := h.st
  have hG := hs.geo
  have hhit := hit_cell hG hs.sub hcH (off := 0) (k := 32) (by decide) (by decide) fun w => by
    obtain ⟨-, d, ls, hob, -⟩ := ha w
    have := Cell.base_lt hG hcH w
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    exact inW_of_heapHolds hs (by decide) hob.holds
  obtain ⟨hcL, hcn⟩ := hhit
  have hcn : 32 ≤ c.n := by omega
  have dg := h.dig c hcL hf hN
  have cl : ∀ j, j < 3 → CleanW M m c j := fun j hj =>
    (dg j (by omega)).resolve_right fun h0 => by have := h0.2.1; omega
  obtain ⟨d, ls, ha⟩ : ∃ (d : W → Nat) (ls : W → List Nat), ∀ w, 2 ^ 63 ≤ a w ∧ CntObj (M w) (c.base w) (d w) (ls w) ∧
      Norm (ls w) ∧ lval (ls w) = a w :=
    ⟨fun w => Classical.choose (ha w).2, fun w => Classical.choose (Classical.choose_spec (ha w).2), fun w =>
      ⟨(ha w).1, Classical.choose_spec (Classical.choose_spec (ha w).2)⟩⟩
  have h63 := fun w => (ha w).1
  have hob := fun w => (ha w).2.1
  have hnorm := fun w => (ha w).2.2.1
  have hval := fun w => (ha w).2.2.2
  -- the length
  obtain ⟨l1, l2⟩ := clean_val (w₀ := none) ((cl 2 (by omega)).sub (off := 16) (k := 8) (by omega) (by omega))
    (BytesVal.of_scalarAt (hob none).size)
  have hlen : ∀ w, (ls w).length = (ls none).length := fun w =>
    bytesVal_unique (BytesVal.of_scalarAt (hob w).size) (l1 w)
  have hpos : 0 < (ls none).length := by
    rcases Nat.eq_zero_or_pos (ls none).length with h0 | h0
    · have h1 := hval none; rw [List.length_eq_zero_iff.1 h0] at h1
      have h2 : (0 : Nat) = a none := h1
      have := h63 none; omega
    · exact h0
  -- the digits
  rcases dg 3 (by omega) with h3 | ⟨hce, -, t, htH, htf, htN, hte, htP1, htP2⟩
  · exfalso
    have hdd := (clean_val (w₀ := none) (h3.sub (off := 24) (k := 8) (by omega) (by omega))
      (BytesVal.of_scalarAt (hob none).digits)).1
    refine hit_clean hG hs.sub (a := d none) (k := 8) (by decide) fun w => ?_
    have he : d w = d none := bytesVal_unique (BytesVal.of_scalarAt (hob w).digits) (hdd w)
    rw [← he]
    have h4 := hlen w
    exact inW_of_heapHolds hs (by decide) ((hob w).limbs.1.sub (Nat.le_refl _) (by omega))
  have htb : ∀ w, d w = t.base w := fun w => by
    have := Cell.base_lt hG htH w
    refine bytesVal_unique (BytesVal.of_scalarAt (hob w).digits) (.mk' (by omega) fun i hi => ?_)
    rw [Nat.add_assoc]; exact htP1 w i hi
  obtain ⟨htL, htn⟩ := hit_cell hG hs.sub htH (off := 0) (k := 8 * (ls none).length) (by decide) (by omega) fun w => by
    have := Cell.base_lt hG htH w
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega), ← htb w, ← hlen w]
    exact inW_of_heapHolds hs (by have := hlen w; omega) (hob w).limbs.1
  have htc : ∀ j, j < (ls none).length → CleanW M m t j := fun j hj =>
    (h.dig t htL htf htN j (by omega)).resolve_right fun h0 => h0.1 hte
  have hwd : ∀ j (hj : j < (ls none).length), (∀ w, BytesVal (M w) (t.base w + 8 * j) 8 (ls none)[j]) ∧
      BytesVal m (t.y + 8 * j) 8 (ls none)[j] := fun j hj =>
    clean_val (w₀ := none) ((htc j hj).sub (Nat.le_refl _) (Nat.le_refl _))
      (.mk' (by simpa using (hob none).limbs.2.1 _ (List.getElem_mem hj)) fun i hi => by
        have := (hob none).limbs.2.2 j hj i hi; rwa [htb none] at this)
  have hls : ∀ w, ls w = ls none := by
    intro w
    refine List.ext_getElem (hlen w) fun j hj hj' => ?_
    refine bytesVal_unique (.mk' (by simpa using (hob w).limbs.2.1 _ (List.getElem_mem hj)) fun i hi => ?_)
      ((hwd j hj').1 w)
    have := (hob w).limbs.2.2 j hj i hi; rwa [htb w] at this
  have hval' : ∀ w, a w = a none := fun w => by rw [← hval w, ← hval none, hls w]
  obtain ⟨hyh, -⟩ := h.numHolds hcL hf hN
  obtain ⟨hth, htlow⟩ := h.numHolds htL htf htN
  have sc : ∀ {off k v : Nat}, off + k ≤ 32 → BytesVal m (c.y + off) k v → ScalarAt m (c.y + off) k v :=
    fun h1 h2 => ⟨h2.1, by simpa using hyh.sub (by omega) (by omega), h2.2⟩
  have hty : t.y < 2 ^ 64 := by have := hth.lt; omega
  refine ⟨a none, hval', hcH, hcL, hf, hN, hcn, ⟨h63 none, t.y, ls none, ⟨?_, hyh.sub (Nat.le_refl _) (by omega), ?_, ?_,
    sc (by omega) l2, sc (by omega) (.mk' (by omega) fun i hi => ?_), ⟨hth.sub (Nat.le_refl _) (by omega),
      (hob none).limbs.2.1, fun k hk i hi => (hwd k hk).2.byte hi⟩, htlow⟩, hnorm none, hval none⟩, fun w => ?_,
      t, htL, fun e => hce (by rw [← e]; exact hte), htf, htN, sc (by omega) (.mk' (by omega) fun i hi => ?_),
      fun w => by rw [← htb w]; exact BytesVal.of_scalarAt (hob w).digits⟩
  · have := (hG.al c hcH).2.1; omega
  · exact sc (by omega) (clean_val (w₀ := none) ((cl 0 (by omega)).sub (off := 7) (k := 1) (by omega) (by omega))
      (BytesVal.of_scalarAt (hob none).tag)).2
  · exact sc (by omega) (clean_val (w₀ := none) ((cl 1 (by omega)).sub (off := 8) (k := 1) (by omega) (by omega))
      (BytesVal.of_scalarAt (hob none).sign)).2
  · rw [Nat.add_assoc]; exact htP2 i hi
  · rw [← hval' w]; exact ⟨h63 w, d w, ls w, hob w, hnorm w, hval w⟩
  · rw [Nat.add_assoc]; exact htP2 i hi

/-- **An argument that is a number in every world.** -/
theorem arg_rel {Comp : ByteArray → Prop} (h : MR lo hi Comp H L M m none) {v : W → RuntimeValue} {u : RuntimeValue}
    (hv : HV H v u) {p : W → Pointer} (hp : ∀ w, v w = .addr (.val (p w))) {a : W → Nat}
    (ha : ∀ w, MArg (M w) (p w).address.toNat (a w)) :
    ∃ (n : Nat) (q : Pointer), u = .addr (.val q) ∧ (∀ w, a w = n) ∧ NatObj cntRep m q.address.toNat n ∧
      ((n < 2 ^ 63 ∧ (∀ w, p w = q) ∧ q.address.toNat = boxWord n) ∨
        ∃ c, NumCell H L M m c n ∧ (∀ w, p w = ptrAt (c.base w)) ∧ q = ptrAt c.y) := by
  rcases hv with ⟨x, y, h1, rfl, h2⟩ | ⟨c, hcH, hf, h1, rfl⟩
  · have hx : ∀ w, x = .val (p w) := fun w => by have := (h1 w).symm.trans (hp w); simpa using this
    have hpe : ∀ w, p w = p none := fun w => by have := (hx w).symm.trans (hx none); simpa using this
    have hy : y = .val (p none) := by
      rcases h2 with h2 | h2
      · rw [h2] at hx; cases hx none
      · rw [h2]; exact hx none
    subst hy
    have hbox : ∀ w, a w < 2 ^ 63 ∧ (p none).address.toNat = boxWord (a w) := by
      by_cases hodd : (p none).address.toNat % 2 = 1
      · intro w
        have h3 := (ha w).1
        rw [hpe w] at h3
        rcases h3 with h3 | ⟨-, h3⟩
        · exact h3
        · have := (cntRep.tag h3).2.1; omega
      · exfalso
        refine hit_clean h.st.geo h.st.sub (a := (p none).address.toNat) (k := 32) (by decide) fun w => ?_
        have h3 := (ha w).1
        rw [hpe w] at h3
        rcases h3 with ⟨-, h3⟩ | ⟨-, -, d, ls, h3, -⟩
        · rw [h3] at hodd; simp only [boxWord] at hodd; omega
        · exact inW_of_heapHolds h.st (by decide) h3.holds
    have hb := hbox none
    refine ⟨a none, p none, rfl, fun w => ?_, .inl hb, .inl ⟨hb.1, hpe, hb.2⟩⟩
    have h3 := (hbox w).2; rw [hb.2] at h3; simp only [boxWord] at h3; omega
  · have hpc : ∀ w, p w = ptrAt (c.base w) := fun w => by have := (hp w).symm.trans (h1 w); simpa using this
    have hpn : ∀ w, (p w).address.toNat = c.base w := fun w => by
      have := Cell.base_lt h.st.geo hcH w
      rw [hpc w]; exact ptrAt_address (by omega)
    have hobj : ∀ w, 2 ^ 63 ≤ a w ∧ cntRep.At (M w) (c.base w) (a w) := fun w => by
      have h3 := (ha w).1
      rw [hpn w] at h3
      rcases h3 with ⟨-, h3⟩ | h3
      · have := Cell.base_mod h.st.geo hcH w; rw [h3] at this; simp only [boxWord] at this; omega
      · exact h3
    have hN : c.num = true := (Cell.base_num c none).1 (by rw [← hpn]; exact (ha none).2 (hobj none).1)
    obtain ⟨n, h3, h4⟩ := cell_num h hcH hf (fun w => (hobj w).2) hN
    have hy := (h.numHolds h4.memL hf hN).1.lt
    exact ⟨n, ptrAt c.y, rfl, h3, .inr ⟨by rw [← h3 none]; exact (hobj none).1, by
      rw [ptrAt_address (by omega)]; exact h4.val⟩, .inr ⟨c, h4, hpc, rfl⟩⟩

end PureVeir.Proof.Arena
