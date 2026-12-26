module

public import PureVeir.Proof.Arena.SoundD
public import PureVeir.Proof.Memcpy
public import PureVeir.Proof.InlineDec.Basic
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic
import all Veir.Data.LLVM.Byte.Basic
import all Veir.ForLean
import all Veir.IR.Attribute
import all Veir.Data.Pointer.Basic

/-!
# `memcpy` under the relation

`copyLoop_bytes`: the bytes after a copy, poison bits included. `copy_sound`: the rule of `stCpy`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The copy of a byte: the value bits under a poison bit are cleared. -/
def cpB (b : MemoryByte) : MemoryByte := ⟨b.value &&& ~~~b.poison, b.poison⟩

theorem cpB_clean {b : MemoryByte} (h : b.poison = 0) : cpB b = b := by
  obtain ⟨v, p⟩ := b
  simp only at h; subst h
  simp only [cpB]
  congr 1
  apply UInt8.toBitVec_inj.1
  show v.toBitVec &&& ~~~(0 : UInt8).toBitVec = v.toBitVec
  rw [show ~~~UInt8.toBitVec 0 = BitVec.allOnes 8 from rfl, BitVec.and_allOnes]

variable {m m' : MemoryState}

/-- A `b8` load that is not undefined behaviour. -/
theorem llvmLoad_b8 {p : Pointer} :
    (∃ e, m.llvmLoad p byte8Type = .ub e) ∨ (p ≠ .null ∧ m.checkAccess p 1 = .ok () ∧
      ∃ b, m.llvmLoad p byte8Type = .ok (.byte 8 b) ∧ UInt8.ofBitVec b.val = (cpB (m.byte p.address)).value ∧
        UInt8.ofBitVec b.poison = (m.byte p.address).poison) := by
  unfold MemoryState.llvmLoad
  by_cases hnull : p = .null
  · left; exact ⟨none, by simp [hnull]⟩
  simp only [hnull, ite_false]
  have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
  rw [hty]
  simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false]
  unfold MemoryState.loadPoison MemoryState.load
  rcases check_cases m p 1 with hc | hc
  · right
    refine ⟨hnull, hc, ?_⟩
    rw [show ((8 / 8 : Nat).toUInt64) = 1 from rfl, hc]
    have e1 : (⟨Array.ofFn fun i : Fin (1 : UInt64).toNat =>
        (m.byte (p.address + i.val.toUInt64)).value⟩ : ByteArray) = ⟨#[(m.byte p.address).value]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp
    have e2 : (⟨Array.ofFn fun i : Fin (1 : UInt64).toNat =>
        (m.byte (p.address + i.val.toUInt64)).poison⟩ : ByteArray) = ⟨#[(m.byte p.address).poison]⟩ := by
      congr 1; apply Array.ext
      · rfl
      · intro i h1 h2
        have : i = 0 := by simpa using h2
        subst this; simp
    simp only [Interp.bind_ok, Interp.pure_eq, e1, e2, toBitVecLE_one]
    exact ⟨_, rfl, rfl, rfl⟩
  · left
    rw [show ((8 / 8 : Nat).toUInt64) = 1 from rfl, hc]
    exact ⟨none, rfl⟩

theorem llvmStore_b8 {p : Pointer} {b : LLVM.Byte 8} :
    (∃ e, m.llvmStore p (.byte 8 b) = .ub e) ∨ m.checkAccess p 1 = .ok () := by
  rcases check_cases m p 1 with hc | hc
  · exact .inr hc
  left
  refine ⟨none, ?_⟩
  by_cases hn : p = .null
  · simp [MemoryState.llvmStore, hn]
  simp only [MemoryState.llvmStore, hn, ite_false]
  unfold MemoryState.store
  rw [show (ByteArray.empty.push (UInt8.ofBitVec b.val)).size.toUInt64 = 1 from rfl, hc]; rfl

theorem llvmStore_b8_ok {p : Pointer} {b : LLVM.Byte 8} (hn : p ≠ .null) (hc : m.checkAccess p 1 = .ok ()) :
    ∃ m', m.llvmStore p (.byte 8 b) = .ok m' := by
  simp only [MemoryState.llvmStore, hn, ite_false]
  apply store_ok_of_check
  exact hc

theorem checkAccess_objects {m1 : MemoryState} (h : m1.objects = m.objects) (p : Pointer) (k : UInt64) :
    m1.checkAccess p k = m.checkAccess p k := by
  unfold MemoryState.checkAccess; rw [h]

theorem addBytes_address (p : Pointer) (i : Nat) : (p.addBytes i).address = UInt64.ofNat (p.address.toNat + i) :=
  UInt64.ofNat_add_toUInt64 p.address i

/-- A copy is undefined behaviour, or every byte of both ranges is accessible. -/
theorem copyLoop_checks (dst src : Pointer) : ∀ (l : List Nat) (m : MemoryState),
    (∃ e, copyLoop dst src l m = .ub e) ∨
      ∀ i ∈ l, m.checkAccess (src.addBytes i) 1 = .ok () ∧ m.checkAccess (dst.addBytes i) 1 = .ok ()
  | [], m => .inr fun i hi => by cases hi
  | i :: is, m => by
    rcases llvmLoad_b8 (m := m) (p := src.addBytes i) with ⟨e, h⟩ | ⟨-, h1, b, h2, -⟩
    · left; exact ⟨e, by simp only [copyLoop, h]; rfl⟩
    rcases llvmStore_b8 (m := m) (p := dst.addBytes i) (b := b) with ⟨e, h⟩ | h3
    · left; exact ⟨e, by simp only [copyLoop, h2, Interp.bind_ok, h]; rfl⟩
    cases hs : m.llvmStore (dst.addBytes i) (.byte 8 b) with
    | ub e => left; exact ⟨e, by simp only [copyLoop, h2, Interp.bind_ok, hs]; rfl⟩
    | fail e =>
      right
      by_cases hn : dst.addBytes i = .null
      · simp [MemoryState.llvmStore, hn] at hs
      · obtain ⟨m', h4⟩ := llvmStore_b8_ok (b := b) hn h3
        rw [h4] at hs; cases hs
    | ok m1 =>
      obtain ⟨ho, -⟩ := MemoryState.llvmStore_objects hs
      rcases copyLoop_checks dst src is m1 with ⟨e, h⟩ | h
      · left; exact ⟨e, by simp only [copyLoop, h2, Interp.bind_ok, hs]; exact h⟩
      · right
        intro j hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact ⟨h1, h3⟩
        · have := h j hj
          rwa [checkAccess_objects ho, checkAccess_objects ho] at this

/-- **The effect of a copy**, poison bits included. The ranges are equal or they do not overlap. -/
theorem copyLoop_bytes (dst src : Pointer) : ∀ (l : List Nat) (m : MemoryState), l.Nodup →
    (∀ i ∈ l, 0 < dst.address.toNat + i ∧ dst.address.toNat + i < 2 ^ 64 ∧ 0 < src.address.toNat + i ∧
      src.address.toNat + i < 2 ^ 64) →
    (∀ i ∈ l, m.checkAccess (src.addBytes i) 1 = .ok () ∧ m.checkAccess (dst.addBytes i) 1 = .ok ()) →
    (∀ i ∈ l, ∀ j ∈ l, i ≠ j → src.address.toNat + i ≠ dst.address.toNat + j) →
    ∃ m', copyLoop dst src l m = .ok m' ∧ m'.objects = m.objects ∧ m'.globals = m.globals ∧
      m'.heapLimit = m.heapLimit ∧ m'.depth = m.depth ∧
      (∀ b, b < 2 ^ 64 → (∀ i ∈ l, b ≠ dst.address.toNat + i) →
        m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
      ∀ i ∈ l, m'.byte (UInt64.ofNat (dst.address.toNat + i)) =
        cpB (m.byte (UInt64.ofNat (src.address.toNat + i)))
  | [], m, _, _, _, _ => ⟨m, rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun i hi => by cases hi⟩
  | i :: is, m, hnd, hlt, hck, hdisj => by
    have hnd' := List.nodup_cons.mp hnd
    have hi := hlt i (by simp)
    have hci := hck i (by simp)
    have hdi := addBytes_address dst i
    have hsi := addBytes_address src i
    have hnn : ∀ (p : Pointer), 0 < p.address.toNat + i → p.address.toNat + i < 2 ^ 64 → p.addBytes i ≠ .null := by
      intro p h1 h2 he
      have := addBytes_address p i
      rw [he] at this
      have := congrArg UInt64.toNat this
      rw [UInt64.toNat_ofNat_of_lt' h2] at this
      have h0 : (Pointer.null).address.toNat = 0 := rfl
      omega
    obtain ⟨b, hb, hbv, hbp⟩ : ∃ b, m.llvmLoad (src.addBytes i) byte8Type = .ok (.byte 8 b) ∧
        UInt8.ofBitVec b.val = (cpB (m.byte (src.addBytes i).address)).value ∧
        UInt8.ofBitVec b.poison = (m.byte (src.addBytes i).address).poison := by
      rcases llvmLoad_b8 (m := m) (p := src.addBytes i) with ⟨e, h⟩ | ⟨-, -, h⟩
      · exfalso
        have hn := hnn src hi.2.2.1 hi.2.2.2
        unfold MemoryState.llvmLoad at h
        have hty : byte8Type.val = .byteType ⟨8⟩ := rfl
        simp only [hn, ite_false] at h
        rw [hty] at h
        simp only [MemoryState.loadByte, Nat.reduceMod, ne_eq, not_true_eq_false, ite_false] at h
        unfold MemoryState.loadPoison MemoryState.load at h
        rw [show ((8 / 8 : Nat).toUInt64) = 1 from rfl, hci.1] at h
        cases h
      · exact h
    obtain ⟨m1, hs⟩ := llvmStore_b8_ok (b := b) (hnn dst hi.1 hi.2.1) hci.2
    obtain ⟨ho1, hg1, hl1, hd1⟩ := MemoryState.llvmStore_objects hs
    obtain ⟨m', h1, ho, hg, hl, hd, hout, hin⟩ := copyLoop_bytes dst src is m1 hnd'.2
      (fun j hj => hlt j (by simp [hj]))
      (fun j hj => by rw [checkAccess_objects ho1, checkAccess_objects ho1]; exact hck j (by simp [hj]))
      (fun a ha b hb => hdisj a (by simp [ha]) b (by simp [hb]))
    have hother : ∀ b, b < 2 ^ 64 → b ≠ dst.address.toNat + i →
        m1.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
      intro b' hb64 hne
      obtain ⟨val, poison, hsize, -, rfl⟩ := MemoryState.llvmStore_writes hs (by simp)
      apply MemoryState.byte_writeBytes_of_ne
      intro j hj heq
      have hsb : storeBytes (RuntimeValue.byte 8 b) ≤ 1 := by simp [storeBytes]
      have hj0 : j = 0 := by omega
      subst hj0
      rw [hdi] at heq
      simp only [Nat.toUInt64_eq] at heq
      rw [show UInt64.ofNat 0 = 0 from rfl, UInt64.add_zero] at heq
      exact hne (UInt64.ofNat_inj_of_lt hi.2.1 hb64 heq).symm
    refine ⟨m', by simp only [copyLoop, hb, Interp.bind_ok, hs]; exact h1, ho.trans ho1, hg.trans hg1,
      hl.trans hl1, hd.trans hd1, fun b' hb64 hbne => ?_, fun j hj => ?_⟩
    · rw [hout b' hb64 (fun k hk => hbne k (by simp [hk])), hother b' hb64 (hbne i (by simp))]
    · rcases List.mem_cons.mp hj with rfl | hj
      · rw [hout _ hi.2.1 (fun k hk heq => hnd'.1 (by
          have : j = k := by omega
          exact this ▸ hk))]
        rw [← hdi, llvmStore_b8_byte hs, hbv, hbp, hsi]; rfl
      · rw [hin j hj, hother _ (hlt j (by simp [hj])).2.2.2
          (hdisj j (by simp [hj]) i (by simp) (fun he => hnd'.1 (he ▸ hj)))]

/-! ## Copies between cells -/

variable [NumB] {X : Ctx} {s s' : ASt} {T : MTy → TypeAttr} {cM : W → CallOracle} {cA : CallOracle}
  {M' : W → MemoryState}

/-- The bytes `[0, len)` of `d` are the copies of the bytes `[o, o + len)` of `c`. -/
structure Copied (M M' : W → MemoryState) (m m' : MemoryState) (c d : Cell) (o len : Nat) : Prop where
  wr : Wr M M' m m' d 0 len
  bM : ∀ i, i < len → ∀ w, (M' w).byte (UInt64.ofNat (d.base w + i)) = cpB ((M w).byte (UInt64.ofNat (c.base w + (o + i))))
  bA : ∀ i, i < len → m'.byte (UInt64.ofNat (d.y + i)) = cpB (m.byte (UInt64.ofNat (c.y + (o + i))))

theorem ptrAt_toNat {a : Nat} (h : a < 2 ^ 64) : (ptrAt a).address.toNat = a := ptrAt_address h

theorem live_check1 {m : MemoryState} {a n i : Nat} (h : LiveHolds m a n) (hi : i < n) (hl : a + n < 2 ^ 64) :
    m.checkAccess ((ptrAt a).addBytes i) 1 = .ok () := by
  have := LiveHolds.checkAccess (m := m) (a := a + i) (n := 1) (h.sub (by omega) (by omega)) (by decide)
  have e : (ptrAt a).addBytes i = ptrAt (a + i) := by
    have := addBytes_address (ptrAt a) i
    rw [ptrAt_toNat (by omega)] at this
    cases hp : (ptrAt a).addBytes i with
    | mk x => rw [hp] at this; simp only at this; rw [this]; rfl
  rw [e]; exact this

/-- One copy, from the place `a + o` of a live range to the live range `b`. -/
theorem copy_one {m : MemoryState} {a b n n' o len : Nat} (ha : LiveHolds m a n) (hb : LiveHolds m b n')
    (h1 : 0 < a ∧ a + n < 2 ^ 64) (h2 : 0 < b ∧ b + n' < 2 ^ 64) (ho : o + len ≤ n) (hl : len ≤ n')
    (hd : (a = b ∧ o = 0) ∨ a + n ≤ b ∨ b + n' ≤ a) :
    ∃ m', m.memcpy (ptrAt b) (ptrAt (a + o)) len = .ok m' ∧ SameOutside m m' b len ∧ m'.heapLimit = m.heapLimit ∧
      m'.depth = m.depth ∧ ∀ i, i < len → m'.byte (UInt64.ofNat (b + i)) = cpB (m.byte (UInt64.ofNat (a + (o + i)))) := by
  rcases Nat.eq_zero_or_pos len with rfl | hpos
  · refine ⟨m, ?_, ⟨rfl, rfl, fun _ _ _ => rfl⟩, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    rw [memcpy_eq _ _ _ _ (by omega)]; rfl
  have hb' : (ptrAt b).address.toNat = b := ptrAt_toNat (by omega)
  have ha' : (ptrAt (a + o)).address.toNat = a + o := ptrAt_toNat (by omega)
  have hmem : ∀ i, i ∈ List.range' 0 len ↔ i < len := fun i => by simp [List.mem_range']
  obtain ⟨m', h3, h4, h5, h6, h7, h8, h9⟩ := copyLoop_bytes (ptrAt b) (ptrAt (a + o)) (List.range' 0 len) m
    List.nodup_range' (fun i hi => by have := (hmem i).1 hi; rw [hb', ha']; omega)
    (fun i hi => by
      have := (hmem i).1 hi
      refine ⟨live_check1 (n := len) (ha.sub (by omega) (by omega)) this (by omega), live_check1 hb (by omega) (by omega)⟩)
    (fun i hi j hj hij => by
      have := (hmem i).1 hi; have := (hmem j).1 hj; rw [hb', ha']; omega)
  refine ⟨m', ?_, ⟨h4, h5, fun x hx hd => h8 x hx fun i hi => ?_⟩, h6, h7, fun i hi => ?_⟩
  · rw [memcpy_eq _ _ _ _ (by rw [hb', ha']; omega)]; exact h3
  · have := (hmem i).1 hi; rw [hb']; omega
  · have := h9 i ((hmem i).2 hi)
    rw [hb', ha', Nat.add_assoc] at this
    exact this

/-- **The copy in all worlds and in the arena.** -/
theorem copy_all (h : Sim X s) {c d : Cell} (hc : c ∈ X.L) (hd : d ∈ X.L) {o len : Nat} (ho : o + len ≤ c.n)
    (hl : len ≤ d.n) (hcd : c = d → o = 0) : ∃ M' m',
    (∀ i, (X.M i).memcpy (ptrAt (d.base i)) (ptrAt (c.base i + o)) len = .ok (M' i)) ∧
      X.m.memcpy (ptrAt d.y) (ptrAt (c.y + o)) len = .ok m' ∧ Copied X.M M' X.m m' c d o len := by
  have hA := h.mr.acc hc
  have hB := h.mr.acc hd
  have h1 := fun i => copy_one (hA.model i) (hB.model i) (hA.posb i) (hB.posb i) ho hl (by
    by_cases he : c = d
    · exact .inl ⟨by rw [he], hcd he⟩
    · have := base_disj h.mr.st.geo (h.mr.st.sub c hc) (h.mr.st.sub d hd) he i; omega)
  obtain ⟨m', h2, h3, h4, h5, h6⟩ := copy_one hA.arena hB.arena hA.posy hB.posy ho hl (by
    by_cases he : c = d
    · exact .inl ⟨by rw [he], hcd he⟩
    · have := h.mr.ar.disj hc hd he; omega)
  have hs := fun i => Classical.choose_spec (h1 i)
  exact ⟨fun i => Classical.choose (h1 i), m', fun i => (hs i).1, h2,
    ⟨⟨fun w => (hs w).2.1, h3, fun w => (hs w).2.2.1, fun w => (hs w).2.2.2.1, h5⟩, fun i hi w => (hs w).2.2.2.2 i hi, h6⟩⟩

theorem Copied.cleanB {M M' : W → MemoryState} {m m' : MemoryState} {c d : Cell} {o len : Nat}
    (h : Copied M M' m m' c d o len) {i : Nat} (hi : i < len) (hb : CleanB M m c (o + i)) : CleanB M' m' d i := by
  obtain ⟨x, h1, h2⟩ := hb
  refine ⟨cpB x, fun w => by rw [h.bM i hi w, h1], fun h0 => ?_⟩
  have h0 : x.poison = 0 := h0
  rw [h.bA i hi, h2 h0]

theorem Copied.word {M M' : W → MemoryState} {m m' : MemoryState} {c d : Cell} {k len : Nat} {H : List Cell}
    (h : Copied M M' m m' c d (8 * k) len) {j : Nat} (hj : 8 * j + 8 ≤ len)
    (hw : CleanW M m c (k + j) ∨ PtrW M m H c (k + j)) : CleanW M' m' d j ∨ PtrW M' m' H d j := by
  refine hw.imp (fun hw i hi => ?_) ?_
  · refine h.cleanB (by omega) ?_
    have := hw i hi
    rwa [show 8 * (k + j) + i = 8 * k + (8 * j + i) by omega] at this
  · rintro ⟨t, h1, h2, h3, h4⟩
    refine ⟨t, h1, h2, fun w i hi => ?_, fun i hi => ?_⟩
    · rw [h.bM _ (by omega) w, show 8 * k + (8 * j + i) = 8 * (k + j) + i by omega, h3 w i hi]
      exact cpB_clean rfl
    · rw [h.bA _ (by omega), show 8 * k + (8 * j + i) = 8 * (k + j) + i by omega, h4 i hi]
      exact cpB_clean rfl

/-- The words of a closure are copied. -/
theorem Copied.clo {M M' : W → MemoryState} {m m' : MemoryState} {c d : Cell} {len : Nat} {C : ByteArray → Prop}
    (h : Copied M M' m m' c d 0 len) (h24 : 24 ≤ len) (hn : len ≤ c.n) (hcl : CloW C M m c)
    (hN : c.num = false) (hg : ∀ s, m'.pointerToGlobal s = m.pointerToGlobal s) : CloW C M' m' d := by
  have hw : ∀ j, 8 * j + 8 ≤ len → CleanW M m c j → CleanW M' m' d j := fun j hj hw i hi =>
    h.cleanB (by omega) ((Nat.zero_add (8 * j + i)).symm ▸ hw i hi)
  refine ⟨fun _ => hw 1 (by omega) (hcl.w1 (by omega)), fun _ => hw 2 (by omega) (hcl.w2 (by omega)), fun _ _ => ?_⟩
  rcases hcl.fn hN (by omega) with ⟨i, hi, h1⟩ | ⟨g, q, h1, h2, h3⟩
  · refine .inl ⟨i, hi, fun w => ?_⟩
    rw [h.bM _ (by omega) w, Nat.zero_add]; exact h1 w
  · refine .inr ⟨g, q, h1, by rw [hg, h2], fun i hi w => ?_⟩
    rw [h.bM _ (by omega) w, Nat.zero_add, h3 i hi w]
    exact cpB_clean rfl

theorem memcpy_checks (m : MemoryState) (dst src : Pointer) (len : Nat) :
    (∃ e, m.memcpy dst src len = .ub e) ∨ ∀ i, i < len →
      m.checkAccess (src.addBytes i) 1 = .ok () ∧ m.checkAccess (dst.addBytes i) 1 = .ok () := by
  by_cases hov : dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + len ∧
      src.address.toNat < dst.address.toNat + len
  · left; unfold MemoryState.memcpy; exact ⟨none, by simp [hov]⟩
  · rw [memcpy_eq _ _ _ _ hov]
    exact (copyLoop_checks dst src _ m).imp id fun h i hi => h i (by simp [List.mem_range', hi])

theorem ptrAt_addBytes (a i : Nat) : (ptrAt a).addBytes i = ptrAt (a + i) := by
  have h1 := addBytes_address (ptrAt a) i
  have h2 : UInt64.ofNat ((ptrAt a).address.toNat + i) = UInt64.ofNat (a + i) := by
    apply UInt64.toNat_inj.1; simp [ptrAt]
  cases hp : (ptrAt a).addBytes i with
  | mk x => rw [hp] at h1; simp only at h1; rw [h1, h2]; rfl

/-- The ranges of a copy that no world forbids lie in the two cells. -/
theorem Sim.hitRange (h : Sim X s) {c : Cell} (hc : c ∈ X.H) {o len : Nat} (ho : o < 2 ^ 64) (hl : 0 < len)
    (ha : ∀ k, k < len → ∀ i, (X.M i).checkAccess (ptrAt (c.base i + o + k)) 1 = .ok ()) :
    c ∈ X.L ∧ o + len ≤ c.n := by
  have key : ∀ k, k < len → c ∈ X.L ∧ o + k + 1 ≤ c.n := by
    intro k
    induction k with
    | zero =>
      intro hk
      exact h.hit hc (o := o) (k := 1) ho (by decide) (by decide) fun i => ha 0 hk i
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := h.mr.st.geo.bound c hc
      have h3 : gapQ = 2 ^ 62 := rfl
      exact h.hit hc (o := o + (k + 1)) (k := 1) (by omega) (by decide) (by decide) fun i => by
        rw [← Nat.add_assoc]; exact ha (k + 1) hk i
  have := key (len - 1) (by omega)
  exact ⟨this.1, by omega⟩

/-- **Copies are sound.** -/
theorem copy_sound (h : Sim X s) {d q n : String} {sig : Sig} (hs : stOp sig X.Comp s (.memcpy d q n) = some s')
    (hN : NOpt (opN X.ap s (.memcpy d q n))) :
    OpS X s' (fun i => execOp T (cM i) (.memcpy d q n) (X.R i, X.M i))
      (execOp T cA (.memcpy d q n) (X.ρ, X.m)) := by
  simp only [stOp, stCpy, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨⟨b, lo, hi, al⟩, hb, kb, hk, kd, hd, x, hx, hs⟩ := hs
  simp only at hs
  split at hs
  · cases hs
  rename_i hcond
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hcond
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hlt⟩ := hcond
  split at hs
  case h_2 => cases hs
  rename_i l lh
  obtain ⟨vn, un, rn, cn⟩ := h.get hx
  obtain ⟨vq, uq, rq, cq⟩ := h.base hb hk (.inl rfl)
  have hN : NumB.k = none ∨ X.ap = true ∨ kd = .sp := hN.imp id fun h => by
    simpa only [opN, hd, Bool.or_eq_true, beq_iff_eq, Option.some.injEq] using h
  -- the cell of the destination
  have hdst : (kd = .sp ∧ s.pend = none ∧ s' = s ∨ (∃ n', s.pend = some (d, .raw n')) ∧ lo = 0 ∧ 24 ≤ l ∧
        X.Clo b ∧ s' = { s.killTag with facts := s.facts.filter (·.2) }) ∧
      ∃ vd ud c', X.RV d vd ud ∧ c' ∈ X.H ∧ (∀ i, vd i = .addr (.val (ptrAt (c'.base i)))) ∧
        ud = .addr (.val (ptrAt c'.y)) ∧ (kd = .sp → c'.fr ≠ none) ∧
        ((∃ n', s.pend = some (d, .raw n')) → X.pd = some c' ∧ c'.fr = none ∧ X.IsB d c') := by
    split at hs
    · rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨rfl, hp⟩ := h1
      cases hs
      refine ⟨.inl ⟨rfl, hp, rfl⟩, ?_⟩
      obtain ⟨vd, ud, rd, c', h1, h2, h3, h4⟩ := h.get hd
      exact ⟨vd, ud, c', rd, h1, h3, h4, fun _ => h2, fun ⟨n', h5⟩ => by rw [hp] at h5; cases h5⟩
    · split at hs
      case h_2 => cases hs
      rename_i d' n' hp
      split at hs
      case isFalse => cases hs
      rename_i h1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h24⟩, hf⟩ := h1
      cases hs
      refine ⟨.inr ⟨⟨n', hp⟩, rfl, h24, h.facts _ (List.contains_iff_mem.1 hf), rfl⟩, ?_⟩
      have := h.pend
      rw [hp] at this
      obtain ⟨c', h1, h2, h3, h4, h5, -⟩ := this
      exact ⟨_, _, c', ⟨h4, h5⟩, h.mr.st.sub _ h1, fun _ => rfl, rfl, fun h => (by cases h), fun _ => ⟨h2, h3, h4⟩⟩
  obtain ⟨hform, vd, ud, c', rd, hc', e1, e2, hsp, hraw⟩ := hdst
  obtain ⟨xn, yn, e3, e4, h3⟩ := cn
  rcases h3 with ⟨rfl, -⟩ | ⟨rfl, len, rfl, h4, h5, h6⟩
  · -- a poison length
    refine .ub ⟨none, none, ?_⟩
    have : ∃ p, vq none = .addr p := by
      rcases cq with ⟨x, y, h4, -⟩ | ⟨o, c, -, -, -, -, -, -, -, -, h4, -⟩
      · exact ⟨x, h4 none⟩
      · exact ⟨_, h4 none⟩
    obtain ⟨p, hp⟩ := this
    simp only [execOp, rd.1, rq.1, rn.1, e1, e3, hp]
  have h6 := h6 rfl
  by_cases h0 : len.toNat = 0
  · -- nothing is copied
    rcases hform with ⟨-, -, rfl⟩ | ⟨-, -, h24, -⟩
    case inr => omega
    have hq : ∃ (p : W → LLVM.Ptr) (p' : LLVM.Ptr), (∀ i, vq i = .addr (p i)) ∧ uq = .addr p' := by
      rcases cq with ⟨x, y, h4, h5, -⟩ | ⟨o, c, -, -, -, -, -, -, -, -, h4, h5⟩
      · exact ⟨fun _ => x, _, h4, h5⟩
      · exact ⟨_, _, h4, h5⟩
    obtain ⟨p, p', h7, h8⟩ := hq
    have key : ∀ (a : Pointer) (b : LLVM.Ptr) (call : CallOracle) (R : Regs) (mm : MemoryState), R d = some (.addr (.val a)) →
        R q = some (.addr b) → R n = some (.int 64 (.val len)) → execOp T call (.memcpy d q n) (R, mm) = .ok (R, mm) := by
      intro a b call R mm k1 k2 k3
      cases b <;> simp only [execOp, k1, k2, k3, h0, if_true]
    exact .inr (.inr (.inr ⟨fun i => (X.R i, X.M i), _, fun i => key _ _ _ _ _ (by rw [rd.1, e1]) (by rw [rq.1, h7]) (by rw [rn.1, e3]),
      key _ _ _ _ _ (by rw [rd.2, e2]) (by rw [rq.2, h8]) (by rw [rn.2, e4]), X, .refl X, h, fun _ => rfl, rfl⟩))
  have hpos : 0 < len.toNat := Nat.pos_of_ne_zero h0
  have run : ∀ (a b : Pointer) (call : CallOracle) (R : Regs) (mm : MemoryState), R d = some (.addr (.val a)) →
      R q = some (.addr (.val b)) → R n = some (.int 64 (.val len)) →
      execOp T call (.memcpy d q n) (R, mm) = (mm.memcpy a b len.toNat >>= fun m' => .ok (R, m')) := by
    intro a b call R mm k1 k2 k3
    simp only [execOp, k1, k2, k3, h0, if_false]; rfl
  rcases cq with ⟨x, y, h7, h8, -⟩ | ⟨o, c, h7, h8, h9, h10, h11, -, h12, -, h13, h14⟩
  · cases x with
    | poison => exact .ub ⟨none, none, by simp only [execOp, rd.1, rq.1, rn.1, e1, e3, h7, h0, if_false]⟩
    | val q' =>
      refine Classical.byContradiction fun hno => h.noHit (q := q'.addBytes 0) (k := 1) (by decide) (by decide) fun i => ?_
      rcases memcpy_checks (X.M i) (ptrAt (c'.base i)) q' len.toNat with ⟨e, h9⟩ | h9
      · refine absurd (OpS.ub ⟨i, e, ?_⟩) hno
        show execOp _ _ _ _ = _
        rw [run _ _ _ _ _ (by rw [rd.1, e1]) (by rw [rq.1, h7]) (by rw [rn.1, e3]), h9]; rfl
      · exact (h9 0 hpos).1
  obtain rfl : o = lo := by omega
  have runM := fun i => run (ptrAt (c'.base i)) (ptrAt (c.base i + o)) (cM i) (X.R i) (X.M i) (by rw [rd.1, e1])
    (by rw [rq.1, h13]) (by rw [rn.1, e3])
  by_cases hall : ∀ i, ∀ k, k < len.toNat → (X.M i).checkAccess ((ptrAt (c.base i + o)).addBytes k) 1 = .ok () ∧
      (X.M i).checkAccess ((ptrAt (c'.base i)).addBytes k) 1 = .ok ()
  case neg =>
    obtain ⟨i, hi⟩ := Classical.not_forall.1 hall
    obtain ⟨e, h15⟩ := (memcpy_checks (X.M i) (ptrAt (c'.base i)) (ptrAt (c.base i + o)) len.toNat).resolve_right hi
    refine .ub ⟨i, e, ?_⟩
    show execOp _ _ _ _ = _
    rw [runM, h15]; rfl
  obtain ⟨hcL, hcn⟩ := h.hitRange h10 hlt hpos fun k hk i => by
    have := (hall i k hk).1; rwa [ptrAt_addBytes] at this
  obtain ⟨hcL', hcn'⟩ := h.hitRange hc' (o := 0) (by decide) hpos fun k hk i => by
    have := (hall i k hk).2; rwa [ptrAt_addBytes] at this
  have hcd : c = c' → o = 0 := by
    rintro rfl
    rcases hform with ⟨rfl, -⟩ | ⟨-, h15, -⟩
    · exact absurd (h12 rfl) (hsp rfl)
    · exact h15
  obtain ⟨M', m', h15, h16, h17⟩ := copy_all h hcL hcL' hcn (by omega) hcd
  have h17' := h17
  have ho8 : o % 8 = 0 := h9 rfl
  obtain ⟨k, rfl⟩ : ∃ k, o = 8 * k := ⟨o / 8, by omega⟩
  have hwd : ∀ j, 8 * j + 8 ≤ c'.n → 0 < 8 * j + 8 → 8 * j < 0 + len.toNat →
      CleanW M' m' c' j ∨ PtrW M' m' X.H c' j := fun j _ _ h18 =>
    h17.word (by omega) (h.mr.wr c hcL (k + j) (by omega))
  suffices hS : Sim (X.wr M' m' X.pd) s' by
    refine .inr (.inr (.inr ⟨fun i => (X.R i, M' i), (X.ρ, m'), fun i => ?_, ?_, _, h17.wr.step X.pd, hS, fun _ => rfl, rfl⟩))
    · show execOp _ _ _ _ = _
      rw [runM, h15]; rfl
    · rw [run _ _ _ _ _ (by rw [rd.2, e2]) (by rw [rq.2, h14]) (by rw [rn.2, e4]), h16]; rfl
  rcases hform with ⟨rfl, hp, rfl⟩ | ⟨hp, h18, h19, h20, rfl⟩
  · -- to the stack
    have hf := hsp rfl
    refine h.wr hcL' (by omega) h17.wr hwd (fun h => absurd h hf) (fun h => absurd h hf) (fun c _ h => h)
      ⟨fun e he => he, .inl (.inl hf)⟩ ?_ ?_ rfl (fun h => absurd h hf)
    · intro f hf'
      have := h.facts f hf'
      split <;> rename_i hf2 <;> simp only [hf2, ite_true, ite_false, Bool.false_eq_true] at this
      · exact this.keep h hcL' (by omega) h17.wr (.inl hf)
      · exact this.keep h hcL' (by omega) h17.wr (.inl hf)
    · have := h.pend; rw [hp] at this ⊢; exact this
  · -- to a new closure
    obtain ⟨h21, hf, hB⟩ := hraw hp
    obtain rfl : k = 0 := by omega
    obtain ⟨hc0, hc1⟩ := h20 c hcL (h12 rfl) h11
    have hNc : c.num = false := by
      rcases hN with hN | hN | hN
      · exact h.mr.st.geo.old hN c h10
      · exact hc0 hN
      · exact absurd hf (hsp hN)
    have hNc' : c'.num = false := by
      obtain ⟨n', hp'⟩ := hp
      have := h.pend; rw [hp'] at this
      obtain ⟨c1, -, h22, -, -, -, -, -, -, h23⟩ := this
      rw [h21] at h22
      exact Option.some.inj h22 ▸ h23
    have hcl : CloW (fun s => X.Comp s = true) M' m' c' :=
      h17.clo (by omega) (by omega) hc1 hNc h17.wr.ptrG
    refine h.wr hcL' (by omega) h17.wr hwd (fun _ _ _ => ?_) (fun _ h => absurd h21 h) (fun c _ h => h)
      ⟨fun e he => (List.mem_filter.1 he).1, .inr ?_⟩ ?_ ?_ rfl (fun _ h => by rw [hNc'] at h; cases h)
    · intro i hi
      exact h17.cleanB (by omega) (by simpa using h.mr.w0 c hcL (h12 rfl) i hi)
    · intro e he
      have := (List.mem_filter.1 he).2
      constructor
      · intro w r h4; rw [h4] at this; cases this
      · intro r h4; rw [h4] at this; cases this
    · intro f hf'
      obtain ⟨h22, h23⟩ := List.mem_filter.1 hf'
      have h24 := h.facts f h22
      simp only [h23, ite_true] at h24 ⊢
      intro c1 hc1 hf1 hB1
      by_cases he : c1 = c'
      · rw [he]; exact ⟨fun _ => hNc', hcl⟩
      · exact (h24 c1 hc1 hf1 hB1).imp id
          (·.same (fun i _ h2 _ => h17.wr.other h hcL' (by omega) hc1 he h2) h17.wr.ptrG)
    · obtain ⟨n', hp⟩ := hp
      have := h.pend
      show PdC _ s.pend
      rw [hp] at this ⊢
      exact this

end PureVeir.Proof.Arena
