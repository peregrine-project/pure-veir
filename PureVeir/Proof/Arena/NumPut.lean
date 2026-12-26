module

public import PureVeir.Proof.Arena.NumFree
public import PureVeir.Proof.Arena.NumMod
public import PureVeir.Proof.RcFree.RtMem
public import PureVeir.Proof.RcFree.Dec
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# A new number of the model runtime is a counted number

`Put m m' i a n f`: from `m` to `m'` only dead objects and the object `i` were made: `n` bytes `f` at the address `a`,
8 modulo 16. `putObj_put`: `putObj` does this in every world. `mRes_cnt`: the result `mRes w n m` is a value of the
contract `RtCnt`, in the mode `alStart`: the digits of a number start their object, and both addresses are 8
modulo 16.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr toLimbs toLimbs_spec Norm Limbs LimbsAt lval Writes)
open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (cntRep StartM cntMode CNum CntObj NewNum CntMem Quiet NumArg numWord idxs idxs_num
  ArgsOK SetAt)

/-- **The mode of the model runtime**: the digits of a number start their object, and the addresses of a number and
    of its digits are 8 modulo 16. -/
@[reducible] def alStart : StartM := ⟨True, True⟩

attribute [local instance] alStart cntMode

/-! ## Growth -/

theorem grow_push {m : MemoryState} {o : MemoryObject}
    (h : ∀ o' ∈ m.objects, o'.base.toNat + o'.size < o.base.toNat) :
    Grow m { m with objects := m.objects.push o } := by
  refine ⟨fun j x hj => ?_, fun j x hj hle i y hij hi => ?_, fun _ _ _ => rfl, rfl⟩
  · have := (Array.getElem?_eq_some_iff.mp hj).1
    simp only [Array.getElem?_push]
    rw [ite_eq_right (by omega)]; exact hj
  · have h1 := (Array.getElem?_eq_some_iff.mp hj).1
    simp only [Array.size_push] at h1
    simp only [Array.getElem?_push] at hj hi
    rw [ite_eq_left (by omega)] at hj
    rw [ite_eq_right (by omega)] at hi
    cases hj; exact h y (Array.mem_of_getElem? hi)

theorem heapInv_push {m : MemoryState} {o : MemoryObject} (h : HeapInv m) (h1 : o.base.toNat + o.size < 2 ^ 64)
    (h2 : 0 < o.size → 0 < o.base.toNat) : HeapInv { m with objects := m.objects.push o } := by
  refine ⟨fun s i hs => ?_, fun x hx => ?_⟩
  · have := h.1 s i hs
    simp only [Array.size_push]; omega
  · rcases Array.mem_push.mp hx with hx | rfl
    · exact h.2 x hx
    · exact ⟨h1, h2⟩

/-- Writes behind the old objects. -/
theorem _root_.PureVeir.Proof.RcBig.Grow.bytesBehind {m m₁ m₂ : MemoryState} {a n : Nat} (h : Grow m m₁)
    (hs : SameOutside m₁ m₂ a n) (hb : ∀ o ∈ m.objects, o.base.toNat + o.size ≤ a) : Grow m m₂ := by
  refine ⟨fun j o hj => by rw [hs.objects]; exact h.objs j o hj,
    fun j o hj hle i o' hij hi => h.ord j o (by rw [← hs.objects]; exact hj) hle i o' hij (by rw [← hs.objects]; exact hi),
    fun b hb' ho => ?_, hs.globals.trans h.globals⟩
  obtain ⟨o, h1, h2, h3⟩ := id ho
  have := hb o h1
  rw [hs.bytes b hb' (.inl (by omega)), h.bytes b hb' ho]

/-! ## One object -/

/-- One new live object with its bytes. -/
structure Put (m m' : MemoryState) (i a n : Nat) (f : Nat → MemoryByte) : Prop where
  grow : Grow m m'
  heap : HeapInv m'
  depth : m'.depth = m.depth
  idx : m.objects.size ≤ i
  obj : ObjAt m' i a n
  new : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j → o.live = true → j = i
  al : a % 16 = 8
  low : 65536 ≤ a
  byte : ∀ k, k < n → m'.byte (UInt64.ofNat (a + k)) = f k

theorem gap_nb {c : Nat} {m : MemoryState} (h : m.objects.size = c ∧ m.nextBase + gapQ < 2 ^ 64) :
    m.nextBase + gapQ < (padMem c gapQ m).nextBase := by
  unfold padMem
  rw [nextBase_push_eq]
  simp only [padObj, h, and_self, ite_true]
  rw [UInt64.toNat_ofNat_of_lt' (show m.nextBase < 2 ^ 64 by omega)]
  omega

theorem nogap_nb {c : Nat} {m : MemoryState} (h : ¬ (m.objects.size = c ∧ m.nextBase + gapQ < 2 ^ 64)) :
    (padMem c gapQ m).nextBase = m.nextBase := by
  unfold padMem
  rw [nextBase_push_eq]
  have := arena_nb m
  simp only [padObj, h, ite_false]
  show max m.nextBase ((0 + 0 + 1 + 16 - 1) / 16 * 16) = _
  omega

/-- **`putObj` makes one live object** in every world. -/
theorem putObj_put {m : MemoryState} (hinv : HeapInv m) (w : W) {n : Nat} (f : Nat → MemoryByte)
    (hfit : Fits (padO w m) n) : ∃ i, Put m (putObj w m n f) i (nAddr (padO w m)) n f := by
  have hmod := MemoryState.nextBase_mod (padO w m)
  have hnb := arena_nb (padO w m)
  have hf := hfit.2
  have hlt : ∀ o ∈ m.objects, o.base.toNat + o.size < m.nextBase := fun o ho => nextBase_gt ho
  have hle : m.nextBase ≤ (padO w m).nextBase := by
    cases w with
    | none => exact Nat.le_refl _
    | some c =>
      by_cases h : m.objects.size = c ∧ m.nextBase + gapQ < 2 ^ 64
      · have := gap_nb h; simp only [padO]; omega
      · simp only [padO, nogap_nb h]; exact Nat.le_refl _
  generalize ha : nAddr (padO w m) = a at hf
  have ha' : a = (padO w m).nextBase + 8 := ha.symm
  let o : MemoryObject := { base := UInt64.ofNat a, size := n, live := true, frame := none }
  have hob : o.base.toNat = a := UInt64.toNat_ofNat_of_lt' (show a < 2 ^ 64 by omega)
  have ho : nextObjD (padO w m) n none 8 = o := by simp only [nextObjD, o, ha']
  -- it is enough to know the objects before the bytes
  suffices h : ∃ i, Grow m { m with objects := pushO w m n } ∧ HeapInv { m with objects := pushO w m n } ∧
      m.objects.size ≤ i ∧ (pushO w m n)[i]? = some o ∧
      ∀ (j : Nat) (x : MemoryObject), (pushO w m n)[j]? = some x → m.objects.size ≤ j → x.live = true → j = i by
    obtain ⟨i, h1, h2, h3, h4, h5⟩ := h
    have hs := putB_same { m with objects := pushO w m n } a f n (by omega)
    have e : putObj w m n f = putB { m with objects := pushO w m n } a f n := by simp only [putObj, ha]
    rw [e]
    refine ⟨i, h1.bytesBehind hs fun x hx => by have := hlt x hx; omega, ?_, putB_depth _ _ _ _, h3,
      ⟨o, by rw [hs.objects]; exact h4, rfl, rfl, hob, rfl, by omega⟩, fun j x hj => h5 j x (by have h6 := hj; rw [hs.objects] at h6; exact h6),
      by omega, by omega, putB_get _ _ _ _ (by omega)⟩
    exact ⟨fun s j hj => by rw [hs.objects]; exact h2.1 s j (by rw [← hs.globals]; exact hj),
      fun x hx => h2.2 x (by rw [← hs.objects]; exact hx)⟩
  have hoo : ∀ x ∈ m.objects, x.base.toNat + x.size < o.base.toNat := fun x hx => by
    have := hlt x hx; rw [hob]; omega
  have hoi : HeapInv { m with objects := m.objects.push o } :=
    heapInv_push hinv (by rw [hob]; show a + n < _; omega) (fun _ => by rw [hob]; omega)
  have hlast : ∀ (A : Array MemoryObject) (x : MemoryObject), (A.push x)[A.size]? = some x := fun A x => by simp
  cases w with
  | none =>
    simp only [padO] at ho
    simp only [pushO, ho]
    refine ⟨m.objects.size, grow_push hoo, hoi, Nat.le_refl _, hlast _ _, fun j x hj hle _ => ?_⟩
    have := (Array.getElem?_eq_some_iff.mp hj).1
    simp only [Array.size_push] at this; omega
  | some c =>
    simp only [padO] at ho ha' hle
    by_cases h : m.objects.size = c ∧ m.nextBase + gapQ < 2 ^ 64
    · have hg := gap_nb h
      have hp : padObj c gapQ m = { base := UInt64.ofNat m.nextBase, size := gapQ, live := false } := by
        simp only [padObj, h, and_self, ite_true]
      have hpb : (UInt64.ofNat m.nextBase).toNat = m.nextBase :=
        UInt64.toNat_ofNat_of_lt' (show m.nextBase < 2 ^ 64 by omega)
      have hnm := arena_nb m
      have e : pushO (some c) m n = (m.objects.push { base := UInt64.ofNat m.nextBase, size := gapQ, live := false }).push o := by
        simp only [pushO, h, and_self, ite_true, ho]
        rw [← hp]; rfl
      rw [e]
      let m₁ : MemoryState := { m with objects := m.objects.push { base := UInt64.ofNat m.nextBase, size := gapQ, live := false } }
      have g1 : Grow m m₁ := grow_push fun x hx => by rw [hpb]; exact hlt x hx
      have i1 : HeapInv m₁ := heapInv_push hinv (by rw [hpb]; exact h.2) (fun _ => by rw [hpb]; omega)
      refine ⟨m₁.objects.size, g1.trans (grow_push (m := m₁) fun x hx => ?_),
        heapInv_push i1 (by rw [hob]; show a + n < _; omega) (fun _ => by rw [hob]; omega),
        g1.size, hlast _ _, fun j x hj hle hl => ?_⟩
      · rcases Array.mem_push.mp hx with hx | rfl
        · exact hoo x hx
        · rw [hpb, hob]; show m.nextBase + gapQ < a; omega
      · have h1 := (Array.getElem?_eq_some_iff.mp hj).1
        simp only [Array.size_push] at h1
        simp only [m₁, Array.size_push]
        by_cases hj' : j = m.objects.size
        · subst hj'
          simp only [Array.getElem?_push, Array.size_push] at hj
          rw [ite_eq_right (by omega)] at hj
          simp only [ite_true, Option.some.injEq] at hj
          subst hj; cases hl
        · omega
    · have hg := nogap_nb h
      simp only [pushO, h, ite_false]
      rw [ho]
      have hta : nAddr (padMem c gapQ m) + n = a + n := by simp only [nAddr]; omega
      rw [hta]
      have htb : (trailO (a + n)).base.toNat = a + n + 1 :=
        UInt64.toNat_ofNat_of_lt' (show a + n + 1 < 2 ^ 64 by omega)
      let m₁ : MemoryState := { m with objects := m.objects.push o }
      have g1 : Grow m m₁ := grow_push hoo
      refine ⟨m.objects.size, g1.trans (grow_push (m := m₁) fun x hx => ?_),
        heapInv_push hoi (by rw [htb]; show a + n + 1 + 0 < _; omega) (fun h0 => absurd h0 (Nat.lt_irrefl 0)),
        Nat.le_refl _, ?_, fun j x hj hle hl => ?_⟩
      · rw [htb]
        rcases Array.mem_push.mp hx with hx | rfl
        · have := hoo x hx; rw [hob] at this; omega
        · rw [hob]; show a + n < _; omega
      · simp only [Array.getElem?_push, Array.size_push]
        rw [ite_eq_right (by omega)]; simp
      · have h1 := (Array.getElem?_eq_some_iff.mp hj).1
        simp only [Array.size_push] at h1
        by_cases hj' : j = m.objects.size + 1
        · subst hj'
          simp only [Array.getElem?_push, Array.size_push, ite_true, Option.some.injEq] at hj
          subst hj; cases hl
        · omega

/-! ## A number -/

/-- The value of an entry point, as the contract states it. -/
def CntV (m : MemoryState) (A : Pointer → Prop) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  CntMem A m r ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n

theorem quiet_self (m : MemoryState) : Quiet m m :=
  ⟨Grow.refl m, fun _ j o hj hle _ => by have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

/-- **Two new objects with the bytes of a number** are a counted number with one reference. -/
theorem put_num {m m₁ m₂ : MemoryState} {j d i a n : Nat} (hn : 2 ^ 63 ≤ n)
    (h1 : Put m m₁ j d (8 * (toLimbs n).length) (digB (toLimbs n)))
    (h2 : Put m₁ m₂ i a 32 (hdrB d (toLimbs n).length)) {A : Pointer → Prop} :
    CntV m A n (m₂, #[argPtr a]) := by
  obtain ⟨hN, hval⟩ := toLimbs_spec n
  have hlen : 0 < (toLimbs n).length := by
    rcases Nat.eq_zero_or_pos (toLimbs n).length with h0 | h0
    · exact absurd (List.length_eq_zero_iff.1 h0) (PureVeir.Proof.Mpn.toLimbs_ne_nil (by omega))
    · exact h0
  generalize toLimbs n = ls at *
  have hg := h1.grow.trans h2.grow
  have hdo := h2.grow.objAt h1.obj
  have hs1 := h1.grow.size
  have hj : j < m₁.objects.size := by
    obtain ⟨o, h3, -⟩ := h1.obj; exact (Array.getElem?_eq_some_iff.mp h3).1
  have hi : m.objects.size ≤ i := Nat.le_trans hs1 h2.idx
  have hji : j ≠ i := by have := h2.idx; omega
  have hdlt := RcMain.Free.objAt_lt hdo
  have halt := RcMain.Free.objAt_lt h2.obj
  have hal := h2.al
  have hald := h1.al
  have hb := h2.byte
  have hdb : ∀ k, k < 8 * ls.length → m₂.byte (UInt64.ofNat (d + k)) = digB ls k := fun k hk => by
    obtain ⟨o, h3, -, -, h4, h5, -⟩ := h1.obj
    rw [h2.grow.bytes (d + k) (by omega) ⟨o, Array.mem_of_getElem? h3, by omega, by omega⟩]
    exact h1.byte k hk
  have hct : BytesVal m₂ a 4 1 := .mk' (by decide) fun k hk => by
    rw [hb k (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  have hmid : BytesVal m₂ (a + 4) 3 0 := .mk' (by decide) fun k hk => by
    rw [Nat.add_assoc, hb (4 + k) (by omega)]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;> rfl
  have htag : BytesVal m₂ (a + 7) 1 250 := .mk' (by decide) fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hb 7 (by omega)
  have hsign : BytesVal m₂ (a + 8) 1 0 := .mk' (by decide) fun k hk => by
    obtain rfl : k = 0 := by omega
    exact hb 8 (by omega)
  have hsize : BytesVal m₂ (a + 16) 8 ls.length := .mk' (by omega) fun k hk => by
    rw [Nat.add_assoc, hb (16 + k) (by omega)]
    simp only [hdrB, show ¬ 16 + k = 0 by omega, show ¬ 16 + k < 7 by omega, show ¬ 16 + k = 7 by omega,
      show ¬ 16 + k = 8 by omega, show ¬ 16 + k < 16 by omega, show 16 + k < 24 by omega, ite_true, ite_false,
      Nat.add_sub_cancel_left]
  have hdig : BytesVal m₂ (a + 24) 8 d := .mk' (by omega) fun k hk => by
    rw [Nat.add_assoc, hb (24 + k) (by omega)]
    simp only [hdrB, show ¬ 24 + k = 0 by omega, show ¬ 24 + k < 7 by omega, show ¬ 24 + k = 7 by omega,
      show ¬ 24 + k = 8 by omega, show ¬ 24 + k < 16 by omega, show ¬ 24 + k < 24 by omega, ite_false,
      Nat.add_sub_cancel_left]
  have hxi := hg.excl_new h2.obj hi
  have hxj := hg.excl_new hdo h1.idx
  have hall := h2.obj.holds (Nat.le_refl a) (Nat.le_refl _)
  have hc : CNum m₂ ⟨a, [numWord j], i, 32⟩ 1 := by
    refine ⟨by show a % 2 = 0; omega, by show a ≠ 0; omega, Nat.le_refl _, h2.obj, fun k o hk hkb _ _ hs => ?_, hct, htag,
      hmid, hxi, ⟨j, d, 8 * ls.length, d, ls.length, rfl, hji, hdo, hsize, hdig, ⟨hlen, Nat.le_refl _, Nat.le_refl _⟩,
        hxj⟩, fun _ => ⟨j, d, _, rfl, hdo, hdig, fun _ => ⟨hal, hald⟩⟩⟩
    refine Classical.byContradiction fun hne => ?_
    have := hxi k o hk hne hs
    have hkb : o.base.toNat = a := hkb
    omega
  have hx : idxs (⟨a, [numWord j], i, 32⟩ : CEnt) = [i, j] := idxs_num rfl
  have hsc : ∀ {off k v : Nat}, off + k ≤ 32 → BytesVal m₂ (a + off) k v → ScalarAt m₂ (a + off) k v := fun h3 h4 =>
    h2.obj.scalarAt (by omega) (by omega) h4
  refine ⟨⟨h2.heap, .inr (.inr ⟨ptrAt a, _, rfl, (ptrAt_address (show a < 2 ^ 64 by omega)).symm, hg, ⟨1, hc, rfl⟩, fun k hk => ?_,
    fun _ k o hk hle _ hl => ?_⟩)⟩, ptrAt a, rfl, ?_⟩
  · rw [hx] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl
    · exact hi
    · exact h1.idx
  · rw [hx]; simp only [List.mem_cons, List.not_mem_nil, or_false]
    rcases Nat.lt_or_ge k m₁.objects.size with h3 | h3
    · have h4 := h2.grow.objs k _ (Array.getElem?_eq_getElem h3)
      rw [hk] at h4; cases h4
      exact .inr (h1.new k _ (Array.getElem?_eq_getElem h3) hle hl)
    · exact .inl (h2.new k o hk h3 hl)
  · show NatObj cntRep m₂ (ptrAt a).address.toNat n
    rw [ptrAt_address (by omega)]
    refine .inr ⟨hn, hn, d, ls, ⟨by omega, hall, hsc (by omega) htag, hsc (by omega) hsign, hsc (by omega) hsize,
      hsc (by omega) hdig, ⟨hdo.holds (Nat.le_refl _) (Nat.le_refl _), hN.1, fun k hk x hx => ?_⟩, h1.low⟩, hN, hval⟩
    rw [show d + 8 * k + x = d + (8 * k + x) by omega, hdb (8 * k + x) (by omega), digB,
      show (8 * k + x) / 8 = k by omega, show (8 * k + x) % 8 = x by omega, List.getD, List.getElem?_eq_getElem hk]
    rfl

/-- **The result of the model runtime** is a value of the contract. -/
theorem mRes_cnt {m : MemoryState} (hinv : HeapInv m) (w : W) (n : Nat) {A : Pointer → Prop} :
    OkOrFail (mRes w n m) (CntV m A n) := by
  unfold mRes
  by_cases hn : n < 2 ^ 63
  · rw [ite_eq_left hn]
    have hb : (ptrAt (boxWord n)).address.toNat = boxWord n := ptrAt_address (by unfold boxWord; omega)
    refine .inr ⟨_, rfl, ⟨hinv, .inl ⟨quiet_self m, fun p hp => ?_⟩⟩, ptrAt (boxWord n), rfl, .inl ⟨hn, hb⟩⟩
    simp only [argPtr, Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, and_true] at hp
    cases hp; rw [hb]; unfold boxWord; omega
  · rw [ite_eq_right hn]
    unfold mNum
    by_cases hF : Fits (padO w m) (8 * (toLimbs n).length) ∧ Fits (padO w (digM w n m)) 32
    · rw [ite_eq_left hF]
      obtain ⟨j, h1⟩ := putObj_put hinv w (digB (toLimbs n)) hF.1
      obtain ⟨i, h2⟩ := putObj_put h1.heap w (hdrB (nAddr (padO w m)) (toLimbs n).length) hF.2
      exact .inr ⟨_, rfl, put_num (by omega) h1 h2⟩
    · rw [ite_eq_right hF]; exact .inl ⟨none, rfl⟩

end PureVeir.Proof.Arena
