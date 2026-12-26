module

public import PureVeir.Proof.RcBig.Grow
public import PureVeir.Proof.RcBig.RCCode
public import PureVeir.Proof.Mpn.Guard
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# A runtime call on the view

The counted model relates values on a view `m₀` of the memory `m` (freed objects live, count words
masked); the runtime's contracts speak of the real memory.

* `CountViewD.grow`: when `m` grows to `m'` (a runtime call), there is a view of `m'` that extends `m₀`.
* `NumOut.natObj`: a number of the view is the same number in the memory, when number objects are
  persistent.
* `NumNew m m' a`: the number object `a` of `m'` is new, and so is its limb array.
  `NumNew.numObj` gives the entry of the counted heap.
* `RtGood`, `goodRt E`: `E` with a check that the memory grows and a returned number object is new or an
  argument. Its results are results of `E` (`goodRt_le`), and it has the models of `E` (`goodRt_models`).
-/

@[expose] public section

namespace PureVeir.Proof.RcBig

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## A view of a grown memory -/

/-- The bytes `f` at the addresses `S`, those of `b` elsewhere. -/
theorem exists_bytes (b : Std.ExtHashMap UInt64 MemoryByte) (f : UInt64 → MemoryByte) :
    ∀ S : List UInt64, ∃ b' : Std.ExtHashMap UInt64 MemoryByte, ∀ x,
      (x ∈ S → b'.getD x .poisoned = f x) ∧ (x ∉ S → b'.getD x .poisoned = b.getD x .poisoned)
  | [] => ⟨b, fun x => ⟨fun h => absurd h (by simp), fun _ => rfl⟩⟩
  | y :: S => by
    obtain ⟨b', h⟩ := exists_bytes b f S
    refine ⟨b'.insert y (f y), fun x => ?_⟩
    rw [Std.ExtHashMap.getD_insert]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hyx : ¬ x = y := fun h => hxy h.symm
      simpa [hxy, hyx] using h x

theorem find?_congr' {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) →
    l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    rw [List.find?_cons, List.find?_cons, h x List.mem_cons_self,
      find?_congr' fun y hy => h y (List.mem_cons_of_mem _ hy)]

section
variable {C D : List Nat} {m₀ m m' : MemoryState}

theorem _root_.PureVeir.Proof.CountViewD.heapInv (hv : CountViewD C D m₀ m) (h : HeapInv m₀) :
    HeapInv m := by
  refine ⟨fun s i hs => by rw [hv.size]; exact h.1 s i (by rw [hv.globals]; exact hs), fun o ho => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have hi' : i < m₀.objects.size := by rw [← hv.size]; exact hi
  have h1 := hv.objects i hi'
  rw [Array.getElem?_eq_getElem hi] at h1
  have h2 := h.2 _ (Array.getElem_mem hi')
  have h3 : m.objects[i] = killIf D i m₀.objects[i] := Option.some.inj h1
  rw [h3]; unfold killIf; split <;> exact h2

theorem _root_.PureVeir.Proof.CountViewD.mono {C' : List Nat} (hv : CountViewD C D m₀ m)
    (h : ∀ c ∈ C, c ∈ C') : CountViewD C' D m₀ m :=
  ⟨hv.size, hv.objects, hv.globals, fun b hb hC => hv.bytes b hb fun c hc => hC c (h c hc)⟩

/-- A range held by the memory is held by the view. -/
theorem _root_.PureVeir.Proof.CountViewD.heapHolds_up (hv : CountViewD C D m₀ m) {b k : Nat}
    (h : HeapHolds m b k) : HeapHolds m₀ b k := by
  obtain ⟨o, ho, hl, hf, h1, h2, h3⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  have hi' : i < m₀.objects.size := by rw [← hv.size]; exact hi
  have h4 := hv.objects i hi'
  rw [Array.getElem?_eq_getElem hi] at h4
  have h5 : m.objects[i] = killIf D i m₀.objects[i] := Option.some.inj h4
  rw [h5] at hl hf h1 h2 h3
  unfold killIf at hl hf h1 h2 h3
  split at hl
  · cases hl
  · rename_i hD
    rw [if_neg hD] at hf h1 h2 h3
    exact ⟨_, Array.getElem_mem hi', hl, hf, h1, h2, h3⟩

/-- A scalar of the memory outside the masked bytes is a scalar of the view. -/
theorem _root_.PureVeir.Proof.CountViewD.scalarAt_up (hv : CountViewD C D m₀ m) {b k v : Nat}
    (hs : ScalarAt m b k v) (hC : ∀ c ∈ C, b + k ≤ c ∨ c + 6 ≤ b) : ScalarAt m₀ b k v := by
  have hlt := hs.2.1.lt
  simp only [leBytes_length] at hlt
  refine ⟨hs.1, hv.heapHolds_up hs.2.1, fun i hi => ?_⟩
  simp only [leBytes_length] at hi
  rw [hv.bytes _ (by omega) fun c hc => by have := hC c hc; omega]
  exact hs.2.2 i (by simpa using hi)

/-- **A view of the grown memory** that extends the view. -/
theorem _root_.PureVeir.Proof.CountViewD.grow (hv : CountViewD C D m₀ m) (hinv : HeapInv m₀)
    (hinv' : HeapInv m') (hC64 : ∀ c ∈ C, c + 6 ≤ 2 ^ 64) (hg : Grow m m') :
    ∃ m₀' D', CountViewD C D' m₀' m' ∧ HeapInv m₀' ∧ Extends m₀ m₀' := by
  obtain ⟨by', hby⟩ := exists_bytes m'.bytes (fun x => m₀.byte x)
    (C.flatMap fun c => (List.range 6).map fun i => UInt64.ofNat (c + i))
  let ob : Array MemoryObject := Array.ofFn (n := m'.objects.size) fun i =>
    if h : i.1 < m₀.objects.size then m₀.objects[i.1] else m'.objects[i.1]
  have hsz : ob.size = m'.objects.size := Array.size_ofFn
  have hle : m₀.objects.size ≤ m'.objects.size := by rw [← hv.size]; exact hg.size
  have hob : ∀ i (h : i < ob.size), ob[i] =
      if h' : i < m₀.objects.size then m₀.objects[i] else m'.objects[i]'(by omega) := fun i h => by
    simp only [ob, Array.getElem_ofFn]
  let mm : MemoryState := { m' with bytes := by', objects := ob }
  have hbyte : ∀ x, mm.byte x = by'.getD x .poisoned := fun x => rfl
  -- an object of the view is an object of the memory, up to liveness
  have hold : ∀ i (h : i < m₀.objects.size), m'.objects[i]? = some (killIf D i m₀.objects[i]) :=
    fun i h => hg.objs i _ (hv.objects i h)
  have hglob : mm.globals = m₀.globals := hg.globals.trans hv.globals.symm
  refine ⟨mm, D.filter (· < m₀.objects.size), ⟨hsz.symm, fun i h => ?_, rfl, fun b hb hC => ?_⟩,
    ⟨fun s i hs => ?_, fun o ho => ?_⟩, ⟨fun i o hi hf => ?_, fun a ha => ?_, fun p s hp => ?_, hglob⟩⟩
  · show _ = some (killIf _ i ob[i])
    rw [hob i h]
    by_cases h' : i < m₀.objects.size
    · rw [dif_pos h', hold i h']
      unfold killIf
      by_cases hD : i ∈ D <;> simp [hD, h']
    · rw [dif_neg h', Array.getElem?_eq_getElem (by rw [← hsz]; exact h)]
      unfold killIf
      simp [h']
  · rw [hbyte, (hby _).2]
    · rfl
    · intro hm
      obtain ⟨c, hc, hm⟩ := List.mem_flatMap.mp hm
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
      simp only [List.mem_range] at hi
      have h1 := hC c hc
      have h2 := congrArg UInt64.toNat he
      have h3 := hC64 c hc
      simp only [UInt64.toNat_ofNat'] at h2
      rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (by omega)] at h2
      omega
  · rw [hglob] at hs
    have := hinv.1 s i hs
    show i < ob.size
    omega
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    have hi : i < ob.size := hi
    show (ob[i]).base.toNat + (ob[i]).size < _ ∧ (0 < (ob[i]).size → 0 < (ob[i]).base.toNat)
    rw [hob i hi]
    split
    · exact hinv.2 _ (Array.getElem_mem _)
    · exact hinv'.2 _ (Array.getElem_mem _)
  · have h1 := (Array.getElem?_eq_some_iff.mp hi).1
    have h2 : i < ob.size := by omega
    show ob[i]? = some o
    rw [Array.getElem?_eq_getElem h2, hob i h2, dif_pos h1, ← Array.getElem?_eq_getElem h1]
    exact hi
  · have halt := ha.lt
    obtain ⟨o, ho, -, -, h1, h2, -⟩ := ha
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    rw [hbyte]
    by_cases hm : UInt64.ofNat a ∈ C.flatMap fun c => (List.range 6).map fun i => UInt64.ofNat (c + i)
    · exact (hby _).1 hm
    · rw [(hby _).2 hm]
      have hb : (killIf D i m₀.objects[i]).base = m₀.objects[i].base := by unfold killIf; split <;> rfl
      have hs : (killIf D i m₀.objects[i]).size = m₀.objects[i].size := by unfold killIf; split <;> rfl
      have h3 : m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a) :=
        hg.bytes a (by omega) ⟨_, Array.mem_of_getElem? (hv.objects i hi), by rw [hb]; exact h1,
          by rw [hb, hs]; omega⟩
      refine Eq.trans h3 (hv.bytes a (by omega) fun c hc => ?_).symm
      by_cases hc' : a < c ∨ c + 6 ≤ a
      · exact hc'
      · exact absurd (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨a - c, by
          simp only [List.mem_range]; omega, by congr 1; omega⟩⟩) hm
  · rw [← hp]
    refine globalAt?_of_bases hglob (fun n i hx' => ?_) _
    have h1 := hinv.1 n i hx'
    have h2 : i < ob.size := by omega
    have h3 : mm.objects[i]? = m₀.objects[i]? := by
      show ob[i]? = _
      rw [Array.getElem?_eq_getElem h2, hob i h2, dif_pos h1, ← Array.getElem?_eq_getElem h1]
    simp only [h3]

end

/-! ## Numbers of the view and of the memory -/

theorem _root_.PureVeir.Proof.ObjAt.holds {m : MemoryState} {i a s b k : Nat} (h : ObjAt m i a s)
    (h1 : a ≤ b) (h2 : b + k ≤ a + s) : HeapHolds m b k := by
  obtain ⟨o, hoi, hl, hf, hb, hs, hlt⟩ := h
  exact ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

theorem _root_.PureVeir.Proof.BytesVal.scalar {m : MemoryState} {b k v : Nat} (h : BytesVal m b k v)
    (hh : HeapHolds m b k) : ScalarAt m b k v := ⟨h.1, by simpa using hh, h.2⟩

variable [NumMode]

section
variable {U G : List CEnt} {T D : List Nat} {m₀ m m' : MemoryState}

/-- **A number of the view is the number of the memory**, when number objects are persistent. -/
theorem NumOut.limbAt {p n : Nat} (hn : NumOut U G m p) (hz : NumMode.z) (hU : UDisj U)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (h : Mpn.limbRep.At m₀ p n) : Mpn.limbRep.At m p n := by
  obtain ⟨-, e, he, rfl, -, -, hn⟩ := hn
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := h
  have hs := hn.size
  have hsc : ∀ {b k v}, ScalarAt m₀ b k v → e.a + 6 ≤ b → b + k ≤ e.a + e.s → ScalarAt m b k v :=
    fun h h1 h2 => (hn.liveEnt he).scalarAt hU hv h h1 h2
  obtain ⟨j, b₀, s, d', l, hj, h16, h24, ⟨hb1, hb2⟩, hjU⟩ := hn.arr
  have o1 := ho.sign
  have o2 : ScalarAt m₀ (e.a + 16) 8 ls.length := ho.size
  have o3 : ScalarAt m₀ (e.a + 24) 8 d := ho.digits
  have k2 := hsc o2 (by omega) (by omega)
  have k3 := hsc o3 (by omega) (by omega)
  have e1 : l = ls.length := Mpn.scalarAt_unique (h16.scalar (hn.obj.holds (by omega) (by omega))) k2
  have e2 : d' = d := Mpn.scalarAt_unique (h24.scalar (hn.obj.holds (by omega) (by omega))) k3
  subst e1 e2
  have hdl := lt_of_objAt hj
  refine ⟨h63, d', ls, ⟨⟨by decide, by decide, (hn.exact hz).scalar (hn.obj.holds (Nat.le_refl _)
    (by omega)), hn.even⟩, hn.obj.holds (Nat.le_refl _) (by simp only [Mpn.mpzBytes]; omega), ?_, k2, k3,
    ⟨hj.holds hb1 hb2, ho.limbs.2.1, fun k hk i hi => ?_⟩, ho.low⟩, hN, hl⟩
  · simp only [Mpn.signOff] at o1 ⊢; exact hsc o1 (by omega) (by omega)
  · rw [← hv.bytes _ (by omega) fun c hc => ?_]
    · exact ho.limbs.2.2 k hk i hi
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hc
      have := (hjU f hf).2; have := hU.size f hf; omega

/-- A number of `2^63` or more is no counted object. -/
theorem CHeap.numOut_of_limbAt {p n : Nat} (h : CHeap U m G T) (hp : URef U G m p)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hn : Mpn.limbRep.At m₀ p n) : NumOut U G m p := by
  obtain ⟨-, h2, ht⟩ := Mpn.limbRep.tag hn
  rcases hp with h1 | h1 | h1
  · omega
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp h1
    have hc := h.obj g hg
    have hs := hc.size
    have := (hc.liveEnt (h.sub g hg)).scalarAt h.udisj hv ht (by omega) (by omega)
    exact absurd (BytesVal.of_scalarAt this) (not_numTag hc)
  · exact h1

/-- A number of the view, box or object, is the number of the memory. -/
theorem CHeap.natObj {p n : Nat} (h : CHeap U m G T) (hp : URef U G m p) (hz : NumMode.z)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hn : NatObj Mpn.limbRep m₀ p n) :
    NatObj Mpn.limbRep m p n :=
  hn.imp id fun ⟨h1, h2⟩ => ⟨h1, (h.numOut_of_limbAt hp hv h2).limbAt hz h.udisj hv h2⟩

/-! ## New number objects -/

omit [NumMode] in
/-- The number object `a` of `m'` and the object `[b, b + sd)` with its limbs are two objects that are
    not in `m`. -/
def NumNew (m m' : MemoryState) (a : Nat) : Prop :=
  ∃ i j b s sd d l, m.objects.size ≤ i ∧ m.objects.size ≤ j ∧ i ≠ j ∧ ObjAt m' i a s ∧ 32 ≤ s ∧
    ObjAt m' j b sd ∧ BytesVal m' (a + 16) 8 l ∧ BytesVal m' (a + 24) 8 d ∧
    (b ≤ d ∧ d + 8 * l ≤ b + sd)

omit [NumMode] in
theorem newEnt_of_grow (hg : Grow m m') {i a s : Nat} (ho : ObjAt m' i a s) (hi : m.objects.size ≤ i)
    (ws : List Nat) : NewEnt m ⟨a, ws, i, s⟩ := by
  obtain ⟨o, hoi, -, -, hb, -, -⟩ := ho
  exact ⟨hi, fun o' ho' => by have := hg.past i o hoi hi o' ho'; rw [hb] at this; exact this⟩

omit [NumMode] in
theorem headerBytes {m : MemoryState} {a : Nat} (h : BytesVal m a 8 (headerWord 250 0)) :
    BytesVal m a 4 0 := by
  refine ⟨by decide, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  rw [h.2 j (by simp only [leBytes_length]; omega), leBytes_getElem, leBytes_getElem]
  match j, hj with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl

/-- A new number object is an entry of the counted heap. -/
theorem NumNew.numObj {a n : Nat} (h : NumNew m m' a) (hg : Grow m m') (hinv' : HeapInv m')
    (hch : CHeap U m G T) (hn : Mpn.limbRep.At m' a n) :
    ∃ e : CEnt, e.a = a ∧ e.ws = [] ∧ NewEnt m e ∧ NumObj (e :: U) m' e := by
  obtain ⟨i, j, b₀, s, sd, d, l, hi, hj, hij, hoi, hs, hoj, h16, h24, hls⟩ := h
  have hf := newEnt_of_grow hg hoi hi []
  have hfd := newEnt_of_grow hg hoj hj []
  have hU := hch.old hfd
  obtain ⟨-, d', ls, ho, -, -⟩ := hn
  have hh := BytesVal.of_scalarAt ho.header.2.2.1
  refine ⟨⟨a, [], i, s⟩, rfl, rfl, hf, ho.header.2.2.2, ?_, hs, hoi, ⟨0, headerBytes hh, fun _ => rfl⟩,
    fun _ => hh, BytesVal.of_scalarAt (tagByte ho.header), hg.excl_new hoi hi,
    ⟨j, b₀, sd, d, l, hoj, h16, h24, hls, fun f hf' => ?_⟩⟩
  · obtain ⟨o, ho', -, -, hb, hsz, -⟩ := hoi
    have := (hinv'.2 o (Array.mem_of_getElem? ho')).2 (by omega)
    show a ≠ 0
    omega
  · rcases List.mem_cons.mp hf' with rfl | hf'
    · refine ⟨fun h => hij h.symm, ?_⟩
      obtain ⟨o, ho', -, -, hb, hsz, -⟩ := hoi
      have := hg.excl_new hoj hj i o ho' hij (by omega)
      show b₀ + sd ≤ a ∨ a + s ≤ b₀
      omega
    · have := hU f hf'
      simp only at this
      exact ⟨by omega, .inr (by omega)⟩

omit [NumMode] in
/-- A new number of the memory is a number of the view. -/
theorem NumNew.limbAt_up {C : List Nat} {a n : Nat} (h : NumNew m m' a)
    (hv : CountViewD C D m₀ m') (hC : ∀ c ∈ C, ∀ i b s, ObjAt m' i b s → m.objects.size ≤ i → c + 6 ≤ b)
    (hn : Mpn.limbRep.At m' a n) : Mpn.limbRep.At m₀ a n := by
  obtain ⟨i, j, b₀, s, sd, d, l, hi, hj, hij, hoi, hs, hoj, h16, h24, hb1, hb2⟩ := h
  obtain ⟨h63, d', ls, ho, hN, hl⟩ := hn
  have ha := fun c hc => hC c hc i a s hoi hi
  have hd := fun c hc => hC c hc j b₀ sd hoj hj
  have o3 : ScalarAt m' (a + 24) 8 d' := ho.digits
  have e2 : d = d' := Mpn.scalarAt_unique (h24.scalar (hoi.holds (by omega) (by omega))) o3
  subst e2
  have hsc : ∀ {b k v}, ScalarAt m' b k v → a ≤ b → ScalarAt m₀ b k v := fun h h1 =>
    hv.scalarAt_up h fun c hc => by have := ha c hc; omega
  have hlt := ho.limbs.1.lt
  refine ⟨h63, d, ls, ⟨⟨ho.header.1, ho.header.2.1, hsc ho.header.2.2.1 (Nat.le_refl _),
    ho.header.2.2.2⟩, hv.heapHolds_up ho.holds, hsc ho.sign (by omega), hsc ho.size (by omega),
    hsc ho.digits (by omega), ⟨hv.heapHolds_up ho.limbs.1, ho.limbs.2.1, fun k hk i hi => ?_⟩, ho.low⟩,
    hN, hl⟩
  rw [hv.bytes _ (by omega) fun c hc => by have := hd c hc; omega]
  exact ho.limbs.2.2 k hk i hi

/-- **The result of a runtime call under the counted heap**: the memory grew to `m'`; the returned
    number `p` is a box, one of the numbers that were there, or a new object. Then `p` is a new
    reference of the counted heap, and it is the number `n` in a view that extends `m₀`. -/
theorem CHeap.rtResult (hch : CHeap U m G T) (hN : NumMode.nat = Mpn.limbRep) (hz : NumMode.z)
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀) (hinv' : HeapInv m') (hg : Grow m m')
    {p n : Nat} (hn : NatObj Mpn.limbRep m' p n)
    (hp : p % 2 = 1 ∨ (∃ k, URef U G m p ∧ NatObj Mpn.limbRep m₀ p k) ∨ NumNew m m' p) :
    ∃ U' D' m₀', CountViewD (U'.map CEnt.a) D' m₀' m' ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧
      CHeap U' m' G (p :: T) ∧ NatObj Mpn.limbRep m₀' p n := by
  obtain ⟨m₀', D', hv', hinv₀', hext⟩ := hv.grow hinv hinv' (fun c hc => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hc
    have := hch.ulim e he; have := hch.udisj.size e he; omega) hg
  rcases hp with hp | ⟨k, hr, hk⟩ | hp
  · refine ⟨U, D', m₀', hv', hinv₀', hext, (hch.grow hg).cons_odd hp, ?_⟩
    rcases hn with h | ⟨-, h⟩
    · exact .inl h
    · have := (Mpn.limbRep.tag h).2.1; omega
  · have h1 := (hch.grow hg).valid
    have hr' : URef U G m' p := hr.imp id (Or.imp id fun h1 =>
      h1.grow hg (fun _ h => h) (fun _ h => .inl h) fun _ h => .inl h)
    have hk' := hk.mono hext
    have := Mpn.natObj_limbRep_unique ((hch.grow hg).natObj hr' hz hv' hk') hn
    subst this
    refine ⟨U, D', m₀', hv', hinv₀', hext, ?_, hk'⟩
    rcases hk with ⟨h2, h3⟩ | ⟨-, h3⟩
    · exact (hch.grow hg).cons_odd (by rw [h3]; unfold boxWord; omega)
    · exact (hch.grow hg).cons_num ((hch.numOut_of_limbAt hr hv h3).grow hg (fun _ h => h)
        (fun _ h => .inl h) fun _ h => .inl h)
  · rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · refine ⟨U, D', m₀', hv', hinv₀', hext, (hch.grow hg).cons_odd (by rw [h2]; unfold boxWord; omega),
        .inl ⟨h1, h2⟩⟩
    · obtain ⟨e, rfl, hw, hf, hno⟩ := hp.numObj hg hinv' hch h2
      refine ⟨e :: U, D', m₀', hv'.mono fun c hc => List.mem_cons_of_mem _ hc, hinv₀', hext,
        hch.allocNum hg hN hf hw hno, .inr ⟨h1, hp.limbAt_up hv' (fun c hc i b s hoi hi => ?_) h2⟩⟩
      obtain ⟨f, hf', rfl⟩ := List.mem_map.mp hc
      have h3 := (hch.old (newEnt_of_grow hg hoi hi []) f hf').1
      have := hch.udisj.size f hf'
      simp only at h3; omega

end

/-! ## The check on the runtime's results -/

omit [NumMode] in
/-- A result of the runtime: the memory grew, and a returned pointer is a box, an argument, or a new
    number object. -/
def RtGood (a : Array RuntimeValue) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  Grow m r.1 ∧ ∀ p : Pointer, r.2 = #[.addr (.val p)] →
    p.address.toNat % 2 = 1 ∨ RuntimeValue.addr (.val p) ∈ a ∨ NumNew m r.1 p.address.toNat

omit [NumMode] in
open Classical in
/-- `E` with a failure for a result that is not `RtGood`. -/
noncomputable def goodRt (E : CallOracle) : CallOracle := fun s a m =>
  match E s a m with
  | .ok r => if RtGood a m r then .ok r else .fail none
  | x => x

omit [NumMode] in
theorem goodRt_iff {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} :
    goodRt E s a m = .ok r ↔ E s a m = .ok r ∧ RtGood a m r := by
  unfold goodRt
  cases h : E s a m with
  | ok r' =>
    simp only
    split
    · rename_i hg
      exact ⟨fun h => by cases h; exact ⟨rfl, hg⟩, fun h => h.1⟩
    · rename_i hg
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · obtain ⟨h1, h2⟩ := h; cases h1; exact absurd h2 hg
  | fail e => simp
  | ub e => simp

omit [NumMode] in
/-- **The check only removes results.** -/
theorem goodRt_le (E : CallOracle) : OracleLe (goodRt E) E := fun _ _ _ _ h => (goodRt_iff.mp h).1

omit [NumMode] in
/-- A specification that allows failure is kept by the check. -/
theorem goodRt_ok {E : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (E s a m) Q) :
    OkOrFail (goodRt E s a m) Q := by
  unfold goodRt
  rcases h with ⟨e, he⟩ | ⟨r, he, hq⟩
  · exact .inl ⟨e, by rw [he]⟩
  · rw [he]; simp only
    split
    · exact .inr ⟨r, rfl, hq⟩
    · exact .inl ⟨none, rfl⟩

omit [NumMode] in
/-- **The check keeps the models of the runtime.** -/
theorem goodRt_models {N : NatRep} {E : CallOracle} (h : RtModels N E) : RtModels N (goodRt E) :=
  h.of_okOrFail fun _ _ _ _ _ h' => goodRt_ok h'

end PureVeir.Proof.RcBig
