module

public import PureVeir.Proof.Arena.NumModel
public import PureVeir.Proof.Arena.SoundE
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# A new number object under the relation of the arena simulation

`mRes_rel`: in every world the model runtime makes a box or a number object for `n` (`mRes`); in the arena run a
function of the runtime returned an owned number `n` (`RetN`). Then the relation holds again, with two new number
cells for an object: the digits and the header.

The arena run has made both objects at once, and the worlds make them one after the other. So the first of the two
steps relates the worlds to the arena memory in which the header is dead.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (toLimbs toLimbs_lval argPtr)
open PureVeir.Proof.Mpn.Cnt (Own RetN NumO NumAt kill objAt_kill)

variable [NumB] {lo hi : Nat} {H L : List Cell} {M M' : W → MemoryState} {m m' : MemoryState}

/-! ## The arena with new objects of numbers -/

/-- A number cell that is a new object of the run from `m` to `m'`. -/
structure NewC (m m' : MemoryState) (c : Cell) : Prop where
  fr : c.fr = none
  num : c.num = true
  obj : ∃ i s, m.objects.size ≤ i ∧ ObjAt m' i c.y s ∧ c.n ≤ s

/-- **New objects of numbers keep the invariant of the arena.** `hX`: every new live object is that of a cell. -/
theorem ArInv.own {X : List Nat} (h : ArInv lo hi L m) (hO : Own m m' X) (cs : List Cell)
    (hcs : ∀ c ∈ cs, NewC m m' c) (hD : ∀ c ∈ cs, ∀ c' ∈ cs, c ≠ c' → c.y + c.n ≤ c'.y ∨ c'.y + c'.n ≤ c.y)
    (hX : ∀ i ∈ X, ∃ c ∈ cs, ∃ s, ObjAt m' i c.y s) : ArInv lo hi (L ++ cs) m' := by
  obtain ⟨p, B, F, h⟩ := h
  have hg := hO.grow
  have hmem : ∀ o ∈ m.objects, o ∈ m'.objects := fun o ho => by
    obtain ⟨i, hi⟩ := Array.mem_iff_getElem?.mp ho
    exact Array.mem_of_getElem? (hg.objs i o hi)
  have hh : ∀ {a n}, HeapHolds m a n → HeapHolds m' a n := fun ⟨o, ho, hr⟩ => ⟨o, hmem o ho, hr⟩
  have hw : ∀ {a v}, WordAt m a v → WordAt m' a v := by
    rintro a v ⟨h1, h2, h3⟩
    refine ⟨h1, hh h2, fun i hi => ?_⟩
    obtain ⟨o, ho, -, -, h4, h5, h6⟩ := h2
    rw [hg.bytes (a + i) (by omega) ⟨o, ho, by omega, by omega⟩]
    exact h3 i hi
  have haf : ∀ c ∈ cs, c.af = some 0 := fun c hc => by simp [Cell.af, (hcs c hc).num]
  have hpast : ∀ c ∈ cs, ∀ o ∈ m.objects, o.base.toNat + o.size < c.y := by
    intro c hc o ho
    obtain ⟨i, s, h1, ⟨o', h2, -, -, h3, -⟩, -⟩ := (hcs c hc).obj
    rw [← h3]; exact hg.past i o' h2 h1 o ho
  have hhp : heapB (L ++ cs) = heapB L := by
    have : cs.filter (·.af.isNone) = [] := by
      rw [List.filter_eq_nil_iff]; intro c hc; simp [haf c hc]
    simp [heapB, this]
  refine ⟨p, B, F, h.al, h.lo0, hh h.arena, hh h.state, h.sep, h.top, hw h.ptr, hw h.lim, h.le, h.tiles,
    by rw [hhp]; exact h.perm, h.node, fun k hk => ?_, fun c hc hf => ?_, fun c hc d hd => ?_,
    fun c hc c' hc' hne hf hf' => ?_, fun K hK => ⟨Nat.le_trans (h.own K hK).1 hO.size,
      fun i o hi hKi hl hf => ?_, fun c hc hf hN => ?_⟩⟩
  · obtain ⟨a, h1, h2⟩ := h.slots k hk
    exact ⟨a, hw h1, h2.congr fun _ _ _ => hw⟩
  · rcases List.mem_append.1 hc with hc | hc
    · exact h.cells c hc hf
    · rw [haf c hc] at hf; cases hf
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨h1, h2, o, ho, h3⟩ := h.stack c hc d hd
      exact ⟨h1, h2, o, hmem o ho, h3⟩
    · obtain ⟨i, s, h1, ⟨o, h2, h3, h4, h5, h6, h7⟩, h8⟩ := (hcs c hc).obj
      obtain ⟨o1, a1, -, -, a2, a3, -⟩ := h.arena
      obtain ⟨o2, b1, -, -, b2, b3, -⟩ := h.state
      have a4 := hpast c hc o1 a1
      have b4 := hpast c hc o2 b1
      have := h.tiles.le
      have := h.le
      exact ⟨by omega, by omega, o, Array.mem_of_getElem? h2, h3, by rw [h4, (hcs c hc).fr], h5, by omega, by omega⟩
  · have key : ∀ x ∈ L, x.af ≠ none → ∀ y ∈ cs, x.y + x.n ≤ y.y := by
      intro x hx hxf y hy
      cases hfx : x.af with
      | none => exact absurd hfx hxf
      | some e =>
        obtain ⟨-, -, o, ho, -, -, h5, h6, -⟩ := h.stack x hx e hfx
        have := hpast y hy o ho; omega
    rcases List.mem_append.1 hc with hc | hc <;> rcases List.mem_append.1 hc' with hc' | hc'
    · exact h.stackD c hc c' hc' hne hf hf'
    · exact .inl (key c hc hf c' hc')
    · exact .inr (key c' hc' hf' c hc)
    · exact hD c hc c' hc' hne
  · rcases Nat.lt_or_ge i m.objects.size with hlt | hge
    · have h1 := hg.objs i _ (Array.getElem?_eq_getElem hlt)
      rw [hi] at h1; cases h1
      obtain ⟨c, hc, h2⟩ := (h.own K hK).2.1 i _ (Array.getElem?_eq_getElem hlt) hKi hl hf
      exact ⟨c, List.mem_append_left _ hc, h2⟩
    · obtain ⟨c, hc, s, o', h1, -, -, h2, -⟩ := hX i ((hO.new i o hi hge).2 hl)
      rw [hi] at h1; cases h1
      exact ⟨c, List.mem_append_right _ hc, (hcs c hc).fr, (hcs c hc).num, h2.symm⟩
  · rcases List.mem_append.1 hc with hc | hc
    · obtain ⟨i, s, h1, h2, h3⟩ := (h.own K hK).2.2 c hc hf hN
      exact ⟨i, s, h1, hg.objAt h2, h3⟩
    · obtain ⟨i, s, h1, h2, h3⟩ := (hcs c hc).obj
      exact ⟨i, s, Nat.le_trans (h.own K hK).1 h1, h2, h3⟩

/-- The bytes of the cells are kept by a run that only made new objects. -/
theorem ArInv.own_bytes {X : List Nat} (h : ArInv lo hi L m) (hO : Own m m' X) : ∀ c ∈ L, ∀ k, k < c.n →
    m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k)) := by
  intro c hc k hk
  obtain ⟨p, B, F, h⟩ := h
  obtain ⟨⟨o, ho, -, h1, h2, h3⟩, -⟩ := h.live hc
  exact hO.grow.bytes _ (by omega) ⟨o, ho, by omega, by omega⟩

theorem Own.bases {X : List Nat} (hO : Own m m' X) (i : Nat) (hi : i < m.objects.size) :
    m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base) := by
  rw [hO.grow.objs i _ (Array.getElem?_eq_getElem hi), Array.getElem?_eq_getElem hi]

theorem MS.sameG {Comp : ByteArray → Bool} {X : List Nat} (hm : MS lo hi Comp H L M m) (hO : Own m m' X) :
    SameG m m' :=
  ⟨pointerToGlobal_congr hO.grow.globals fun s i hi => Own.bases hO i (hm.mr.gbase none s i hi).1,
    globalAt?_congr' hO.grow.globals fun s i hi => Own.bases hO i (hm.mr.gbase none s i hi).1⟩

/-- **A run that leaves no new live object** keeps the relation. -/
theorem MS.quiet {Comp : ByteArray → Bool} (hm : MS lo hi Comp H L M m) (hO : Own m m' []) :
    MS lo hi Comp H L M m' := by
  have har := hm.mr.ar.own hO [] (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
  rw [List.append_nil] at har
  exact ⟨hm.mr.shrink (List.Sublist.refl L) hm.mr.st (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) har
    (fun w => (hm.mr.dep w).trans hO.depth.symm) hO.grow.globals (Own.bases hO) (hm.mr.ar.own_bytes hO),
    (hm.sameG hO).gp hm.gp⟩

/-! ## One new object, in all worlds -/

section
variable {Comp : ByteArray → Prop}

theorem nextBase_putB (m : MemoryState) (a : Nat) (f : Nat → MemoryByte) (n : Nat) :
    (putB m a f n).nextBase = m.nextBase := by rw [nextBase_eq, nextBase_eq, putB_objects]

/-- What the worlds have after an object of `n` bytes with the bytes `f w`. -/
def objW (M : W → MemoryState) (n : Nat) (f : W → Nat → MemoryByte) (w : W) : MemoryState :=
  putObj w (M w) n (f w)

/-- The cell of that object. -/
def objC (M : W → MemoryState) (n y ex : Nat) : Cell := newCellD (padW M) n none 8 y ex

/-- The worlds with the new object, before its bytes. -/
def objP (M : W → MemoryState) (n : Nat) (w : W) : MemoryState := { M w with objects := pushO w (M w) n }

/-- **The order of the new objects does not matter**: a dead object behind the new object instead of one at the
    address 0 before it. -/
theorem MR.swap {pd : Option Cell} {n : Nat} (h0 : MR lo hi Comp H L M m none) (hn8 : n % 8 = 0)
    (hfit : ∀ w, nAddr (padW M w) + n + 2 ≤ 2 ^ 64) {H' L' : List Cell}
    (hg : m'.globals = m.globals) (hob : ∀ i : Nat, i < m.objects.size → m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base))
    (hsz : ∀ i : Nat, i < m.objects.size → i < m'.objects.size)
    (h : MR lo hi Comp H' L' (pushWD (padW M) n none 8) m' pd) : MR lo hi Comp H' L' (objP M n) m' pd := by
  have hs : ∀ c k, SameB (pushWD (padW M) n none 8) (objP M n) m' m' c k := fun c k =>
    ⟨fun w => by cases w <;> rfl, rfl⟩
  have key : ∀ c : Nat, objP M n (some c) = pushWD (padW M) n none 8 (some c) ∨
      (padObj c gapQ (M (some c)) = { base := 0, size := 0, live := false } ∧ (objP M n (some c)).objects =
        ((M (some c)).objects.push (nextObjD (padW M (some c)) n none 8)).push (trailO (nAddr (padW M (some c)) + n))) := by
    intro c
    by_cases hc : (M (some c)).objects.size = c ∧ (M (some c)).nextBase + gapQ < 2 ^ 64
    · left; simp only [objP, pushO, hc, and_self, ite_true]; rfl
    · right; exact ⟨by simp only [padObj, hc, ite_false], by simp only [objP, pushO, hc, ite_false]; rfl⟩
  have hobj : ∀ c : Nat, (pushWD (padW M) n none 8 (some c)).objects =
      ((M (some c)).objects.push (padObj c gapQ (M (some c)))).push (nextObjD (padW M (some c)) n none 8) := fun _ => rfl
  have hst : MSt H' L' (objP M n) := by
    refine h.st.kill (List.Sublist.refl _) (fun w => ?_) (fun w => by cases w <;> rfl) (fun w => by cases w <;> rfl)
      (fun w => ?_) (fun w => ?_)
    · cases w with
      | none => exact h.st.live none
      | some c =>
        have h1 := h.st.live (some c)
        rcases key c with h2 | ⟨h2, h3⟩
        · rw [h2]; exact h1
        · unfold LiveIs at h1 ⊢
          rw [hobj, h2] at h1
          rw [h3, ← h1]
          simp [trailO, nextObjD]
    · cases w with
      | none => rfl
      | some c =>
        rcases key c with h2 | ⟨h2, h3⟩
        · rw [h2]
        · rw [h3, hobj]; simp
    · cases w with
      | none => rfl
      | some c =>
        rcases key c with h2 | ⟨h2, h3⟩
        · rw [h2]
        · have hf := hfit (some c)
          have hm := MemoryState.nextBase_mod (padW M (some c))
          simp only [nAddr] at hf
          rw [nextBase_eq, nextBase_eq, h3, hobj, h2]
          simp only [Array.toList_push, List.foldl_append, List.foldl_cons, List.foldl_nil, trailO, nextObjD, nAddr]
          rw [UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega), UInt64.toNat_ofNat_of_lt' (show _ < 2 ^ 64 by omega)]
          generalize List.foldl _ _ _ = a
          show (max (max a _) _ + _) / _ * _ = (max (max a (0 + 0 + 1)) _ + _) / _ * _
          omega
  refine ⟨hst, h.ar, fun w => ?_, fun w => ?_, fun w s i hi => ?_, fun c hc j hj => ?_, fun c hc hf => ?_, fun c hc hf hp => ?_,
    h.small, fun c hc hf hN j hj => (h.dig c hc hf hN j hj).same fun i _ => hs c _⟩
  · rw [← h.dep w]; cases w <;> rfl
  · rw [← h.glob w]; cases w <;> rfl
  · obtain ⟨h1, h2, h3⟩ := h0.gbase w s i (hg ▸ hi)
    have h4 : i < (objP M n w).objects.size ∧ (objP M n w).objects[i]? = (M w).objects[i]? := by
      cases w with
      | none =>
        simp only [objP, pushO, Array.size_push, Array.getElem?_push]
        exact ⟨by omega, by rw [ite_eq_right (by omega)]⟩
      | some c =>
        rcases key c with h5 | ⟨-, h5⟩
        · rw [h5, hobj]
          simp only [Array.size_push, Array.getElem?_push]
          exact ⟨by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
        · rw [h5]
          simp only [Array.size_push, Array.getElem?_push]
          exact ⟨by omega, by rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    exact ⟨hsz i h1, h4.1, by rw [h4.2, h3, hob i h1]⟩
  · exact (h.wr c hc j hj).imp (CleanW.same fun i _ => hs c _) (PtrW.same fun i _ => hs c _)
  · exact (h.w0 c hc hf).same fun i _ => hs c _
  · exact (h.hd c hc hf hp).same (h.small c hc hf).1 (fun i _ _ => hs c i) fun _ => rfl

theorem objC_num (M : W → MemoryState) (n y ex : Nat) : (objC M n y ex).num = true := by
  have := MemoryState.nextBase_mod (padW M none)
  simp only [Cell.num, objC, newCellD]
  exact decide_eq_true (by omega)

/-- **One new object of a number**, with its bytes, in all worlds. The arena memory `m'` has it already. -/
theorem MR.newObj (h : MR lo hi Comp H L M m none) (hk : NumB.k ≠ none) {n y ex : Nat} (hn8 : n % 8 = 0)
    (hn0 : 8 ≤ n) (hy : y % 8 = 0) (hfit : Fits (padO none (M none)) n) (f : W → Nat → MemoryByte)
    (har : ArInv lo hi (L ++ [objC M n y ex]) m') (hdep : m'.depth = m.depth) (hglob : m'.globals = m.globals)
    (hobj : ∀ i : Nat, i < m.objects.size → m'.objects[i]?.map (·.base) = m.objects[i]?.map (·.base))
    (hbytes : ∀ c ∈ L, ∀ k, k < c.n → m'.byte (UInt64.ofNat (c.y + k)) = m.byte (UInt64.ofNat (c.y + k)))
    (hdig : ∀ j, 8 * j + 8 ≤ n → DigW (objW M n f) m' (objC M n y ex :: H) (objC M n y ex) j)
    (h0 : CleanW (objW M n f) m' (objC M n y ex) 0) (h1 : 16 ≤ n → CleanW (objW M n f) m' (objC M n y ex) 1)
    (h2 : 24 ≤ n → CleanW (objW M n f) m' (objC M n y ex) 2) :
    MR lo hi Comp (objC M n y ex :: H) (L ++ [objC M n y ex]) (objW M n f) m' none := by
  obtain ⟨hp, ha⟩ := h.pad
  have hlim : (padW M none).heapLimit = 2 ^ 62 := hp.st.lim0
  have hfit' : (padW M none).nextBase + 8 + n + 1 ≤ 2 ^ 62 := by
    have := hfit; unfold Fits nAddr at this; rw [padO_eq, hlim] at this; exact this.1
  obtain ⟨h3, h4⟩ := hp.allocAuxD ha (δ := 8) (.inr rfl) (fun _ => hk) hfit' hn8 none hy ex
    (fun _ => ⟨hn0, fun h => by cases h⟩) har hdep hglob hobj hbytes
  have h3 := h.swap hn8 (fun w => by have := hp.st.nb w; simp only [shD, nAddr] at *; omega) hglob hobj (fun i hi => by
    have := hobj i hi
    rw [Array.getElem?_eq_getElem hi] at this
    rcases Nat.lt_or_ge i m'.objects.size with h5 | h5
    · exact h5
    · rw [Array.getElem?_eq_none h5] at this; cases this) h3
  have hbase := newCellD_base hp.st n none 8 y ex
  have hnum := objC_num M n y ex
  have hcL : objC M n y ex ∈ L ++ [objC M n y ex] := by simp
  have hcn : (objC M n y ex).n = n := rfl
  have hlt : ∀ w, (padW M w).nextBase + 8 + n ≤ 2 ^ 64 := fun w => by
    have := hp.st.nb w; simp only [shD] at this; omega
  have he : ∀ w, objW M n f w = putB (objP M n w) ((padW M w).nextBase + 8) (f w) n := by
    intro w; simp only [objW, putObj, nAddr, padO_eq]; rfl
  have hptr : ∀ j, 8 * j + 8 ≤ n → CleanW (objW M n f) m' (objC M n y ex) j ∨
      PtrW (objW M n f) m' (objC M n y ex :: H) (objC M n y ex) j := fun j hj =>
    (hdig j hj).imp id fun ⟨_, _, t, ht, hf, _, _, hP⟩ => ⟨t, ht, hf, hP⟩
  refine h3.write (pd' := none) (off := 0) (k := n) hcL (by rw [hcn]; omega) (fun w => ?_) (fun w => ?_)
    (fun w => ?_) ⟨rfl, rfl, fun _ _ _ => rfl⟩ rfl (fun j hj _ _ => hptr j hj) (fun _ _ _ => h0) (fun _ _ => ⟨fun hN => ?_, fun _ => ?_⟩)
    (fun c' hne _ hc => ?_) (fun _ _ j hj _ _ => hdig j hj)
  · show SameOutside _ _ ((newCellD (padW M) n none 8 y ex).base w + 0) n
    rw [hbase, he]; exact putB_same _ _ _ _ (by have := hlt w; omega)
  · rw [he, putB_limit]
  · rw [he, putB_depth]
  · exact absurd (hnum.symm.trans hN) (by decide)
  · exact ⟨h1, h2, fun hN => absurd (hnum.symm.trans hN) (by decide)⟩
  · exact hne (Option.some.inj hc).symm

/-- What fits in the world without a gap fits in every world. -/
theorem MR.fits (h : MR lo hi Comp H L M m none) {n : Nat} (hfit : Fits (padO none (M none)) n) (w : W) :
    Fits (padO w (M w)) n := by
  have a := hfit
  have b := h.pad.1.st.nb w
  have d := h.pad.1.st.lim0
  unfold Fits nAddr at a ⊢
  rw [padO_eq] at a ⊢
  cases w with
  | none => exact a
  | some c =>
    have e := h.pad.1.st.lim c
    simp only [shD] at b
    omega

/-- The bytes of the new object. -/
theorem MR.objW_byte (h : MR lo hi Comp H L M m none) {n : Nat} (y ex : Nat) (hfit : Fits (padO none (M none)) n)
    (f : W → Nat → MemoryByte) (w : W) {k : Nat} (hk : k < n) :
    (objW M n f w).byte (UInt64.ofNat ((objC M n y ex).base w + k)) = f w k := by
  have hp := h.pad.1
  have hfit' : (padW M none).nextBase + 8 + n + 1 ≤ 2 ^ 62 := by
    have := hfit; unfold Fits nAddr at this; rw [padO_eq, hp.st.lim0] at this; exact this.1
  have hnb := hp.st.nb w
  simp only [shD] at hnb
  rw [show (objC M n y ex).base w = (padW M w).nextBase + 8 from newCellD_base hp.st n none 8 y ex w]
  simp only [objW, putObj, nAddr, padO_eq]
  exact putB_get _ _ _ _ (by omega) k hk

theorem MR.objC_base (h : MR lo hi Comp H L M m none) (n y ex : Nat) (w : W) :
    (objC M n y ex).base w = nAddr (padO w (M w)) := by
  rw [padO_eq]; exact newCellD_base h.pad.1.st n none 8 y ex w

end

/-! ## A new number -/

theorem hdrB_of_lt {d d' l k : Nat} (hk : k < 24) : hdrB d l k = hdrB d' l k := by
  unfold hdrB
  simp only [hk, ite_true]

/-- The bytes of the header of a number of the runtime, but for those that the model leaves poisoned. -/
theorem hdr_arena {p d : Nat} {ls : List Nat} (hc : BytesVal m p 4 1) (hm : BytesVal m (p + 4) 3 0)
    (h : PureVeir.Proof.RcMain.Free.CntObj m p d ls) {k : Nat} (hk : k < 32) (d' : Nat)
    (hd : d' = d ∨ k < 24) (h0 : (hdrB d' ls.length k).poison = 0) :
    m.byte (UInt64.ofNat (p + k)) = hdrB d' ls.length k := by
  have key : ∀ {b n v : Nat}, BytesVal m b n v → ∀ i, i < n →
      m.byte (UInt64.ofNat (b + i)) = ⟨UInt8.ofNat (v / 2 ^ (8 * i)), 0⟩ := fun hb i hi => by
    rw [hb.2 i (by simpa using hi), leBytes_getElem]
  have ht := key (BytesVal.of_scalarAt h.tag) 0 (by decide)
  have hs := key (BytesVal.of_scalarAt h.sign) 0 (by decide)
  by_cases h1 : k < 4
  · have := key hc k h1
    rw [this]
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl <;> rfl
  by_cases h2 : k < 7
  · have := key hm (k - 4) (by omega)
    rw [show p + 4 + (k - 4) = p + k by omega] at this
    rw [this]
    rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6) with rfl | rfl | rfl <;> rfl
  by_cases h3 : k = 7
  · subst h3; exact ht
  by_cases h4 : k = 8
  · subst h4; exact hs
  have e0 : k ≠ 0 := by omega
  by_cases h5 : k < 16
  · exfalso; revert h0
    simp only [hdrB, e0, h2, h3, h4, h5, ite_true, ite_false]; decide
  by_cases h6 : k < 24
  · have := key (BytesVal.of_scalarAt h.size) (k - 16) (by omega)
    rw [show p + 16 + (k - 16) = p + k by omega] at this
    simp only [hdrB, e0, h2, h3, h4, h5, h6, ite_true, ite_false]
    exact this
  · have := key (BytesVal.of_scalarAt h.digits) (k - 24) (by omega)
    rw [show p + 24 + (k - 24) = p + k by omega] at this
    simp only [hdrB, e0, h2, h3, h4, h5, h6, ite_false]
    rw [hd.resolve_right h6]; exact this

theorem digB_arena {d : Nat} {ls : List Nat} (h : PureVeir.Proof.Mpn.LimbsAt m d ls) {k : Nat}
    (hk : k < 8 * ls.length) : m.byte (UInt64.ofNat (d + k)) = digB ls k := by
  have h1 : k / 8 < ls.length := by omega
  have := h.2.2 (k / 8) h1 (k % 8) (by omega)
  rw [show d + 8 * (k / 8) + k % 8 = d + k by omega] at this
  rw [this, digB, List.getD, List.getElem?_eq_getElem h1]; rfl

/-- **A number that the runtime returns**: in the worlds the model runtime makes it. -/
theorem mRes_rel {Comp : ByteArray → Bool} (hk : NumB.k ≠ none) (hm : MS lo hi Comp H L M m) {n : Nat}
    {r : MemoryState × Array RuntimeValue} (hr : RetN m n r) :
    SimO (fun w => mRes w n (M w)) (.ok r) (Post lo hi Comp H m .ptr) := by
  obtain ⟨m', rs⟩ := r
  obtain ⟨X, p, hp, hrs, hO, hN⟩ := hr
  simp only at hrs hO hN
  subst hrs
  rcases hN with ⟨hn, rfl, rfl⟩ | ⟨i, j, rfl, hii, hj, hN⟩
  · -- a box
    simp only [mRes, hn, ite_true]
    exact .ok ⟨H, L, M, m', _, _, fun _ h => h, hm.quiet hO, hm.sameG hO, hO.depth, fun _ => rfl, rfl,
      .inl ⟨_, _, fun _ => rfl, rfl, .inr rfl⟩⟩
  have hbig : ¬ n < 2 ^ 63 := by have := hN.big; omega
  simp only [mRes, hbig, ite_false]
  by_cases hF : Fits (padO none (M none)) (8 * (toLimbs n).length) ∧ Fits (padO none (digM none n (M none))) 32
  case neg => exact .inr (.inl ⟨none, by simp only [mNum, hF, ite_false]⟩)
  obtain ⟨d, s, ls, hdo, hds, hob, hnorm, hval⟩ := hN.dig
  obtain rfl : ls = toLimbs n := by rw [← hval, toLimbs_lval hnorm]
  have hlen : 0 < (toLimbs n).length := by
    rcases Nat.eq_zero_or_pos (toLimbs n).length with h0 | h0
    · exact absurd (List.length_eq_zero_iff.1 h0) (PureVeir.Proof.Mpn.toLimbs_ne_nil (by omega))
    · exact h0
  generalize hls : toLimbs n = ls at *
  have hd8 : d % 8 = 0 := by
    obtain ⟨o, h1, -, -, h2, -⟩ := hdo; rw [← h2]; exact hO.mod8 j o h1 hj
  have hp8 : p % 8 = 0 := by
    obtain ⟨o, h1, -, -, h2, -⟩ := hN.hdr; rw [← h2]; exact hO.mod8 i o h1 hii
  -- the digits
  let mI := kill i m'
  have hOI : Own m mI [j] := hO.kill hii (fun k hk => by simpa using hk)
  let f1 : W → Nat → MemoryByte := fun _ => digB ls
  let cd : Cell := objC M (8 * ls.length) d 0
  have hdoI : ObjAt mI j d s := objAt_kill hdo hN.ne.symm
  have ncd : ∀ {m₂ : MemoryState}, ObjAt m₂ j d s → NewC m m₂ cd := fun h => ⟨rfl, objC_num _ _ _ _, j, s, hj, h, hds⟩
  have ar1 : ArInv lo hi (L ++ [cd]) mI := hm.mr.ar.own hOI [cd] (fun c hc => by
      rw [List.mem_singleton.1 hc]; exact ncd hdoI) (fun c hc c' hc' hne => absurd
      ((List.mem_singleton.1 hc).trans (List.mem_singleton.1 hc').symm) hne)
    (fun k hk => ⟨cd, by simp, s, by rw [List.mem_singleton.1 hk]; exact hdoI⟩)
  have cl1 : ∀ q, 8 * q + 8 ≤ 8 * ls.length → CleanW (objW M (8 * ls.length) f1) mI cd q := fun q hq t ht =>
    ⟨digB ls (8 * q + t), fun w => hm.mr.objW_byte d 0 hF.1 f1 w (by omega),
      fun _ => digB_arena hob.limbs (by omega)⟩
  have r1 := hm.mr.newObj hk (ex := 0) (by omega) (by omega) hd8 hF.1 f1 ar1 hOI.depth hOI.grow.globals (Own.bases hOI)
    (hm.mr.ar.own_bytes hOI) (fun q hq => .inl (cl1 q hq)) (cl1 0 (by omega)) (fun h => cl1 1 (by omega))
    (fun h => cl1 2 (by omega))
  -- the header
  let M1 := objW M (8 * ls.length) f1
  let f2 : W → Nat → MemoryByte := fun w => hdrB (nAddr (padO w (M w))) ls.length
  let ch : Cell := objC M1 32 p 1
  have hM1 : ∀ w, digM w n (M w) = M1 w := fun w => by simp only [digM, hls]; rfl
  have hF2 : Fits (padO none (M1 none)) 32 := by rw [← hM1]; exact hF.2
  have hdisj : p + 32 ≤ d ∨ d + s ≤ p := by
    obtain ⟨o, h1, -, -, h2, h3, -⟩ := hN.hdr
    have := hO.excl hdo hj i o h1 hN.ne (by omega); omega
  have ar2 : ArInv lo hi ((L ++ [cd]) ++ [ch]) m' := by
    rw [List.append_assoc]
    refine hm.mr.ar.own hO [cd, ch] (fun c hc => ?_) (fun c hc c' hc' hne => ?_) (fun k hk => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact ncd hdo
      · exact ⟨rfl, objC_num _ _ _ _, i, 32, hii, hN.hdr, Nat.le_refl _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc hc'
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
      · exact absurd rfl hne
      · show d + 8 * ls.length ≤ p ∨ p + 32 ≤ d; omega
      · show p + 32 ≤ d ∨ d + 8 * ls.length ≤ p; omega
      · exact absurd rfl hne
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl
      · exact ⟨ch, by simp, 32, hN.hdr⟩
      · exact ⟨cd, by simp, s, hdo⟩
  have cl2 : ∀ q, q < 3 → CleanW (objW M1 32 f2) m' ch q := fun q hq t ht =>
    ⟨hdrB 0 ls.length (8 * q + t), fun w => (r1.objW_byte p 1 hF2 f2 w (by omega)).trans (hdrB_of_lt (by omega)),
      fun h0 => hdr_arena hN.count hN.mid hob (by omega) 0 (.inr (by omega)) h0⟩
  have r2 := r1.newObj hk (ex := 1) (m' := m') (n := 32) (y := p) (by omega) (by omega) hp8 hF2 f2 ar2 rfl rfl
    (fun k _ => (killAt_base m' i k).symm) (fun _ _ _ _ => rfl) (fun q hq => by
      by_cases h3 : q < 3
      · exact .inl (cl2 q h3)
      · obtain rfl : q = 3 := by omega
        refine .inr ⟨Nat.one_ne_zero, rfl, cd, by simp [cd], rfl, objC_num _ _ _ _, rfl, fun w t ht => ?_, fun t ht => ?_⟩
        · have h1 := r1.objW_byte p 1 hF2 f2 w (k := 8 * 3 + t) (by omega)
          refine h1.trans ?_
          rw [show cd.base w = nAddr (padO w (M w)) from hm.mr.objC_base _ _ _ w]
          have e : 8 * 3 + t - 24 = t := by omega
          simp only [f2, hdrB, e, show ¬ 8 * 3 + t = 0 by omega, show ¬ 8 * 3 + t < 7 by omega,
            show ¬ 8 * 3 + t = 7 by omega, show ¬ 8 * 3 + t = 8 by omega, show ¬ 8 * 3 + t < 16 by omega,
            show ¬ 8 * 3 + t < 24 by omega, ite_false]
        · have h1 := (BytesVal.of_scalarAt hob.digits).2 t (by simpa using ht)
          rw [leBytes_getElem] at h1
          rw [show ch.y + (8 * 3 + t) = p + 24 + t by show p + _ = _; omega]
          exact h1) (cl2 0 (by omega)) (fun _ => cl2 1 (by omega)) (fun _ => cl2 2 (by omega))
  have hall : ∀ w, Fits (padO w (M w)) (8 * ls.length) ∧ Fits (padO w (M1 w)) 32 := fun w =>
    ⟨hm.mr.fits hF.1 w, r1.fits hF2 w⟩
  refine .inr (.inr (.inr ⟨fun w => (objW M1 32 f2 w, #[argPtr (ch.base w)]), _, fun w => ?_, rfl, ch :: cd :: H,
    L ++ [cd] ++ [ch], objW M1 32 f2, m', _, _, fun c hc => by simp [hc], ⟨r2, (hm.sameG hO).gp hm.gp⟩, hm.sameG hO,
    hO.depth, fun _ => rfl, rfl, .inr ⟨ch, by simp, rfl, fun _ => rfl, rfl⟩⟩))
  have h1 := hall w
  rw [← hM1] at h1
  simp only [mNum, hls, h1, and_self, ite_true, numM]
  rw [show ch.base w = nAddr (padO w (M1 w)) from r1.objC_base _ _ _ w, hM1]
  rfl

end PureVeir.Proof.Arena
