module

public import PureVeir.Proof.RcFree.PrimRun
public import PureVeir.Proof.RcFree.Num
public import PureVeir.Proof.RcFree.Rt
public import PureVeir.Proof.RcBig.MpnG.Base
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The memory of a call of the runtime with counted numbers

Lemmas on `cntRt` (`Rt.lean`): the stores of counts (`SetAt`), the arguments of a call (`ArgsOK`), and the
death of the work objects (`killNew`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow enterF NumNew)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntMode

/-! ## Stores of counts -/

/-- `m'` is `m` but for the count words at `ps`. -/
structure SetAt (ps : List Nat) (m m' : MemoryState) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  depth : m'.depth = m.depth
  bytes : ∀ b, b < 2 ^ 64 → (∀ p ∈ ps, b < p ∨ p + 4 ≤ b) →
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)

section
variable {ps : List Nat} {m m' m₁ m₂ : MemoryState}

theorem SetAt.refl (ps : List Nat) (m : MemoryState) : SetAt ps m m := ⟨rfl, rfl, rfl, fun _ _ _ => rfl⟩

theorem SetAt.objAt (h : SetAt ps m m') {i a s : Nat} (ho : ObjAt m i a s) : ObjAt m' i a s := by
  unfold ObjAt; rw [h.objects]; exact ho

theorem SetAt.heapInv (h : SetAt ps m m') (hi : HeapInv m) : HeapInv m' := by
  unfold HeapInv GlobalsInRange; rw [h.objects, h.globals]; exact hi

theorem SetAt.byteVal (h : SetAt ps m m') {b k v : Nat} (hb : BytesVal m b k v) (hlt : b + k ≤ 2 ^ 64)
    (hd : ∀ p ∈ ps, b + k ≤ p ∨ p + 4 ≤ b) : BytesVal m' b k v :=
  hb.congr fun j hj => h.bytes _ (by omega) fun p hp => by have := hd p hp; omega

theorem setCnt_ok {a i s k c : Nat} (ho : ObjAt m i a s) (hs : 4 ≤ s) (h0 : a ≠ 0) (hb : BytesVal m a 4 k)
    (hc : c < 2 ^ 32) : ∃ m', setCnt m a c = .ok m' ∧ SetAt [a] m m' ∧ BytesVal m' a 4 c := by
  obtain ⟨m', h1, h2, h3⟩ := store_count (ho.scalarAt (Nat.le_refl _) (by omega) hb) h0 hc
  obtain ⟨-, -, -, hd⟩ := MemoryState.llvmStore_objects h1
  exact ⟨m', h1, ⟨h3.objects, h3.globals, hd, fun b hb' h => h3.bytes b hb' (h a (by simp))⟩,
    BytesVal.of_scalarAt h2⟩

/-- The count words at `ps` are in objects and do not overlap. -/
structure CntsOK (m : MemoryState) (ps : List Nat) : Prop where
  obj : ∀ p ∈ ps, ∃ i s k, ObjAt m i p s ∧ 4 ≤ s ∧ p ≠ 0 ∧ BytesVal m p 4 k
  sep : ∀ p ∈ ps, ∀ q ∈ ps, p = q ∨ p + 4 ≤ q ∨ q + 4 ≤ p

theorem setCnts_ok (f : Nat → Nat) : ∀ (ps : List Nat) (m : MemoryState), CntsOK m ps →
    (∀ p ∈ ps, f p < 2 ^ 32) →
    ∃ m', setCnts f ps m = .ok m' ∧ SetAt ps m m' ∧ ∀ p ∈ ps, BytesVal m' p 4 (f p)
  | [], m, _, _ => ⟨m, rfl, SetAt.refl _ _, fun _ h => by cases h⟩
  | p :: ps, m, h, hf => by
    obtain ⟨i, s, k, h1, h2, h3, h4⟩ := h.obj p (by simp)
    obtain ⟨m1, e1, s1, b1⟩ := setCnt_ok h1 h2 h3 h4 (hf p (by simp))
    have hO : CntsOK m1 ps := by
      refine ⟨fun q hq => ?_, fun q hq q' hq' => h.sep q (by simp [hq]) q' (by simp [hq'])⟩
      obtain ⟨i', s', k', h1', h2', h3', h4'⟩ := h.obj q (by simp [hq])
      have hlt := objAt_lt h1'
      rcases h.sep q (by simp [hq]) p (by simp) with rfl | hd
      · exact ⟨i', s', _, s1.objAt h1', h2', h3', b1⟩
      · exact ⟨i', s', k', s1.objAt h1', h2', h3', s1.byteVal h4' (by omega) fun x hx => by
          rw [List.mem_singleton.mp hx]; omega⟩
    obtain ⟨m2, e2, s2, b2⟩ := setCnts_ok f ps m1 hO fun q hq => hf q (by simp [hq])
    refine ⟨m2, by simp only [setCnts, e1, Interp.bind_ok, e2], ⟨s2.objects.trans s1.objects,
      s2.globals.trans s1.globals, s2.depth.trans s1.depth, fun b hb hd => ?_⟩, fun q hq => ?_⟩
    · rw [s2.bytes b hb fun q hq => hd q (by simp [hq]), s1.bytes b hb fun q hq => by
        rw [List.mem_singleton.mp hq]; exact hd p (by simp)]
    · by_cases hqs : q ∈ ps
      · exact b2 q hqs
      · obtain rfl : q = p := (List.mem_cons.mp hq).resolve_right hqs
        have hlt := objAt_lt h1
        refine s2.byteVal b1 (by omega) fun x hx => ?_
        rcases h.sep q (by simp) x (by simp [hx]) with rfl | hd
        · exact absurd hx hqs
        · exact hd

/-! ## The arguments -/

section
variable [StartM]

/-- The arguments `ps` of a call: counted numbers, equal or separate. -/
structure ArgsOK (inc : Prop) (m : MemoryState) (ps : List Nat) : Prop where
  num : ∀ p ∈ ps, ∃ e n, e.a = p ∧ CNum m e (n + 1) ∧ (inc → n + 2 < 2 ^ 32)
  sep : ∀ p ∈ ps, ∀ q ∈ ps, p = q ∨ ∃ e e' n n', e.a = p ∧ e'.a = q ∧ CNum m e n ∧ CNum m e' n' ∧ Sep e e'
  val : ∀ p ∈ ps, ∃ v, cntRep.At m p v

theorem ArgsOK.nil {inc : Prop} {m : MemoryState} : ArgsOK inc m [] :=
  ⟨fun _ h => by (cases h), fun _ h => by (cases h), fun _ h => by (cases h)⟩

/-- The value of a number object after a change outside its fields and its digits. -/
theorem CNum.move {e : CEnt} {n v : Nat} (hc : CNum m e n) (h : cntRep.At m e.a v)
    (hobj : ∀ i ∈ idxs e, ∀ a s, ObjAt m i a s → ObjAt m' i a s)
    (hby : ∀ b, b < 2 ^ 64 → ((e.a + 4 ≤ b ∧ b < e.a + 32) ∨ ∃ j c s, j ∈ idxs e ∧ j ≠ e.i ∧ ObjAt m j c s ∧
      c ≤ b ∧ b < c + s ∧ (∀ (j' : Nat) (o : MemoryObject), m.objects[j']? = some o → j' ≠ j → 0 < o.size →
        o.base.toNat + o.size ≤ c ∨ c + s ≤ o.base.toNat)) →
      m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) : cntRep.At m' e.a v := by
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := h
  have hs := hc.size
  have hlt := objAt_lt hc.obj
  obtain ⟨j, b, s, d', l, hw, hji, hoj, h16, h24, ⟨-, hb1, hb2⟩, hx⟩ := hc.arr
  have e1 : l = ls.length := Mpn.scalarAt_unique (h16.scalar (hc.obj.holds (by omega) (by omega))) ho.size
  have e2 : d' = d := Mpn.scalarAt_unique (h24.scalar (hc.obj.holds (by omega) (by omega))) ho.digits
  subst e1 e2
  have hdl := objAt_lt hoj
  have hi' := hobj e.i (self_mem_idxs e) _ _ hc.obj
  have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
  have hj' := hobj j hj _ _ hoj
  have hsc : ∀ {b k v}, ScalarAt m b k v → e.a + 4 ≤ b → b + k ≤ e.a + 32 → ScalarAt m' b k v :=
    fun h' h1 h2 => hi'.scalarAt (by omega) (by omega)
      ((BytesVal.of_scalarAt h').congr fun i hi => hby _ (by omega) (.inl ⟨by omega, by omega⟩))
  refine ⟨h63, d', ls, ⟨ho.even, hi'.holds (Nat.le_refl _) (by omega), hsc ho.tag (by omega) (by omega),
    hsc ho.sign (by omega) (by omega), hsc ho.size (by omega) (by omega), hsc ho.digits (by omega) (by omega),
    ⟨hj'.holds hb1 hb2, ho.limbs.2.1, fun k hk i hi => ?_⟩, ho.low⟩, hN, hl⟩
  rw [hby _ (by omega) (.inr ⟨j, b, s, hj, hji, hoj, by omega, by omega, hx⟩)]
  exact ho.limbs.2.2 k hk i hi

omit [StartM] in
/-- A counted number with count 0 is one of `limbRep`. -/
theorem limbAt_of_cnt {a v : Nat} (h : cntRep.At m a v) (h0 : BytesVal m a 4 0)
    (hm : BytesVal m (a + 4) 3 0) (ht : BytesVal m (a + 7) 1 250) : Mpn.limbRep.At m a v := by
  obtain ⟨h63, d, ls, ho, hN, hl⟩ := h
  have hlt := ho.holds.lt
  refine ⟨h63, d, ls, ⟨⟨by omega, by omega, ⟨by decide, ho.holds.sub (Nat.le_refl _) (by simp), fun i hi => ?_⟩,
    ho.even⟩, ho.holds, ho.sign, ho.size, ho.digits, ho.limbs, ho.low⟩, hN, hl⟩
  simp only [leBytes_length] at hi
  rw [leBytes_getElem]
  have key : ∀ {b k w : Nat}, BytesVal m b k w → ∀ j, j < k → m.byte (UInt64.ofNat (b + j)) =
      ⟨UInt8.ofNat (w / 2 ^ (8 * j)), 0⟩ := fun h j hj => by
    rw [h.2 j (by simpa using hj), leBytes_getElem]
  rcases (by omega : i < 4 ∨ (4 ≤ i ∧ i < 7) ∨ i = 7) with h1 | ⟨h1, h2⟩ | rfl
  · rw [key h0 i h1]
    have : headerWord 250 0 / 2 ^ (8 * i) % 256 = 0 / 2 ^ (8 * i) % 256 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> decide
    congr 1
    apply UInt8.toNat_inj.mp; simpa using this.symm
  · have := key hm (i - 4) (by omega)
    rw [show a + 4 + (i - 4) = a + i by omega] at this
    rw [this]
    have : headerWord 250 0 / 2 ^ (8 * i) % 256 = 0 / 2 ^ (8 * (i - 4)) % 256 := by
      rcases (by omega : i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl <;> decide
    congr 1
    apply UInt8.toNat_inj.mp; simpa using this.symm
  · have := key ht 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this]; rfl

variable {inc : Prop}

theorem ArgsOK.cnts (h : ArgsOK inc m ps) : CntsOK m ps := by
  refine ⟨fun p hp => ?_, fun p hp q hq => ?_⟩
  · obtain ⟨e, n, rfl, hc, -⟩ := h.num p hp
    exact ⟨e.i, e.s, _, hc.obj, by have := hc.size; omega, hc.ne0, hc.count⟩
  · rcases h.sep p hp q hq with h1 | ⟨e, e', n, n', rfl, rfl, h1, h2, h3⟩
    · exact .inl h1
    · have := h3.2; have := h1.size; have := h2.size; omega

/-- **A number argument after stores of counts of arguments.** -/
theorem ArgsOK.move (h : ArgsOK inc m ps) (hs : SetAt ps m m') {p v : Nat} (hp : p ∈ ps)
    (hv : cntRep.At m p v) : cntRep.At m' p v := by
  obtain ⟨e, n, rfl, hc, -⟩ := h.num p hp
  have hse := hc.size
  refine hc.move hv (fun i _ a s ho => hs.objAt ho) fun b hb hr => hs.bytes b hb fun q hq => ?_
  rcases hr with hr | ⟨j, c, s, hj, hji, hoj, h1, h2, hx⟩
  · rcases h.sep _ hp q hq with h3 | ⟨e₁, e₂, n₁, n₂, h3, rfl, h4, h5, h6⟩
    · omega
    · have := h6.2; have := h4.size; have := h5.size; omega
  · -- the object of `q` is not that of the digits
    have hob : ∃ iq sq, ObjAt m iq q sq ∧ 32 ≤ sq ∧ iq ≠ j := by
      rcases h.sep _ hp q hq with h3 | ⟨e₁, e₂, n₁, n₂, h3, rfl, h4, h5, h6⟩
      · exact ⟨e.i, e.s, h3 ▸ hc.obj, hse, fun h => hji h.symm⟩
      · refine ⟨e₂.i, e₂.s, h5.obj, h5.size, fun hij => ?_⟩
        -- the digits of `e₁` are those of `e`
        have hi : e₁.i = e.i := by
          obtain ⟨o, h7, h8, h9, h10, h11, -⟩ := h4.obj
          exact hc.uniq _ o h7 (h10.trans h3) h9 h8 (by have := h4.size; omega)
        obtain ⟨j₀, b₀, s₀, d₀, l₀, hw₀, -, hoj₀, h16₀, h24₀, hd₀, hx₀⟩ := hc.arr
        obtain ⟨j₁, b₁, s₁, d₁, l₁, hw₁, -, hoj₁, h16₁, h24₁, hd₁, hx₁⟩ := h4.arr
        rw [h3] at h16₁ h24₁
        have el : l₀ = l₁ := Mpn.scalarAt_unique (h16₀.scalar (hc.obj.holds (by omega) (by omega)))
          (h16₁.scalar (hc.obj.holds (by omega) (by omega)))
        have ed : d₀ = d₁ := Mpn.scalarAt_unique (h24₀.scalar (hc.obj.holds (by omega) (by omega)))
          (h24₁.scalar (hc.obj.holds (by omega) (by omega)))
        have hjj : j = j₀ := by
          rw [idxs_num hw₀] at hj
          rcases List.mem_cons.mp hj with h | h
          · exact absurd h hji
          · exact List.mem_singleton.mp h
        have h01 : j₀ = j₁ := by
          apply Classical.byContradiction
          intro hne
          obtain ⟨o, h7, -, -, h10, h11, -⟩ := hoj₁
          have := hx₀ j₁ o h7 (fun h => hne h.symm) (by omega)
          omega
        exact h6.1 j (by rw [idxs_num hw₁, hjj, h01]; simp) (hij ▸ self_mem_idxs e₂)
    obtain ⟨iq, sq, ⟨o, h7, -, -, h10, h11, -⟩, hsq, hij⟩ := hob
    have := hx iq o h7 hij (by omega)
    omega

/-- The arguments with counts 0 are numbers of `limbRep`. -/
theorem ArgsOK.zero (h : ArgsOK inc m ps) (hs : SetAt ps m m') (h0 : ∀ p ∈ ps, BytesVal m' p 4 0)
    {p v : Nat} (hp : p ∈ ps) (hv : cntRep.At m p v) : Mpn.limbRep.At m' p v := by
  have h1 := h.move hs hp hv
  obtain ⟨e, n, rfl, hc, -⟩ := h.num p hp
  have hse := hc.size
  have hlt := objAt_lt hc.obj
  have hd : ∀ q ∈ ps, q + 4 ≤ e.a + 4 ∨ e.a + 8 ≤ q := fun q hq => by
    rcases h.sep _ hp q hq with h3 | ⟨e₁, e₂, n₁, n₂, h3, rfl, h4, h5, h6⟩
    · omega
    · have := h6.2; have := h4.size; have := h5.size; omega
  exact limbAt_of_cnt h1 (h0 _ hp)
    (hs.byteVal hc.mid (by omega) fun q hq => by have := hd q hq; omega)
    (hs.byteVal hc.tag (by omega) fun q hq => by have := hd q hq; omega)

end

/-- The memory after the call, with the counts given back, only grew. -/
theorem grow_restore (h1 : SetAt ps m m₁) (hg : Grow m₁ m₂) (h3 : SetAt ps m₂ m')
    (hb : ∀ p ∈ ps, ∃ k, BytesVal m p 4 k ∧ BytesVal m' p 4 k) : Grow m m' := by
  have hsz : m₁.objects.size = m.objects.size := by rw [h1.objects]
  refine ⟨fun j o hj => ?_, fun j o' hj hle i o hij hi => ?_, fun b hbl hob => ?_,
    h3.globals.trans (hg.globals.trans h1.globals)⟩
  · rw [h3.objects]; exact hg.objs j o (by rw [h1.objects]; exact hj)
  · rw [h3.objects] at hj hi; exact hg.ord j o' hj (by omega) i o hij hi
  · by_cases hp : ∃ p ∈ ps, p ≤ b ∧ b < p + 4
    · obtain ⟨p, hp, h4, h5⟩ := hp
      obtain ⟨k, h6, h7⟩ := hb p hp
      have e1 := h6.2 (b - p) (by simp; omega)
      have e2 := h7.2 (b - p) (by simp; omega)
      rw [show p + (b - p) = b by omega] at e1 e2
      rw [e1, e2]
    · have hd : ∀ p ∈ ps, b < p ∨ p + 4 ≤ b := fun p hpp => by
        apply Classical.byContradiction; intro h; exact hp ⟨p, hpp, by omega, by omega⟩
      rw [h3.bytes b hbl hd, hg.bytes b hbl (by rw [h1.objects]; exact hob), h1.bytes b hbl hd]

/-! ## The death of the work objects -/

theorem killNew_get (b : Nat) (ks : List Nat) (m : MemoryState) (i : Nat) :
    (killNew b ks m).objects[i]? = m.objects[i]?.map fun o =>
      if b ≤ i ∧ o.frame = none ∧ ks.any (holdsB o) = false then { o with live := false } else o := by
  simp [killNew, Array.getElem?_mapIdx]

theorem killNew_shape {b : Nat} {ks : List Nat} {i : Nat} {o : MemoryObject}
    (h : (killNew b ks m).objects[i]? = some o) :
    ∃ o₁, m.objects[i]? = some o₁ ∧ o.base = o₁.base ∧ o.size = o₁.size ∧ o.frame = o₁.frame ∧
      (o.live = true → o₁.live = true ∧ (b ≤ i → o.frame = none → ks.any (holdsB o₁) = true)) := by
  rw [killNew_get, Option.map_eq_some_iff] at h
  obtain ⟨o₁, h1, h2⟩ := h
  refine ⟨o₁, h1, ?_⟩
  split at h2
  · subst h2; exact ⟨rfl, rfl, rfl, fun h => by cases h⟩
  · rename_i hc
    subst h2
    refine ⟨rfl, rfl, rfl, fun h => ⟨h, fun hb hf => ?_⟩⟩
    cases ha : ks.any (holdsB o₁) with
    | true => rfl
    | false => exact absurd ⟨hb, hf, ha⟩ hc

theorem killNew_old {b : Nat} {ks : List Nat} {i : Nat} {o : MemoryObject}
    (h : m.objects[i]? = some o) (hi : i < b ∨ ks.any (holdsB o) = true) :
    (killNew b ks m).objects[i]? = some o := by
  rw [killNew_get, h, Option.map_some]
  split
  · rename_i hc
    rcases hi with h1 | h1
    · omega
    · rw [h1] at hc; exact absurd hc.2.2 (by simp)
  · rfl

theorem killNew_heapInv {b : Nat} {ks : List Nat} (h : HeapInv m) : HeapInv (killNew b ks m) := by
  refine ⟨fun s i hs => ?_, fun o ho => ?_⟩
  · have := h.1 s i hs; simpa [killNew] using this
  · obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
    obtain ⟨o₁, h1, h2, h3, -⟩ := killNew_shape (Array.getElem?_eq_getElem hi)
    rw [h2, h3]; exact h.2 o₁ (Array.mem_of_getElem? h1)

/-- The death of new objects keeps the growth. -/
theorem grow_killNew {ks : List Nat} (h : Grow m m') : Grow m (killNew m.objects.size ks m') := by
  refine ⟨fun j o hj => killNew_old (h.objs j o hj) (.inl (Array.getElem?_eq_some_iff.mp hj).1),
    fun j o' hj hle i o hij hi => ?_, h.bytes, h.globals⟩
  obtain ⟨o₁, h1, h2, -⟩ := killNew_shape hj
  obtain ⟨o₂, h3, h4, h5, -⟩ := killNew_shape hi
  rw [h2, h4, h5]; exact h.ord j o₁ h1 hle i o₂ hij h3

/-- With no address to keep, every new heap object dies. -/
theorem quiet_killNew [NumM] (h : Grow m m') : Quiet m (killNew m.objects.size [] m') := by
  refine ⟨grow_killNew h, fun _ j o hj hle hf => ?_⟩
  obtain ⟨o₁, -, -, -, -, h1⟩ := killNew_shape hj
  cases hl : o.live with
  | false => rfl
  | true => have := (h1 hl).2 hle hf; simp at this

theorem killNew_objAt {b : Nat} {ks : List Nat} {i a s x : Nat} (ho : ObjAt m i a s) (hx : x ∈ ks)
    (h1 : a ≤ x) (h2 : x < a + s) : ObjAt (killNew b ks m) i a s := by
  obtain ⟨o, h3, h4, h5, h6, h7, h8⟩ := ho
  exact ⟨o, killNew_old h3 (.inr (List.any_eq_true.mpr ⟨x, hx, by simp [holdsB]; omega⟩)), h4, h5, h6, h7, h8⟩

end

end PureVeir.Proof.RcMain.Free
