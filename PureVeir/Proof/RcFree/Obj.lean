module

public import PureVeir.Proof.RCApplyCnt
public import PureVeir.Proof.EmitReal.CArr
public import PureVeir.Proof.RcMain.LeakP
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# Counted number objects and their digits

A number of `2^63` or more is a counted object like a constructor object: an entry of the list `G` of
the live counted objects, whose count is its number of references. It owns a second heap object, the
digits, that has no header and no count and that no reference names; `pg_free_big` frees both.

The entry of a number object has the index `j` of its digits in its list of fields, as the word
`numWord j`, which is odd (so it is no reference) and at least `2^64` (so it is no field of another
object). `idxs e` lists the heap objects of the entry `e`: its own index, and that of its digits.

* `CNum m e n`: the facts of the number object `e` with count `n`.
* `NumM`: how the runtime counts numbers, which `pg_dec` runs, and whether the runtime leaves work objects.
  The modes in use are `cntMode` (`PrimRun.lean`), `liveMode` (`Joint.lean`), `bigMode'` and `bigModeN`
  (`JointLink.lean`).
* `CAny m e n`: a counted object: a constructor object or a closure with count `n`, a number object whose
  count is related to `n` by the mode (`CntOK`), or, in a mode with `arr`, an array or a byte array with count `n` (`CSeq`).
  `NoArr` is the class of the modes without arrays.
* `DFrame F m m'`: `m'` differs from `m` in the count words of `F` and in the liveness of the heap objects
  `idxs e` for `e` in `F`. It is the frame of `RCCount` for the list `ext F`.
* `UDisj U`: the entries of `U` have different heap objects, digits included.

The names are those of `RCCount`, in the namespace `RcMain.Free`, so that the texts of the rules are those of
the development without number objects.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The heap objects of an entry -/

/-- The word that names the digits `j` in the entry of a number object. -/
def numWord (j : Nat) : Nat := 2 ^ 64 + 2 * j + 1

theorem numWord_odd (j : Nat) : numWord j % 2 = 1 := by unfold numWord; omega

/-- The index of the digits, for the entry of a number object. -/
def arrI (e : CEnt) : Option Nat :=
  match e.ws with
  | [] => none
  | [w] => if 2 ^ 64 ≤ w then some ((w - 2 ^ 64) / 2) else none
  | _ :: _ :: _ => none

theorem arrI_num {e : CEnt} {j : Nat} (h : e.ws = [numWord j]) : arrI e = some j := by
  have h1 : 2 ^ 64 ≤ numWord j := by unfold numWord; omega
  have h2 : (numWord j - 2 ^ 64) / 2 = j := by unfold numWord; omega
  simp only [arrI, h, if_pos h1, h2]

theorem arrI_none {e : CEnt} (h : ∀ w ∈ e.ws, w < 2 ^ 64) : arrI e = none := by
  unfold arrI
  split
  · rfl
  · rename_i w hw
    rw [if_neg (by have := h w (by rw [hw]; simp); omega)]
  · rfl

/-- The indices of the heap objects of an entry. -/
def idxs (e : CEnt) : List Nat := e.i :: (arrI e).toList

theorem self_mem_idxs (e : CEnt) : e.i ∈ idxs e := List.mem_cons_self

theorem idxs_of_none {e : CEnt} (h : arrI e = none) : idxs e = [e.i] := by simp [idxs, h]

theorem idxs_num {e : CEnt} {j : Nat} (h : e.ws = [numWord j]) : idxs e = [e.i, j] := by
  simp [idxs, arrI_num h]

/-- The entries `e` of `F`, once for each of their heap objects. -/
def ext (F : List CEnt) : List CEnt := F.flatMap fun e => (idxs e).map fun i => { e with i := i }

theorem mem_ext {F : List CEnt} {f : CEnt} :
    f ∈ ext F ↔ ∃ e ∈ F, ∃ i ∈ idxs e, { e with i := i } = f := by
  simp [ext, List.mem_flatMap]

theorem ext_mono {F F' : List CEnt} (h : ∀ e ∈ F, e ∈ F') : ∀ f ∈ ext F, f ∈ ext F' := by
  intro f hf
  obtain ⟨e, he, i, hi, rfl⟩ := mem_ext.mp hf
  exact mem_ext.mpr ⟨e, h e he, i, hi, rfl⟩

theorem sub_ext (F : List CEnt) : ∀ e ∈ F, e ∈ ext F :=
  fun e he => mem_ext.mpr ⟨e, he, e.i, self_mem_idxs e, rfl⟩

/-! ## The frame -/

/-- `m'` differs from `m` only in the count words of `F` and in liveness (objects are only killed: the
    heap objects of `F`, and those with a frame). -/
abbrev DFrame (F : List CEnt) (m m' : MemoryState) : Prop := PureVeir.Proof.DFrame (ext F) m m'

section
variable {F F' : List CEnt} {m m' m₁ m₂ : MemoryState}

theorem DFrame.refl (F : List CEnt) (m : MemoryState) : DFrame F m m := PureVeir.Proof.DFrame.refl _ m

theorem DFrame.trans (h₁ : DFrame F m m₁) (h₂ : DFrame F' m₁ m₂) (hs : ∀ e ∈ F', e ∈ F) :
    DFrame F m m₂ := PureVeir.Proof.DFrame.trans h₁ h₂ (ext_mono hs)

theorem DFrame.mono (h : DFrame F m m') (hs : ∀ e ∈ F, e ∈ F') : DFrame F' m m' :=
  PureVeir.Proof.DFrame.mono h (ext_mono hs)

theorem DFrame.depth (F : List CEnt) (m : MemoryState) (d : Nat) :
    DFrame F m ({ m with depth := d } : MemoryState) := PureVeir.Proof.DFrame.depth _ m d

theorem DFrame.popFrame (F : List CEnt) (m : MemoryState) (d : Nat) : DFrame F m (m.popFrame d) :=
  PureVeir.Proof.DFrame.popFrame _ m d

theorem DFrame.ofSameOutside {g : CEnt} (hs : SameOutside m m' g.a 4) : DFrame [g] m m' :=
  (PureVeir.Proof.DFrame.ofSameOutside hs).mono (sub_ext [g])

/-- Killing one heap object of `g`. -/
theorem DFrame.kill_idx {g : CEnt} {i : Nat} (hi : i ∈ idxs g) :
    DFrame [g] m ({ m with objects := m.objects.modify i fun o => { o with live := false } }) :=
  (PureVeir.Proof.DFrame.kill_at (m := m) { g with i := i }).mono fun e he => by
    rw [List.mem_singleton.mp he]; exact mem_ext.mpr ⟨g, by simp, i, hi, rfl⟩

theorem DFrame.kill_at (g : CEnt) :
    DFrame [g] m ({ m with objects := m.objects.modify g.i fun o => { o with live := false } }) :=
  DFrame.kill_idx (self_mem_idxs g)

theorem DFrame.byteVal (h : DFrame F m m') {b k v : Nat} (hb : BytesVal m b k v) (hlt : b + k ≤ 2 ^ 64)
    (hF : ∀ e ∈ F, b + k ≤ e.a ∨ e.a + 4 ≤ b) : BytesVal m' b k v :=
  PureVeir.Proof.DFrame.byteVal h hb hlt fun f hf => by
    obtain ⟨e, he, i, -, rfl⟩ := mem_ext.mp hf; exact hF e he

theorem DFrame.objAt (h : DFrame F m m') {i a s : Nat} (ho : ObjAt m i a s) (hF : ∀ e ∈ F, i ∉ idxs e) :
    ObjAt m' i a s :=
  PureVeir.Proof.DFrame.objAt h ho fun f hf => by
    obtain ⟨e, he, i', hi, rfl⟩ := mem_ext.mp hf
    exact fun hii => hF e he (hii ▸ hi)
end

/-- The addresses of the list `ext F` are those of `F`. -/
theorem ext_addr {F U : List CEnt} (h : ∀ e ∈ F, e ∈ U) : ∀ f ∈ ext F, f.a ∈ U.map CEnt.a := by
  intro f hf
  obtain ⟨e, he, i, -, rfl⟩ := mem_ext.mp hf
  exact List.mem_map.mpr ⟨e, h e he, rfl⟩

/-- A frame keeps the view, with the killed objects added to the freed ones. -/
theorem DFrame.view {U F : List CEnt} {D : List Nat} {m₀ m m' : MemoryState} (hf : DFrame F m m')
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hF : ∀ e ∈ F, e ∈ U) :
    ∃ D', CountViewD (U.map CEnt.a) D' m₀ m' := hv.ofDFrame hf (ext_addr hF)

/-! ## The mode -/

/-- The counts of the number objects: the number of references, or 0; or there are no number objects. -/
inductive CntK where
  | counted
  | zero
  | none

/-- **The mode of the number objects.** `old`: `pg_dec` is that of `compileProgRC` (`decFn`), which never frees
    a number, and not that of `compileProgRCN` (`decFnN`). `cnt`: the counts of numbers. `tidy`: the runtime
    leaves no live work object; only then the development says which objects are live. `start`: the digits of
    every number are the start of a heap object, as the code of `pg_free_big` needs; with `al` also the
    addresses of the number object and of its digits are 8 modulo 16, and those of the other counted objects 0
    modulo 16 (the model runtime of the arena route, the front-end development). `ok`: `decFn` does not fit counted
    numbers. `arr`: the heap can hold array objects, and `pg_dec` is `decFnNA`, which frees them (`arrOk`). -/
class NumM where
  old : Bool
  cnt : CntK
  tidy : Prop
  start : Prop
  al : Prop
  ok : old = true → cnt ≠ .counted
  arr : Bool
  arrOk : arr = true → old = false

/-- **A mode without array objects.** Its counted objects are the constructor objects, the closures and the numbers. -/
class NoArr [NumM] : Prop where
  no : NumM.arr = false

/-! ## Entries with different heap objects -/

/-- The entries `e` and `e'` have different heap objects, and those with headers do not overlap. -/
def Sep (e e' : CEnt) : Prop :=
  (∀ i ∈ idxs e, i ∉ idxs e') ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a)

/-- The universe of counted objects: distinct addresses, different heap objects. In a mode with `al`, the
    entries that are no numbers have addresses 0 modulo 16. -/
structure UDisj [NumM] (U : List CEnt) : Prop where
  nodup : (U.map CEnt.a).Nodup
  size : ∀ e ∈ U, 8 ≤ e.s
  disj : ∀ e ∈ U, ∀ e' ∈ U, e.a ≠ e'.a → Sep e e'
  al : NumM.al → ∀ e ∈ U, arrI e = none → e.a % 16 = 0

theorem UDisj.toOld [NumM] {U : List CEnt} (h : UDisj U) : PureVeir.Proof.UDisj U :=
  ⟨h.nodup, h.size, fun e he e' he' hne =>
    ⟨fun hi => (h.disj e he e' he' hne).1 e.i (self_mem_idxs e) (hi ▸ self_mem_idxs e'),
      (h.disj e he e' he' hne).2⟩⟩

theorem UDisj.eq_of_a [NumM] {U : List CEnt} (h : UDisj U) {e e' : CEnt} (he : e ∈ U) (he' : e' ∈ U)
    (ha : e.a = e'.a) : e = e' := h.toOld.eq_of_a he he' ha

theorem UDisj.rcAvoid [NumM] {U : List CEnt} (h : UDisj U) {g : CEnt} (hg : g ∈ U) {b k : Nat}
    (h1 : g.a + 6 ≤ b) (h2 : b + k ≤ g.a + g.s) : ∀ c ∈ U.map CEnt.a, b + k ≤ c ∨ c + 6 ≤ b :=
  h.toOld.rcAvoid hg h1 h2

/-! ## Number objects -/

/-- The facts of the counted number object `e` with count `n` in `m`. Its digits are `l` words at `d`,
    inside the heap object `j = [b, b + s)`; in a mode with `start`, at the start of that object. -/
structure CNum [NumM] (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  even : e.a % 2 = 0
  ne0 : e.a ≠ 0
  size : 32 ≤ e.s
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  tag : BytesVal m (e.a + 7) 1 250
  /-- The size field and the byte before the tag are 0. -/
  mid : BytesVal m (e.a + 4) 3 0
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat
  arr : ∃ j b s d l, e.ws = [numWord j] ∧ j ≠ e.i ∧ ObjAt m j b s ∧ BytesVal m (e.a + 16) 8 l ∧
    BytesVal m (e.a + 24) 8 d ∧ (1 ≤ l ∧ b ≤ d ∧ d + 8 * l ≤ b + s) ∧
    ∀ (j' : Nat) (o : MemoryObject), m.objects[j']? = some o → j' ≠ j → 0 < o.size →
      o.base.toNat + o.size ≤ b ∨ b + s ≤ o.base.toNat
  start : NumM.start → ∃ j b s, e.ws = [numWord j] ∧ ObjAt m j b s ∧ BytesVal m (e.a + 24) 8 b ∧
    (NumM.al → e.a % 16 = 8 ∧ b % 16 = 8)

/-! ## Counts in a mode -/

/-- The count `c` of a number object with `n` references. -/
def CntOK [NumM] (n c : Nat) : Prop :=
  match NumM.cnt with
  | .counted => c = n
  | .zero => c = 0
  | .none => False

/-- The count of `e` is its number of references: always, but for a number object of count 0. -/
def Tight [NumM] (e : CEnt) : Prop := NumM.cnt = .counted ∨ arrI e = none

variable [NumM]

theorem CntOK.refl (h : NumM.cnt = .counted) (n : Nat) : CntOK n n := by simp [CntOK, h]

theorem CntOK.eq (h : NumM.cnt = .counted) {n c : Nat} (hc : CntOK n c) : c = n := by
  simpa [CntOK, h] using hc

theorem CntOK.re (h : NumM.cnt ≠ .counted) {n c : Nat} (hc : CntOK n c) (n' : Nat) : CntOK n' c := by
  unfold CntOK at hc ⊢
  split at hc
  · rename_i h'; exact absurd h' h
  · exact hc
  · exact hc

/-- An uncounted number has count 0. -/
theorem CntOK.eq_zero (h : NumM.cnt ≠ .counted) {n c : Nat} (hc : CntOK n c) : c = 0 ∧ NumM.cnt = .zero := by
  unfold CntOK at hc
  split at hc
  · rename_i h'; exact absurd h' h
  · exact ⟨hc, by assumption⟩
  · exact hc.elim

/-- A counted object: a constructor object, a closure, a number object or, in a mode with arrays, an array or a byte
    array. -/
def CAny (m : MemoryState) (e : CEnt) (n : Nat) : Prop :=
  CObj m e n ∨ CClo m e n ∨ (∃ c, CNum m e c ∧ CntOK n c) ∨ (NumM.arr = true ∧ CSeq m e n)

/-- Without arrays there are three kinds. -/
theorem CAny.three [h0 : NoArr] {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) :
    CObj m e n ∨ CClo m e n ∨ ∃ c, CNum m e c ∧ CntOK n c :=
  h.imp id (.imp id fun h => h.resolve_right fun h => by have := h0.no; rw [h.1] at this; cases this)

omit [NumM] in
theorem objAt_lt {m : MemoryState} {i a s : Nat} (h : ObjAt m i a s) : a + s < 2 ^ 64 := by
  obtain ⟨o, -, -, -, -, -, h⟩ := h; exact h

section
variable {m m' : MemoryState} {e : CEnt} {n : Nat}

theorem cObj_arrI (h : CObj m e n) : arrI e = none := arrI_none fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  simpa using (h.fields k hk).1

theorem cClo_arrI (h : CClo m e n) : arrI e = none := arrI_none fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  simpa using (h.fields k hk).1

/-- An array entry has one heap object. -/
theorem cArr_arrI (h : CArr m e n) : arrI e = none := arrI_none h.ws_lt

/-- The same for an array of either kind. -/
theorem cSeq_arrI (h : CSeq m e n) : arrI e = none := arrI_none h.ws_lt

theorem CAny.even (h : CAny m e n) : e.a % 2 = 0 := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> exact c.even
theorem CAny.ne0 (h : CAny m e n) : e.a ≠ 0 := by rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> exact c.ne0
theorem CAny.obj (h : CAny m e n) : ObjAt m e.i e.a e.s := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> exact c.obj
theorem CAny.uniq (h : CAny m e n) : ObjUniq m e.i e.a := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> exact c.uniq
/-- The count of a counted object, or an untracked number object. -/
theorem CAny.count_or (h : CAny m e n) :
    BytesVal m e.a 4 n ∨ (¬ Tight e ∧ ∃ c, CNum m e c ∧ CntOK n c) := by
  rcases h with c | c | ⟨k, c, hk⟩ | ⟨-, c⟩
  · exact .inl c.count
  · exact .inl c.count
  · by_cases hc : NumM.cnt = .counted
    · exact .inl (hk.eq hc ▸ c.count)
    · obtain ⟨j, -, -, -, -, hw, -⟩ := id c.arr
      exact .inr ⟨fun ht => ht.elim hc fun h => by simp [arrI_num hw] at h, k, c, hk⟩
  · exact .inl c.count

theorem CAny.num_of_loose (h : CAny m e n) (ht : ¬ Tight e) : ∃ c, CNum m e c ∧ CntOK n c := by
  rcases h with c | c | h | ⟨-, c⟩
  · exact absurd (.inr (cObj_arrI c)) ht
  · exact absurd (.inr (cClo_arrI c)) ht
  · exact h
  · exact absurd (.inr (cSeq_arrI c)) ht

theorem CAny.count (h : CAny m e n) (ht : Tight e) : BytesVal m e.a 4 n :=
  h.count_or.resolve_right fun h => h.1 ht

/-- An untracked number object has no exact count. -/
theorem CAny.re (h : CAny m e n) (ht : ¬ Tight e) (n' : Nat) : CAny m e n' := by
  rcases h with c | c | ⟨k, c, hk⟩ | ⟨-, c⟩
  · exact absurd (.inr (cObj_arrI c)) ht
  · exact absurd (.inr (cClo_arrI c)) ht
  · exact .inr (.inr (.inl ⟨k, c, hk.re (fun h => ht (.inl h)) n'⟩))
  · exact absurd (.inr (cSeq_arrI c)) ht

theorem CAny.size (h : CAny m e n) : 8 ≤ e.s := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> have := c.size <;> omega
theorem CAny.lt (h : CAny m e n) : e.a + e.s < 2 ^ 64 := objAt_lt h.obj
theorem CAny.excl (h : CAny m e n) : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i →
    0 < o.size → o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩ <;> exact c.excl

/-- The heap objects of a counted object are objects of the memory. -/
theorem CAny.idx_lt (h : CAny m e n) : ∀ i ∈ idxs e, i < m.objects.size := by
  have h0 : e.i < m.objects.size := by
    obtain ⟨o, ho, -⟩ := h.obj; exact (Array.getElem?_eq_some_iff.mp ho).1
  intro i hi
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩
  · rw [idxs_of_none (cObj_arrI c), List.mem_singleton] at hi; exact hi ▸ h0
  · rw [idxs_of_none (cClo_arrI c), List.mem_singleton] at hi; exact hi ▸ h0
  · obtain ⟨j, b, s, d, l, hw, -, ⟨o, ho, -⟩, -⟩ := c.arr
    rw [idxs_num hw] at hi
    rcases List.mem_cons.mp hi with rfl | hi
    · exact h0
    · rw [List.mem_singleton.mp hi]; exact (Array.getElem?_eq_some_iff.mp ho).1
  · rw [idxs_of_none (cSeq_arrI c), List.mem_singleton] at hi; exact hi ▸ h0

/-- An object with a tag below 245 is a constructor object. -/
theorem CAny.cObj_of_tag {t : Nat} (hc : CAny m e n) (ht : BytesVal m (e.a + 7) 1 t) (h245 : t < 245) :
    CObj m e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨-, c⟩
  · exact c
  · have := ht.byte_unique c.tag; omega
  · have := ht.byte_unique c.tag; omega
  · obtain ⟨t', h', htv⟩ := c.tag
    have := htv.byte_unique ht; omega

theorem CAny.cClo_of_tag (hc : CAny m e n) (ht : BytesVal m (e.a + 7) 1 245) : CClo m e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨-, c⟩
  · obtain ⟨t, htl, htv⟩ := c.tag
    have := htv.byte_unique ht; omega
  · exact c
  · have := ht.byte_unique c.tag; omega
  · obtain ⟨t', h', htv⟩ := c.tag
    have := htv.byte_unique ht; omega

theorem CAny.cNum_of_tag (hc : CAny m e n) (ht : BytesVal m (e.a + 7) 1 250) :
    ∃ c, CNum m e c ∧ CntOK n c := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨-, c⟩
  · obtain ⟨t, htl, htv⟩ := c.tag
    have := htv.byte_unique ht; omega
  · have := ht.byte_unique c.tag; omega
  · exact ⟨k, c, hk⟩
  · obtain ⟨t', h', htv⟩ := c.tag
    have := htv.byte_unique ht; omega

/-- An object with the tag of the arrays is an array. -/
theorem CAny.cArr_of_tag (hc : CAny m e n) (ht : BytesVal m (e.a + 7) 1 246) : NumM.arr = true ∧ CArr m e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h, c | c⟩
  · obtain ⟨t, htl, htv⟩ := c.tag
    have := htv.byte_unique ht; omega
  · have := ht.byte_unique c.tag; omega
  · have := ht.byte_unique c.tag; omega
  · exact ⟨h, c⟩
  · have := ht.byte_unique c.tag; omega

/-- An object with the tag of the byte arrays is a byte array. -/
theorem CAny.cByt_of_tag (hc : CAny m e n) (ht : BytesVal m (e.a + 7) 1 248) : NumM.arr = true ∧ CByt m e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h, c | c⟩
  · obtain ⟨t, htl, htv⟩ := c.tag
    have := htv.byte_unique ht; omega
  · have := ht.byte_unique c.tag; omega
  · have := ht.byte_unique c.tag; omega
  · have := ht.byte_unique c.tag; omega
  · exact ⟨h, c⟩

/-- The tag byte of a counted object, from the header of the view. -/
theorem CAny.tag_of_header {U : List CEnt} {D : List Nat} {m₀ : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (hg : e ∈ U) (hc : CAny m e n) {t o : Nat}
    (hh : HeaderAt m₀ e.a t o) : BytesVal m (e.a + 7) 1 t := by
  have hs := hc.size
  have hlt := hc.lt
  have h1 := hh.tag_byte
  rw [hv.bytes (e.a + 7) (by omega) (fun c hc => by
    have := hU.rcAvoid hg (b := e.a + 7) (k := 1) (by omega) (by omega) c hc; omega)] at h1
  refine ⟨by have := hh.1; simpa using this, fun j hj => ?_⟩
  simp only [leBytes_length] at hj
  obtain rfl : j = 0 := by omega
  rw [Nat.add_zero, h1]
  simp [leBytes_getElem]

theorem CAny.cObj_of_header {U : List CEnt} {D : List Nat} {m₀ : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hU : UDisj U) (hg : e ∈ U) (hc : CAny m e n) {t o : Nat}
    (hh : HeaderAt m₀ e.a t o) (ht : t < 245) : CObj m e n :=
  hc.cObj_of_tag (hc.tag_of_header hv hU hg hh) ht

/-- A range of the view that starts inside the counted object `e` lies inside it. -/
theorem CAny.inObj {C D : List Nat} {m₀ : MemoryState} (hv : CountViewD C D m₀ m) (hc : CAny m e n)
    {b k : Nat} (hh : HeapHolds m₀ b k) (h1 : e.a ≤ b) (h2 : b < e.a + e.s) (hk : 0 < k) :
    b + k ≤ e.a + e.s := by
  obtain ⟨o, hom, -, -, hb, he, -⟩ := hh
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hom
  have hm := hv.objects j hj
  have hkb : (killIf D j m₀.objects[j]).base = m₀.objects[j].base := by unfold killIf; split <;> rfl
  have hks : (killIf D j m₀.objects[j]).size = m₀.objects[j].size := by unfold killIf; split <;> rfl
  by_cases hji : j = e.i
  · subst hji
    obtain ⟨o', ho', -, -, hob, hos, -⟩ := hc.obj
    rw [hm] at ho'; cases ho'
    rw [hkb] at hob; rw [hks] at hos
    omega
  · have := hc.excl j _ hm hji (by rw [hks]; omega)
    rw [hkb, hks] at this
    omega

/-- A number object when the objects are kept, its count changes and its other bytes do not. -/
theorem CNum.setCount {n' : Nat} (hc : CNum m e n) (hs : SameOutside m m' e.a 4)
    (hn : BytesVal m' e.a 4 n') : CNum m' e n' := by
  have hlt := objAt_lt hc.obj
  have hsz := hc.size
  have hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ 2 ^ 64 → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h1 h2 hv => hv.congr fun j hj => hs.bytes (b + j) (by omega) (by omega)
  have ho : ∀ {i a s : Nat}, ObjAt m i a s → ObjAt m' i a s := fun ⟨o, h1, h2⟩ =>
    ⟨o, by rw [hs.objects]; exact h1, h2⟩
  obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hx⟩ := hc.arr
  exact ⟨hc.even, hc.ne0, hc.size, ho hc.obj, fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj),
    hn, hb _ _ _ (by omega) (by omega) hc.tag, hb _ _ _ (by omega) (by omega) hc.mid,
    fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj),
    ⟨j, b, s, d, l, hw, hji, ho hoj, hb _ _ _ (by omega) (by omega) h16,
      hb _ _ _ (by omega) (by omega) h24, hdl, fun j o' hj => hx j o' (by rw [← hs.objects]; exact hj)⟩,
    fun h => (hc.start h).imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
      ⟨h.1, ho h.2.1, hb _ _ _ (by omega) (by omega) h.2.2.1, h.2.2.2⟩⟩

theorem CAny.setCount {n' : Nat} (hc : CAny m e n) (hs : SameOutside m m' e.a 4)
    (hn : BytesVal m' e.a 4 n') (ht : Tight e) : CAny m' e n' := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h, c⟩
  · exact .inl (c.setCount hs hn)
  · exact .inr (.inl (c.setCount hs hn))
  · obtain ⟨j, -, -, -, -, hw, -⟩ := id c.arr
    exact .inr (.inr (.inl ⟨n', c.setCount hs hn, CntOK.refl (ht.resolve_right fun h => by
      rw [arrI_num hw] at h; cases h) n'⟩))
  · exact .inr (.inr (.inr ⟨h, c.setCount hs hn⟩))
end

/-! ## Counted objects across a frame -/

section
variable {F : List CEnt} {m m' : MemoryState} {e : CEnt} {n : Nat}

theorem ext_sep (hF : ∀ e' ∈ F, Sep e e') : ∀ f ∈ ext F,
    e.i ≠ f.i ∧ (e.a + e.s ≤ f.a ∨ f.a + f.s ≤ e.a) := by
  intro f hf
  obtain ⟨e', he', i, hi, rfl⟩ := mem_ext.mp hf
  exact ⟨fun h => (hF e' he').1 e.i (self_mem_idxs e) (h ▸ hi), (hF e' he').2⟩

theorem ext_size (hF : ∀ e' ∈ F, 4 ≤ e'.s) : ∀ f ∈ ext F, 4 ≤ f.s := by
  intro f hf
  obtain ⟨e', he', i, -, rfl⟩ := mem_ext.mp hf; exact hF e' he'

theorem DFrame.cObj (h : DFrame F m m') (hc : CObj m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CObj m' e n :=
  PureVeir.Proof.DFrame.cObj h hc (ext_sep hF) (ext_size hF8)

theorem DFrame.cClo (h : DFrame F m m') (hc : CClo m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CClo m' e n :=
  PureVeir.Proof.DFrame.cClo h hc (ext_sep hF) (ext_size hF8)

theorem DFrame.cNum (h : DFrame F m m') (hc : CNum m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CNum m' e n := by
  have hs := hc.size
  have hlt := objAt_lt hc.obj
  have hb : ∀ {b k v}, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun h1 h2 hv => h.byteVal hv (by omega) fun e' he' => by
      have := (hF e' he').2; have := hF8 e' he'; omega
  obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hx⟩ := hc.arr
  exact ⟨hc.even, hc.ne0, hc.size, h.objAt hc.obj fun e' he' => (hF e' he').1 _ (self_mem_idxs e),
    PureVeir.Proof.DFrame.objUniq h hc.uniq, hb (Nat.le_refl _) (by omega) hc.count,
    hb (by omega) (by omega) hc.tag, hb (by omega) (by omega) hc.mid, PureVeir.Proof.DFrame.excl h hc.excl,
    ⟨j, b, s, d, l, hw, hji, h.objAt hoj fun e' he' => (hF e' he').1 _ (by rw [idxs_num hw]; simp),
      hb (by omega) (by omega) h16, hb (by omega) (by omega) h24, hdl,
      PureVeir.Proof.DFrame.excl h hx⟩,
    fun hst => (hc.start hst).imp fun _ h' => h'.imp fun _ h' => h'.imp fun _ h' =>
      ⟨h'.1, h.objAt h'.2.1 fun e' he' => (hF e' he').1 _ (by rw [idxs_num h'.1]; simp),
        hb (by omega) (by omega) h'.2.2.1, h'.2.2.2⟩⟩

theorem DFrame.cArr (h : DFrame F m m') (hc : CArr m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CArr m' e n := CArr.dframe h hc (ext_sep hF) (ext_size hF8)

theorem DFrame.cSeq (h : DFrame F m m') (hc : CSeq m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CSeq m' e n := CSeq.dframe h hc (ext_sep hF) (ext_size hF8)

theorem DFrame.cAny (h : DFrame F m m') (hc : CAny m e n) (hF : ∀ e' ∈ F, Sep e e')
    (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CAny m' e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h1, c⟩
  · exact .inl (h.cObj c hF hF8)
  · exact .inr (.inl (h.cClo c hF hF8))
  · exact .inr (.inr (.inl ⟨k, h.cNum c hF hF8, hk⟩))
  · exact .inr (.inr (.inr ⟨h1, h.cSeq c hF hF8⟩))
end

/-! ## Counted objects beside new objects -/

theorem CNum.fresh {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {e : CEnt} {n : Nat}
    (c : CNum m e n) : CNum m' e n := by
  have hlt : ∀ {i a s : Nat}, ObjAt m i a s → a + s < A := fun ⟨o, hoi, _, _, hb, hs, _⟩ => by
    have := hF.past o (Array.mem_of_getElem? hoi); omega
  have h1 := hlt c.obj
  have hs := c.size
  obtain ⟨j, b, s, d, l, hw, hji, hoj, h16, h24, hdl, hx⟩ := c.arr
  exact ⟨c.even, c.ne0, c.size, hF.objAt c.obj, hF.objUniq c.obj c.uniq, hF.byteVal c.count (by omega),
    hF.byteVal c.tag (by omega), hF.byteVal c.mid (by omega), hF.excl h1 c.excl,
    ⟨j, b, s, d, l, hw, hji, hF.objAt hoj, hF.byteVal h16 (by omega), hF.byteVal h24 (by omega), hdl,
      hF.excl (hlt hoj) hx⟩,
    fun h => (c.start h).imp fun _ h => h.imp fun _ h => h.imp fun _ h =>
      ⟨h.1, hF.objAt h.2.1, hF.byteVal h.2.2.1 (by omega), h.2.2.2⟩⟩

theorem CAny.fresh {m m' : MemoryState} {A : Nat} (hF : FreshAbove m m' A) {e : CEnt} {n : Nat}
    (hc : CAny m e n) : CAny m' e n := by
  rcases hc with c | c | ⟨k, c, hk⟩ | ⟨h1, c⟩
  · rcases PureVeir.Proof.CAny.fresh hF (.inl c) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases PureVeir.Proof.CAny.fresh hF (.inr c) with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr (.inl ⟨k, c.fresh hF, hk⟩))
  · exact .inr (.inr (.inr ⟨h1, c.fresh hF⟩))

/-- A new object is a fresh region. -/
theorem _root_.PureVeir.Proof.NewObj.freshAbove {m m' : MemoryState} {e : CEnt} (hN : NewObj m m' e)
    (hlt : e.a < 2 ^ 64) : FreshAbove m m' e.a := by
  obtain ⟨on, hpush, hb, -⟩ := hN.objects
  refine ⟨hN.past, fun j o hj => ?_, fun j o hj hs => ?_, fun b hb => hN.bytes b (by omega) hb⟩
  · have := (Array.getElem?_eq_some_iff.mp hj).1
    rw [hpush, Array.getElem?_push, if_neg (by omega)]; exact hj
  · rw [hpush, Array.getElem?_push] at hj
    split at hj
    · cases hj; omega
    · have := (Array.getElem?_eq_some_iff.mp hj).1; omega

theorem CAny.newObj {m m' : MemoryState} {e g : CEnt} {n : Nat} (hc : CAny m g n) (hN : NewObj m m' e)
    (hlt : e.a < 2 ^ 64) : CAny m' g n := hc.fresh (hN.freshAbove hlt)

/-! ## Persistent objects -/

/-- A persistent object at `p` (count `0`) outside the counted objects `U`. -/
def PersOut (U : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  p % 2 = 0 ∧ p ≠ 0 ∧ BytesVal m p 4 0 ∧ ∃ j b s, ObjAt m j b s ∧ b ≤ p ∧ p + 4 ≤ b + s ∧
    ∀ e ∈ U, j ∉ idxs e ∧ (p + 4 ≤ e.a ∨ e.a + e.s ≤ p)

theorem DFrame.persOut {U F : List CEnt} {m m' : MemoryState} (h : DFrame F m m')
    (hFU : ∀ e ∈ F, e ∈ U) (hU : ∀ e ∈ U, 8 ≤ e.s) {p : Nat} (hp : PersOut U m p) : PersOut U m' p := by
  obtain ⟨h2, h0, hb, j, b, s, ho, h1, h3, hU'⟩ := hp
  have hlt := objAt_lt ho
  refine ⟨h2, h0, h.byteVal hb (by omega) fun e he => ?_, j, b, s,
    h.objAt ho fun e he => (hU' e (hFU e he)).1, h1, h3, hU'⟩
  have := (hU' e (hFU e he)).2; have := hU e (hFU e he); omega

/-- A valid reference: a box, a live counted object, or a persistent object. -/
def URef (U G : List CEnt) (m : MemoryState) (p : Nat) : Prop :=
  p % 2 = 1 ∨ p ∈ G.map CEnt.a ∨ PersOut U m p

/-! ## The total number of references -/

/-- The number of references that the entry `e` holds: a number object holds none. -/
def wlen (e : CEnt) : Nat := if (arrI e).isSome then 0 else e.ws.length

/-- The total number of references. -/
def total (G : List CEnt) (Tk : List Nat) : Nat := Tk.length + (G.map wlen).sum

theorem count_le_wlen (e : CEnt) {c : Nat} (hc : c % 2 = 0) (ho : ∀ j, arrI e = some j → e.ws = [numWord j]) :
    e.ws.count c ≤ wlen e := by
  unfold wlen
  cases h : arrI e with
  | none => simpa using List.count_le_length
  | some j =>
    rw [ho j h]
    have : numWord j ≠ c := fun hh => by have := numWord_odd j; omega
    simp [this]

theorem sum_length_sublist {G G' : List CEnt} (h : G'.Sublist G) :
    (G'.map wlen).sum ≤ (G.map wlen).sum := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons]; omega

/-- The word that names the digits is the only field of a number object. -/
theorem CAny.numWs {m : MemoryState} {e : CEnt} {n : Nat} (h : CAny m e n) (j : Nat)
    (hj : arrI e = some j) : e.ws = [numWord j] := by
  rcases h with c | c | ⟨_, c, _⟩ | ⟨-, c⟩
  · rw [cObj_arrI c] at hj; cases hj
  · rw [cClo_arrI c] at hj; cases hj
  · obtain ⟨j', b, s, d, l, hw, -⟩ := c.arr
    rw [arrI_num hw] at hj; cases hj; exact hw
  · rw [cSeq_arrI c] at hj; cases hj

end PureVeir.Proof.RcMain.Free
