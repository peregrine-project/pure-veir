module

public import PureVeir.Proof.EmitReal.Obj
public import PureVeir.Proof.RCApplyCnt
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory

/-!
# The counted array object

`CArr m e n` is the array object of Lean's runtime (`ArrObjAt`, tag 246) as an entry `e` of a counted heap, with the
count `n`. The counted heap of the realised operations (`EmitReal/CHeapX.lean`) and the main heap (`RcFree/Obj.lean`) use
it. The lemmas say that it stays when the memory changes elsewhere, whatever the mode of the numbers.

* `CArr.move`: its object and its bytes past the count are the same; the count can be another one;
* `CArr.setCount`, `CArr.dframe`, `CArr.fresh`: a store into the count word, a frame of `RCCount`, new objects.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- **A counted array object**: address `e.a`, element words `e.ws`, index `i` and size `s` of
    its heap object, count `n`. -/
structure CArr (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  ne0 : e.a ≠ 0
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  arr : ArrObjAt m e.a e.ws
  /-- The array object lies inside the heap object `e.i`. -/
  inside : ∀ cap, WordAt m (e.a + 16) cap → arrDataOff cap ≤ e.s
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat

variable {m m' : MemoryState} {e : CEnt} {n n' : Nat}

theorem CArr.even (hc : CArr m e n) : e.a % 2 = 0 := hc.arr.1

theorem CArr.lt (hc : CArr m e n) : e.a + e.s < 2 ^ 64 := by
  obtain ⟨o, -, -, -, -, -, h⟩ := hc.obj; exact h

theorem CArr.bounds (hc : CArr m e n) : ∃ cap, WordAt m (e.a + 16) cap ∧ e.ws.length ≤ cap ∧
    24 + 8 * cap ≤ e.s := by
  obtain ⟨-, -, -, -, cap, hcap, hcw, -, -⟩ := hc.arr
  exact ⟨cap, hcw, hcap, hc.inside cap hcw⟩

theorem CArr.size (hc : CArr m e n) : 24 + 8 * e.ws.length ≤ e.s := by
  obtain ⟨cap, -, h1, h2⟩ := hc.bounds; omega

theorem CArr.tag (hc : CArr m e n) : BytesVal m (e.a + 7) 1 246 := BytesVal.of_scalarAt hc.arr.2.1

theorem CArr.fields (hc : CArr m e n) (k : Nat) (hk : k < e.ws.length) : PtrAt m (e.a + 24 + 8 * k) e.ws[k] := by
  obtain ⟨-, -, -, -, -, -, -, -, hel⟩ := hc.arr
  have := hel k hk
  unfold arrDataOff at this
  rwa [← Nat.add_assoc] at this

theorem CArr.ws_lt (hc : CArr m e n) : ∀ w ∈ e.ws, w < 2 ^ 64 := fun w hw => by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
  simpa using (hc.fields k hk).1

/-- The facts of an array entry in a memory that has its object and its bytes past the count. -/
theorem CArr.move (hc : CArr m e n) (ho : ObjAt m' e.i e.a e.s) (hu : ObjUniq m' e.i e.a)
    (hx : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat)
    (hn : BytesVal m' e.a 4 n')
    (hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v) : CArr m' e n' := by
  obtain ⟨cap, hcw, hcap, hin⟩ := hc.bounds
  have hlt := hc.lt
  obtain ⟨hev, h7, h6, hsz, -, -, -, -, hel⟩ := hc.arr
  have hmv : ∀ {b k v : Nat}, ScalarAt m b k v → e.a + 4 ≤ b → b + k ≤ e.a + e.s → ScalarAt m' b k v :=
    fun h h1 h2 => ho.scalarAt (by omega) h2 (hb _ _ _ h1 h2 (BytesVal.of_scalarAt h))
  have hcw' : WordAt m' (e.a + 16) cap := hmv hcw (by omega) (by omega)
  refine ⟨hc.ne0, ho, hu, hn, ⟨hev, hmv h7 (by omega) (by omega), hmv h6 (by omega) (by omega),
    hmv hsz (by omega) (by omega), cap, hcap, hcw', ho.heapHolds (Nat.le_refl _) (by unfold arrDataOff; omega),
    fun k hk => hmv (hel k hk) (by unfold arrDataOff; omega) (by unfold arrDataOff; omega)⟩, fun cap' h' => ?_, hx⟩
  have := PtrAt.unique h' hcw'
  subst this; exact hin

theorem CArr.setCount (hc : CArr m e n) (hs : SameOutside m m' e.a 4) (hn : BytesVal m' e.a 4 n') : CArr m' e n' := by
  have hlt := hc.lt
  obtain ⟨o, hoi, h⟩ := hc.obj
  exact hc.move ⟨o, by rw [hs.objects]; exact hoi, h⟩ (fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj))
    (fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)) hn
    fun b k v h1 h2 hv => hv.congr fun j hj => hs.bytes (b + j) (by omega) (by omega)

theorem CArr.dframe {F : List CEnt} (h : DFrame F m m') (hc : CArr m e n)
    (hF : ∀ e' ∈ F, e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a)) (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CArr m' e n := by
  have hlt := hc.lt
  have h8 := hc.size
  have hb : ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h1 h2 hv => h.byteVal hv (by omega) fun e' he' => by
      have := (hF e' he').2; have := hF8 e' he'; omega
  exact hc.move (h.objAt hc.obj fun e' he' => (hF e' he').1) (h.objUniq hc.uniq) (h.excl hc.excl)
    (hb _ _ _ (Nat.le_refl _) (by omega) hc.count) fun b k v h1 h2 => hb b k v (by omega) h2

theorem CArr.fresh {A : Nat} (hF : FreshAbove m m' A) (hc : CArr m e n) : CArr m' e n := by
  have h8 := hc.size
  have h1 : e.a + e.s < A := by
    obtain ⟨o, hoi, -, -, hb, hs, -⟩ := hc.obj
    have := hF.past o (Array.mem_of_getElem? hoi); omega
  exact hc.move (hF.objAt hc.obj) (hF.objUniq hc.obj hc.uniq) (hF.excl h1 hc.excl)
    (hF.byteVal hc.count (by omega)) fun b k v _ h2 hv => hF.byteVal hv (by omega)

/-! ## Byte arrays -/

/-- **A counted byte array**: address `e.a`, index `i` and size `s` of its heap object, count `n`. It holds no
    reference, so `e.ws` is empty; the bytes are in the memory only. -/
structure CByt (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  ne0 : e.a ≠ 0
  obj : ObjAt m e.i e.a e.s
  uniq : ObjUniq m e.i e.a
  count : BytesVal m e.a 4 n
  ws : e.ws = []
  byt : ∃ bs, ByteObjAt m e.a bs
  /-- The byte array lies inside the heap object `e.i`. -/
  inside : ∀ cap, WordAt m (e.a + 16) cap → 24 + cap ≤ e.s
  excl : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i → 0 < o.size →
    o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat

theorem CByt.even (hc : CByt m e n) : e.a % 2 = 0 := by obtain ⟨_, h⟩ := hc.byt; exact h.1

theorem CByt.lt (hc : CByt m e n) : e.a + e.s < 2 ^ 64 := by
  obtain ⟨o, -, -, -, -, -, h⟩ := hc.obj; exact h

theorem CByt.size (hc : CByt m e n) : 24 ≤ e.s := by
  obtain ⟨_, -, -, -, -, cap, -, hcw, -, -⟩ := hc.byt
  have := hc.inside cap hcw; omega

theorem CByt.tag (hc : CByt m e n) : BytesVal m (e.a + 7) 1 248 := by
  obtain ⟨_, h⟩ := hc.byt; exact BytesVal.of_scalarAt h.2.1

/-- The bytes stay when the object and the memory past the count do. -/
theorem CByt.moveObj {bs : List Nat} (hc : CByt m e n) (h : ByteObjAt m e.a bs) (ho : ObjAt m' e.i e.a e.s)
    (hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v) :
    ByteObjAt m' e.a bs := by
  have hlt := hc.lt
  obtain ⟨hev, h7, h6, hsz, cap, hcap, hcw, -, hel⟩ := h
  have hin := hc.inside cap hcw
  have hmv : ∀ {b k v : Nat}, ScalarAt m b k v → e.a + 4 ≤ b → b + k ≤ e.a + e.s → ScalarAt m' b k v :=
    fun h h1 h2 => ho.scalarAt (by omega) h2 (hb _ _ _ h1 h2 (BytesVal.of_scalarAt h))
  exact ⟨hev, hmv h7 (by omega) (by omega), hmv h6 (by omega) (by omega), hmv hsz (by omega) (by omega), cap, hcap,
    hmv hcw (by omega) (by omega), ho.heapHolds (Nat.le_refl _) (by omega),
    fun k hk => hmv (hel k hk) (by omega) (by omega)⟩

theorem CByt.move (hc : CByt m e n) (ho : ObjAt m' e.i e.a e.s) (hu : ObjUniq m' e.i e.a)
    (hx : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat)
    (hn : BytesVal m' e.a 4 n')
    (hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v) : CByt m' e n' := by
  obtain ⟨bs, h⟩ := hc.byt
  have h' := hc.moveObj h ho hb
  refine ⟨hc.ne0, ho, hu, hn, hc.ws, ⟨bs, h'⟩, fun cap' hw' => ?_, hx⟩
  have h24 := hc.size
  obtain ⟨-, -, -, -, cap, -, hcw, -, -⟩ := h
  have := PtrAt.unique hw' (ho.scalarAt (b := e.a + 16) (by omega) (by omega)
    (hb _ _ _ (by omega) (by omega) (BytesVal.of_scalarAt hcw)))
  subst this; exact hc.inside _ hcw

/-! ## Arrays of both kinds

The heap needs the same facts of an array and of a byte array: they stand here for both, so a proof by cases on the kinds
of the counted objects has one case for the two. Only `pg_dec` and the operations on the elements tell them apart. -/

/-- **A counted array or byte array.** -/
inductive CSeq (m : MemoryState) (e : CEnt) (n : Nat) : Prop where
  | arr (h : CArr m e n)
  | byt (h : CByt m e n)

theorem CSeq.ne0 (hc : CSeq m e n) : e.a ≠ 0 := by cases hc with | arr h => exact h.ne0 | byt h => exact h.ne0
theorem CSeq.obj (hc : CSeq m e n) : ObjAt m e.i e.a e.s := by
  cases hc with | arr h => exact h.obj | byt h => exact h.obj
theorem CSeq.uniq (hc : CSeq m e n) : ObjUniq m e.i e.a := by
  cases hc with | arr h => exact h.uniq | byt h => exact h.uniq
theorem CSeq.count (hc : CSeq m e n) : BytesVal m e.a 4 n := by
  cases hc with | arr h => exact h.count | byt h => exact h.count
theorem CSeq.excl (hc : CSeq m e n) : ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ e.i →
    0 < o.size → o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat := by
  cases hc with | arr h => exact h.excl | byt h => exact h.excl
theorem CSeq.even (hc : CSeq m e n) : e.a % 2 = 0 := by cases hc with | arr h => exact h.even | byt h => exact h.even

theorem CSeq.lt (hc : CSeq m e n) : e.a + e.s < 2 ^ 64 := by
  cases hc with | arr h => exact h.lt | byt h => exact h.lt

theorem CSeq.size (hc : CSeq m e n) : 24 + 8 * e.ws.length ≤ e.s := by
  cases hc with
  | arr h => exact h.size
  | byt h => rw [h.ws]; exact h.size

theorem CSeq.ws_lt (hc : CSeq m e n) : ∀ w ∈ e.ws, w < 2 ^ 64 := by
  cases hc with
  | arr h => exact h.ws_lt
  | byt h => rw [h.ws]; simp

theorem CSeq.tag (hc : CSeq m e n) : ∃ t, (t = 246 ∨ t = 248) ∧ BytesVal m (e.a + 7) 1 t := by
  cases hc with
  | arr h => exact ⟨_, .inl rfl, h.tag⟩
  | byt h => exact ⟨_, .inr rfl, h.tag⟩

theorem CSeq.move (hc : CSeq m e n) (ho : ObjAt m' e.i e.a e.s) (hu : ObjUniq m' e.i e.a)
    (hx : ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → j ≠ e.i → 0 < o.size →
      o.base.toNat + o.size ≤ e.a ∨ e.a + e.s ≤ o.base.toNat)
    (hn : BytesVal m' e.a 4 n')
    (hb : ∀ b k v, e.a + 4 ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v) : CSeq m' e n' := by
  cases hc with
  | arr h => exact .arr (h.move ho hu hx hn hb)
  | byt h => exact .byt (h.move ho hu hx hn hb)

theorem CSeq.setCount (hc : CSeq m e n) (hs : SameOutside m m' e.a 4) (hn : BytesVal m' e.a 4 n') : CSeq m' e n' := by
  have hlt := hc.lt
  obtain ⟨o, hoi, h⟩ := hc.obj
  exact hc.move ⟨o, by rw [hs.objects]; exact hoi, h⟩ (fun j o' hj => hc.uniq j o' (by rw [← hs.objects]; exact hj))
    (fun j o' hj => hc.excl j o' (by rw [← hs.objects]; exact hj)) hn
    fun b k v h1 h2 hv => hv.congr fun j hj => hs.bytes (b + j) (by omega) (by omega)

theorem CSeq.dframe {F : List CEnt} (h : DFrame F m m') (hc : CSeq m e n)
    (hF : ∀ e' ∈ F, e.i ≠ e'.i ∧ (e.a + e.s ≤ e'.a ∨ e'.a + e'.s ≤ e.a)) (hF8 : ∀ e' ∈ F, 4 ≤ e'.s) : CSeq m' e n := by
  have hlt := hc.lt
  have h8 := hc.size
  have hb : ∀ b k v, e.a ≤ b → b + k ≤ e.a + e.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h1 h2 hv => h.byteVal hv (by omega) fun e' he' => by
      have := (hF e' he').2; have := hF8 e' he'; omega
  exact hc.move (h.objAt hc.obj fun e' he' => (hF e' he').1) (h.objUniq hc.uniq) (h.excl hc.excl)
    (hb _ _ _ (Nat.le_refl _) (by omega) hc.count) fun b k v h1 h2 => hb b k v (by omega) h2

theorem CSeq.fresh {A : Nat} (hF : FreshAbove m m' A) (hc : CSeq m e n) : CSeq m' e n := by
  have h8 := hc.size
  have h1 : e.a + e.s < A := by
    obtain ⟨o, hoi, -, -, hb, hs, -⟩ := hc.obj
    have := hF.past o (Array.mem_of_getElem? hoi); omega
  exact hc.move (hF.objAt hc.obj) (hF.objUniq hc.obj hc.uniq) (hF.excl h1 hc.excl)
    (hF.byteVal hc.count (by omega)) fun b k v _ h2 hv => hF.byteVal hv (by omega)

end PureVeir.Proof
