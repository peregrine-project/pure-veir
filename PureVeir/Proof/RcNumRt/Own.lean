module

public import PureVeir.Proof.RcNumRt.Code
public import PureVeir.Proof.RcBig.MpnG.Base
public import PureVeir.Proof.RcFree.Num
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# Owned heap objects

`Own m₀ m L`: `m` is `m₀` with new objects (`MpnG.RtAlloc`: the objects of `m₀`, live or freed, and their
bytes are unchanged), and a new object that is live has its index in `L`. Freed new objects are allowed.
This is the invariant of a function of the runtime with counts: `L` lists what it still has to free or to
return.

* `Own.writes`, `alloc_ruleC`, `free_rule`: a store, an allocation, `pg_free` of a new object.
* `Own.trans`: the call of a function with a specification from its own start.
* `Own.enter`, `Own.ret`: the frame of a call.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- The bytes are disjoint from every object, live or freed. -/
abbrev Fresh := PureVeir.Proof.RcBig.MpnG.FreshIn

structure Own (m₀ m : MemoryState) (L : List Nat) : Prop where
  rt : PureVeir.Proof.RcBig.MpnG.RtAlloc m₀ m
  new : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m₀.objects.size ≤ i →
    o.frame = none ∧ (o.live = true → i ∈ L)
  /-- `pg_alloc` gives addresses that are multiples of 8. -/
  mod8 : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m₀.objects.size ≤ i →
    o.base.toNat % 8 = 0

section
variable {m₀ m m₁ m₂ : MemoryState} {L L' : List Nat}

theorem Own.ext (h : Own m₀ m L) : Extends m₀ m := h.rt.ext
theorem Own.heap (h : Own m₀ m L) : HeapInv m := h.rt.heap
theorem Own.grow (h : Own m₀ m L) : Grow m₀ m := h.rt.grow
theorem Own.size (h : Own m₀ m L) : m₀.objects.size ≤ m.objects.size := h.rt.grow.size
theorem Own.depth (h : Own m₀ m L) : m.depth = m₀.depth := h.rt.rt.depth

theorem Own.refl (h : HeapInv m) : Own m m [] :=
  ⟨.refl h, fun i o hi hl => by have := (Array.getElem?_eq_some_iff.mp hi).1; omega,
    fun i o hi hl => by have := (Array.getElem?_eq_some_iff.mp hi).1; omega⟩

theorem Own.sub (h : Own m₀ m L) (hs : ∀ i ∈ L, i ∈ L') : Own m₀ m L' :=
  ⟨h.rt, fun i o hi hl => ⟨(h.new i o hi hl).1, fun h' => hs i ((h.new i o hi hl).2 h')⟩, h.mod8⟩

theorem Own.writes {a len : Nat} (h : Own m₀ m₁ L) (hw : Writes m₁ m₂ a len) (hf : Fresh m₀ a len)
    (hinv : HeapInv m₀) : Own m₀ m₂ L :=
  ⟨h.rt.writes hw hf hinv, fun i o hi hl => h.new i o (by rw [← hw.objects]; exact hi) hl,
    fun i o hi hl => h.mod8 i o (by rw [← hw.objects]; exact hi) hl⟩

theorem Own.trans (h₁ : Own m₀ m₁ L) (h₂ : Own m₁ m₂ L') : Own m₀ m₂ (L ++ L') := by
  refine ⟨h₁.rt.trans h₂.rt, fun i o hi hl => ?_, fun i o hi hl => ?_⟩
  case refine_2 =>
    rcases Nat.lt_or_ge i m₁.objects.size with hlt | hge
    · have h3 := h₂.grow.objs i _ (Array.getElem?_eq_getElem hlt)
      rw [hi] at h3; cases h3
      exact h₁.mod8 i _ (Array.getElem?_eq_getElem hlt) hl
    · exact h₂.mod8 i o hi hge
  rcases Nat.lt_or_ge i m₁.objects.size with hlt | hge
  · have h3 := h₂.grow.objs i _ (Array.getElem?_eq_getElem hlt)
    rw [hi] at h3; cases h3
    have := h₁.new i _ (Array.getElem?_eq_getElem hlt) hl
    exact ⟨this.1, fun h => List.mem_append_left _ (this.2 h)⟩
  · have := h₂.new i o hi hge
    exact ⟨this.1, fun h => List.mem_append_right _ (this.2 h)⟩

/-! ## Frames -/

theorem Own.enter (h : Own m₀ m L) : Own (enter m₀) (enter m) L := by
  have hd := h.depth
  refine ⟨⟨⟨⟨h.ext.objects, h.ext.bytes, h.ext.globalAt, h.ext.globals⟩, h.heap, h.rt.rt.objects,
    h.rt.rt.bytes, by show m.depth + 1 = m₀.depth + 1; rw [hd]⟩,
    ⟨h.grow.objs, h.grow.ord, h.grow.bytes, h.grow.globals⟩⟩, h.new, h.mod8⟩

theorem Own.ret (hn : NLA m₀) (h : Own (Mpn.enter m₀) m L) : Own m₀ (m.popFrame m₀.depth) L := by
  refine ⟨PureVeir.Proof.RcBig.MpnG.rtAlloc_return hn h.rt, fun i o hi hl => ?_, fun i o hi hl => ?_⟩
  case refine_2 =>
    simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨o₁, h1, h2⟩ := hi
    have h3 := h.mod8 i o₁ h1 hl
    have h4 := h.new i o₁ h1 hl
    simp only [h4.1, reduceCtorEq, ite_false] at h2
    subst h2; exact h3
  simp only [MemoryState.popFrame, Array.getElem?_map, Option.map_eq_some_iff] at hi
  obtain ⟨o₁, h1, h2⟩ := hi
  have h3 := h.new i o₁ h1 hl
  simp only [h3.1, reduceCtorEq, ite_false] at h2
  subst h2; exact h3

/-! ## New objects -/

/-- A new object is disjoint from every other object. -/
theorem Own.excl (h : Own m₀ m L) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i) :
    ∀ (j : Nat) (o : MemoryObject), m.objects[j]? = some o → j ≠ i → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := h.grow.excl_new ho hi

theorem Own.uniq (h : Own m₀ m L) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i)
    (hs : 0 < s) : ObjUniq m i a := by
  intro j o hj hb _ _ hp
  apply Classical.byContradiction
  intro hne
  have := h.excl ho hi j o hj hne hp
  omega

/-- The bytes of a new object are fresh. -/
theorem Own.fresh (h : Own m₀ m L) {i a s : Nat} (ho : ObjAt m i a s) (hi : m₀.objects.size ≤ i) :
    Fresh m₀ a s := by
  intro o ho'
  obtain ⟨o', h1, -, -, h2, -⟩ := ho
  have := h.grow.past i o' h1 hi o ho'
  exact .inl (by omega)

theorem objAt_congr {i a s : Nat} (h : ObjAt m i a s) (ho : m₁.objects = m.objects) : ObjAt m₁ i a s := by
  obtain ⟨o, h1, h2⟩ := h; exact ⟨o, by rw [ho]; exact h1, h2⟩

theorem objAt_holds {i a s : Nat} (h : ObjAt m i a s) : HeapHolds m a s := by
  obtain ⟨o, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨o, Array.mem_of_getElem? h1, h2, h3, by omega, by omega, by omega⟩

theorem objAt_idx {i a s : Nat} (h : ObjAt m i a s) : i < m.objects.size := by
  obtain ⟨o, h1, -⟩ := h; exact (Array.getElem?_eq_some_iff.mp h1).1

/-- **`pg_alloc`**: the new object is the last one. -/
theorem alloc_ruleC (hr : Own m₀ m L) (hn : NLA m) {n : Nat} (h : n < 2 ^ 64) :
    OkOrFail (pgAlloc #[argWord n] m) fun r => Own m₀ r.1 (m.objects.size :: L) ∧ NLA r.1 ∧
      Own m r.1 [m.objects.size] ∧ ∃ a, r.2 = #[argPtr a] ∧ a % 8 = 0 ∧ 65536 ≤ a ∧ a + n < 2 ^ 64 ∧
        ObjAt r.1 m.objects.size a n ∧ Fresh m a n ∧ Fresh m₀ a n := by
  have hw : (⟨BitVec.ofNat 64 n⟩ : UInt64).toNat = n := word_toNat h
  have e : pgAlloc #[argWord n] m = (m.alloc ⟨BitVec.ofNat 64 n⟩ none >>= fun r =>
      .ok (r.1, #[RuntimeValue.addr (.val r.2)])) := rfl
  rw [e]
  cases ha : m.alloc ⟨BitVec.ofNat 64 n⟩ none with
  | ub e => exact absurd ha (alloc_ne_ub _ _ _ _)
  | fail e => exact .inl ⟨e, rfl⟩
  | ok r =>
    obtain ⟨m', p⟩ := r
    have hA := allocAt_of_alloc ha
    obtain ⟨h1, h2, ho⟩ := hr.rt.alloc ha
    obtain ⟨h3, h4, -⟩ := (PureVeir.Proof.RcBig.MpnG.RtAlloc.refl hr.heap).alloc ha
    rw [hw] at hA h2 h4 ho
    have hnew : Own m m' [m.objects.size] := by
      have key : ∀ (i : Nat) (o : MemoryObject), m'.objects[i]? = some o → m.objects.size ≤ i →
          (o.frame = none ∧ (o.live = true → i ∈ [m.objects.size])) ∧ o.base.toNat % 8 = 0 := by
        intro i o hi hl
        have h5 := (Array.getElem?_eq_some_iff.mp hi).1
        rw [hA.1] at hi h5
        simp only [Array.size_push] at h5
        obtain rfl : i = m.objects.size := by omega
        simp only [Array.getElem?_push_size, Option.some.injEq] at hi
        subst hi; exact ⟨⟨rfl, fun _ => by simp⟩, hA.2.2.2.1⟩
      exact ⟨h3, fun i o hi hl => (key i o hi hl).1, fun i o hi hl => (key i o hi hl).2⟩
    exact .inr ⟨_, rfl, (hr.trans hnew).sub (fun k hk => by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; exact hk.symm), (allocNone_nla hn ha).1, hnew, p.address.toNat, by
      simp [argPtr, ptrAt_self], hA.2.2.2.1, hA.2.2.2.2, hA.2.1, ho, h4, h2⟩

/-! ## `pg_free` -/

/-- The memory in which the object `i` is dead. -/
def kill (i : Nat) (m : MemoryState) : MemoryState :=
  { m with objects := m.objects.modify i fun o => { o with live := false } }

theorem kill_get (i k : Nat) (m : MemoryState) : (kill i m).objects[k]? =
    if i = k then (m.objects[k]?).map (fun o => { o with live := false }) else m.objects[k]? := by
  simp only [kill, Array.getElem?_modify]

theorem kill_size (i : Nat) (m : MemoryState) : (kill i m).objects.size = m.objects.size := by
  simp [kill]

/-- The objects of `kill i m` are those of `m`, but for their liveness. -/
theorem kill_shape {i k : Nat} {o : MemoryObject} (h : (kill i m).objects[k]? = some o) :
    ∃ o₁, m.objects[k]? = some o₁ ∧ o.base = o₁.base ∧ o.size = o₁.size ∧ o.frame = o₁.frame ∧
      (o.live = true → o₁.live = true ∧ i ≠ k) := by
  rw [kill_get] at h
  split at h
  · obtain ⟨o₁, h1, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨o₁, h1, rfl, rfl, rfl, fun h => by simp at h⟩
  · rename_i hne; exact ⟨o, h, rfl, rfl, rfl, fun h => ⟨h, hne⟩⟩

theorem objAt_kill {i k a s : Nat} (h : ObjAt m k a s) (hne : k ≠ i) : ObjAt (kill i m) k a s := by
  obtain ⟨o, h1, h2⟩ := h
  exact ⟨o, by rw [kill_get, ite_eq_right (fun h => hne h.symm)]; exact h1, h2⟩

theorem kill_heapInv {i : Nat} (h : HeapInv m) : HeapInv (kill i m) := by
  refine ⟨fun s j hs => by rw [kill_size]; exact h.1 s j hs, fun o ho => ?_⟩
  obtain ⟨k, hk, rfl⟩ := Array.getElem_of_mem ho
  obtain ⟨o₁, h1, h2, h3, -⟩ := kill_shape (Array.getElem?_eq_getElem hk)
  rw [h2, h3]; exact h.2 o₁ (Array.mem_of_getElem? h1)

theorem kill_nla {i : Nat} (h : NLA m) : NLA (kill i m) := by
  intro o ho k hk hlt
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ho
  obtain ⟨o₁, h1, -, -, h4, h5⟩ := kill_shape (Array.getElem?_eq_getElem hj)
  have := h o₁ (Array.mem_of_getElem? h1) k (by rw [← h4]; exact hk) hlt
  cases hl : (kill i m).objects[j].live with
  | false => rfl
  | true => rw [(h5 hl).1] at this; exact this

theorem kill_globalAt (i : Nat) (m : MemoryState) (p : Pointer) :
    (kill i m).globalAt? p = m.globalAt? p := by
  refine globalAt?_of_bases (m := m) (m' := kill i m) rfl (fun s' j _ => ?_) p
  unfold kill
  simp only [Array.getElem?_modify]
  cases m.objects[j]? with
  | none => simp
  | some o => by_cases h : i = j <;> simp [h]

theorem Own.kill {i : Nat} (h : Own m₀ m L) (hi : m₀.objects.size ≤ i)
    (hL : ∀ k ∈ L, k = i ∨ k ∈ L') : Own m₀ (kill i m) L' := by
  have hobj : ∀ (k : Nat) (o : MemoryObject), m₀.objects[k]? = some o →
      (Cnt.kill i m).objects[k]? = some o := fun k o hk => by
    have := (Array.getElem?_eq_some_iff.mp hk).1
    rw [kill_get, ite_eq_right (by omega)]; exact h.grow.objs k o hk
  refine ⟨⟨⟨⟨fun k o hk _ => hobj k o hk, h.ext.bytes, fun p s hp => ?_, h.ext.globals⟩,
    kill_heapInv h.heap, hobj, h.rt.rt.bytes, h.depth⟩,
    ⟨hobj, fun j o' hj hle k o hkj hk => ?_, h.grow.bytes, h.grow.globals⟩⟩, fun k o hk hl => ?_, fun k o hk hl => by
      obtain ⟨o₁, h1, h2, -⟩ := kill_shape hk
      rw [h2]; exact h.mod8 k o₁ h1 hl⟩
  · rw [kill_globalAt]; exact h.ext.globalAt p s hp
  · obtain ⟨o₁, h1, h2, h3, -⟩ := kill_shape hj
    obtain ⟨o₂, h4, h5, h6, -⟩ := kill_shape hk
    rw [h2, h5, h6]; exact h.grow.ord j o₁ h1 hle k o₂ hkj h4
  · obtain ⟨o₁, h1, -, -, h4, h5⟩ := kill_shape hk
    have := h.new k o₁ h1 hl
    exact ⟨h4.trans this.1, fun hlv => (hL k (this.2 (h5 hlv).1)).resolve_left fun h => (h5 hlv).2 h.symm⟩

/-- **`pg_free` of a new object.** -/
theorem free_rule (h : Own m₀ m L) (hn : NLA m) {i a s : Nat} (ho : ObjAt m i a s)
    (hi : m₀.objects.size ≤ i) (hs : 0 < s) (hL : ∀ k ∈ L, k = i ∨ k ∈ L') :
    OkOrFail (pgFreeModel #[argPtr a] m) fun r => r = (kill i m, #[argPtr a]) ∧ Own m₀ (kill i m) L' ∧
      NLA (kill i m) :=
  .inr ⟨_, pgFree_at ho hs (h.uniq ho hi hs), rfl, h.kill hi hL, kill_nla hn⟩

end

end PureVeir.Proof.Mpn.Cnt
