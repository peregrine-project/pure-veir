module

public import PureVeir.WeakForm.Persist
public import PureVeir.Proof.EmitReal.Models
import all Veir.Interpreter.Memory

/-!
# The footprint of a value

`Extends` excludes each client that writes to a heap object that was there when `main` returned, or frees one. `main_apply` asks only
that the closure still represents `f`. Here is what a client has to keep for this.

* `Reach m a b`: the address `b` is `a`, or a word that is stored in an object that `a` reaches, behind the reached address.
  `Footprint m a i`: the live heap object `i` holds a reached address. This does not depend on the value. It can be larger than the
  value needs, since the bytes of a scalar field count as an address.
* `KeepsOn S m m'`: the objects `S` of `m` are the same in `m'`, with the same bytes, and the symbols are the same. The
  other objects can be written to or freed.
* `RObj_keepsOn`: a representation is kept if its footprint is kept.

Limits: no number objects (`R.nat = NatRep.none`, as in the route without counts), and scalar fields inside their objects (`XVal`).
-/

@[expose] public section

namespace PureVeir.WeakForm

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- What the word `a` reaches in `m`. -/
inductive Reach (m : MemoryState) (a : Nat) : Nat → Prop
  | root : Reach m a a
  | step {b c n q : Nat} : Reach m a b → HeapHolds m b n → b ≤ c → c + 8 ≤ b + n → PtrAt m c q → Reach m a q

/-- The live heap object `i`, which ends below `2^64`, holds the address `b`. -/
def InObj (m : MemoryState) (i b : Nat) : Prop :=
  ∃ o : MemoryObject, m.objects[i]? = some o ∧ o.live = true ∧ o.frame = none ∧ o.base.toNat ≤ b ∧
    b < o.base.toNat + o.size ∧ o.base.toNat + o.size < 2 ^ 64

/-- The objects that the word `a` reaches. -/
def Footprint (m : MemoryState) (a i : Nat) : Prop := ∃ b, Reach m a b ∧ InObj m i b

/-- `m'` has the heap objects `S` of `m`, with the same bytes, and the symbols of `m`. -/
structure KeepsOn (S : Nat → Prop) (m m' : MemoryState) : Prop where
  objects : ∀ (i : Nat) (o : MemoryObject), S i → m.objects[i]? = some o → o.frame = none → m'.objects[i]? = some o
  bytes : ∀ (i b : Nat), S i → InObj m i b → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  globalAt : ∀ (p : Pointer) (s : ByteArray), m.globalAt? p = some s → m'.globalAt? p = some s
  globals : m'.globals = m.globals

/-- An extension keeps all objects. -/
theorem KeepsOn.of_extends {m m' : MemoryState} (h : Extends m m') (S : Nat → Prop) : KeepsOn S m m' :=
  ⟨fun i o _ => h.objects i o, fun _ b _ ⟨o, h1, h2, h3, h4, h5, h6⟩ =>
    h.bytes b ⟨o, Array.mem_of_getElem? h1, h2, h3, h4, by omega, h6⟩, h.globalAt, h.globals⟩

/-- **A free of an object outside `S`** keeps `S`. -/
theorem KeepsOn.free {S : Nat → Prop} (m : MemoryState) {i : Nat} (hi : ¬ S i) :
    KeepsOn S m { m with objects := m.objects.modify i fun o => { o with live := false } } where
  objects j o hj ho _ := by
    have : i ≠ j := fun h => hi (h ▸ hj)
    simp [Array.getElem?_modify, this, ho]
  bytes _ _ _ _ := rfl
  globalAt p s hp := by
    rw [← hp]
    refine globalAt?_of_bases (m := m)
      (m' := { m with objects := m.objects.modify i fun o => { o with live := false } }) rfl (fun s j _ => ?_) p
    simp only [Array.getElem?_modify]
    split
    · cases m.objects[j]? <;> rfl
    · rfl
  globals := rfl

/-- **Stores outside `S`** keep `S`. -/
theorem KeepsOn.write {S : Nat → Prop} {m m' : MemoryState} (ho : m'.objects = m.objects) (hg : m'.globals = m.globals)
    (hb : ∀ i b, S i → InObj m i b → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) : KeepsOn S m m' where
  objects i o _ h _ := by rw [ho]; exact h
  bytes := hb
  globalAt p s hp := by rw [← hp]; exact globalAt?_of_bases hg (fun s j _ => by rw [ho]) p
  globals := hg

open Classical in
/-- The memory `m` where only the objects `S` are heap objects. -/
noncomputable def onlyM (S : Nat → Prop) (m : MemoryState) : MemoryState :=
  { m with objects := m.objects.mapIdx fun i o => if S i then o else { o with frame := some 0 } }

section
variable {S : Nat → Prop} {m m' : MemoryState}

theorem onlyM_get {i : Nat} {o : MemoryObject} (h : (onlyM S m).objects[i]? = some o) (hf : o.frame = none) :
    S i ∧ m.objects[i]? = some o := by
  simp only [onlyM, Array.getElem?_mapIdx, Option.map_eq_some_iff] at h
  obtain ⟨o', h1, h2⟩ := h
  split at h2
  · subst h2; exact ⟨by assumption, h1⟩
  · subst h2; cases hf

theorem onlyM_of {i : Nat} {o : MemoryObject} (hs : S i) (h : m.objects[i]? = some o) :
    (onlyM S m).objects[i]? = some o := by
  simp [onlyM, h, hs]

theorem onlyM_globalAt (p : Pointer) : (onlyM S m).globalAt? p = m.globalAt? p := by
  refine globalAt?_of_bases (m' := onlyM S m) (m := m) rfl (fun s i _ => ?_) p
  simp only [onlyM, Array.getElem?_mapIdx, Option.map_map]
  cases m.objects[i]? with
  | none => rfl
  | some o => simp only [Option.map_some, Function.comp]; split <;> rfl

theorem extends_onlyM (h : KeepsOn S m m') : Extends (onlyM S m) m' where
  objects i o hi hf := let ⟨h1, h2⟩ := onlyM_get hi hf; h.objects i o h1 h2 hf
  bytes a ha := by
    obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := ha
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
    obtain ⟨hs, hi⟩ := onlyM_get hi h2
    exact h.bytes i a hs ⟨o, hi, h1, h2, h3, by omega, h5⟩
  globalAt p s hp := h.globalAt p s (by rw [← hp, onlyM_globalAt])
  globals := h.globals

/-- What an object of `S` holds, it holds in the restricted memory. -/
theorem holds_only {b n : Nat} (hn : 0 < n) (hS : ∀ i, InObj m i b → S i) (h : HeapHolds m b n) : HeapHolds (onlyM S m) b n := by
  obtain ⟨o, ho, h1, h2, h3, h4, h5⟩ := h
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
  exact ⟨o, Array.mem_of_getElem? (onlyM_of (hS i ⟨o, hi, h1, h2, h3, by omega, h5⟩) hi), h1, h2, h3, h4, h5⟩

theorem scalar_only {b n c k w : Nat} (hh : HeapHolds (onlyM S m) b n) (h1 : b ≤ c) (h2 : c + k ≤ b + n) (h : ScalarAt m c k w) :
    ScalarAt (onlyM S m) c k w :=
  ⟨h.1, hh.sub h1 (by simpa using h2), h.2.2⟩

theorem Reach.trans {a b c : Nat} (h : Reach m a b) (h' : Reach m b c) : Reach m a c := by
  induction h' with
  | root => exact h
  | step _ h1 h2 h3 h4 ih => exact ih.step h1 h2 h3 h4
end

section
variable {S : Nat → Prop} {m m' : MemoryState} {R : RtCtx}

mutual
/-- A value is represented in the restriction to its footprint. -/
theorem RObj_only [NoKinds R] (hN : R.nat = NatRep.none) : ∀ (v : IVal) (a : Nat), (∀ b, Reach m a b → ∀ i, InObj m i b → S i) →
    XVal R v → RObj R m v a → RObj R (onlyM S m) v a
  | .erased, _, _, _, h => h
  | .num _, _, _, _, h => by
    rw [RObj, hN] at h ⊢
    exact h.imp id fun h => h.2.elim
  | .str _, _, _, _, h => h
  | .ctor i os sc, a, hS, hx, h => by
    rw [RObj_ctorN] at h ⊢
    rw [XVal] at hx
    refine h.imp id fun ⟨h1, h2, h3, h4, h5, h6⟩ => ?_
    have hh := holds_only (S := S) (by unfold ctorBytes; omega) (hS a .root) h2
    refine ⟨⟨h1.1, h1.2.1, scalar_only hh (Nat.le_refl _) (by unfold ctorBytes; omega) h1.2.2.1, h1.2.2.2⟩, hh, h3, ?_,
      fun key v hk => scalar_only hh (Nat.le_add_right _ _) ?_ (h5 key v hk), h6⟩
    · exact RFields_only hN os _ hS h2 hh (Nat.le_add_right _ _) (by unfold ctorBytes ctorObjOff; omega) hx.2 h4
    · have := hx.1 key v hk; omega
  | .pap f us, a, hS, hx, h => by
    rw [RObj] at h ⊢
    rw [XVal] at hx
    obtain ⟨⟨h1, ⟨fp, h2, h3⟩, h4, h5, h6⟩, h7, h8⟩ := h
    have hh := holds_only (S := S) (by unfold cloObjOff; omega) (hS a .root) h6
    refine ⟨⟨⟨h1.1, h1.2.1, scalar_only hh (Nat.le_refl _) (by unfold cloObjOff; omega) h1.2.2.1, h1.2.2.2⟩,
      ⟨fp, scalar_only hh (Nat.le_add_right _ _) (by unfold cloObjOff cloFunOff; omega) h2, by rw [onlyM_globalAt]; exact h3⟩,
      scalar_only hh (Nat.le_add_right _ _) (by unfold cloObjOff cloArityOff; omega) h4,
      scalar_only hh (Nat.le_add_right _ _) (by unfold cloObjOff cloNumFixedOff; omega) h5, hh⟩, ?_, h8⟩
    exact RFields_only hN us _ hS h6 hh (Nat.le_add_right _ _) (by unfold cloObjOff; omega) hx h7
  | .jp .., _, _, _, h => h

theorem RFields_only [NoKinds R] (hN : R.nat = NatRep.none) : ∀ (vs : List IVal) (c : Nat) {a n : Nat},
    (∀ b, Reach m a b → ∀ i, InObj m i b → S i) → HeapHolds m a n → HeapHolds (onlyM S m) a n → a ≤ c →
    c + 8 * vs.length ≤ a + n → XVals R vs → RFields R m vs c → RFields R (onlyM S m) vs c
  | [], _, _, _, _, _, _, _, _, _, h => h
  | v :: vs, c, a, n, hS, h0, hh, h1, h2, hx, h => by
    simp only [List.length_cons] at h2
    rw [XVals] at hx
    rw [RFields] at h ⊢
    obtain ⟨⟨q, hq, hr⟩, hs⟩ := h
    refine ⟨⟨q, scalar_only hh h1 (by omega) hq, RObj_only hN v q (fun b hb => hS b ?_) hx.1 hr⟩,
      RFields_only hN vs (c + 8) hS h0 hh (by omega) (by omega) hx.2 hs⟩
    exact (Reach.root.step h0 h1 (by omega) hq).trans hb
end

/-- **The footprint lemma**: a representation is kept by each step that keeps the objects that it reaches. So a client can write
    to the other objects and free them. -/
theorem RObj_keepsOn [NoKinds R] (hN : R.nat = NatRep.none) {v : IVal} {a : Nat} (hx : XVal R v) (hk : KeepsOn (Footprint m a) m m')
    (h : RObj R m v a) : RObj R m' v a :=
  RObj_mono_ext (extends_onlyM hk) _ _ (RObj_only hN v a (fun b hb _ hi => ⟨b, hb, hi⟩) hx h)
end

end PureVeir.WeakForm
