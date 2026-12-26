module

public import PureVeir.Proof.InlineDec.Basic
import all Veir.Interpreter.Memory

/-!
# Memories that differ in the frame numbers

A run with loops has fewer frames than the run with calls. `rf d F m` is the memory `m` with the depth `d` and
the frame `F i` for the object `i`: loads, stores, copies and the symbols do not see the difference.

`MR φ m₁ m₂`: `m₂` is `rf _ _ m₁`, the depth and the frame of every live object are mapped by `φ`, and no live
object of `m₁` belongs to a frame above the depth.

`Ref R x y`: the run `x` fails, or the run `y` has undefined behaviour, or both return results related by `R`.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-! ## Outcomes -/

/-- `x` fails, or `y` is undefined behaviour, or both return, with results related by `R`. -/
def Ref {α β : Type} (R : α → β → Prop) (x : Interp α) (y : Interp β) : Prop :=
  (∃ e, x = .fail e) ∨ (∃ e, y = .ub e) ∨ ∃ a b, x = .ok a ∧ y = .ok b ∧ R a b

variable {α β γ δ : Type}

theorem Ref.fail {R : α → β → Prop} {e : Option OperationPtr} {y : Interp β} : Ref R (.fail e) y := .inl ⟨e, rfl⟩

theorem Ref.ub {R : α → β → Prop} {x : Interp α} {e : Option OperationPtr} : Ref R x (.ub e) := .inr (.inl ⟨e, rfl⟩)

theorem Ref.ok {R : α → β → Prop} {a : α} {b : β} (h : R a b) : Ref R (.ok a) (.ok b) :=
  .inr (.inr ⟨a, b, rfl, rfl, h⟩)

theorem Ref.bind {R : α → β → Prop} {S : γ → δ → Prop} {x : Interp α} {y : Interp β} {f : α → Interp γ}
    {g : β → Interp δ} (h : Ref R x y) (hf : ∀ a b, R a b → Ref S (f a) (g b)) : Ref S (x >>= f) (y >>= g) := by
  rcases h with ⟨e, rfl⟩ | ⟨e, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .fail
  · exact .ub
  · exact hf a b h

theorem Ref.mono {R S : α → β → Prop} {x : Interp α} {y : Interp β} (h : Ref R x y) (hf : ∀ a b, R a b → S a b) :
    Ref S x y := by
  rcases h with h | h | ⟨a, b, h1, h2, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨a, b, h1, h2, hf a b h⟩)

theorem Ref.trans {ε : Type} {R : α → β → Prop} {S : β → ε → Prop} {Q : α → ε → Prop} {x : Interp α}
    {y : Interp β} {z : Interp ε} (h : Ref R x y) (h' : Ref S y z) (hq : ∀ a b c, R a b → S b c → Q a c) :
    Ref Q x z := by
  rcases h with h | ⟨e, rfl⟩ | ⟨a, b, rfl, rfl, h⟩
  · exact .inl h
  · rcases h' with ⟨_, h'⟩ | h' | ⟨_, _, h', -⟩
    · cases h'
    · exact .inr (.inl h')
    · cases h'
  · rcases h' with ⟨_, h'⟩ | h' | ⟨b', c, h1, rfl, h'⟩
    · cases h'
    · exact .inr (.inl h')
    · cases h1; exact .ok (hq a b c h h')

/-- The same outcome, with a mapped result. -/
theorem Ref.of_map {R : α → β → Prop} {x : Interp α} {g : α → β} (h : ∀ a, x = .ok a → R a (g a)) :
    Ref R x (x.map g) := by
  cases x with
  | ok a => exact .ok (h a rfl)
  | fail e => exact .fail
  | ub e => exact .ub

/-! ## Memories with other frame numbers -/

/-- The object `o` with the frame `f`. -/
def reO (f : Option Nat) (o : MemoryObject) : MemoryObject := { o with frame := f }

/-- `m` with the depth `d` and the frame `F i` for the object `i`. -/
def rf (d : Nat) (F : Nat → Option Nat) (m : MemoryState) : MemoryState :=
  { m with depth := d, objects := m.objects.mapIdx fun i o => reO (F i) o }

variable {d : Nat} {F : Nat → Option Nat} {m : MemoryState}

theorem rf_get (i : Nat) : (rf d F m).objects[i]? = m.objects[i]?.map (reO (F i)) := by
  simp [rf]

theorem rf_size : (rf d F m).objects.size = m.objects.size := by simp [rf]

theorem rf_any (p : MemoryObject → Bool) (h : ∀ f o, p (reO f o) = p o) :
    (rf d F m).objects.any p = m.objects.any p := by
  rw [Bool.eq_iff_iff, Array.any_eq_true', Array.any_eq_true']
  constructor
  · rintro ⟨o, ho, hp⟩
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
    rw [rf_get] at hi
    obtain ⟨o', h1, rfl⟩ := Option.map_eq_some_iff.1 hi
    exact ⟨o', Array.mem_of_getElem? h1, by rw [← h (F i)]; exact hp⟩
  · rintro ⟨o, ho, hp⟩
    obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
    exact ⟨reO (F i) o, Array.mem_of_getElem? (i := i) (by rw [rf_get, hi]; rfl), by rw [h]; exact hp⟩

theorem rf_checkAccess (p : Pointer) (n : UInt64) : (rf d F m).checkAccess p n = m.checkAccess p n := by
  unfold MemoryState.checkAccess
  rw [rf_any _ fun _ _ => rfl]

theorem rf_load (p : Pointer) (n : UInt64) : (rf d F m).load p n = m.load p n := by
  unfold MemoryState.load; rw [rf_checkAccess]; rfl

theorem rf_loadPoison (p : Pointer) (n : UInt64) : (rf d F m).loadPoison p n = m.loadPoison p n := by
  unfold MemoryState.loadPoison; rw [rf_checkAccess]; rfl

theorem rf_llvmLoad (p : Pointer) (t : TypeAttr) : (rf d F m).llvmLoad p t = m.llvmLoad p t := by
  unfold MemoryState.llvmLoad MemoryState.intLoad MemoryState.hasPoison MemoryState.loadByte
  simp only [rf_load, rf_loadPoison]
  rfl

theorem rf_store (p : Pointer) (val poison : ByteArray) (h : poison.size = val.size) :
    (rf d F m).store p val poison h = (m.store p val poison h).map (rf d F) := by
  rw [MemoryState.store_eq, MemoryState.store_eq, rf_checkAccess]
  cases m.checkAccess p val.size.toUInt64 <;> rfl

theorem rf_storeInt {n : Nat} (m : MemoryState) (p : Pointer) (v : LLVM.Int n) :
    (rf d F m).storeInt p v = (m.storeInt p v).map (rf d F) := by
  cases v <;> simp only [MemoryState.storeInt, MemoryState.empoison, MemoryState.storeBits] <;>
    apply rf_store

theorem rf_llvmStore (p : Pointer) (v : RuntimeValue) :
    (rf d F m).llvmStore p v = (m.llvmStore p v).map (rf d F) := by
  unfold MemoryState.llvmStore
  split
  · rfl
  · split
    · apply rf_storeInt
    · apply rf_store
    · apply rf_store
    · apply rf_store
    · split
      · rfl
      · rw [← Array.foldlM_toList, ← Array.foldlM_toList]
        exact foldlM_map (rf d F) (fun b a => rf_storeInt b _ _) _ m
    · rfl

theorem rf_copyLoop (dst src : Pointer) : ∀ (l : List Nat) (m : MemoryState),
    copyLoop dst src l (rf d F m) = (copyLoop dst src l m).map (rf d F)
  | [], m => rfl
  | i :: is, m => by
    simp only [copyLoop, rf_llvmLoad]
    cases m.llvmLoad (src.addBytes i) byte8Type with
    | fail e => rfl
    | ub e => rfl
    | ok v =>
      show ((rf d F m).llvmStore _ _ >>= _) = Interp.map _ (m.llvmStore _ _ >>= _)
      rw [rf_llvmStore]
      cases m.llvmStore (dst.addBytes i) v with
      | fail e => rfl
      | ub e => rfl
      | ok m1 => exact rf_copyLoop dst src is m1

theorem rf_memcpy (dst src : Pointer) (n : Nat) :
    (rf d F m).memcpy dst src n = (m.memcpy dst src n).map (rf d F) := by
  by_cases hov : dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + n ∧
      src.address.toNat < dst.address.toNat + n
  · unfold MemoryState.memcpy
    simp [hov]
  · rw [memcpy_eq _ dst src n hov, memcpy_eq _ dst src n hov, rf_copyLoop]

theorem rf_nextBase : (rf d F m).nextBase = m.nextBase := by
  have h : ∀ (l : List MemoryObject) (k a : Nat),
      ((l.mapIdx fun i o => reO (F (i + k)) o).foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) a) =
        l.foldl (fun past obj => max past (obj.base.toNat + obj.size + 1)) a := by
    intro l
    induction l with
    | nil => intro k a; rfl
    | cons o l ih =>
      intro k a
      rw [List.mapIdx_cons, List.foldl_cons, List.foldl_cons]
      have := ih (k + 1) (max a (o.base.toNat + o.size + 1))
      simpa only [Nat.add_assoc, Nat.add_comm 1 k, reO] using this
  unfold MemoryState.nextBase
  have h' := h m.objects.toList 0 MemoryState.arenaSize.toNat
  simp only [← Array.foldl_toList, rf, Array.toList_mapIdx]
  simp only [Nat.add_zero] at h'
  rw [h']

theorem rf_push (f : Option Nat) (o : MemoryObject) (m : MemoryState) :
    rf d (fun i => if i = m.objects.size then f else F i) { m with objects := m.objects.push o } =
      { rf d F m with objects := (rf d F m).objects.push (reO f o) } := by
  simp only [rf, MemoryState.mk.injEq, true_and, and_true]
  apply Array.ext_getElem?
  intro i
  simp only [Array.getElem?_mapIdx, Array.getElem?_push, Array.size_mapIdx]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h]

theorem rf_globalAt (p : Pointer) : (rf d F m).globalAt? p = m.globalAt? p := by
  refine globalAt?_of_bases (m := m) (m' := rf d F m) rfl (fun s i _ => ?_) p
  simp only [rf_get, Option.map_map]
  rfl

theorem rf_pointerToGlobal (s : ByteArray) : (rf d F m).pointerToGlobal s = m.pointerToGlobal s := by
  unfold MemoryState.pointerToGlobal
  show (m.globals[s]? >>= fun i => (rf d F m).objects[i]? >>= fun obj => _) = _
  cases m.globals[s]? with
  | none => rfl
  | some i =>
    show ((rf d F m).objects[i]? >>= _) = (m.objects[i]? >>= _)
    rw [rf_get]
    cases m.objects[i]? <;> rfl

theorem rf_castSem (op : String) (a b : MTy) (v : RuntimeValue) :
    castSem (rf d F m) op a b v = castSem m op a b v := by
  unfold castSem; rfl

/-! ## The same bytes -/

/-- The memories have the same byte at every address, and the other fields are equal. The maps of the bytes may
    differ: one can hold a byte that the other gives by default. The contracts of the number kernels fix bytes. -/
structure BE (m m' : MemoryState) : Prop where
  bytes : ∀ a, m'.byte a = m.byte a
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  heapLimit : m'.heapLimit = m.heapLimit
  depth : m'.depth = m.depth

theorem BE.refl (m : MemoryState) : BE m m := ⟨fun _ => rfl, rfl, rfl, rfl, rfl⟩

variable {m' : MemoryState}

theorem BE.checkAccess (h : BE m m') (p : Pointer) (n : UInt64) : m'.checkAccess p n = m.checkAccess p n := by
  unfold MemoryState.checkAccess; rw [h.objects]

theorem BE.load (h : BE m m') (p : Pointer) (n : UInt64) : m'.load p n = m.load p n := by
  unfold MemoryState.load; simp only [h.checkAccess, h.bytes]

theorem BE.loadPoison (h : BE m m') (p : Pointer) (n : UInt64) : m'.loadPoison p n = m.loadPoison p n := by
  unfold MemoryState.loadPoison; simp only [h.checkAccess, h.bytes]

theorem BE.llvmLoad (h : BE m m') (p : Pointer) (t : TypeAttr) : m'.llvmLoad p t = m.llvmLoad p t := by
  unfold MemoryState.llvmLoad MemoryState.intLoad MemoryState.hasPoison MemoryState.loadByte
  simp only [h.load, h.loadPoison]
  rfl

theorem writeBytes_be {b b' : Std.ExtHashMap UInt64 MemoryByte} (a : UInt64) (val poison : ByteArray)
    (h : ∀ x, b'.getD x .poisoned = b.getD x .poisoned) (x : UInt64) :
    (MemoryState.writeBytes b' a val poison).getD x .poisoned =
      (MemoryState.writeBytes b a val poison).getD x .poisoned := by
  unfold MemoryState.writeBytes
  generalize List.range val.size = l
  induction l generalizing b b' with
  | nil => exact h x
  | cons i l ih =>
    rw [List.foldl_cons, List.foldl_cons]
    refine ih fun y => ?_
    rw [Std.ExtHashMap.getD_insert, Std.ExtHashMap.getD_insert, h y]

theorem BE.store (h : BE m m') (p : Pointer) (val poison : ByteArray) (hp : poison.size = val.size) :
    Ref BE (m.store p val poison hp) (m'.store p val poison hp) := by
  rw [MemoryState.store_eq, MemoryState.store_eq, h.checkAccess]
  cases m.checkAccess p val.size.toUInt64 with
  | ok _ => exact .ok ⟨writeBytes_be _ _ _ h.bytes, h.objects, h.globals, h.heapLimit, h.depth⟩
  | fail _ => exact .fail
  | ub _ => exact .ub

theorem BE.storeInt {n : Nat} (h : BE m m') (p : Pointer) (v : LLVM.Int n) :
    Ref BE (m.storeInt p v) (m'.storeInt p v) := by
  cases v <;> simp only [MemoryState.storeInt, MemoryState.empoison, MemoryState.storeBits] <;>
    apply h.store

/-- Loops with related steps are related. -/
theorem Ref.foldlM {ι : Type} {R : α → β → Prop} {f : α → ι → Interp α} {g : β → ι → Interp β}
    (hf : ∀ a b i, R a b → Ref R (f a i) (g b i)) :
    ∀ (l : List ι) {a : α} {b : β}, R a b → Ref R (l.foldlM f a) (l.foldlM g b)
  | [], _, _, h => .ok h
  | i :: l, a, b, h => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact Ref.bind (hf a b i h) fun _ _ h' => Ref.foldlM hf l h'

theorem BE.llvmStore (h : BE m m') (p : Pointer) (v : RuntimeValue) :
    Ref BE (m.llvmStore p v) (m'.llvmStore p v) := by
  unfold MemoryState.llvmStore
  split
  · exact .ub
  · split
    · apply h.storeInt
    · apply h.store
    · apply h.store
    · apply h.store
    · split
      · exact .fail
      · rw [← Array.foldlM_toList, ← Array.foldlM_toList]
        refine Ref.foldlM (R := BE) (fun a b i hab => ?_) _ h
        exact BE.storeInt hab _ _
    · exact .fail

theorem BE.copyLoop (dst src : Pointer) : ∀ (l : List Nat) {m m' : MemoryState}, BE m m' →
    Ref BE (copyLoop dst src l m) (PureVeir.Proof.copyLoop dst src l m')
  | [], _, _, h => .ok h
  | i :: is, m, m', h => by
    simp only [PureVeir.Proof.copyLoop, h.llvmLoad]
    cases m.llvmLoad (src.addBytes i) byte8Type with
    | fail e => exact .fail
    | ub e => exact .ub
    | ok v =>
      show Ref BE (m.llvmStore _ v >>= _) (m'.llvmStore _ v >>= _)
      exact Ref.bind (h.llvmStore _ v) fun a b hab => BE.copyLoop dst src is hab

theorem BE.memcpy (h : BE m m') (dst src : Pointer) (n : Nat) :
    Ref BE (m.memcpy dst src n) (m'.memcpy dst src n) := by
  by_cases hov : dst.address.toNat ≠ src.address.toNat ∧ dst.address.toNat < src.address.toNat + n ∧
      src.address.toNat < dst.address.toNat + n
  · unfold MemoryState.memcpy
    simp only [hov, and_self, ne_eq, not_false_eq_true, if_true]
    first | exact .ub | exact .fail
  · rw [memcpy_eq _ dst src n hov, memcpy_eq _ dst src n hov]; exact BE.copyLoop dst src _ h

theorem BE.nextBase (h : BE m m') : m'.nextBase = m.nextBase := by
  unfold MemoryState.nextBase; rw [h.objects]

theorem BE.globalAt (h : BE m m') (p : Pointer) : m'.globalAt? p = m.globalAt? p := by
  unfold MemoryState.globalAt? MemoryState.pointerToGlobal; rw [h.objects, h.globals]

theorem BE.pointerToGlobal (h : BE m m') (s : ByteArray) : m'.pointerToGlobal s = m.pointerToGlobal s := by
  unfold MemoryState.pointerToGlobal; rw [h.objects, h.globals]

/-! ## The relation -/

/-- Strictly monotone. -/
def SMono (φ : Nat → Nat) : Prop := ∀ a b, a < b → φ a < φ b

theorem SMono.inj {φ : Nat → Nat} (h : SMono φ) {a b : Nat} (he : φ a = φ b) : a = b := by
  rcases Nat.lt_trichotomy a b with h1 | h1 | h1
  · have := h _ _ h1; omega
  · exact h1
  · have := h _ _ h1; omega

/-- **The memories agree up to the frame numbers**, which `φ` maps for the live objects. -/
structure MR (φ : Nat → Nat) (m₁ m₂ : MemoryState) : Prop where
  ex : ∃ F, BE (rf (φ m₁.depth) F m₁) m₂ ∧
    ∀ i o, m₁.objects[i]? = some o → o.live = true → F i = o.frame.map φ
  nla : NLA m₁

/-- A live object of a frame up to `j` of `m'` is one of `m`. -/
def KL (j : Nat) (m m' : MemoryState) : Prop :=
  ∀ (i : Nat) (o' : MemoryObject), m'.objects[i]? = some o' → o'.live = true → ∀ k, o'.frame = some k → k ≤ j →
    ∃ o : MemoryObject, m.objects[i]? = some o ∧ o.live = true ∧ o.frame = some k

theorem KL.refl {j : Nat} {m : MemoryState} : KL j m m := fun _ o h1 h2 _ h3 _ => ⟨o, h1, h2, h3⟩

theorem KL.trans {j : Nat} {m₁ m₂ m₃ : MemoryState} (h : KL j m₁ m₂) (h' : KL j m₂ m₃) : KL j m₁ m₃ := by
  intro i o h1 h2 k h3 h4
  obtain ⟨o', a1, a2, a3⟩ := h' i o h1 h2 k h3 h4
  exact h i o' a1 a2 k a3 h4

theorem KL.le {i j : Nat} {m m' : MemoryState} (h : KL j m m') (hi : i ≤ j) : KL i m m' :=
  fun a o h1 h2 k h3 h4 => h a o h1 h2 k h3 (Nat.le_trans h4 hi)

theorem KL.of_objects {j : Nat} {m m' : MemoryState} (h : m'.objects = m.objects) : KL j m m' := by
  intro i o h1 h2 k h3 _
  rw [h] at h1
  exact ⟨o, h1, h2, h3⟩

variable {φ : Nat → Nat} {m₁ m₂ : MemoryState}

theorem MR.start (h : NLA m) : MR id m m := by
  refine ⟨⟨fun i => (m.objects[i]?).bind (·.frame), ?_, fun i o h1 _ => by simp [h1]⟩, h⟩
  have : m.objects.mapIdx (fun i o => reO ((m.objects[i]?).bind (·.frame)) o) = m.objects := by
    apply Array.ext_getElem?
    intro i
    rw [Array.getElem?_mapIdx]
    cases h : m.objects[i]? with
    | none => rfl
    | some o => simp [reO, h]
  simp only [rf, id, this]
  exact .refl m

theorem MR.depth (h : MR φ m₁ m₂) : m₂.depth = φ m₁.depth := by
  obtain ⟨F, hb, -⟩ := h.ex; exact hb.depth

theorem MR.congr {ψ : Nat → Nat} (h : MR φ m₁ m₂) (he : ∀ k, k ≤ m₁.depth → φ k = ψ k) : MR ψ m₁ m₂ := by
  obtain ⟨F, h1, h2⟩ := h.ex
  refine ⟨⟨F, by rw [← he _ (Nat.le_refl _)]; exact h1, fun i o h3 h4 => ?_⟩, h.nla⟩
  rw [h2 i o h3 h4]
  cases hf : o.frame with
  | none => rfl
  | some k =>
    have hk : k ≤ m₁.depth := by
      rcases Nat.lt_or_ge m₁.depth k with h5 | h5
      · have := h.nla o (Array.mem_of_getElem? h3) k hf h5
        rw [h4] at this; cases this
      · exact h5
    simp [he k hk]

/-- A change of the bytes. -/
theorem MR.bytes {F : Nat → Option Nat} (h2 : ∀ i o, m₁.objects[i]? = some o → o.live = true → F i = o.frame.map φ)
    (hn : NLA m₁) {m' : MemoryState} (ho : m'.objects = m₁.objects) (hd : m'.depth = m₁.depth) :
    MR φ m' (rf (φ m₁.depth) F m') :=
  ⟨⟨F, by rw [hd]; exact .refl _, fun i o h3 h4 => h2 i o (ho ▸ h3) h4⟩, hn.of_objects ho hd⟩

/-- The second memory up to its map of the bytes. -/
theorem MR.be {m₃ : MemoryState} (h : MR φ m₁ m₂) (hb : BE m₂ m₃) : MR φ m₁ m₃ := by
  obtain ⟨F, h1, h2⟩ := h.ex
  exact ⟨⟨F, ⟨fun a => (hb.bytes a).trans (h1.bytes a), hb.objects.trans h1.objects, hb.globals.trans h1.globals,
    hb.heapLimit.trans h1.heapLimit, hb.depth.trans h1.depth⟩, h2⟩, h.nla⟩

/-- What a step of the first run leaves: the relation, the depth, no new live object of a frame up to `j`. -/
structure Res (φ : Nat → Nat) (j : Nat) (m r₁ r₂ : MemoryState) : Prop where
  mr : MR φ r₁ r₂
  dep : r₁.depth = m.depth
  kl : KL j m r₁

theorem MR.res {j : Nat} (h : MR φ m₁ m₂) : Res φ j m₁ m₁ m₂ := ⟨h, rfl, .refl⟩

theorem Res.trans {j : Nat} {m a b c d : MemoryState} (h : Res φ j m a b) (h' : Res φ j a c d) : Res φ j m c d :=
  ⟨h'.mr, h'.dep.trans h.dep, h.kl.trans h'.kl⟩

theorem MR.load (h : MR φ m₁ m₂) (p : Pointer) (t : TypeAttr) : m₂.llvmLoad p t = m₁.llvmLoad p t := by
  obtain ⟨F, hb, -⟩ := h.ex; exact (hb.llvmLoad _ _).trans (rf_llvmLoad _ _)

theorem MR.globalAt (h : MR φ m₁ m₂) (p : Pointer) : m₂.globalAt? p = m₁.globalAt? p := by
  obtain ⟨F, hb, -⟩ := h.ex; exact (hb.globalAt _).trans (rf_globalAt _)

theorem MR.pointerToGlobal (h : MR φ m₁ m₂) (s : ByteArray) : m₂.pointerToGlobal s = m₁.pointerToGlobal s := by
  obtain ⟨F, hb, -⟩ := h.ex; exact (hb.pointerToGlobal _).trans (rf_pointerToGlobal _)

theorem MR.cast (_ : MR φ m₁ m₂) (op : String) (a b : MTy) (v : RuntimeValue) :
    castSem m₂ op a b v = castSem m₁ op a b v := by
  unfold castSem; rfl

theorem Res.be {j : Nat} {m r₁ r₂ r₃ : MemoryState} (h : Res φ j m r₁ r₂) (hb : BE r₂ r₃) : Res φ j m r₁ r₃ :=
  ⟨h.mr.be hb, h.dep, h.kl⟩

theorem MR.store {j : Nat} (h : MR φ m₁ m₂) (p : Pointer) (v : RuntimeValue) :
    Ref (Res φ j m₁) (m₁.llvmStore p v) (m₂.llvmStore p v) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine Ref.trans ?_ (hb.llvmStore p v) fun _ _ _ h1 h2 => Res.be h1 h2
  rw [rf_llvmStore]
  refine Ref.of_map fun m' he => ?_
  obtain ⟨ho, -, -, hd⟩ := MemoryState.llvmStore_objects he
  exact ⟨MR.bytes h2 h.nla ho hd, hd, .of_objects ho⟩

theorem MR.memcpy {j : Nat} (h : MR φ m₁ m₂) (p q : Pointer) (n : Nat) :
    Ref (Res φ j m₁) (m₁.memcpy p q n) (m₂.memcpy p q n) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine Ref.trans ?_ (hb.memcpy p q n) fun _ _ _ h1 h2 => Res.be h1 h2
  rw [rf_memcpy]
  refine Ref.of_map fun m' he => ?_
  obtain ⟨ho, hd⟩ := memcpy_objects he
  exact ⟨MR.bytes h2 h.nla ho hd, hd, .of_objects ho⟩

theorem getElem?_push' {a : Array MemoryObject} {x o : MemoryObject} {i : Nat} (h : (a.push x)[i]? = some o) :
    (i = a.size ∧ o = x) ∨ a[i]? = some o := by
  rw [Array.getElem?_push] at h
  split at h
  · rename_i hi; cases h; exact .inl ⟨hi, rfl⟩
  · exact .inr h

/-- An object appended on both sides. -/
theorem MR.push {j : Nat} (h : MR φ m₁ m₂) {o₁ o₂ : MemoryObject} (hb : o₂ = reO o₂.frame o₁)
    (hf : o₁.live = true → o₂.frame = o₁.frame.map φ ∧ ∀ k, o₁.frame = some k → k ≤ m₁.depth ∧ j < k) :
    Res φ j m₁ { m₁ with objects := m₁.objects.push o₁ } { m₂ with objects := m₂.objects.push o₂ } := by
  obtain ⟨F, hbe, h2⟩ := h.ex
  refine ⟨⟨⟨fun i => if i = m₁.objects.size then o₂.frame else F i, ?_, fun i o h3 h4 => ?_⟩, ?_⟩, rfl, ?_⟩
  · rw [rf_push, ← hb]
    exact ⟨hbe.bytes, by show m₂.objects.push o₂ = _; rw [hbe.objects], hbe.globals, hbe.heapLimit, hbe.depth⟩
  · rcases getElem?_push' h3 with ⟨rfl, rfl⟩ | h3
    · simp only [if_true]; exact (hf h4).1
    · have : i ≠ m₁.objects.size := by
        intro he; subst he; simp at h3
      simp only [if_neg this]; exact h2 i o h3 h4
  · intro o ho k hk hlt
    rcases Array.mem_push.1 ho with ho | rfl
    · exact h.nla o ho k hk hlt
    · cases hl : o.live with
      | false => rfl
      | true => have := ((hf hl).2 k hk).1; simp only at hlt; omega
  · intro i o h3 h4 k h5 h6
    rcases getElem?_push' h3 with ⟨rfl, rfl⟩ | h3
    · have := ((hf h4).2 k h5).2; omega
    · exact ⟨o, h3, h4, h5⟩

theorem MR.nextBase (h : MR φ m₁ m₂) : m₂.nextBase = m₁.nextBase := by
  obtain ⟨F, hb, -⟩ := h.ex; exact hb.nextBase.trans rf_nextBase

theorem MR.size (h : MR φ m₁ m₂) : m₂.objects.size = m₁.objects.size := by
  obtain ⟨F, hb, -⟩ := h.ex; rw [hb.objects]; exact rf_size

theorem MR.heapLimit (h : MR φ m₁ m₂) : m₂.heapLimit = m₁.heapLimit := by
  obtain ⟨F, hb, -⟩ := h.ex; exact hb.heapLimit

theorem MR.byte (h : MR φ m₁ m₂) (a : UInt64) : m₂.byte a = m₁.byte a := by
  obtain ⟨F, hb, -⟩ := h.ex; exact hb.bytes a

/-- An allocation, on the heap or in the current frame. -/
theorem MR.alloc {j : Nat} (h : MR φ m₁ m₂) (n : UInt64) {f₁ f₂ : Option Nat}
    (hf : (f₁ = none ∧ f₂ = none) ∨ (f₁ = some m₁.depth ∧ f₂ = some m₂.depth ∧ j < m₁.depth)) :
    Ref (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (m₁.alloc n f₁) (m₂.alloc n f₂) := by
  unfold MemoryState.alloc
  dsimp only
  by_cases hc : m₁.nextBase + n.toNat + 1 > 2 ^ 64 ∨ m₁.nextBase + n.toNat + 1 > m₁.heapLimit
  · rw [ite_eq_left hc]; exact .fail
  · rw [ite_eq_right hc, ite_eq_right (by rw [h.nextBase, h.heapLimit]; exact hc)]
    refine .ok ⟨by rw [h.nextBase], h.push (o₁ := ⟨m₁.nextBase.toUInt64, n.toNat, true, f₁⟩)
      (o₂ := ⟨m₂.nextBase.toUInt64, n.toNat, true, f₂⟩) (by simp [reO, h.nextBase]) fun _ => ?_⟩
    rcases hf with ⟨rfl, rfl⟩ | ⟨rfl, rfl, hj⟩
    · exact ⟨rfl, fun k hk => by cases hk⟩
    · refine ⟨by simp [h.depth], fun k hk => ?_⟩
      cases hk
      exact ⟨Nat.le_refl _, hj⟩

/-! ## Frames -/

/-- The map of the frames after a call: the new frame goes to the new frame. -/
def upφ (φ : Nat → Nat) (d : Nat) : Nat → Nat := fun k => if k ≤ d then φ k else φ d + (k - d)

theorem upφ_mono (h : SMono φ) (d : Nat) : SMono (upφ φ d) := by
  intro a b hab
  unfold upφ
  split <;> split
  · exact h a b hab
  · rename_i h1 h2
    have : φ a ≤ φ d := by
      rcases Nat.lt_or_eq_of_le h1 with h3 | rfl
      · exact Nat.le_of_lt (h _ _ h3)
      · exact Nat.le_refl _
    omega
  · omega
  · omega

/-- A frame pushed on both sides. -/
theorem MR.enter (h : MR φ m₁ m₂) :
    MR (upφ φ m₁.depth) { m₁ with depth := m₁.depth + 1 } { m₂ with depth := m₂.depth + 1 } := by
  have h' := h.congr (ψ := upφ φ m₁.depth) fun k hk => by simp [upφ, hk]
  obtain ⟨F, h1, h2⟩ := h'.ex
  refine ⟨⟨F, ?_, h2⟩, fun o ho k hk hlt => h.nla o ho k hk (by simp only at hlt; omega)⟩
  have hd := h.depth
  have e : upφ φ m₁.depth (m₁.depth + 1) = φ m₁.depth + 1 := by
    unfold upφ; rw [ite_eq_right (by omega)]; omega
  refine ⟨h1.bytes, h1.objects, h1.globals, h1.heapLimit, ?_⟩
  show m₂.depth + 1 = upφ φ m₁.depth (m₁.depth + 1)
  rw [e, hd]

theorem popFrame_get (m : MemoryState) (d i : Nat) : (m.popFrame d).objects[i]? =
    m.objects[i]?.map fun o => if o.frame = some (d + 1) then { o with live := false } else o := by
  simp [MemoryState.popFrame]

/-- A live object after a frame is popped was live, in another frame. -/
theorem popFrame_live {m : MemoryState} {d i : Nat} {o : MemoryObject} (h : (m.popFrame d).objects[i]? = some o)
    (hl : o.live = true) : m.objects[i]? = some o ∧ o.frame ≠ some (d + 1) := by
  rw [popFrame_get] at h
  cases ho : m.objects[i]? with
  | none => rw [ho] at h; cases h
  | some o' =>
    rw [ho, Option.map_some] at h
    split at h
    · cases h; cases hl
    · rename_i hf; cases h; exact ⟨rfl, hf⟩

/-- Every memory with the objects of `m₁` up to the frames, given by its fields. -/
theorem mr_of {m₁ m₂ : MemoryState} (h1 : ∀ a, m₂.byte a = m₁.byte a) (h2 : m₂.globals = m₁.globals)
    (h3 : m₂.heapLimit = m₁.heapLimit) (h4 : m₂.depth = φ m₁.depth)
    (h5 : ∀ i : Nat, ∃ f, m₂.objects[i]? = m₁.objects[i]?.map (reO f) ∧
      ∀ o : MemoryObject, m₁.objects[i]? = some o → o.live = true → f = o.frame.map φ)
    (hn : NLA m₁) : MR φ m₁ m₂ := by
  refine ⟨⟨fun i => Classical.choose (h5 i), ?_, fun i o h6 h7 => (Classical.choose_spec (h5 i)).2 o h6 h7⟩, hn⟩
  refine ⟨h1, ?_, h2, h3, h4⟩
  apply Array.ext_getElem?
  intro i
  rw [rf_get]
  exact (Classical.choose_spec (h5 i)).1

/-- The frame popped on both sides. -/
theorem MR.leave {d : Nat} (hφ : SMono φ) (h : MR φ m₁ m₂) (hd : m₁.depth = d + 1) (hd' : φ (d + 1) = φ d + 1) :
    MR φ (m₁.popFrame d) (m₂.popFrame (φ d)) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine mr_of hb.bytes hb.globals hb.heapLimit rfl (fun i => ?_) (popFrame_nla h.nla hd)
  rw [popFrame_get, popFrame_get, hb.objects, rf_get]
  refine ⟨F i, ?_, fun o ho hl => ?_⟩
  · cases ho : m₁.objects[i]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, reO]
      cases hl : o.live with
      | true =>
        have h3 := h2 i o ho hl
        have : (F i = some (φ d + 1)) ↔ o.frame = some (d + 1) := by
          rw [h3, ← hd']
          cases o.frame with
          | none => simp
          | some k => simp only [Option.map_some, Option.some.injEq]; exact ⟨hφ.inj, fun h => by rw [h]⟩
        by_cases hf : o.frame = some (d + 1)
        · simp [hf, this.2 hf]
        · simp [hf, mt this.1 hf, hl]
      | false =>
        cases o
        simp only at hl; subst hl
        congr 1
        split <;> split <;> rfl
  · cases ho' : m₁.objects[i]? with
    | none => rw [ho'] at ho; cases ho
    | some o' =>
      rw [ho', Option.map_some] at ho
      split at ho
      · cases ho; cases hl
      · cases ho; exact h2 i _ ho' hl

/-- No live object belongs to the current frame. -/
def NF (m : MemoryState) : Prop :=
  ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → o.live = true → o.frame ≠ some m.depth

theorem NF.enter {m : MemoryState} (h : NLA m) : NF { m with depth := m.depth + 1 } := by
  intro i o h1 h2 h3
  have := h o (Array.mem_of_getElem? h1) _ h3 (Nat.lt_succ_self _)
  rw [h2] at this; cases this

theorem NF.res {j : Nat} {m r₁ r₂ : MemoryState} (h : NF m) (hr : Res φ j m r₁ r₂) (hj : m.depth ≤ j) : NF r₁ := by
  intro i o h1 h2 h3
  obtain ⟨o', a1, a2, a3⟩ := hr.kl i o h1 h2 _ h3 (by rw [hr.dep]; exact hj)
  exact h i o' a1 a2 (by rw [← hr.dep]; exact a3)

/-- The map of the frames after a jump that the other run makes by a call: the current frame goes to the
    new one. -/
def jmpφ (φ : Nat → Nat) (d : Nat) : Nat → Nat := fun k => if k < d then φ k else φ k + 1

theorem jmpφ_mono (h : SMono φ) (d : Nat) : SMono (jmpφ φ d) := by
  intro a b hab
  have := h a b hab
  unfold jmpφ
  split <;> split <;> omega

/-- **The jump**: the first run stays in its frame, the second pushes one. -/
theorem MR.jump (h : MR φ m₁ m₂) (hf : NF m₁) :
    MR (jmpφ φ m₁.depth) m₁ { m₂ with depth := m₂.depth + 1 } := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine ⟨⟨F, ⟨hb.bytes, hb.objects, hb.globals, hb.heapLimit, ?_⟩, fun i o h3 h4 => ?_⟩, h.nla⟩
  · show m₂.depth + 1 = jmpφ φ m₁.depth m₁.depth
    rw [h.depth]; simp [jmpφ]
  rw [h2 i o h3 h4]
  cases hk : o.frame with
  | none => rfl
  | some k =>
    have h5 : k ≤ m₁.depth := by
      rcases Nat.lt_or_ge m₁.depth k with h5 | h5
      · have := h.nla o (Array.mem_of_getElem? h3) k hk h5
        rw [h4] at this; cases this
      · exact h5
    have h6 : k ≠ m₁.depth := fun he => hf i o h3 h4 (he ▸ hk)
    have h7 : k < m₁.depth := by omega
    simp [jmpφ, h7]

/-- **The return from the frames of a jump**: the second run pops its frame, the first keeps its own. -/
theorem MR.back (h : MR (jmpφ φ m₁.depth) m₁ m₂) (hf : NF m₁) (hφ : SMono φ) :
    MR φ m₁ (m₂.popFrame (φ m₁.depth)) := by
  obtain ⟨F, hb, h2⟩ := h.ex
  refine mr_of hb.bytes hb.globals hb.heapLimit rfl (fun i => ⟨F i, ?_, fun o ho hl => ?_⟩) h.nla
  · rw [popFrame_get, hb.objects, rf_get]
    cases ho : m₁.objects[i]? with
    | none => rfl
    | some o =>
      simp only [Option.map_some, reO]
      cases hl : o.live with
      | true =>
        have : F i ≠ some (φ m₁.depth + 1) := by
          rw [h2 i o ho hl]
          intro he
          cases hk : o.frame with
          | none => rw [hk] at he; cases he
          | some k =>
            rw [hk] at he
            have h3 : jmpφ φ m₁.depth k = jmpφ φ m₁.depth m₁.depth := by
              simpa [jmpφ] using he
            exact hf i o ho hl (by rw [hk, (jmpφ_mono hφ _).inj h3])
        simp [this]
      | false =>
        cases o
        simp only at hl; subst hl
        congr 1
        split <;> rfl
  · rw [h2 i o ho hl]
    cases hk : o.frame with
    | none => rfl
    | some k =>
      have h5 : k ≤ m₁.depth := by
        rcases Nat.lt_or_ge m₁.depth k with h5 | h5
        · have := h.nla o (Array.mem_of_getElem? ho) k hk h5
          rw [hl] at this; cases this
        · exact h5
      have h6 : k ≠ m₁.depth := fun he => hf i o ho hl (he ▸ hk)
      have h7 : k < m₁.depth := by omega
      simp [jmpφ, h7]

/-! ## Functions of the runtime that keep the relation -/

/-- `g₁` and `g₂` keep the relation, for every map of the frames. -/
def Resp (g₁ g₂ : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)) : Prop :=
  ∀ φ, SMono φ → ∀ a m₁ m₂, MR φ m₁ m₂ →
    Ref (fun r₁ r₂ => r₁.2 = r₂.2 ∧ Res φ m₁.depth m₁ r₁.1 r₂.1) (g₁ a m₁) (g₂ a m₂)

/-- The oracles keep the relation at every symbol. -/
def RespO (c₁ c₂ : CallOracle) : Prop := ∀ s, Resp (c₁ s) (c₂ s)

theorem pgAlloc_resp : Resp pgAlloc pgAlloc := by
  intro φ _ a m₁ m₂ h
  unfold pgAlloc
  split
  · refine Ref.bind (h.alloc (j := m₁.depth) _ (.inl ⟨rfl, rfl⟩)) fun a b hab => ?_
    obtain ⟨a1, a2⟩ := a
    obtain ⟨b1, b2⟩ := b
    obtain ⟨h1, h2⟩ := hab
    simp only at h1; subst h1
    exact .ok ⟨rfl, h2⟩
  all_goals first | exact .fail | exact .ub

theorem pgFreeModel_resp : Resp pgFreeModel pgFreeModel := by
  intro φ _ a m₁ m₂ h
  obtain ⟨F, hb, h2⟩ := h.ex
  unfold pgFreeModel
  rw [hb.objects]
  split
  · rename_i p hp
    have hi : (rf (φ m₁.depth) F m₁).objects.findIdx? (fun o => o.base == p.address && o.frame.isNone &&
        o.live && 0 < o.size) = m₁.objects.findIdx? (fun o => o.base == p.address && o.frame.isNone &&
        o.live && 0 < o.size) := by
      have hq : ∀ i o, m₁.objects[i]? = some o →
          ((reO (F i) o).base == p.address && (reO (F i) o).frame.isNone && (reO (F i) o).live &&
            decide (0 < (reO (F i) o).size)) =
          (o.base == p.address && o.frame.isNone && o.live && decide (0 < o.size)) := by
        intro i o ho
        simp only [reO]
        cases hl : o.live with
        | false => simp
        | true => rw [h2 i o ho hl, Option.isNone_map]; rfl
      have key : ∀ i, m₁.objects.findIdx? (fun o => o.base == p.address && o.frame.isNone && o.live && 0 < o.size) =
            some i → (rf (φ m₁.depth) F m₁).objects.findIdx? (fun o => o.base == p.address && o.frame.isNone &&
              o.live && 0 < o.size) = some i := by
        intro i hs
        rw [Array.findIdx?_eq_some_iff_getElem] at hs ⊢
        obtain ⟨hlt, h3, h4⟩ := hs
        refine ⟨by simpa [rf] using hlt, ?_, fun j hj => ?_⟩
        · have := hq i _ (Array.getElem?_eq_getElem hlt)
          simp only [rf, Array.getElem_mapIdx]
          rw [this]; exact h3
        · have := hq j _ (Array.getElem?_eq_getElem (Nat.lt_trans hj hlt))
          simp only [rf, Array.getElem_mapIdx]
          rw [this]; exact h4 j hj
      cases hs : m₁.objects.findIdx? (fun o => o.base == p.address && o.frame.isNone && o.live && 0 < o.size) with
      | some i => exact key i hs
      | none =>
        rw [Array.findIdx?_eq_none_iff] at hs ⊢
        intro o ho
        obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
        rw [rf_get] at hi
        cases ho' : m₁.objects[i]? with
        | none => rw [ho'] at hi; cases hi
        | some o' =>
          rw [ho', Option.map_some] at hi; cases hi
          rw [hq i o' ho']
          exact hs o' (Array.mem_of_getElem? ho')
    rw [hi]
    split
    · rename_i i _
      have hg : ∀ (k : Nat) (o : MemoryObject), (m₁.objects.modify i fun o => { o with live := false })[k]? = some o → o.live = true →
          m₁.objects[k]? = some o := by
        intro k o h3 h4
        rw [Array.getElem?_modify] at h3
        split at h3
        · cases ho : m₁.objects[k]? with
          | none => rw [ho] at h3; cases h3
          | some o' => rw [ho] at h3; cases h3; cases h4
        · exact h3
      refine .ok ⟨rfl, ⟨⟨F, ?_, fun k o h3 h4 => h2 k o (hg k o h3 h4) h4⟩, ?_⟩, rfl, ?_⟩
      · refine ⟨hb.bytes, ?_, hb.globals, hb.heapLimit, hb.depth⟩
        apply Array.ext_getElem?
        intro k
        simp only [rf, Array.getElem?_modify, Array.getElem?_mapIdx]
        split
        · cases m₁.objects[k]? <;> rfl
        · rfl
      · intro o ho k hk hlt
        cases hl : o.live with
        | false => rfl
        | true =>
          obtain ⟨n, hn⟩ := Array.getElem?_of_mem ho
          have := h.nla o (Array.mem_of_getElem? (hg n o hn hl)) k hk hlt
          rw [hl] at this; exact this
      · intro k o h3 h4 q h5 _
        exact ⟨o, hg k o h3 h4, h4, h5⟩
    · exact .fail
  all_goals exact .fail

end PureVeir.Proof.Loop
