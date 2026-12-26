module

public import PureVeir.Proof.RCCtor
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The constructor rule under the counted heap

The pass (with `Ctx.init`) follows `let y := ctor i xs` by the marked increment
`RC.mkInit y (RC.initWord …)`, which the emitter compiles to one store of the counted header word
(count `1`) over the persistent header that `allocObj` wrote.

* `initStore_bytes`: that store writes count `1`, `m_other` and `m_tag`.
* `NewObj`, `CObj.newObj`: an allocation past every object keeps the counted objects.
* `ctorInit_facts`: after `allocCtor` and the store, the new object is a counted object with
  count `1` whose fields are the argument addresses.
* `CHeap.alloc`: the counting invariant with the new object: the field references move from the
  owned variables into the object, the object holds one reference (its variable's).
* `CountViewD.init`: the view (with the persistent header) with the new object counted.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

theorem u8_eq_of_mod {x y : Nat} (h : x % 256 = y % 256) : UInt8.ofNat x = UInt8.ofNat y := by
  have e1 : ∀ n, (UInt8.ofNat n).toNat = n % 256 := fun n => UInt8.toNat_ofNat
  apply UInt8.toNat_inj.mp
  rw [e1, e1]; exact h

/-! ## The counted header word -/

theorem initWord_eq' (t o s : Nat) :
    RC.initWord t o s = t * 2 ^ 56 + o * 2 ^ 48 + (if s < 2 ^ 16 then s else 0) * 2 ^ 32 + 1 := rfl

theorem initWord_lt {t o s : Nat} (ht : t < 256) (ho : o < 256) : RC.initWord t o s < 2 ^ 64 := by
  rw [initWord_eq']
  have hs : (if s < 2 ^ 16 then s else 0) < 2 ^ 16 := by split <;> omega
  generalize (if s < 2 ^ 16 then s else 0) = s' at hs ⊢
  omega

theorem initWord_byte {t o s j : Nat} (ht : t < 256) (ho : o < 256) (hj : j < 8) :
    (j < 4 → UInt8.ofNat (RC.initWord t o s / 2 ^ (8 * j)) = UInt8.ofNat (1 / 2 ^ (8 * j))) ∧
    (6 ≤ j → UInt8.ofNat (RC.initWord t o s / 2 ^ (8 * j)) = UInt8.ofNat (headerWord t o / 2 ^ (8 * j))) ∧
    (j = 6 → UInt8.ofNat (RC.initWord t o s / 2 ^ (8 * j)) = UInt8.ofNat o) ∧
    (j = 7 → UInt8.ofNat (RC.initWord t o s / 2 ^ (8 * j)) = UInt8.ofNat t) := by
  rw [initWord_eq']
  have hs : (if s < 2 ^ 16 then s else 0) < 2 ^ 16 := by split <;> omega
  generalize (if s < 2 ^ 16 then s else 0) = s' at hs ⊢
  unfold headerWord
  refine ⟨fun h4 => u8_eq_of_mod ?_, fun h6 => u8_eq_of_mod ?_, fun h6 => u8_eq_of_mod ?_,
    fun h7 => u8_eq_of_mod ?_⟩
  · rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) with rfl | rfl | rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reducePow] <;> omega
  · rcases (by omega : j = 6 ∨ j = 7) with rfl | rfl <;>
      simp only [Nat.reduceMul, Nat.reducePow] <;> omega
  · subst h6; simp only [Nat.reduceMul, Nat.reducePow]; omega
  · subst h7; simp only [Nat.reduceMul, Nat.reducePow]; omega

/-- **The init store**: the counted header word written over a header gives count `1`, `m_other`
    `o` and `m_tag` `t`, and changes nothing else. -/
theorem initStore_bytes {m m' : MemoryState} {a t o s : Nat} (ht : t < 256) (ho : o < 256)
    (ha : a + 8 ≤ 2 ^ 64)
    (hs : m.llvmStore (ptrAt a) (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t o s)))) = .ok m') :
    BytesVal m' a 4 1 ∧ BytesVal m' (a + 6) 1 o ∧ BytesVal m' (a + 7) 1 t ∧
    (∀ b, b < 2 ^ 64 → (b < a ∨ a + 8 ≤ b) → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)) ∧
    m'.objects = m.objects ∧ m'.globals = m.globals ∧ m'.heapLimit = m.heapLimit := by
  have hW := initWord_lt (s := s) ht ho
  have hby : ∀ j, j < 8 → m'.byte (UInt64.ofNat (a + j)) =
      ⟨UInt8.ofNat (RC.initWord t o s / 2 ^ (8 * j)), 0⟩ :=
    fun j hj => llvmStore_int_bytes' (w := 64) (by simp) hW (by omega) hs (by omega)
  obtain ⟨ho', hg', hl', -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨⟨by decide, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩, ⟨by omega, fun j hj => ?_⟩,
    fun b hb hd => ?_, ho', hg', hl'⟩
  · simp only [leBytes_length] at hj
    rw [hby j (by omega), leBytes_getElem, (initWord_byte ht ho (by omega : j < 8)).1 hj]
  · simp only [leBytes_length] at hj
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hby 6 (by omega), leBytes_getElem, (initWord_byte ht ho (by omega : 6 < 8)).2.2.1 rfl]
    simp
  · simp only [leBytes_length] at hj
    obtain rfl : j = 0 := by omega
    rw [Nat.add_zero, hby 7 (by omega), leBytes_getElem, (initWord_byte ht ho (by omega : 7 < 8)).2.2.2 rfl]
    simp
  · have hpa : (ptrAt a).address.toNat = a := ptrAt_address (by omega)
    exact llvmStore_byte_other hs hb (by rw [hpa]; simp [storeBytes]; omega)
      (by rw [hpa]; simp [storeBytes]; omega)

/-! ## A new object -/

theorem BytesVal.congr {m m' : MemoryState} {b k v : Nat} (h : BytesVal m b k v)
    (hb : ∀ j, j < k → m'.byte (UInt64.ofNat (b + j)) = m.byte (UInt64.ofNat (b + j))) :
    BytesVal m' b k v :=
  ⟨h.1, fun j hj => by rw [hb j (by simpa using hj)]; exact h.2 j hj⟩

/-- `m'` is `m` with a new live heap object for `e` (index `e.i`, past every object of `m`); the
    bytes below it are unchanged. -/
structure NewObj (m m' : MemoryState) (e : CEnt) : Prop where
  objects : ∃ o : MemoryObject, m'.objects = m.objects.push o ∧ o.base.toNat = e.a ∧ o.size = e.s ∧
    o.live = true ∧ o.frame = none
  idx : e.i = m.objects.size
  past : ∀ o ∈ m.objects, o.base.toNat + o.size < e.a
  bytes : ∀ b, b < 2 ^ 64 → b < e.a → m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b)
  globals : m'.globals = m.globals

/-- A counted object of `m` is a counted object of `m'` with the same count. -/
theorem CObj.newObj {m m' : MemoryState} {e g : CEnt} {n : Nat} (hc : CObj m g n)
    (hN : NewObj m m' e) : CObj m' g n := by
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hgp : g.a + g.s < e.a := by have := hN.past o (Array.mem_of_getElem? hoi); omega
  have hlt := hc.lt
  have hsz := hc.size
  obtain ⟨on, hpush, hnb, -, -, -⟩ := hN.objects
  have hi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  have hb : ∀ b k v, b + k ≤ g.a + g.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h hv => hv.congr fun j hj => hN.bytes _ (by omega) (by omega)
  obtain ⟨t, ht, htv⟩ := hc.tag
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, ⟨o, ?_, hl, hf, hob, hos, holt⟩,
    fun j o' hj hb' hf' hl' hs' => ?_, hb _ _ _ (by omega) hc.count, ⟨t, ht, hb _ _ _ (by omega) htv⟩,
    hb _ _ _ (by omega) hc.other, fun k hk => hb _ _ _ (by omega) (hc.fields k hk),
    fun j o' hj hji hs' => ?_⟩
  · rw [hpush, Array.getElem?_push, if_neg (by omega)]; exact hoi
  · rw [hpush, Array.getElem?_push] at hj
    split at hj
    · cases hj; omega
    · exact hc.uniq j o' hj hb' hf' hl' hs'
  · rw [hpush, Array.getElem?_push] at hj
    split at hj
    · cases hj; exact .inr (by omega)
    · exact hc.excl j o' hj hji hs'

/-- A counted closure of `m` is a counted closure of `m'` after a new object. -/
theorem CClo.newObj {m m' : MemoryState} {e g : CEnt} {n : Nat} (hc : CClo m g n)
    (hN : NewObj m m' e) : CClo m' g n := by
  obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
  have hgp : g.a + g.s < e.a := by have := hN.past o (Array.mem_of_getElem? hoi); omega
  have hlt := hc.lt
  have hsz := hc.size
  obtain ⟨on, hpush, hnb, -, -, -⟩ := hN.objects
  have hi : g.i < m.objects.size := (Array.getElem?_eq_some_iff.mp hoi).1
  have hb : ∀ b k v, b + k ≤ g.a + g.s → BytesVal m b k v → BytesVal m' b k v :=
    fun b k v h hv => hv.congr fun j hj => hN.bytes _ (by omega) (by omega)
  refine ⟨hc.even, hc.ne0, hc.lt, hc.len, hc.size, ⟨o, ?_, hl, hf, hob, hos, holt⟩,
    fun j o' hj hb' hf' hl' hs' => ?_, hb _ _ _ (by omega) hc.count, hb _ _ _ (by omega) hc.tag,
    hb _ _ _ (by unfold cloNumFixedOff; omega) hc.nfix,
    fun k hk => hb _ _ _ (by unfold cloObjOff; omega) (hc.fields k hk),
    fun j o' hj hji hs' => ?_⟩
  · rw [hpush, Array.getElem?_push, if_neg (by omega)]; exact hoi
  · rw [hpush, Array.getElem?_push] at hj
    split at hj
    · cases hj; omega
    · exact hc.uniq j o' hj hb' hf' hl' hs'
  · rw [hpush, Array.getElem?_push] at hj
    split at hj
    · cases hj; exact .inr (by omega)
    · exact hc.excl j o' hj hji hs'


/-- A counted object of either kind of `m` is one of `m'` with the same count. -/
theorem CAny.newObj {m m' : MemoryState} {e g : CEnt} {n : Nat} (hc : CAny m g n)
    (hN : NewObj m m' e) : CAny m' g n := by
  rcases hc with c | c
  · exact Or.inl (c.newObj hN)
  · exact Or.inr (c.newObj hN)

theorem sum_count_zero {G : List CEnt} {c : Nat} (h : c ∉ G.flatMap CEnt.ws) :
    (G.map fun e => e.ws.count c).sum = 0 := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    simp only [List.flatMap_cons, List.mem_append, not_or] at h
    simp only [List.map_cons, List.sum_cons, List.count_eq_zero.mpr h.1, ih h.2]

theorem refs_zero {G : List CEnt} {T : List Nat} {c : Nat} (h : c ∉ T ++ G.flatMap CEnt.ws) :
    refs G T c = 0 := by
  unfold refs
  rw [List.count_eq_zero.mpr fun hc => h (List.mem_append_left _ hc),
    sum_count_zero fun hc => h (List.mem_append_right _ hc)]

/-- **The counted heap with a new object** `e` (a constructor object or a closure) whose fields
    are the references `Lf` (moved from those held outside) and which holds one reference (its
    address, held outside). -/
theorem CHeap.allocAny {U G : List CEnt} {m m' : MemoryState} {Lf Tk : List Nat} {e : CEnt}
    (h : CHeap U m G (Lf ++ Tk)) (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e)
    (hws : e.ws = Lf) (hc : CAny m' e 1) :
    CHeap (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 := by
  have hU : ∀ g ∈ U, g.a + g.s < e.a ∧ g.i < m.objects.size := by
    intro g hg
    obtain ⟨o, ho, hb, hs⟩ := h.uobj g hg
    have := hN.past o (Array.mem_of_getElem? ho)
    exact ⟨by omega, (Array.getElem?_eq_some_iff.mp ho).1⟩
  have hne : ∀ g ∈ U, g.a ≠ e.a := fun g hg => by have := (hU g hg).1; omega
  have heG : e.a ∉ G.map CEnt.a := fun hm => by
    obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm
    exact hne g (h.sub g hg) hga
  have hcl' : CClosed (e :: G) (e.a :: Tk) := by
    intro p hp
    have hp' : p = e.a ∨ p ∈ (Lf ++ Tk) ++ G.flatMap CEnt.ws := by
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact .inl rfl
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ hp))
      · rw [List.flatMap_cons] at hp
        rcases List.mem_append.mp hp with hp | hp
        · rw [hws] at hp; exact .inr (List.mem_append_left _ (List.mem_append_left _ hp))
        · exact .inr (List.mem_append_right _ hp)
    rcases hp' with rfl | hp'
    · exact .inr (by simp)
    · rcases hcl p hp' with h1 | h1
      · exact .inl h1
      · exact .inr (by simp [h1])
  have hrefs : ∀ c, c ≠ e.a → refs (e :: G) (e.a :: Tk) c = refs G (Lf ++ Tk) c := by
    intro c hc
    rw [refs_cons_ne hc]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws]
    omega
  have hrefs_e : refs (e :: G) (e.a :: Tk) e.a = 1 := by
    have h0 : refs G (Lf ++ Tk) e.a = 0 := refs_zero fun hm => by
      rcases hcl e.a hm with h1 | h1
      · have := hc.even; omega
      · exact heG h1
    rw [refs_cons_self]
    simp only [refs, List.map_cons, List.sum_cons, List.count_append, hws] at h0 ⊢
    omega
  have hud : UDisj (e :: U) := by
    refine ⟨?_, fun g hg => ?_, fun g hg g' hg' hne' => ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨fun hm => by obtain ⟨g, hg, hga⟩ := List.mem_map.mp hm; exact hne g hg hga, h.udisj.nodup⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · have := hc.size; omega
      · exact h.udisj.size g hg
    · rcases List.mem_cons.mp hg with hge | hgU <;> rcases List.mem_cons.mp hg' with hge' | hgU'
      · exact absurd (by rw [hge, hge']) hne'
      · rw [hge]; have := hU g' hgU'; rw [hN.idx]; exact ⟨by omega, .inr (by omega)⟩
      · rw [hge']; have := hU g hgU; rw [hN.idx]; exact ⟨by omega, .inl (by omega)⟩
      · exact h.udisj.disj g hgU g' hgU' hne'
  refine ⟨⟨hud, fun g hg => ?_, ?_, fun g hg => ?_, fun p hp => ?_, fun g hg => ?_⟩, hcl', ?_⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (h.sub g hg)
  · simp only [List.map_cons, List.nodup_cons]; exact ⟨heG, h.nodup⟩
  · rcases List.mem_cons.mp hg with rfl | hg
    · rw [hrefs_e]; exact hc
    · rw [hrefs g.a (hne g (h.sub g hg))]; exact (h.obj g hg).newObj hN
  · rcases hcl' p hp with h1 | h1
    · exact .inl h1
    · exact .inr (.inl h1)
  · rcases List.mem_cons.mp hg with rfl | hg
    · obtain ⟨o, hpush, hb, hs, -, -⟩ := hN.objects
      exact ⟨o, by rw [hpush, hN.idx]; simp, hb, hs⟩
    · obtain ⟨o, ho, hb, hs⟩ := h.uobj g hg
      obtain ⟨on, hpush, -⟩ := hN.objects
      exact ⟨o, by rw [hpush, Array.getElem?_push, if_neg (by have := (hU g hg).2; omega)]; exact ho,
        hb, hs⟩
  · simp only [total, List.length_cons, List.length_append, List.map_cons, List.sum_cons, hws]
    omega

/-- **The counted heap with a new object** `e` whose fields are the references `Lf` (moved from
    those held outside) and which holds one reference (its address, held outside). -/
theorem CHeap.alloc {U G : List CEnt} {m m' : MemoryState} {Lf Tk : List Nat} {e : CEnt}
    (h : CHeap U m G (Lf ++ Tk)) (hcl : CClosed G (Lf ++ Tk)) (hN : NewObj m m' e)
    (hws : e.ws = Lf) (hc : CObj m' e 1) :
    CHeap (e :: U) m' (e :: G) (e.a :: Tk) ∧ CClosed (e :: G) (e.a :: Tk) ∧
      total (e :: G) (e.a :: Tk) = total G (Lf ++ Tk) + 1 :=
  h.allocAny hcl hN hws (Or.inl hc)

/-! ## The new constructor object -/

/-- The counted object of `allocCtor m i qs` at `P`. -/
def ctorEnt (m : MemoryState) (i : CtorInfo) (qs : List Pointer) (P : Pointer) : CEnt :=
  ⟨P.address.toNat, qs.map (·.address.toNat), m.objects.size, ctorBytes i.size i.usize i.ssize⟩

/-- **The new constructor object**: after `allocCtor` and the store of the counted header word,
    the object is new (past every object of `m`) and a counted object with count `1` whose fields
    are the addresses `qs`. -/
theorem ctorInit_facts {m m' m'' : MemoryState} {i : CtorInfo} {qs : List Pointer} {P : Pointer}
    (h : PureVeir.Proof.allocCtor m i qs = .ok (m', P)) (hlen : qs.length = i.size)
    (htag : i.cidx < 245) (hsz : i.size < 256) (hus : i.usize = 0) (hss : i.ssize = 0)
    (hs : m'.llvmStore (ptrAt P.address.toNat)
      (.int 64 (.val (BitVec.ofNat 64 (RC.initWord i.cidx i.size (ctorBytes i.size i.usize i.ssize))))) = .ok m'') :
    NewObj m m'' (ctorEnt m i qs P) ∧ CObj m'' (ctorEnt m i qs P) 1 ∧ m''.heapLimit = m.heapLimit ∧
      P.address.toNat + 8 + 8 * i.size < 2 ^ 64 := by
  have hcb : ctorBytes i.size i.usize i.ssize = 8 + 8 * i.size + 8 * i.usize + i.ssize := rfl
  have hb : ctorBytes i.size i.usize i.ssize < 2 ^ 64 := by omega
  obtain ⟨hobj, hlt, hpast, h16, h64k, -, hfld, hout, hglob, hlim⟩ :=
    allocCtor_facts h hlen (by omega) hsz hb hus hss
  obtain ⟨hc4, hc6, hc7, hout2, ho2, hg2, hl2⟩ := initStore_bytes (a := P.address.toNat)
    (by omega : i.cidx < 256) hsz (by omega) hs
  have hlenm : (qs.map (·.address.toNat)).length = i.size := by rw [List.length_map, hlen]
  refine ⟨⟨⟨⟨P.address, ctorBytes i.size i.usize i.ssize, true, none⟩, by rw [ho2, hobj], rfl, rfl, rfl,
    rfl⟩, rfl, hpast, fun b hb hlt' => ?_, hg2.trans hglob⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hc4,
    ⟨i.cidx, htag, hc7⟩, ?_, ?_, ?_⟩, hl2.trans hlim, by omega⟩
  · rw [hout2 b hb (.inl hlt'), hout b hb (.inl hlt')]
  · show P.address.toNat % 2 = 0; omega
  · show P.address.toNat ≠ 0; omega
  · show P.address.toNat + 8 + 8 * (qs.map (·.address.toNat)).length < 2 ^ 64
    rw [hlenm]; omega
  · show (qs.map (·.address.toNat)).length < 256
    rw [hlenm]; exact hsz
  · show 8 + 8 * (qs.map (·.address.toNat)).length ≤ ctorBytes i.size i.usize i.ssize
    rw [hlenm]; omega
  · refine ⟨⟨P.address, ctorBytes i.size i.usize i.ssize, true, none⟩, ?_, rfl, rfl, rfl, rfl,
      by show P.address.toNat + ctorBytes i.size i.usize i.ssize < 2 ^ 64; omega⟩
    show m''.objects[m.objects.size]? = _
    rw [ho2, hobj]; simp
  · intro j o hj hb' hf hl hs'
    show j = m.objects.size
    rw [ho2, hobj, Array.getElem?_push] at hj
    split at hj
    · assumption
    · have := hpast o (Array.mem_of_getElem? hj)
      have hb'' : o.base.toNat = P.address.toNat := hb'
      omega
  · show BytesVal m'' (P.address.toNat + 6) 1 (qs.map (·.address.toNat)).length
    rw [hlenm]; exact hc6
  · intro k hk
    simp only [ctorEnt, List.getElem_map, List.length_map] at hk ⊢
    have hk' : k < qs.length := hk
    refine (hfld k hk').congr fun j hj => hout2 _ (by have := qs[k].address.toNat_lt; omega) (.inr (by omega))
  · intro j o hj hji _
    show o.base.toNat + o.size ≤ P.address.toNat ∨ _
    rw [ho2, hobj, Array.getElem?_push] at hj
    split at hj
    · exact absurd (by assumption) hji
    · exact .inl (by have := hpast o (Array.mem_of_getElem? hj); omega)

/-! ## The view with the new object counted -/

/-- **The view after the init store**: the memory's header of the new object at `c` is the
    counted one, the view's the persistent one (`headerWord t o`); they agree outside the six RC
    bytes, so the view holds with `c` counted. -/
theorem CountViewD.init {C D : List Nat} {m₀ m m' : MemoryState} (hv : CountViewD C D m₀ m)
    {c t o s : Nat} (ht : t < 256) (ho : o < 256) (hc : c + 8 ≤ 2 ^ 64)
    (h₀ : BytesVal m₀ c 8 (headerWord t o))
    (hs : m.llvmStore (PureVeir.Proof.ptrAt c) (.int 64 (.val (BitVec.ofNat 64 (RC.initWord t o s)))) = .ok m') :
    CountViewD (c :: C) D m₀ m' := by
  obtain ⟨ho', hg', -, -⟩ := MemoryState.llvmStore_objects hs
  refine ⟨by rw [ho', hv.size], fun i hi => by rw [ho']; exact hv.objects i hi,
    by rw [hg', hv.globals], fun b hb hC => ?_⟩
  have hcC := hC c List.mem_cons_self
  by_cases hr : c ≤ b ∧ b < c + 8
  · have h1 := llvmStore_int_bytes' (j := b - c) (w := 64) (by simp) (initWord_lt (s := s) ht ho)
      (by omega) hs (by omega)
    have h2 := h₀.2 (b - c) (by simp; omega)
    rw [show c + (b - c) = b by omega] at h1 h2
    rw [h1, h2, leBytes_getElem, (initWord_byte ht ho (by omega : b - c < 8)).2.1 (by omega)]
  · have hpa : (PureVeir.Proof.ptrAt c).address.toNat = c := ptrAt_address (by omega)
    rw [llvmStore_byte_other hs hb (by rw [hpa]; simp [storeBytes]; omega)
      (by rw [hpa]; simp [storeBytes]; omega), hv.bytes b hb (fun c' h => hC c' (List.mem_cons_of_mem _ h))]

/-! ## The constructor rule -/

theorem listRel_append_split {α β : Type} {r : α → β → Prop} {ys : List α} :
    ∀ {xs : List α} {L : List β}, ListRel r (xs ++ ys) L →
      ∃ L₁ L₂, L = L₁ ++ L₂ ∧ ListRel r xs L₁ ∧ ListRel r ys L₂
  | [], L, h => ⟨[], L, rfl, .nil, h⟩
  | _ :: _, _, h => by
    cases h with
    | cons hr h' =>
      obtain ⟨L₁, L₂, rfl, h1, h2⟩ := listRel_append_split h'
      exact ⟨_ :: L₁, L₂, rfl, .cons hr h1, h2⟩

theorem listRel_get {α β : Type} {r : α → β → Prop} {O : List α} {L : List β} (h : ListRel r O L) :
    O.length = L.length ∧ ∀ j (h1 : j < O.length) (h2 : j < L.length), r O[j] L[j] := by
  induction h with
  | nil => exact ⟨rfl, fun j h1 => absurd h1 (by simp)⟩
  | cons hr _ ih =>
    obtain ⟨hl, hg⟩ := ih
    refine ⟨by simp [hl], fun j h1 h2 => ?_⟩
    cases j with
    | zero => exact hr
    | succ j => exact hg j (by simpa using h1) (by simpa using h2)

/-- The environment after `let y := ctor i …` with `y` in the register `r` (`genCode`). -/
def ctorEnv (env : Compiler.Env) (y : FVarId) (r : String) (i : CtorInfo) : Compiler.Env :=
  { env with vars := env.vars.insert y (r, .obj), ctors := env.ctors.insert y i.name }

theorem map_ptr_toNat : ∀ (l : List Nat), (∀ p ∈ l, p < 2 ^ 64) →
    (l.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).map (·.address.toNat) = l
  | [], _ => rfl
  | a :: l, hl => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from hl a List.mem_cons_self),
      map_ptr_toNat l fun p hp => hl p (List.mem_cons_of_mem _ hp)⟩

theorem namesBelow_ctorEnv {env : Compiler.Env} {n n' : Nat} {y : FVarId} {r : String} {i : CtorInfo}
    (hn : NamesBelow env n) (hle : n ≤ n') (hr : OldName n' r) :
    NamesBelow (ctorEnv env y r i) n' :=
  namesBelow_let (x := y) (bt := .obj) hn hle hr

theorem VarAddr.ctorEnv {env : Compiler.Env} {regs regs' : Regs} {n : Nat} {z y : FVarId} {p : Nat}
    {r : String} {i : CtorInfo} (h : VarAddr env regs z p) (hzy : z ≠ y) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') : VarAddr (PureVeir.Proof.ctorEnv env y r i) regs' z p :=
  h.let (r := r) (bt := .obj) hzy hn ha

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The constructor rule under the counted heap**: `let y := ctor i xs` (object fields, at least
    one) followed by the pass's `RC.mkInit y w` (the store of the counted header word `w`): the
    references of the owned `xs` move into the new object, which is counted with count `1` and
    owned by `y`; the universe of counted objects grows by the new object; one unit of the budget
    is used (the new reference). -/
theorem sim_ctor_cnt (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsz : xs.length = ci.size) (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size)
    (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx
        (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k)))
      (CntPre R M U env ρ (xs ++ O) V Tx B) Q := by
  have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
  have hb : ctorBytes ci.size ci.usize ci.ssize < 2 ^ 64 := by omega
  have hne : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
    have : (ci.size == 0) = false := by simp; omega
    simp [this]
  have hasz : args.size = ci.size := by
    rw [← Array.length_toList, hargs, List.length_map, hsz]
  have hak : ∀ j (hj : j < args.size), ∃ hj' : j < xs.length, args[j] = .fvar xs[j] := by
    intro j hj
    have hj' : j < xs.length := by omega
    refine ⟨hj', ?_⟩
    rw [← Array.getElem_toList]
    simp [hargs]
  have hO : ∀ j (hj : j < args.size), ObjArg env args[j] := by
    intro j hj
    obtain ⟨hj', he⟩ := hak j hj
    rw [he]
    obtain ⟨q, hq⟩ := hxo _ (List.getElem_mem hj')
    intro s t hst; rw [hq] at hst; cases hst; rfl
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M env ρ regs₀ m₀ ∧ CHeap U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < 2 ^ 32 ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (ctorOps_spec hcall hO hasz hb hne)) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [hasz, ← hlx, hsz], fun j hj hj' => ?_⟩
        obtain ⟨hjx, hja⟩ := hak j hj
        have hjl : j < Lxs.length := by omega
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx hjl
        exact ⟨xs[j], q, hja, hq, hnb _ _ _ hq, by simp [hrq]⟩
      · rwa [List.append_assoc] at hch
      · rwa [List.append_assoc] at hcl
      · rwa [List.append_assoc] at hbud
      · intro p hp; have := hBw p hp; rwa [List.append_assoc Lxs L' Tx] at this
    · rw [hval]
      change CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) (.inc d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) false true k rfl)) _ Q
      rw [genCode]
      refine CTriple.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp [ctorEnv] at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [if_pos (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTriple.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
            (d.fvarId :: O) V Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTriple.bind (Q' := fun bs _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
          ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
            ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTriple.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      have hne_rc : r ≠ nm "c" n := hold.ne digitFree_c (Nat.le_refl _)
      simp only [execOp, Regs.set_same, Regs.set_other _ _ hne_rc, hrP]
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hlen : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = ci.size := by
        rw [List.length_map, ← hlx, hsz]
      have hws : (ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P).ws = Lxs :=
        map_ptr_toNat Lxs hLlt
      obtain ⟨hobj, hlt, -, -, h64k, -, -, -, -, -⟩ := allocCtor_facts hal hlen (by omega) hsz256 hb hus hss
      have hlive : LiveHolds m P.address.toNat 8 :=
        ⟨_, by rw [hobj]; exact Array.mem_push_self, rfl, Nat.le_refl _, by simp; omega, by simp; omega⟩
      obtain ⟨m'', hst⟩ := llvmStore_i64_ok hlive (by omega)
        (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      simp only [cInt, bitVec_ofInt_natCast]
      rw [hP, hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      refine OkOrFail.ok ?_
      dsimp only
      -- the counted heap with the new object
      obtain ⟨hN, hcobj, -, -⟩ := ctorInit_facts hal hlen htag hsz256 hus hss hst
      obtain ⟨hch', hcl', htot⟩ := CHeap.alloc hch hcl hN hws hcobj
      -- the view, with the heap limit of the memory
      let m₀s : MemoryState := { m₀ with heapLimit := m₁.heapLimit }
      have hvs' : CountViewD (U.map CEnt.a) D m₀s m₁ := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
      have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
      have hinvs : HeapInv m₀s := hinv
      have hvss : VS R M env ρ regs₀ m₀s := hvs.mono hnb hexs (AgreeBelow.refl _ _)
      obtain ⟨m₀', hal₀, hv', -⟩ := allocCtor_view hvs' rfl hal hlen hb
      obtain ⟨-, -, -, -, -, hhdr₀, -, -, -, -⟩ := allocCtor_facts hal₀ hlen (by omega) hsz256 hb hus hss
      have hv'' := hv'.init (c := P.address.toNat) (by omega : ci.cidx < 256) hsz256 (by omega) hhdr₀ hst
      -- the new value on the view
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length),
          RObj R m₀s vs[j] (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer))[j].address.toNat := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        have hjl : j < Lxs.length := by simpa using h2
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, -⟩ := hgx j hjx hjl
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        simp only [List.getElem_map]
        exact hrel'
      obtain ⟨hext, hinv', hrv⟩ := alloc_ctor_spec (R := R) hinvs (by omega : ci.cidx < 256) hsz256 hb
        (by omega : vs.length = ci.size) hlen hrel hal₀ (ctorHasFields_of_pos hpos)
      have hag' : AgreeBelow n₀ regs₀ (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) :=
        hag.trans (AgreeBelow.set digitFree_c hle _)
      have hrP' : (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) r =
          some (.addr (.val P)) := by rw [Regs.set_other _ _ hne_rc]; exact hrP
      have hvsn : VS R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) _ m₀' :=
        ⟨varState_let (x := d.fvarId) hvss.1 hnb hext hag' hrP' hrv, hvss.2.1.trans hext, hvss.2.2⟩
      refine ⟨ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: U, namesBelow_ctorEnv hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp [ctorEnv], by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.ctorEnv (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.ctorEnv (hyV' z hz) hnb hag',
        m₀', _, ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: G, hv'', hinv', hvsn,
        hch', hcl', ?_, ?_⟩
      · have htot' := htot
        change total _ (P.address.toNat :: (L' ++ Tx)) = _ at htot'
        change total _ (P.address.toNat :: (L' ++ Tx)) + (B - 1) < 2 ^ 32
        rw [htot']; omega
      · intro p hp
        rcases hBw p hp with h1 | h1
        · exact .inl h1
        · right
          have hgoal : p ∈ Lxs ∨ p ∈ L' ++ Tx ∨ p ∈ G.flatMap CEnt.ws := by
            rcases List.mem_append.mp h1 with h2 | h2
            · rcases List.mem_append.mp h2 with h3 | h3
              · exact .inl h3
              · exact .inr (.inl h3)
            · exact .inr (.inr h2)
          rcases hgoal with h2 | h2 | h2
          · exact List.mem_append_right _ (by rw [List.flatMap_cons, hws]; exact List.mem_append_left _ h2)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h2)
          · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h2)

/-- **The rule for a constructor without fields under the counted heap**: `let y := ctor i []`
    is `lean_box cidx` (no allocation, nothing inserted by the pass); `y` owns the box, one token
    more (one unit of the budget). -/
theorem sim_ctor0_cnt {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (hc : ci.cidx < 2 ^ 63)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ) (d.fvarId :: O) V
        Tx (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hbl := boxWord_lt hc
  have hodd : boxWord ci.cidx % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord ci.cidx)))) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      have hc' : (args.size != ci.size) = false := by simp [hsz]
      simp only [hc', Bool.false_eq_true, ite_false, h0, ite_true]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · rw [hval]
      change CTriple ctx T call (genCode (ctorEnv env d.fvarId r ci) k) _ Q
      refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      have hrel : Rv R m₀ .obj (.ctor ci [] []) (.addr (.val (ptrAt (boxWord ci.cidx)))) := by
        show RObj R m₀ (.ctor ci [] []) (ptrAt (boxWord ci.cidx)).address.toNat
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
        rw [ptrAt_address hbl, RObj_ctorN]
        exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
      refine ⟨U, namesBelow_ctorEnv hnb hle hold, boxWord ci.cidx :: L, Bw,
        .cons ⟨r, by simp [ctorEnv], hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.ctorEnv (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.ctorEnv (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord ci.cidx :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord ci.cidx :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

/-- **A `let` whose value is a box under the counted heap** (not a constructor): the generator's
    code for the value is `lean_box kb`, and the λpure value `v` is realised by that box on every
    memory; `y` owns the box, one token and one unit of budget. -/
theorem sim_boxLet_cnt {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {kb : Nat} (hkb : kb < 2 ^ 63)
    (hne : ∀ i a h, d.value ≠ .ctor i a h) (hnf : ∀ f a h, d.value ≠ .fap f a h)
    (hgl : genLet env d.value .obj = boxConst kb)
    (hrel : ∀ m, Rv R m .obj v (.addr (.val (ptrAt (boxWord kb)))))
    (hty : rtyOf d.type = .ok .obj) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTriple ctx T call (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (d.fvarId :: O) V Tx (B - 1)) Q) :
    CTriple ctx T call (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hbl := boxWord_lt hkb
  have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTriple.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.1 (hnf _ _ _)
  · simp only [rty, hty, pure_bind]
    refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord kb)))) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTriple.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hgl]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · refine CTriple.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      refine ⟨U, namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr (hrel m₀), hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord kb :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord kb :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

theorem genLet_lit_box {env : Compiler.Env} {k : Nat} (hk : k < 2 ^ 63) :
    genLet env (.lit (.nat k)) .obj = boxConst k := by
  simp only [genLet, litOf]
  rw [if_pos hk]

theorem genLet_erased_box {env : Compiler.Env} : genLet env .erased .obj = boxConst 0 := by
  simp only [genLet]
  rfl

theorem rv_erased_box {R : RtCtx} (m : MemoryState) :
    Rv R m .obj .erased (.addr (.val (ptrAt (boxWord 0)))) := by
  show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
  rw [ptrAt_address (by decide), RObj]

end PureVeir.Proof
