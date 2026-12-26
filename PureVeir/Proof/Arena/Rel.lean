module

public import PureVeir.Proof.Arena.Defs
public import PureVeir.Proof.StartMem
import all Veir.Interpreter.Memory

/-!
# The relation between the worlds of the model run and the arena run

* `W`: the worlds. `none` is the model run with `pgAlloc`; `some c` has a gap of `gapQ` bytes at the
  object index `c` (`padMem`).
* `Cell`: a cell with its size, its frame, its base in the world `none`, the worlds in which it lies
  behind the gap, and its base in the arena.
* `Geo H`: the geometry of all cells that ever existed. Two cells are separated in some world.
* `SimO x y R`: the arena outcome `y` fails, or the model run `x none` fails, or some world is
  undefined behaviour, or all return and the results are related.
* `hit_cell`, `hit_clean`: **an access that every world allows stays inside the cell of its pointer**,
  and an access through a number is undefined behaviour in some world.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The worlds: no gap, or a gap at an object index. -/
abbrev W := Option Nat

/-- The length of the gap. -/
def gapQ : Nat := 2 ^ 62

/-- How far the gap moves the objects behind it. -/
def shD : Nat := 2 ^ 62 + 16

/-- A cell. -/
structure Cell where
  /-- The size in bytes. -/
  n : Nat
  /-- The frame, `none` for a heap cell. -/
  fr : Option Nat
  /-- The base in the world `none`. -/
  b : Nat
  /-- Whether the cell lies behind the gap of a world. -/
  sh : W → Bool
  /-- The base in the arena. -/
  y : Nat
  /-- The length of its block in the arena (for a heap cell). -/
  ex : Nat

/-- Whether the cell belongs to a number object: the model's runtime of the numbers places its objects at addresses
    that are 8 modulo 16, all other cells are at multiples of 16. -/
def Cell.num (c : Cell) : Bool := decide (c.b % 16 = 8)

/-- The frame of a cell as the arena sees it: `none` for a block of the arena; a number cell is an object outside
    of the arena, like a stack cell. -/
def Cell.af (c : Cell) : Option Nat := if c.num then some 0 else c.fr

/-- **The heaps with number objects.** `k = none`: the runs have no number objects. `k = some K`: they may have
    them, and in the arena run the objects from the index `K` on were made by the run. -/
class NumB where
  k : Option Nat

/-- Without a declared instance: no number objects. -/
@[reducible] instance (priority := low) NumB.old : NumB := ⟨none⟩

/-- The base in a world. -/
def Cell.base(c : Cell) (w : W) : Nat := c.b + if c.sh w then shD else 0

/-- The object in a world. -/
def Cell.obj (c : Cell) (w : W) : MemoryObject :=
  { base := UInt64.ofNat (c.base w), size := c.n, live := true, frame := c.fr }

variable [NumB]

/-- The geometry of the cells. -/
structure Geo (H : List Cell) : Prop where
  bound : ∀ c ∈ H, c.b + c.n < gapQ
  pos : ∀ c ∈ H, 65536 ≤ c.b
  sh0 : ∀ c ∈ H, c.sh none = false
  shft : ∀ c ∈ H, ∃ w, c.sh w = true
  sep : ∀ c ∈ H, ∀ c' ∈ H, c ≠ c' → ∃ w, c.sh w ≠ c'.sh w
  disj : ∀ c ∈ H, ∀ c' ∈ H, c ≠ c' → c.b + c.n < c'.b ∨ c'.b + c'.n < c.b
  al : ∀ c ∈ H, c.b % 8 = 0 ∧ c.y % 8 = 0 ∧ c.n % 8 = 0
  /-- Without number objects no cell is one. -/
  old : NumB.k = none → ∀ c ∈ H, c.num = false

omit [NumB] in
theorem Cell.num_false {c : Cell} (h : c.b % 16 = 0) : c.num = false := by simp [Cell.num, h]

omit [NumB] in
theorem Cell.af_eq {c : Cell} (h : c.num = false) : c.af = c.fr := by simp [Cell.af, h]

omit [NumB] in
/-- A block of the arena is a heap cell that is no number. -/
theorem Cell.af_none {c : Cell} : c.af = none ↔ c.fr = none ∧ c.num = false := by
  unfold Cell.af; cases c.num <;> simp

theorem Cell.base_none {H : List Cell} (hG : Geo H) {c : Cell} (hc : c ∈ H) : c.base none = c.b := by
  simp [Cell.base, hG.sh0 c hc]

theorem Cell.base_lt {H : List Cell} (hG : Geo H) {c : Cell} (hc : c ∈ H) (w : W) :
    c.base w + c.n < 2 ^ 64 := by
  have := hG.bound c hc
  simp only [Cell.base, gapQ, shD] at *
  split <;> omega

theorem Cell.base_mod {H : List Cell} (hG : Geo H) {c : Cell} (hc : c ∈ H) (w : W) :
    c.base w % 8 = 0 := by
  have := (hG.al c hc).1
  simp only [Cell.base, shD]
  split <;> omega

omit [NumB] in
/-- The mark of a number cell is the same in every world. -/
theorem Cell.base_num (c : Cell) (w : W) : c.base w % 16 = 8 ↔ c.num = true := by
  simp only [Cell.base, shD, Cell.num, decide_eq_true_eq]
  split <;> omega

omit [NumB]

/-! ## Outcomes -/

/-- The outcomes of the worlds and the outcome of the arena run. -/
def SimO {α β : Type} (x : W → Interp α) (y : Interp β) (R : (W → α) → β → Prop) : Prop :=
  (∃ e, y = .fail e) ∨ (∃ e, x none = .fail e) ∨ (∃ w e, x w = .ub e) ∨
    ∃ a b, (∀ w, x w = .ok (a w)) ∧ y = .ok b ∧ R a b

theorem SimO.bind {α β γ δ : Type} {x : W → Interp α} {y : Interp β} {R : (W → α) → β → Prop}
    {f : W → α → Interp γ} {g : β → Interp δ} {S : (W → γ) → δ → Prop} (h : SimO x y R)
    (hf : ∀ a b, R a b → SimO (fun w => f w (a w)) (g b) S) :
    SimO (fun w => x w >>= f w) (y >>= g) S := by
  rcases h with ⟨e, h⟩ | ⟨e, h⟩ | ⟨w, e, h⟩ | ⟨a, b, h1, h2, h3⟩
  · exact .inl ⟨e, by rw [h]; rfl⟩
  · exact .inr (.inl ⟨e, by simp only [h]; rfl⟩)
  · exact .inr (.inr (.inl ⟨w, e, by simp only [h]; rfl⟩))
  · have := hf a b h3
    simp only [h1, h2, Interp.bind_ok]
    exact this

theorem SimO.ok {α β : Type} {R : (W → α) → β → Prop} {a : W → α} {b : β} (h : R a b) :
    SimO (fun w => .ok (a w)) (.ok b) R := .inr (.inr (.inr ⟨a, b, fun _ => rfl, rfl, h⟩))

theorem SimO.mono {α β : Type} {x : W → Interp α} {y : Interp β} {R S : (W → α) → β → Prop}
    (h : SimO x y R) (hRS : ∀ a b, R a b → S a b) : SimO x y S :=
  h.imp_right (Or.imp_right (Or.imp_right fun ⟨a, b, h1, h2, h3⟩ => ⟨a, b, h1, h2, hRS a b h3⟩))

theorem SimO.congr {α β : Type} {x x' : W → Interp α} {y y' : Interp β} {R : (W → α) → β → Prop}
    (h : SimO x y R) (hx : ∀ w, x' w = x w) (hy : y' = y) : SimO x' y' R := by
  obtain rfl : x' = x := funext hx
  subst hy; exact h

/-! ## Accesses -/

/-- `k` bytes from the address `a` lie in one of the cells `L`, placed as in the world `w`. -/
def InW (L : List Cell) (w : W) (a k : Nat) : Prop :=
  ∃ c ∈ L, c.base w ≤ a ∧ a + k ≤ c.base w + c.n

variable [NumB]

/-- **An access through a pointer into the cell `c`** that every world allows lies inside `c`. -/
theorem hit_cell {H L : List Cell} (hG : Geo H) (hL : ∀ c ∈ L, c ∈ H) {c : Cell} (hc : c ∈ H)
    {off k : Nat} (ho : off < 2 ^ 64) (hk : 0 < k)
    (h : ∀ w, InW L w ((c.base w + off) % 2 ^ 64) k) : c ∈ L ∧ off + k ≤ c.n := by
  obtain ⟨j, hj, h1, h2⟩ := h none
  have hjH := hL j hj
  rw [Cell.base_none hG hc, Cell.base_none hG hjH] at *
  have bj := hG.bound j hjH
  have bc := hG.bound c hc
  by_cases hcj : c = j
  · subst hcj
    refine ⟨hj, ?_⟩
    simp only [gapQ] at *
    omega
  · exfalso
    obtain ⟨w, hw⟩ := hG.sep c hc j hjH hcj
    obtain ⟨i, hi, h3, h4⟩ := h w
    have hiH := hL i hi
    have bi := hG.bound i hiH
    have key : i = j ∨ i.b + i.n < j.b ∨ j.b + j.n < i.b := by
      by_cases e : i = j
      · exact .inl e
      · exact .inr (hG.disj i hiH j hjH e)
    simp only [Cell.base, gapQ, shD] at *
    cases h5 : c.sh w <;> cases h6 : j.sh w <;> simp only [h5, h6, ne_eq, not_true_eq_false,
      reduceCtorEq, not_false_eq_true] at hw
    all_goals
      rcases key with rfl | key
      · simp only [h5, h6, ite_true, ite_false, Bool.false_eq_true] at *
        omega
      · cases h7 : i.sh w <;> simp only [h5, h6, h7, ite_true, ite_false, Bool.false_eq_true] at * <;>
          omega

/-- **An access through a number** is not allowed in every world. -/
theorem hit_clean {H L : List Cell} (hG : Geo H) (hL : ∀ c ∈ L, c ∈ H) {a k : Nat} (hk : 0 < k)
    (h : ∀ w, InW L w a k) : False := by
  obtain ⟨j, hj, h1, h2⟩ := h none
  have hjH := hL j hj
  rw [Cell.base_none hG hjH] at *
  have bj := hG.bound j hjH
  obtain ⟨w, hw⟩ := hG.shft j hjH
  obtain ⟨i, hi, h3, h4⟩ := h w
  have hiH := hL i hi
  have bi := hG.bound i hiH
  have key : i = j ∨ i.b + i.n < j.b ∨ j.b + j.n < i.b := by
    by_cases e : i = j
    · exact .inl e
    · exact .inr (hG.disj i hiH j hjH e)
  simp only [Cell.base, gapQ, shD] at *
  rcases key with rfl | key
  · simp only [hw, ite_true] at *
    omega
  · cases h7 : i.sh w <;> simp only [hw, h7, ite_true, ite_false, Bool.false_eq_true] at * <;> omega

/-! ## The live objects of a world -/

/-- The live objects of the memory `m` are the cells `L` in the world `w`. -/
def LiveIs (L : List Cell) (w : W) (m : MemoryState) : Prop :=
  m.objects.toList.filter (·.live) = L.map (·.obj w)

/-- An access that is not undefined behaviour lies in a cell. -/
theorem inW_of_check {H L : List Cell} (hG : Geo H) (hL : ∀ c ∈ L, c ∈ H) {w : W} {m : MemoryState}
    (h : LiveIs L w m) {p : Pointer} {k : UInt64} (hk : k ≠ 0) {u : Unit}
    (hc : m.checkAccess p k = .ok u) : InW L w p.address.toNat k.toNat := by
  unfold MemoryState.checkAccess at hc
  simp only [hk, ite_false, Interp.pure_eq, Interp.bind_ok] at hc
  split at hc
  · rename_i ha
    rw [Array.any_eq_true'] at ha
    obtain ⟨o, ho, ha⟩ := ha
    simp only [Bool.and_eq_true, MemoryObject.holds, decide_eq_true_eq] at ha
    have : o ∈ L.map (·.obj w) := by
      rw [← h]; exact List.mem_filter.2 ⟨Array.mem_toList_iff.2 ho, ha.1⟩
    obtain ⟨c, hcL, rfl⟩ := List.mem_map.1 this
    have hlt := Cell.base_lt hG (hL c hcL) w
    refine ⟨c, hcL, ?_⟩
    have h2 := ha.2
    simp only [Cell.obj] at h2
    rwa [UInt64.toNat_ofNat_of_lt' (show c.base w < 2 ^ 64 by omega)] at h2
  · cases hc

/-- An access inside a cell is allowed. -/
theorem check_of_inW {H L : List Cell} (hG : Geo H) (hL : ∀ c ∈ L, c ∈ H) {w : W} {m : MemoryState}
    (h : LiveIs L w m) {p : Pointer} {k : UInt64}
    (hc : InW L w p.address.toNat k.toNat) : m.checkAccess p k = .ok () := by
  obtain ⟨c, hcL, h1, h2⟩ := hc
  have hlt := Cell.base_lt hG (hL c hcL) w
  unfold MemoryState.checkAccess
  split
  · rfl
  · rw [if_pos]
    · rfl
    · rw [Array.any_eq_true']
      have : c.obj w ∈ m.objects.toList.filter (·.live) := by
        rw [h]; exact List.mem_map_of_mem hcL
      obtain ⟨h3, h4⟩ := List.mem_filter.1 this
      refine ⟨c.obj w, Array.mem_toList_iff.1 h3, ?_⟩
      simp only [Bool.and_eq_true, MemoryObject.holds, decide_eq_true_eq]
      refine ⟨h4, ?_⟩
      simp only [Cell.obj]
      rw [UInt64.toNat_ofNat_of_lt' (show c.base w < 2 ^ 64 by omega)]
      exact ⟨h1, h2⟩

end PureVeir.Proof.Arena
