module

public import PureVeir.Proof.Mpn.FftTable

/-!
# The transforms on words

`RepB p c m n F a`: the array `a` has `n` blocks of `m` words below `c p`, and block `b` holds the numbers `F b`. The loops
over blocks and the recursion by quarters both give the transforms of the tree theorem: `fwd_rep`, `inv_rep`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind

variable {R : Type _} [CommRing R]

attribute [local instance] Semiring.natCast

/-- The word `x` is below `c p` and stands for `r`. -/
def Is (p c : Nat) (x : Nat) (r : R) : Prop := x < c * p ∧ (x : R) = r

/-- `m` words for the numbers `f`. -/
def Rep (p c m : Nat) (f : Nat → R) (a : List Nat) : Prop := a.length = m ∧ ∀ j, j < m → Is p c (a.getD j 0) (f j)

/-- `n` blocks of `m` words. -/
def RepB (p c m n : Nat) (F : Nat → Nat → R) (a : List Nat) : Prop :=
  a.length = n * m ∧ ∀ b j, b < n → j < m → Is p c (a.getD (b * m + j) 0) (F b j)

theorem Is.trans {p c x : Nat} {r s : R} (h : Is p c x r) (e : r = s) : Is p c x s := e ▸ h

theorem rep_pair {p c x y : Nat} {f : Nat → R} (hx : Is p c x (f 0)) (hy : Is p c y (f 1)) : Rep p c 2 f [x, y] :=
  ⟨by simp, fun j hj => match j, hj with
    | 0, _ => hx
    | 1, _ => hy⟩

theorem Rep.congr {p c m : Nat} {f g : Nat → R} {a : List Nat} (h : Rep p c m f a) (e : ∀ j, j < m → f j = g j) :
    Rep p c m g a := ⟨h.1, fun j hj => e j hj ▸ h.2 j hj⟩

theorem RepB.congr {p c m n : Nat} {F G : Nat → Nat → R} {a : List Nat} (h : RepB p c m n F a)
    (e : ∀ b j, b < n → j < m → F b j = G b j) : RepB p c m n G a := ⟨h.1, fun b j hb hj => e b j hb hj ▸ h.2 b j hb hj⟩

theorem repB_one {p c m : Nat} {F : Nat → Nat → R} {a : List Nat} : RepB p c m 1 F a ↔ Rep p c m (F 0) a := by
  constructor
  · intro h
    refine ⟨by simpa using h.1, fun j hj => ?_⟩
    have := h.2 0 j (by decide) hj; simpa using this
  · intro h
    refine ⟨by simpa using h.1, fun b j hb hj => ?_⟩
    obtain rfl : b = 0 := by omega
    have := h.2 j hj; simpa using this

theorem mul_add_lt {b n m j : Nat} (hb : b < n) (hj : j < m) : b * m + j < n * m :=
  calc b * m + j < b * m + m := by omega
    _ = (b + 1) * m := (Nat.succ_mul _ _).symm
    _ ≤ n * m := Nat.mul_le_mul_right _ hb

/-- Blocks of `4q` words are four times as many blocks of `q` words. -/
theorem repB_split {p c' q n : Nat} {F : Nat → Nat → R} {a : List Nat} :
    RepB p c' (4 * q) n F a ↔ RepB p c' q (4 * n) (fun b j => F (b / 4) (b % 4 * q + j)) a := by
  have e : ∀ b j, b / 4 * (4 * q) + (b % 4 * q + j) = b * q + j := fun b j => by
    have h : b * q = (4 * (b / 4) + b % 4) * q := by rw [Nat.div_add_mod]
    rw [h, Nat.add_mul]; grind
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; grind, fun b j hb hj => ?_⟩
    have := h2 (b / 4) (b % 4 * q + j) (by omega) (mul_add_lt (Nat.mod_lt _ (by decide)) hj)
    rwa [e] at this
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1]; grind, fun b j hb hj => ?_⟩
    have hq : 0 < q := by omega
    have h3 : j / q < 4 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hj)
    have key : ∀ c r, c < 4 → r < q → Is p c' (a.getD (b * (4 * q) + (c * q + r)) 0) (F b (c * q + r)) := by
      intro c r hc hr
      have := h2 (4 * b + c) r (by omega) hr
      rw [← e] at this
      simp only [show (4 * b + c) / 4 = b by omega, show (4 * b + c) % 4 = c by omega] at this
      exact this
    have := key (j / q) (j % q) h3 (Nat.mod_lt _ hq)
    rwa [Nat.div_add_mod'] at this

/-- One block as four quarters. -/
theorem rep_quarters {p c q : Nat} {f : Nat → R} {a : List Nat} :
    Rep p c (4 * q) f a ↔ RepB p c q 4 (fun b j => f (b * q + j)) a := by
  rw [← repB_one (F := fun _ => f), repB_split]
  constructor <;> exact fun h => h.congr fun b j hb hj => by simp only [Nat.mod_eq_of_lt (show b < 4 from hb)]

/-- The loop over the blocks. -/
theorem blocks_rep {p c c' m : Nat} {op : Nat → List Nat → List Nat} : ∀ {n first : Nat} {F G : Nat → Nat → R} {a : List Nat},
    (∀ b x, b < n → Rep p c m (F b) x → Rep p c' m (G b) (op (first + b) x)) → RepB p c m n F a →
    RepB p c' m n G (blocks m op n first a)
  | 0, _, _, _, _, _, _ => ⟨by simp [blocks], fun _ _ h => absurd h (by omega)⟩
  | n + 1, first, F, G, a, hop, h => by
    obtain ⟨h1, h2⟩ := h
    have h3 : (n + 1) * m = m + n * m := by rw [Nat.succ_mul, Nat.add_comm]
    have hx : Rep p c m (F 0) (a.take m) := ⟨by rw [List.length_take]; omega, fun j hj => by
      have := h2 0 j (by omega) hj
      rw [Nat.zero_mul, Nat.zero_add] at this
      rwa [getD_take hj]⟩
    have hy : RepB p c m n (fun b => F (b + 1)) (a.drop m) := ⟨by rw [List.length_drop]; omega, fun b j hb hj => by
      have := h2 (b + 1) j (by omega) hj
      rwa [getD_drop, ← Nat.add_assoc, Nat.add_comm m, ← Nat.succ_mul]⟩
    have ihx := hop 0 _ (by omega) hx
    rw [Nat.add_zero] at ihx
    have ihy := blocks_rep (first := first + 1) (G := fun b => G (b + 1))
      (fun b x hb hx => by
        have := hop (b + 1) x (by omega) hx
        rwa [show first + (b + 1) = first + 1 + b by omega] at this) hy
    refine ⟨by rw [blocks, List.length_append, ihx.1, ihy.1]; omega, fun b j hb hj => ?_⟩
    rw [blocks]
    cases b with
    | zero => rw [Nat.zero_mul, Nat.zero_add, getD_append_lt (by rw [ihx.1]; exact hj)]; exact ihx.2 j hj
    | succ b =>
      rw [Nat.succ_mul, Nat.add_comm (b * m), Nat.add_assoc, getD_append_add ihx.1]
      exact ihy.2 b j (by omega) hj

/-- The loop over the quarters. -/
theorem quad_rep {p c c' q : Nat} {Fn : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat} {F G : Nat → Nat → R} {a : List Nat}
    (hF : ∀ j x0 x1 x2 x3, j < q → Is p c x0 (F 0 j) → Is p c x1 (F 1 j) → Is p c x2 (F 2 j) → Is p c x3 (F 3 j) →
      Is p c' (Fn x0 x1 x2 x3).1 (G 0 j) ∧ Is p c' (Fn x0 x1 x2 x3).2.1 (G 1 j) ∧
        Is p c' (Fn x0 x1 x2 x3).2.2.1 (G 2 j) ∧ Is p c' (Fn x0 x1 x2 x3).2.2.2 (G 3 j))
    (h : RepB p c q 4 F a) : RepB p c' q 4 G (quad q Fn a) := by
  have hj := fun j (hj : j < q) => hF j _ _ _ _ hj (h.2 0 j (by decide) hj) (h.2 1 j (by decide) hj)
    (h.2 2 j (by decide) hj) (h.2 3 j (by decide) hj)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Nat.add_comm q, Nat.add_comm (2 * q), Nat.add_comm (3 * q)] at hj
  refine ⟨by simp only [quad, List.length_append, List.length_map, List.length_range]; omega, fun b j hb hjq => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := hj j hjq
  unfold quad
  have hl : ∀ f : Nat → Nat, ((List.range q).map f).length = q := fun f => by simp
  rw [List.append_assoc, List.append_assoc]
  match b, hb with
  | 0, _ => rw [Nat.zero_mul, Nat.zero_add, getD_append_lt (by rw [hl]; exact hjq), getD_map_range hjq]; exact h0
  | 1, _ =>
    rw [Nat.one_mul, getD_append_add (hl _), getD_append_lt (by rw [hl]; exact hjq), getD_map_range hjq]; exact h1
  | 2, _ =>
    rw [show 2 * q + j = q + (q + j) by omega, getD_append_add (hl _), getD_append_add (hl _),
      getD_append_lt (by rw [hl]; exact hjq), getD_map_range hjq]
    exact h2
  | 3, _ =>
    rw [show 3 * q + j = q + (q + (q + j)) by omega, getD_append_add (hl _), getD_append_add (hl _),
      getD_append_add (hl _), getD_map_range hjq]
    exact h3

theorem quot_eq {c q j : Nat} (h : j < q) : (c * q + j) / q = c := by
  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
theorem rem_eq {c q j : Nat} (h : j < q) : (c * q + j) % q = j := by
  rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt h]

/-! ## The butterflies -/

section
variable {p : Nat} (hp : (p : R) = 0) (hlt : p < 2 ^ 62) (h0 : 0 < p)
include hp hlt h0

theorem is_red {x : Nat} {r : R} (h : Is p 4 x r) : Is p 2 (red x (2 * p)) r :=
  ⟨red_lt (by have := h.1; omega) (by have := h.1; omega), by rw [red_cast hp (by have := h.1; omega)]; exact h.2⟩

omit hp in
theorem is_add {x y : Nat} {r s : R} (h : Is p 2 x r) (h' : Is p 2 y s) : Is p 4 (wAdd x y) (r + s) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  rw [wAdd_eq (by omega)]; exact ⟨by omega, by rw [cast_add, h2, h4]⟩

theorem is_sub {x y : Nat} {r s : R} (h : Is p 2 x r) (h' : Is p 2 y s) : Is p 4 (wAdd (wSub x y) (2 * p)) (r - s) := by
  obtain ⟨h1, h2⟩ := h; obtain ⟨h3, h4⟩ := h'
  rw [wAdd_wSub (by omega) (by omega) (by omega)]
  refine ⟨by omega, ?_⟩
  have := congrArg (Nat.cast (R := R)) (show x + 2 * p - y + y = x + 2 * p by omega)
  rw [cast_add, cast_add, cast_mul_p hp, h2, h4] at this
  grind

theorem is_mul {x : Nat} {t : Tw} {r s : R} (hx : x < 2 ^ 64) (h : (x : R) = r) (ht : TwIs p t s) :
    Is p 2 (mulLazy x t p) (r * s) :=
  ⟨(mulLazy_spec hlt h0 ht.1 hx).1, by rw [mulLazy_cast hp hlt h0 ht.1 hx, h, ht.2]⟩

theorem is_mul4 {x : Nat} {t : Tw} {r s : R} (h : Is p 4 x r) (ht : TwIs p t s) : Is p 2 (mulLazy x t p) (r * s) :=
  is_mul hp hlt h0 (by have := h.1; omega) h.2 ht

theorem bf4_is {w1 w2 w3 : Tw} {t1 t2 t3 r0 r1 r2 r3 : R} {x0 x1 x2 x3 : Nat} (hw1 : TwIs p w1 t1) (hw2 : TwIs p w2 t2)
    (hw3 : TwIs p w3 t3) (hx0 : Is p 4 x0 r0) (hx1 : Is p 4 x1 r1) (hx2 : Is p 4 x2 r2) (hx3 : Is p 4 x3 r3) :
    Is p 4 (bf4 p w1 w2 w3 x0 x1 x2 x3).1 (r0 + r2 * t1 + (r1 + r3 * t1) * t2) ∧
      Is p 4 (bf4 p w1 w2 w3 x0 x1 x2 x3).2.1 (r0 + r2 * t1 - (r1 + r3 * t1) * t2) ∧
      Is p 4 (bf4 p w1 w2 w3 x0 x1 x2 x3).2.2.1 (r0 - r2 * t1 + (r1 - r3 * t1) * t3) ∧
      Is p 4 (bf4 p w1 w2 w3 x0 x1 x2 x3).2.2.2 (r0 - r2 * t1 - (r1 - r3 * t1) * t3) := by
  have a0 := is_red hp hlt h0 hx0
  have a1 := is_red hp hlt h0 hx1
  have a2 := is_mul4 hp hlt h0 hx2 hw1
  have a3 := is_mul4 hp hlt h0 hx3 hw1
  have b0 := is_red hp hlt h0 (is_add hlt h0 a0 a2)
  have b2 := is_red hp hlt h0 (is_sub hp hlt h0 a0 a2)
  have b1 := is_mul4 hp hlt h0 (is_add hlt h0 a1 a3) hw2
  have b3 := is_mul4 hp hlt h0 (is_sub hp hlt h0 a1 a3) hw3
  exact ⟨is_add hlt h0 b0 b1, is_sub hp hlt h0 b0 b1, is_add hlt h0 b2 b3, is_sub hp hlt h0 b2 b3⟩

theorem bf2_is {w : Tw} {t r0 r1 : R} {x0 x1 : Nat} (hw : TwIs p w t) (hx0 : Is p 4 x0 r0) (hx1 : Is p 4 x1 r1) :
    Is p 4 (bf2 p w x0 x1).1 (r0 + r1 * t) ∧ Is p 4 (bf2 p w x0 x1).2 (r0 - r1 * t) := by
  have a0 := is_red hp hlt h0 hx0
  have a1 := is_mul4 hp hlt h0 hx1 hw
  exact ⟨is_add hlt h0 a0 a1, is_sub hp hlt h0 a0 a1⟩

theorem bi2_is {v : Tw} {t r0 r1 : R} {x0 x1 : Nat} (hw : TwIs p v t) (hx0 : Is p 2 x0 r0) (hx1 : Is p 2 x1 r1) :
    Is p 2 (bi2 p v x0 x1).1 (r0 + r1) ∧ Is p 2 (bi2 p v x0 x1).2 ((r0 - r1) * t) :=
  ⟨is_red hp hlt h0 (is_add hlt h0 hx0 hx1), is_mul4 hp hlt h0 (is_sub hp hlt h0 hx0 hx1) hw⟩

theorem bi4_is {v1 v2 v3 : Tw} {t1 t2 t3 r0 r1 r2 r3 : R} {x0 x1 x2 x3 : Nat} (hw1 : TwIs p v1 t1) (hw2 : TwIs p v2 t2)
    (hw3 : TwIs p v3 t3) (hx0 : Is p 2 x0 r0) (hx1 : Is p 2 x1 r1) (hx2 : Is p 2 x2 r2) (hx3 : Is p 2 x3 r3) :
    Is p 2 (bi4 p v1 v2 v3 x0 x1 x2 x3).1 (r0 + r1 + (r2 + r3)) ∧
      Is p 2 (bi4 p v1 v2 v3 x0 x1 x2 x3).2.1 ((r0 - r1) * t2 + (r2 - r3) * t3) ∧
      Is p 2 (bi4 p v1 v2 v3 x0 x1 x2 x3).2.2.1 ((r0 + r1 - (r2 + r3)) * t1) ∧
      Is p 2 (bi4 p v1 v2 v3 x0 x1 x2 x3).2.2.2 (((r0 - r1) * t2 - (r2 - r3) * t3) * t1) := by
  have b0 := is_red hp hlt h0 (is_add hlt h0 hx0 hx1)
  have b1 := is_mul4 hp hlt h0 (is_sub hp hlt h0 hx0 hx1) hw2
  have b2 := is_red hp hlt h0 (is_add hlt h0 hx2 hx3)
  have b3 := is_mul4 hp hlt h0 (is_sub hp hlt h0 hx2 hx3) hw3
  exact ⟨is_red hp hlt h0 (is_add hlt h0 b0 b2), is_red hp hlt h0 (is_add hlt h0 b1 b3),
    is_mul4 hp hlt h0 (is_sub hp hlt h0 b0 b2) hw1, is_mul4 hp hlt h0 (is_sub hp hlt h0 b1 b3) hw1⟩

end

end PureVeir.Proof.Mpn.Fft
