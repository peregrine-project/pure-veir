module

public import PureVeir.Proof.RcRet.Bud
public import PureVeir.Proof.InlineDec.Basic

/-!
# A memory that fits a budget

`Fits G Tk B m`: the references of the counted heap and the budget stay below `2 ^ 32`; the memory `m` has the bytes
of the budget below the limit `LimB.lim`; and no live object belongs to a frame of a finished call (`Arena`), which the
runtime functions on numbers need.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-- The end of the memory the run may use, and the frame depth at which it starts. -/
class LimB where
  lim : Nat
  base : Nat

/-- No live object belongs to a frame above the depth `d`, and the memory is at the depth `d` at least. -/
structure Arena (d : Nat) (m : MemoryState) : Prop where
  depth : d ≤ m.depth
  dead : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → ∀ k, o.frame = some k → d < k → o.live = false

section
variable {d : Nat} {m m' : MemoryState} {F : List CEnt}

theorem Arena.of_nla (h : NLA m) : Arena m.depth m :=
  ⟨Nat.le_refl _, fun _ o ho k hk hlt => h o (Array.mem_of_getElem? ho) k hk hlt⟩

theorem Arena.nla (h : Arena d m) : NLA m := fun o ho k hk hlt => by
  obtain ⟨i, hi⟩ := Array.getElem?_of_mem ho
  exact h.dead i o hi k hk (Nat.lt_of_le_of_lt h.depth hlt)

theorem Arena.frame (h : Arena d m) (hF : PureVeir.Proof.DFrame F m m') (hd : d ≤ m'.depth) : Arena d m' := by
  refine ⟨hd, fun i o' ho' k hk hlt => ?_⟩
  have hi : i < m.objects.size := by rw [← hF.size]; exact (Array.getElem?_eq_some_iff.mp ho').1
  obtain ⟨o₂, h1, -, -, h2, h3⟩ := hF.kill i _ (Array.getElem?_eq_getElem hi)
  rw [ho'] at h1; cases h1
  have := h.dead i _ (Array.getElem?_eq_getElem hi) k (h2 ▸ hk) hlt
  cases hl : o'.live with
  | false => rfl
  | true => rw [h3 hl] at this; exact this

/-- New objects without a frame. -/
theorem Arena.grow (h : Arena d m) (hd : m'.depth = m.depth)
    (ho : ∀ (i : Nat) (o : MemoryObject), m.objects[i]? = some o → m'.objects[i]? = some o)
    (hn : ∀ (i : Nat) (o : MemoryObject), m'.objects[i]? = some o → m.objects.size ≤ i → o.frame = none) :
    Arena d m' := by
  refine ⟨hd ▸ h.depth, fun i o' ho' k hk hlt => ?_⟩
  by_cases hi : i < m.objects.size
  · have h1 := ho i _ (Array.getElem?_eq_getElem hi)
    rw [ho'] at h1; cases h1
    exact h.dead i _ (Array.getElem?_eq_getElem hi) k hk hlt
  · rw [hn i o' ho' (by omega)] at hk; cases hk

theorem Arena.push (h : Arena d m) {o : MemoryObject} (hd : m'.depth = m.depth) (ho : m'.objects = m.objects.push o)
    (hf : o.frame = none) : Arena d m' := by
  refine h.grow hd (fun i o' h1 => ?_) fun i o' h1 h2 => ?_
  · have := (Array.getElem?_eq_some_iff.mp h1).1
    rw [ho, Array.getElem?_push_lt this, ← h1, Array.getElem?_eq_getElem this]
  · rw [ho, Array.getElem?_push] at h1
    split at h1
    · cases h1; exact hf
    · have := (Array.getElem?_eq_some_iff.mp h1).1; omega

theorem Arena.congr (h : Arena d m) (hd : m'.depth = m.depth) (ho : m'.objects = m.objects) : Arena d m' :=
  h.grow hd (fun _ _ h1 => ho ▸ h1) fun i o h1 h2 => by
    have := (Array.getElem?_eq_some_iff.mp h1).1; rw [ho] at this; omega
end

@[simp] theorem Bud.sub_zero (B : Bud) : B - (⟨0, 0⟩ : Bud) = B := rfl
@[simp] theorem Bud.add_zero (B : Bud) : B + (⟨0, 0⟩ : Bud) = B := rfl

variable [NumM] [LiveB] [LimB]

/-- The references of the counted heap with the budget fit in a count word, the bytes of the budget in the memory, and
    no frame of a finished call is live. -/
structure Fits (G : List CEnt) (Tk : List Nat) (B : Bud) (m : MemoryState) : Prop where
  refs : total G Tk + B.r < 2 ^ 32
  room : Room LimB.lim B.b m
  arena : Arena LimB.base m

variable {G G' F : List CEnt} {Tk Tk' : List Nat} {B B' : Bud} {m m' : MemoryState}

/-- Less references and less bytes on a memory with the same objects. -/
theorem Fits.of (h : Fits G Tk B m) (hF : DFrame F m m') (hd : LimB.base ≤ m'.depth)
    (hr : total G' Tk' + B'.r ≤ total G Tk + B.r) (hb : B'.b ≤ B.b) : Fits G' Tk' B' m' :=
  ⟨Nat.lt_of_le_of_lt hr h.1, (hF.room h.2).sub hb, h.arena.frame hF.base hd⟩

theorem Fits.same (h : Fits G Tk B m) (hr : total G' Tk' + B'.r ≤ total G Tk + B.r) (hb : B'.b ≤ B.b) :
    Fits G' Tk' B' m := h.of (DFrame.refl [] m) h.arena.depth hr hb

theorem Fits.frame (h : Fits G Tk B m) (hF : DFrame F m m') (hd : LimB.base ≤ m'.depth) : Fits G Tk B m' :=
  h.of hF hd (Nat.le_refl _) (Nat.le_refl _)

theorem Fits.budget (h : Fits G Tk B m) (hB : B' ≤ B) : Fits G Tk B' m :=
  h.same (by have := hB.1; omega) hB.2

/-- One reference more, paid from the budget. -/
theorem Fits.cons {p : Nat} (h : Fits G Tk B m) (hB : 1 ≤ B) : Fits G (p :: Tk) (B - 1) m := by
  refine h.same ?_ ?_
  · have := hB.1
    simp only [total, List.length_cons, Bud.sub_r, Bud.ofNat_r] at this ⊢; omega
  · simp only [Bud.sub_b]; omega

end PureVeir.Proof.RcRet
