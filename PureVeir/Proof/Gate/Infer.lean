module

public import PureVeir.Proof.RCBorrowPassFrag
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# What borrow inference guarantees

`RCB.inferBorrow` computes ownership flags by a bounded iteration that only adds owned parameters. For the
ownership check two facts are enough, and they hold after any number of rounds, so the bound of the iteration
plays no part:

* `infer_keep`: the entry points, and the functions that a reached body stores in a closure, own all their
  parameters;
* `infer_rets`: a parameter that the body returns is owned.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Compiler.RCB (Sig)

/-- `S'` owns what `S` owns. -/
def SLe (S S' : Sig) : Prop := ∀ f i, S.owned f i = true → S'.owned f i = true

theorem SLe.refl (S : Sig) : SLe S S := fun _ _ h => h
theorem SLe.trans {A B C : Sig} (h : SLe A B) (h' : SLe B C) : SLe A C := fun f i hf => h' f i (h f i hf)

theorem owned_set (S : Sig) (g f : Name) (fl : List Bool) (i : Nat) :
    (S.set g fl).owned f i = if f = g then fl.getD i true else S.owned f i := by
  unfold RCB.Sig.owned RCB.Sig.flags RCB.Sig.set
  rw [List.find?_cons]
  by_cases h : f = g
  · subst h; simp
  · have h1 : (g == f) = false := by simpa using Ne.symm h
    simp only [h1, if_neg h]
    have : (S.filter (·.1 != g)).find? (·.1 == f) = S.find? (·.1 == f) := by
      rw [List.find?_filter]
      congr 1
      funext x
      by_cases h2 : x.1 = f
      · have : (x.1 != g) = true := by rw [h2]; simpa using h
        simp only [this, Bool.true_and]
        by_cases h3 : x.1 = f <;> simp [h3]
      · have : (x.1 == f) = false := by simpa using h2
        simp [this]
    rw [this]

theorem getD_zipIdx_map {α : Type} (g : α × Nat → Bool) : ∀ (l : List α) (n i : Nat),
    ((l.zipIdx n).map g).getD i true = match l[i]? with | some a => g (a, n + i) | none => true
  | [], n, i => by simp
  | a :: l, n, 0 => by simp
  | a :: l, n, i + 1 => by
    have := getD_zipIdx_map g l (n + 1) i
    rw [show n + 1 + i = n + (i + 1) from by omega] at this
    simpa using this

theorem sle_set {S : Sig} {g : Name} {fl : List Bool} (h : ∀ i, S.owned g i = true → fl.getD i true = true) :
    SLe S (S.set g fl) := by
  intro f i hf
  rw [owned_set]
  split
  · rename_i e; exact h i (e ▸ hf)
  · exact hf

theorem sle_foldl {α : Type} {g : Sig → α → Sig} (h : ∀ S a, SLe S (g S a)) : ∀ (l : List α) (S : Sig),
    SLe S (l.foldl g S)
  | [], S => .refl S
  | a :: l, S => (h S a).trans (sle_foldl h l (g S a))

theorem sle_tailRound (projB : Bool) (P : IProg) (S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) :
    SLe S (RCB.tailRound projB P S f d b) := by
  unfold RCB.tailRound
  refine sle_foldl (fun S a => ?_) _ S
  obtain ⟨g, ys⟩ := a
  dsimp only
  split
  · refine sle_set fun i hi => ?_
    rw [getD_zipIdx_map]
    split
    · simp only [Nat.zero_add, hi, Bool.true_or]
    · rfl
  · exact .refl S

theorem ownRound_ge (P : IProg) (R S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) (i : Nat)
    (h : S.owned f i = true) : (RCB.ownRound P R S f d b).getD i true = true := by
  unfold RCB.ownRound
  dsimp only
  rw [getD_zipIdx_map]
  split
  · simp only [Nat.zero_add, h, Bool.true_or]
  · rfl

theorem ownRound_rets (P : IProg) (R S : Sig) (f : Name) (d : Decl .impure) (b : Code .impure) (i : Nat)
    {p : Param .impure} (hp : d.params.toList[i]? = some p) (h : p.fvarId ∈ RCB.rets [] b) :
    (RCB.ownRound P R S f d b).getD i true = true := by
  unfold RCB.ownRound
  dsimp only
  rw [getD_zipIdx_map, hp]
  simp only [Bool.or_eq_true]
  exact .inr (List.contains_iff_mem.2 (List.mem_append_right _ h))

/-- The signature owns the parameters that the body of `f` returns. -/
def RetOwned (P : IProg) (S : Sig) (f : Name) : Prop :=
  ∀ d b, RCB.bodyOf P f = some (d, b) → ∀ i p, d.params.toList[i]? = some p → p.fvarId ∈ RCB.rets [] b →
    S.owned f i = true

theorem RetOwned.mono {P : IProg} {S S' : Sig} {f : Name} (h : RetOwned P S f) (hs : SLe S S') : RetOwned P S' f :=
  fun d b hb i p hp hr => hs f i (h d b hb i p hp hr)

theorem round_spec (projB : Bool) (P : IProg) (R : Sig) (keep : List Name) : ∀ (fs : List Name) (S : Sig),
    SLe S (RCB.round projB P R fs keep S) ∧
      ∀ f ∈ fs, keep.contains f = false → RetOwned P (RCB.round projB P R fs keep S) f
  | [], S => ⟨.refl S, fun _ h => by cases h⟩
  | g :: fs, S => by
    let S₁ : Sig := if keep.contains g then S else
      match RCB.bodyOf P g with
      | some (d, b) => RCB.tailRound projB P (S.set g (RCB.ownRound P R S g d b)) g d b
      | none => S
    have e : RCB.round projB P R (g :: fs) keep S = RCB.round projB P R fs keep S₁ := rfl
    obtain ⟨h1, h2⟩ := round_spec projB P R keep fs S₁
    have h3 : SLe S S₁ := by
      show SLe S (if keep.contains g then S else _)
      split
      · exact .refl S
      · split
        · rename_i d b _
          exact (sle_set (ownRound_ge P R S g d b)).trans (sle_tailRound _ _ _ _ _ _)
        · exact .refl S
    rw [e]
    refine ⟨h3.trans h1, fun f hf hk => ?_⟩
    rcases List.mem_cons.1 hf with rfl | hf
    · refine RetOwned.mono (fun d b hb i p hp hr => ?_) h1
      show Sig.owned (if keep.contains f then S else _) f i = true
      rw [hk, hb]
      refine sle_tailRound _ _ _ _ _ _ f i ?_
      rw [owned_set, if_pos rfl]
      exact ownRound_rets P R S f d b i hp hr
    · exact h2 f hf hk

theorem go_spec (projB : Bool) (P : IProg) (R : Sig) (fs keep : List Name) : ∀ (n : Nat) (S : Sig),
    SLe S (RCB.inferBorrow.go P projB R fs keep (n + 1) S) ∧
      ∀ f ∈ fs, keep.contains f = false → RetOwned P (RCB.inferBorrow.go P projB R fs keep (n + 1) S) f
  | n, S => by
    obtain ⟨h1, h2⟩ := round_spec projB P R keep fs S
    rw [RCB.inferBorrow.go]
    dsimp only
    split
    · exact ⟨h1, h2⟩
    · match n with
      | 0 => rw [RCB.inferBorrow.go]; exact ⟨h1, h2⟩
      | n + 1 =>
        obtain ⟨h3, -⟩ := go_spec projB P R fs keep n (RCB.round projB P R fs keep S)
        exact ⟨h1.trans h3, fun f hf hk => (h2 f hf hk).mono h3⟩

/-- The names whose parameters are all owned: the entry points and the names in closures. -/
def keepN (P : IProg) (roots : List Name) : List Name :=
  roots ++ (RCB.reach P roots).flatMap fun f => match RCB.bodyOf P f with
    | some (_, b) => RCB.papNames b
    | none => []

/-- The first signature. -/
def sig0 (P : IProg) (roots : List Name) : Sig :=
  (RCB.reach P roots).filterMap fun f => match RCB.bodyOf P f with
    | some (d, _) => some (f, d.params.toList.map fun _ => (keepN P roots).contains f)
    | none => none

theorem inferBorrow_eq (P : IProg) (roots : List Name) (projB : Bool) : ∃ R n, RCB.inferBorrow P roots projB =
    RCB.inferBorrow.go P projB R (RCB.reach P roots) (keepN P roots) (n + 1) (sig0 P roots) := ⟨_, _, rfl⟩

theorem getD_map_const {α : Type} (l : List α) (i : Nat) : (l.map fun _ => true).getD i true = true := by
  induction l generalizing i with
  | nil => simp
  | cons a l ih => cases i <;> simp_all

theorem sig0_owned {P : IProg} {roots : List Name} {f : Name}
    (h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots) (i : Nat) : (sig0 P roots).owned f i = true := by
  unfold RCB.Sig.owned RCB.Sig.flags
  cases hf : (sig0 P roots).find? (·.1 == f) with
  | none => rfl
  | some e =>
    have h1 := List.mem_of_find?_eq_some hf
    have h2 : e.1 = f := by simpa using List.find?_some hf
    obtain ⟨g, hg, h3⟩ := List.mem_filterMap.1 h1
    split at h3
    · cases h3
      obtain rfl : g = f := h2
      rcases h with h | h
      · simp only [Option.map_some, List.contains_iff_mem.2 h]
        exact getD_map_const _ i
      · exact absurd hg h
    · cases h3

/-- **The entry points and the functions in closures own their parameters**, and so does every name that is not
    reached. -/
theorem infer_keep {P : IProg} {roots : List Name} {projB : Bool} {f : Name}
    (h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots) (i : Nat) :
    (RCB.inferBorrow P roots projB).owned f i = true := by
  obtain ⟨R, n, e⟩ := inferBorrow_eq P roots projB
  rw [e]
  exact (go_spec projB P R _ _ n _).1 f i (sig0_owned h i)

/-- **A returned parameter is owned.** -/
theorem infer_rets {P : IProg} {roots : List Name} {projB : Bool} (f : Name) :
    RetOwned P (RCB.inferBorrow P roots projB) f := by
  by_cases h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots
  · exact fun _ _ _ i _ _ _ => infer_keep h i
  · obtain ⟨h1, h2⟩ := not_or.1 h
    obtain ⟨R, n, e⟩ := inferBorrow_eq P roots projB
    rw [e]
    exact (go_spec projB P R _ _ n _).2 f (Classical.not_not.1 h2) (by simpa using h1)

end PureVeir.Proof.RcMain.Gate
