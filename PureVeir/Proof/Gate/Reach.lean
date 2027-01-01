module

public import PureVeir.Proof.RCBorrowPassFrag
public import PureVeir.Proof.RcMain.GateP
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The two worklists are complete

`reachD` (the check) and `RCB.reach` (the passes) compute the names that a program reaches with a bounded number of
steps. A step takes one name from the list, and each name adds the calls of its body once. So the number of calls
is enough:

* `reachD_closed`: the bound of `reachD` is this number, so its result is always closed;
* `reach_spec`: the result of `RCB.reach` is closed when the program has at most `maxNames` calls.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The sum of `c` over the elements of `U` that are not in `acc`. -/
def restSum (c : Name → Nat) (U acc : List Name) : Nat := ((U.filter fun f => !acc.contains f).map c).sum

theorem restSum_le (c : Name → Nat) {f : Name} {acc : List Name} : ∀ U : List Name,
    restSum c U (f :: acc) ≤ restSum c U acc
  | [] => Nat.le_refl _
  | g :: U => by
    have ih := restSum_le c (f := f) (acc := acc) U
    unfold restSum at ih ⊢
    rw [List.filter_cons, List.filter_cons]
    by_cases h1 : g ∈ acc
    · have h2 : g ∈ f :: acc := List.mem_cons_of_mem _ h1
      simpa [h1, h2] using ih
    · by_cases h2 : g = f
      · have h3 : g ∈ f :: acc := by rw [h2]; exact List.mem_cons_self
        simp only [List.contains_iff_mem.2 h3, Bool.not_true, Bool.false_eq_true, ite_false]
        split
        · simp only [List.map_cons, List.sum_cons]; omega
        · exact ih
      · have h3 : g ∉ f :: acc := by simp [h1, h2]
        simp only [List.contains_eq_mem, h1, h3, decide_false, Bool.not_false, ite_true, List.map_cons, List.sum_cons]
        simp only [List.contains_eq_mem] at ih
        omega

/-- A new element of `acc` takes its share out of the sum. -/
theorem restSum_cons (c : Name → Nat) {f : Name} {acc : List Name} (hf : f ∉ acc) : ∀ U : List Name, f ∈ U →
    restSum c U (f :: acc) + c f ≤ restSum c U acc
  | [], h => by cases h
  | g :: U, h => by
    by_cases h2 : g = f
    · subst h2
      have ih := restSum_le c (f := g) (acc := acc) U
      unfold restSum at ih ⊢
      rw [List.filter_cons, List.filter_cons]
      have h3 : g ∈ g :: acc := List.mem_cons_self
      simp only [List.contains_iff_mem.2 h3, Bool.not_true, Bool.false_eq_true, ite_false]
      have h4 : (!acc.contains g) = true := by simpa using hf
      rw [if_pos h4]
      simp only [List.map_cons, List.sum_cons]; omega
    · have ih := restSum_cons c hf U ((List.mem_cons.1 h).resolve_left (Ne.symm h2))
      unfold restSum at ih ⊢
      rw [List.filter_cons, List.filter_cons]
      by_cases h1 : g ∈ acc
      · have h3 : g ∈ f :: acc := List.mem_cons_of_mem _ h1
        simp only [List.contains_iff_mem.2 h3, List.contains_iff_mem.2 h1, Bool.not_true, Bool.false_eq_true, ite_false]
        exact ih
      · have h3 : g ∉ f :: acc := by simp [h1, h2]
        have h4 : (!acc.contains g) = true := by simpa using h1
        have h5 : (!(f :: acc).contains g) = true := by simpa using h3
        rw [if_pos h4, if_pos h5]
        simp only [List.map_cons, List.sum_cons]; omega

/-! ## The worklist of the passes -/

/-- The number of calls in the body of `f`. -/
def callsN (P : IProg) (f : Name) : Nat :=
  match RCB.bodyOf P f with
  | some (_, b) => (RCB.callees b).length
  | none => 0

variable {P : IProg}

/-- What the worklist gives: the names in `R` have bodies and call only names of `R` or names without a body. -/
structure Reached (P : IProg) (R : List Name) : Prop where
  body : ∀ f ∈ R, RCB.bodyOf P f ≠ none
  closed : ∀ f ∈ R, ∀ d b, RCB.bodyOf P f = some (d, b) → ∀ g ∈ RCB.callees b, RCB.bodyOf P g ≠ none → g ∈ R

theorem reach_go {U : List Name} (hU : ∀ f, RCB.bodyOf P f ≠ none → f ∈ U) : ∀ (n : Nat) (todo acc : List Name),
    todo.length + restSum (callsN P) U acc ≤ n → (∀ f ∈ acc, RCB.bodyOf P f ≠ none) →
    (∀ f ∈ acc, ∀ d b, RCB.bodyOf P f = some (d, b) → ∀ g ∈ RCB.callees b, RCB.bodyOf P g ≠ none →
      g ∈ acc ∨ g ∈ todo) →
    (∀ f ∈ acc, f ∈ RCB.reach.go P n todo acc) ∧
      (∀ f ∈ todo, RCB.bodyOf P f ≠ none → f ∈ RCB.reach.go P n todo acc) ∧
      Reached P (RCB.reach.go P n todo acc) := by
  have done : ∀ acc : List Name, (∀ f ∈ acc, RCB.bodyOf P f ≠ none) →
      (∀ f ∈ acc, ∀ d b, RCB.bodyOf P f = some (d, b) → ∀ g ∈ RCB.callees b, RCB.bodyOf P g ≠ none →
        g ∈ acc ∨ g ∈ []) → (∀ f ∈ acc, f ∈ acc.reverse) ∧ Reached P acc.reverse := fun acc h1 h2 =>
    ⟨fun f hf => List.mem_reverse.2 hf, fun f hf => h1 f (List.mem_reverse.1 hf), fun f hf d b hb g hg hg' =>
      List.mem_reverse.2 ((h2 f (List.mem_reverse.1 hf) d b hb g hg hg').resolve_right (by simp))⟩
  intro n
  induction n with
  | zero =>
    intro todo acc hn h1 h2
    obtain rfl : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [RCB.reach.go]
    obtain ⟨h3, h4⟩ := done acc h1 h2
    exact ⟨h3, fun f hf => (by cases hf), h4⟩
  | succ n ih =>
    intro todo acc hn h1 h2
    cases todo with
    | nil =>
      have e : RCB.reach.go P (n + 1) [] acc = acc.reverse := by rw [RCB.reach.go]; simp
      rw [e]
      obtain ⟨h3, h4⟩ := done acc h1 h2
      exact ⟨h3, fun f hf => (by cases hf), h4⟩
    | cons f todo =>
      rw [List.length_cons] at hn
      rw [RCB.reach.go]
      split
      · rename_i hf
        have hf : f ∈ acc := List.contains_iff_mem.1 hf
        obtain ⟨h3, h4, h5⟩ := ih todo acc (by omega) h1 fun g hg d b hb x hx hx' =>
          (h2 g hg d b hb x hx hx').elim .inl fun h => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ hf)) .inr
        exact ⟨h3, fun g hg hg' => (List.mem_cons.1 hg).elim (fun e => h3 g (e ▸ hf)) fun h => h4 g h hg', h5⟩
      · rename_i hf
        have hf : f ∉ acc := fun h => hf (List.contains_iff_mem.2 h)
        split
        · rename_i d b hb
          have hb' : RCB.bodyOf P f ≠ none := by rw [hb]; simp
          have hs := restSum_cons (callsN P) hf U (hU f hb')
          have hc : callsN P f = (RCB.callees b).length := by unfold callsN; rw [hb]
          obtain ⟨h3, h4, h5⟩ := ih (todo ++ RCB.callees b) (f :: acc) (by rw [List.length_append]; omega)
            (fun g hg => (List.mem_cons.1 hg).elim (fun e => e ▸ hb') (h1 g)) fun g hg d' b' hg' x hx hx' => by
              rcases List.mem_cons.1 hg with rfl | hg
              · rw [hb] at hg'; cases hg'
                exact .inr (List.mem_append_right _ hx)
              · rcases h2 g hg d' b' hg' x hx hx' with h | h
                · exact .inl (List.mem_cons_of_mem _ h)
                · rcases List.mem_cons.1 h with rfl | h
                  · exact .inl List.mem_cons_self
                  · exact .inr (List.mem_append_left _ h)
          exact ⟨fun g hg => h3 g (List.mem_cons_of_mem _ hg), fun g hg hg' => (List.mem_cons.1 hg).elim
            (fun e => h3 g (e ▸ List.mem_cons_self)) fun h => h4 g (List.mem_append_left _ h) hg', h5⟩
        · rename_i hb
          obtain ⟨h3, h4, h5⟩ := ih todo acc (by omega) h1 fun g hg d b hb' x hx hx' =>
            (h2 g hg d b hb' x hx hx').elim .inl fun h =>
              (List.mem_cons.1 h).elim (fun e => absurd (e ▸ hb) hx') .inr
          exact ⟨h3, fun g hg hg' => (List.mem_cons.1 hg).elim (fun e => absurd (e ▸ hb) hg') fun h => h4 g h hg', h5⟩

/-- **The passes reach every name that the program calls**, when the roots and the calls are at most `maxNames`. -/
theorem reach_spec {U roots : List Name} (hU : ∀ f, RCB.bodyOf P f ≠ none → f ∈ U)
    (hn : roots.length + (U.map (callsN P)).sum ≤ maxNames) :
    (∀ f ∈ roots, RCB.bodyOf P f ≠ none → f ∈ RCB.reach P roots) ∧ Reached P (RCB.reach P roots) := by
  unfold RCB.reach
  have e : restSum (callsN P) U [] = (U.map (callsN P)).sum := by
    unfold restSum; congr 2; exact List.filter_eq_self.2 fun _ _ => rfl
  obtain ⟨-, h1, h2⟩ := reach_go hU maxNames roots [] (by rw [e]; exact hn) (fun _ h => by cases h)
    fun _ h => by cases h
  exact ⟨h1, h2⟩

/-- Every reached name has a body, whatever the number of steps. -/
theorem reach_body {roots : List Name} : ∀ f ∈ RCB.reach P roots, RCB.bodyOf P f ≠ none := by
  have key : ∀ (n : Nat) (todo acc : List Name), (∀ f ∈ acc, RCB.bodyOf P f ≠ none) →
      ∀ f ∈ RCB.reach.go P n todo acc, RCB.bodyOf P f ≠ none := by
    intro n
    induction n with
    | zero => intro todo acc h f hf; rw [RCB.reach.go] at hf; exact h f (List.mem_reverse.1 hf)
    | succ n ih =>
      intro todo acc h
      cases todo with
      | nil =>
        have e : RCB.reach.go P (n + 1) [] acc = acc.reverse := by rw [RCB.reach.go]; simp
        rw [e]; exact fun f hf => h f (List.mem_reverse.1 hf)
      | cons g todo =>
        rw [RCB.reach.go]
        split
        · exact ih _ _ h
        · split
          · rename_i hb
            exact ih _ _ fun f hf => (List.mem_cons.1 hf).elim (fun e => by rw [e, hb]; simp) (h f)
          · exact ih _ _ h
  exact key _ _ _ fun _ h => by cases h

/-! ## The worklist of the check -/

variable {ds : List (Decl .impure)}

theorem reachL_spec {U : List Name} (hU : ∀ f, refsN ds f ≠ [] → f ∈ U) : ∀ (n : Nat) (todo don : List Name),
    todo.length + restSum (fun f => (refsN ds f).length) U don ≤ n → don.Nodup →
    (∀ f ∈ don, ∀ g ∈ refsN ds f, g ∈ don ∨ g ∈ todo) →
    (∀ f ∈ don, f ∈ reachL ds n todo don) ∧ (∀ f ∈ todo, f ∈ reachL ds n todo don) ∧
      (reachL ds n todo don).Nodup ∧ ∀ f ∈ reachL ds n todo don, ∀ g ∈ refsN ds f, g ∈ reachL ds n todo don := by
  intro n
  induction n with
  | zero =>
    intro todo don hn hd h2
    obtain rfl : todo = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [reachL]
    exact ⟨fun f h => h, fun f hf => (by cases hf), hd, fun f hf g hg => (h2 f hf g hg).resolve_right (by simp)⟩
  | succ n ih =>
    intro todo don hn hd h2
    cases todo with
    | nil =>
      rw [reachL]
      exact ⟨fun f h => h, fun f hf => (by cases hf), hd, fun f hf g hg => (h2 f hf g hg).resolve_right (by simp)⟩
    | cons f todo =>
      rw [List.length_cons] at hn
      rw [reachL]
      split
      · rename_i hf
        have hf : f ∈ don := List.contains_iff_mem.1 hf
        obtain ⟨h3, h4, h5⟩ := ih todo don (by omega) hd fun g hg x hx =>
          (h2 g hg x hx).elim .inl fun h => (List.mem_cons.1 h).elim (fun e => .inl (e ▸ hf)) .inr
        exact ⟨h3, fun g hg => (List.mem_cons.1 hg).elim (fun e => h3 g (e ▸ hf)) (h4 g), h5⟩
      · rename_i hf
        have hf : f ∉ don := fun h => hf (List.contains_iff_mem.2 h)
        have hs : (refsN ds f).length + restSum (fun f => (refsN ds f).length) U (f :: don) ≤
            restSum (fun f => (refsN ds f).length) U don := by
          by_cases h0 : refsN ds f = []
          · have := restSum_le (fun f => (refsN ds f).length) (f := f) (acc := don) U
            rw [h0]; simpa using this
          · have := restSum_cons (fun f => (refsN ds f).length) hf U (hU f h0)
            omega
        obtain ⟨h3, h4, h5⟩ := ih (refsN ds f ++ todo) (f :: don) (by rw [List.length_append]; omega)
          (List.nodup_cons.2 ⟨hf, hd⟩) fun g hg x hx => by
            rcases List.mem_cons.1 hg with rfl | hg
            · exact .inr (List.mem_append_left _ hx)
            · rcases h2 g hg x hx with h | h
              · exact .inl (List.mem_cons_of_mem _ h)
              · rcases List.mem_cons.1 h with rfl | h
                · exact .inl List.mem_cons_self
                · exact .inr (List.mem_append_right _ h)
        exact ⟨fun g hg => h3 g (List.mem_cons_of_mem _ hg), fun g hg => (List.mem_cons.1 hg).elim
          (fun e => h3 g (e ▸ List.mem_cons_self)) fun h => h4 g (List.mem_append_right _ h), h5⟩

theorem refsN_of_nodup : ∀ {ds : List (Decl .impure)}, (ds.map (·.name)).Nodup → ∀ d ∈ ds, refsN ds d.name = refsD d := by
  intro ds hn d hd
  have : (progC ds).decl? d.name = some d := by
    show ds.find? (fun x => x.name == d.name) = some d
    induction ds with
    | nil => cases hd
    | cons a ds ih =>
      rw [List.map_cons, List.nodup_cons] at hn
      rw [List.find?_cons]
      rcases List.mem_cons.1 hd with rfl | hd
      · simp
      · have hne : (a.name == d.name) = false := by
          refine beq_eq_false_iff_ne.2 fun e => hn.1 ?_
          rw [e]; exact List.mem_map.2 ⟨d, hd, rfl⟩
        rw [hne]; exact ih hn.2 hd
  unfold refsN; rw [this]

/-- **The names that the check reaches are always closed**, for a program with distinct names. -/
theorem reachD_closed (root : Name) (hn : (ds.map (·.name)).Nodup) :
    root ∈ reachD root ds ∧ (reachD root ds).Nodup ∧ ∀ f ∈ reachD root ds, ∀ g ∈ refsN ds f, g ∈ reachD root ds := by
  have hU : ∀ f, refsN ds f ≠ [] → f ∈ ds.map (·.name) := fun f hf => by
    unfold refsN at hf
    split at hf
    · rename_i d hd
      obtain ⟨h1, h2⟩ := IProg.ofDecls_decl (ds := ds) hd
      exact List.mem_map.2 ⟨d, h1, h2⟩
    · exact absurd rfl hf
  have e : restSum (fun f => (refsN ds f).length) (ds.map (·.name)) [] = (ds.map fun d => (refsD d).length).sum := by
    unfold restSum
    have e1 : (ds.map (·.name)).filter (fun f => !([] : List Name).contains f) = ds.map (·.name) :=
      List.filter_eq_self.2 fun _ _ => rfl
    rw [e1, List.map_map]
    congr 1
    refine List.map_congr_left fun d hd => ?_
    show (refsN ds d.name).length = _
    rw [refsN_of_nodup hn d hd]
  obtain ⟨-, h1, h2, h3⟩ := reachL_spec hU ((ds.map fun d => (refsD d).length).sum + 2) [root] []
    (by rw [e, List.length_singleton]; omega) List.nodup_nil fun _ h => by cases h
  exact ⟨h1 root (List.mem_singleton.2 rfl), h2, h3⟩

theorem closedB_reachD (root : Name) (hn : (ds.map (·.name)).Nodup) : closedB root (reachD root ds) ds = true := by
  obtain ⟨h1, -, h3⟩ := reachD_closed root hn
  simp only [closedB, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨h1, h3⟩

end PureVeir.Proof.RcMain.Gate
