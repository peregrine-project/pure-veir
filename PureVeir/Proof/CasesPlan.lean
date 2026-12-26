module

public import PureVeir.Proof.Cfg
import all Lean.Compiler.LCNF.Basic

/-!
# The first loop of the `cases` branch

The emitter collects the alternatives of a `cases` in a loop over `cs.alts` (`planBody`): the
first alternative of each constructor tag gets a fresh label `alt…`, the first `default` is
recorded. `plan_spec`: the loop changes only the counter and ends in a state with `PlanInv`.
`plan_lookup`: with `PlanInv` at the end, the alternative that `altForTag` selects for a tag is the
one the switch reaches: the entry of the tag if there is one, else the default.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx}

/-- The constructor tag of an alternative. -/
def ctorTag? : Alt .impure → Option Nat
  | .ctorAlt i _ _ => some i.cidx
  | _ => none

def isDflt : Alt .impure → Bool
  | .default _ => true
  | _ => false

theorem altForTag_eq (l : List (Alt .impure)) (t : Nat) :
    altForTag l t = (l.findSome? fun a => if ctorTag? a = some t then some a.getCode else none).orElse
      fun _ => l.findSome? fun a => if isDflt a then some a.getCode else none := by
  unfold altForTag
  congr 1
  · congr 1; funext a
    cases a with
    | ctorAlt i c h =>
      simp only [ctorTag?, Option.some.injEq, Alt.getCode]
      by_cases hi : i.cidx = t
      · simp [hi]
      · simp [hi, beq_iff_eq]
    | default c => simp [ctorTag?]
    | alt n ps c h => simp [ctorTag?]
  · funext u; congr 1; funext a
    cases a <;> simp [isDflt, Alt.getCode]

theorem findSome?_of_first {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (j : Nat) (a : α) (b : β), l[j]? = some a → f a = some b →
      (∀ jj a', jj < j → l[jj]? = some a' → f a' = none) → l.findSome? f = some b
  | [], j, a, b, h, _, _ => by simp at h
  | x :: xs, 0, a, b, h, hf, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h; simp [List.findSome?_cons, hf]
  | x :: xs, j + 1, a, b, h, hf, hb => by
    have hx : f x = none := hb 0 x (by omega) (by simp)
    rw [List.findSome?_cons, hx]
    exact findSome?_of_first xs j a b (by simpa using h) hf
      fun jj a' hj h' => hb (jj + 1) a' (by omega) (by simpa using h')

theorem findSome?_none {α β : Type} {f : α → Option β} :
    ∀ (l : List α), (∀ (jj : Nat) (a : α), l[jj]? = some a → f a = none) → l.findSome? f = none
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.findSome?_cons, h 0 x (by simp)]
    exact findSome?_none xs fun jj a h' => h (jj + 1) a (by simpa using h')

/-! ## The invariant -/

/-- The state of the loop after the alternatives `[0, j)`, with labels made in `[n₀, n)`. -/
structure PlanInv (cs : Cases .impure) (n₀ j : Nat) (st : PlanSt) (n : Nat) : Prop where
  le : n₀ ≤ n
  seen : st.1.toList = st.2.1.toList.map (·.1)
  nodup : (st.2.1.toList.map (·.2.1)).Nodup
  label : ∀ e ∈ st.2.1.toList, NewName n₀ n e.2.1
  idx : ∀ e ∈ st.2.1.toList, e.2.2 < j ∧ (cs.alts[e.2.2]?.bind ctorTag?) = some e.1
  first : ∀ e ∈ st.2.1.toList, ∀ jj < e.2.2, (cs.alts[jj]?.bind ctorTag?) ≠ some e.1
  complete : ∀ jj < j, ∀ t, (cs.alts[jj]?.bind ctorTag?) = some t → ∃ e ∈ st.2.1.toList, e.1 = t
  dflt : match st.2.2 with
    | some jd => jd < j ∧ (cs.alts[jd]?.map isDflt) = some true ∧
        ∀ jj < jd, (cs.alts[jj]?.map isDflt) ≠ some true
    | none => ∀ jj < j, (cs.alts[jj]?.map isDflt) ≠ some true

theorem planInv_init (cs : Cases .impure) (n₀ : Nat) :
    PlanInv cs n₀ 0 ((#[] : Array Nat), (#[] : Array (Nat × String × Nat)), (none : Option Nat)) n₀ :=
  ⟨Nat.le_refl _, rfl, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => absurd h (Nat.not_lt_zero _)),
    (fun _ h => absurd h (Nat.not_lt_zero _))⟩

/-- A generator that changes only the counter, from a counter satisfying `P`. -/
def CounterOnly {α : Type} (ctx : FnCtx) (g : GenM α) (P : Nat → Prop) (Q : α → Nat → Prop) :
    Prop :=
  ∀ fs ms a fs' ms', P fs.next → g ctx fs ms = .ok ((a, fs'), ms') →
    fs' = { fs with next := fs'.next } ∧ ms' = ms ∧ fs.next ≤ fs'.next ∧ Q a fs'.next

theorem CounterOnly.forIn'_range' {σ : Type} (I : Nat → σ → Nat → Prop) :
    ∀ (len s : Nat) (st : σ) (g : (k : Nat) → k ∈ List.range' s len → σ → GenM (ForInStep σ)),
    (∀ k hk st, CounterOnly ctx (g k hk st) (I k st)
      (fun r n => ∃ st', r = .yield st' ∧ I (k + 1) st' n)) →
    CounterOnly ctx (forIn' (List.range' s len) st g) (I s st) (fun r n => I (s + len) r n)
  | 0, s, st, g, _ => by
    intro fs ms a fs' ms' hp h
    simp only [List.range'_zero, List.forIn'_nil] at h
    change Except.ok ((st, fs), ms) = _ at h
    cases h
    exact ⟨rfl, rfl, Nat.le_refl _, by simpa using hp⟩
  | len + 1, s, st, g, hg => by
    intro fs ms a fs'' ms'' hp h
    simp only [List.range'_succ, List.forIn'_cons] at h
    change (do let ((r, fs'), ms') ← g s _ st ctx fs ms; _) = _ at h
    cases hr : g s (by simp) st ctx fs ms with
    | error e => rw [hr] at h; cases h
    | ok r =>
      obtain ⟨⟨r, fs'⟩, ms'⟩ := r
      rw [hr] at h
      obtain ⟨hfs, hms, hn, st', rfl, hi⟩ := hg s (by simp) st fs ms _ fs' ms' hp hr
      have := CounterOnly.forIn'_range' I len (s + 1) st'
        (fun a m b => g a (by simp only [List.mem_range'_1] at m ⊢; omega) b)
        (fun k hk => hg k (by simp only [List.mem_range'_1] at hk ⊢; omega))
      obtain ⟨hfs', hms', hn', hi'⟩ := this fs' ms' a fs'' ms'' hi h
      refine ⟨?_, hms'.trans hms, Nat.le_trans hn hn', ?_⟩
      · rw [hfs', hfs]
      · rwa [show s + (len + 1) = s + 1 + len by omega]

theorem CounterOnly.forRange {σ : Type} (I : Nat → σ → Nat → Prop) (n : Nat) (st : σ)
    (g : (k : Nat) → k ∈ [0:n] → σ → GenM (ForInStep σ))
    (hg : ∀ k (hk : k ∈ [0:n]) st, CounterOnly ctx (g k hk st) (I k st)
      (fun r n => ∃ st', r = .yield st' ∧ I (k + 1) st' n)) :
    CounterOnly ctx (forIn' [0:n] st g) (I 0 st) (fun r n' => I n r n') := by
  rw [Std.Legacy.Range.forIn'_eq_forIn'_range']
  have := CounterOnly.forIn'_range' (ctx := ctx) I [0:n].size [0:n].start st
    (fun a h b => g a (Std.Legacy.Range.mem_of_mem_range' h) b)
    (fun k hk => hg k (Std.Legacy.Range.mem_of_mem_range' hk))
  simpa [Std.Legacy.Range.size] using this

theorem PlanInv.step_none {cs : Cases .impure} {n₀ j : Nat} {st : PlanSt} {n : Nat}
    (h : PlanInv cs n₀ j st n) (htag : (cs.alts[j]?.bind ctorTag?) = none ∨
      ∃ t, (cs.alts[j]?.bind ctorTag?) = some t ∧ ∃ e ∈ st.2.1.toList, e.1 = t)
    (hd : (cs.alts[j]?.map isDflt) ≠ some true ∨ st.2.2.isSome) :
    PlanInv cs n₀ (j + 1) st n := by
  refine ⟨h.le, h.seen, h.nodup, h.label, fun e he => ⟨by have := (h.idx e he).1; omega,
    (h.idx e he).2⟩, h.first, fun jj hjj t ht => ?_, ?_⟩
  · by_cases hjj' : jj < j
    · exact h.complete jj hjj' t ht
    · obtain rfl : jj = j := by omega
      rcases htag with h0 | ⟨t', h1, e, he, het⟩
      · rw [h0] at ht; cases ht
      · rw [h1] at ht; cases ht; exact ⟨e, he, het⟩
  · have hdf := h.dflt
    revert hdf hd
    cases st.2.2 with
    | some jd => intro _ hdf; exact ⟨by omega, hdf.2.1, hdf.2.2⟩
    | none =>
      intro hd hdf jj hjj
      rcases hd with hd | hd
      · by_cases hjj' : jj < j
        · exact hdf jj hjj'
        · obtain rfl : jj = j := by omega
          exact hd
      · cases hd

theorem planBody_spec (cs : Cases .impure) (n₀ j : Nat) (hj : j ∈ [:cs.alts.size]) (st : PlanSt) :
    CounterOnly ctx (planBody cs j hj st) (PlanInv cs n₀ j st)
      (fun r n => ∃ st', r = .yield st' ∧ PlanInv cs n₀ (j + 1) st' n) := by
  intro fs ms a fs' ms' hp h
  have hjs : j < cs.alts.size := hj.2.1
  obtain ⟨seen, alts, dflt⟩ := st
  have hget : cs.alts[j]? = some cs.alts[j] := Array.getElem?_eq_getElem hjs
  unfold planBody at h
  revert h hget
  generalize cs.alts[j] = x
  intro h hget
  cases x with
  | alt n ps c hh => exact absurd hh (by decide)
  | ctorAlt i c hh =>
    simp only at h
    by_cases hs : seen.contains i.cidx = true
    · simp only [hs, Bool.not_true, Bool.false_eq_true, ite_false] at h
      change Except.ok ((ForInStep.yield (seen, alts, dflt), fs), ms) = _ at h
      cases h
      refine ⟨rfl, rfl, Nat.le_refl _, _, rfl, hp.step_none (.inr ⟨i.cidx, by simp [hget, ctorTag?], ?_⟩)
        (.inl (by simp [hget, isDflt]))⟩
      have hm : i.cidx ∈ seen.toList := by simpa [Array.contains_iff_mem] using hs
      rw [hp.seen] at hm
      obtain ⟨e, he, het⟩ := List.mem_map.mp hm
      exact ⟨e, he, het⟩
    · simp only [hs, Bool.not_false, ite_true] at h
      change Except.ok ((ForInStep.yield (seen.push i.cidx, alts.push (i.cidx, "alt" ++ toString fs.next, j), dflt),
        { fs with next := fs.next + 1 }), ms) = _ at h
      cases h
      refine ⟨rfl, rfl, Nat.le_succ _, _, rfl, ?_⟩
      have hnot : ∀ e ∈ alts.toList, e.1 ≠ i.cidx := by
        intro e he het
        apply hs
        have : i.cidx ∈ seen.toList := by rw [hp.seen]; exact List.mem_map.mpr ⟨e, he, het⟩
        simpa [Array.contains_iff_mem] using this
      have hnew : NewName n₀ (fs.next + 1) ("alt" ++ toString fs.next) :=
        (newName_fresh (by simp [DigitFree]) fs.next).mono hp.le (Nat.le_refl _)
      refine ⟨show n₀ ≤ fs.next + 1 by have := hp.le; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have := hp.seen; simp only at this
        simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil, this]
      · simp only [Array.toList_push, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hp.nodup, by simp, fun x hx y hy => ?_⟩
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
        simp only [List.mem_singleton] at hy; subst hy
        exact (hp.label e he).ne (newName_fresh (by simp [DigitFree]) fs.next) (Nat.le_refl _)
      · intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact (hp.label e he).mono (Nat.le_refl _) (Nat.le_succ _)
        · exact hnew
      · intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact ⟨by have := (hp.idx e he).1; omega, (hp.idx e he).2⟩
        · exact ⟨Nat.lt_succ_self _, by simp [hget, ctorTag?]⟩
      · intro e he
        simp only [Array.toList_push, List.mem_append, List.mem_singleton] at he
        rcases he with he | rfl
        · exact hp.first e he
        · intro jj hjj ht
          obtain ⟨e', he', het'⟩ := hp.complete jj hjj _ ht
          exact hnot e' he' het'
      · intro jj hjj t ht
        by_cases hjj' : jj < j
        · obtain ⟨e, he, het⟩ := hp.complete jj hjj' t ht
          exact ⟨e, by simp [he], het⟩
        · obtain rfl : jj = j := by omega
          simp only [hget, Option.bind_some, ctorTag?, Option.some.injEq] at ht
          exact ⟨(i.cidx, "alt" ++ toString fs.next, jj), by simp, ht⟩
      · have hdf := hp.dflt
        revert hdf
        cases dflt with
        | some jd => intro hdf; exact ⟨by have := hdf.1; omega, hdf.2.1, hdf.2.2⟩
        | none =>
          intro hdf jj hjj
          by_cases hjj' : jj < j
          · exact hdf jj hjj'
          · obtain rfl : jj = j := by omega
            simp [hget, isDflt]
  | default c =>
    simp only at h
    cases hd : dflt with
    | some jd =>
      rw [hd] at h
      change Except.ok ((ForInStep.yield (seen, alts, some jd), fs), ms) = _ at h
      cases h
      refine ⟨rfl, rfl, Nat.le_refl _, _, rfl, ?_⟩
      subst hd
      exact hp.step_none (.inl (by simp [hget, ctorTag?])) (.inr rfl)
    | none =>
      rw [hd] at h
      change Except.ok ((ForInStep.yield (seen, alts, some j), fs), ms) = _ at h
      cases h
      refine ⟨rfl, rfl, Nat.le_refl _, _, rfl, ?_⟩
      subst hd
      refine ⟨hp.le, hp.seen, hp.nodup, hp.label, fun e he => ⟨by have := (hp.idx e he).1; omega,
        (hp.idx e he).2⟩, hp.first, fun jj hjj t ht => ?_, ⟨Nat.lt_succ_self _, by simp [hget, isDflt], hp.dflt⟩⟩
      by_cases hjj' : jj < j
      · exact hp.complete jj hjj' t ht
      · obtain rfl : jj = j := by omega
        simp [hget, ctorTag?] at ht

/-- The first loop of the `cases` branch. -/
theorem plan_spec (cs : Cases .impure) (n₀ : Nat) :
    CounterOnly ctx (forIn' [:cs.alts.size] ((#[] : Array Nat), (#[] : Array (Nat × String × Nat)),
      (none : Option Nat)) (planBody cs)) (fun n => n = n₀)
      (fun st n => PlanInv cs n₀ cs.alts.size st n) := by
  intro fs ms a fs' ms' hp h
  subst hp
  exact CounterOnly.forRange (ctx := ctx) (fun j st n => PlanInv cs fs.next j st n) cs.alts.size _ _
    (fun j hj st => planBody_spec cs fs.next j hj st) fs ms a fs' ms' (planInv_init cs fs.next) h

/-- The alternative of a tag: of its entry, else of the default. -/
theorem plan_lookup {cs : Cases .impure} {n₀ n : Nat} {st : PlanSt}
    (h : PlanInv cs n₀ cs.alts.size st n) {t : Nat} {code : Code .impure}
    (hsrc : altForTag cs.alts.toList t = some code) :
    (∀ e ∈ st.2.1.toList, e.1 = t → (cs.alts[e.2.2]?.map Alt.getCode) = some code) ∧
    ((∀ e ∈ st.2.1.toList, e.1 ≠ t) → ∃ jd, st.2.2 = some jd ∧
      (cs.alts[jd]?.map Alt.getCode) = some code) := by
  rw [altForTag_eq] at hsrc
  refine ⟨fun e he het => ?_, fun hno => ?_⟩
  · obtain ⟨hlt, htag⟩ := h.idx e he
    cases ha : cs.alts[e.2.2]? with
    | none => rw [ha] at htag; cases htag
    | some a =>
      rw [ha, Option.bind_some] at htag
      have hf : cs.alts.toList.findSome? (fun a => if ctorTag? a = some t then some a.getCode else none) =
          some a.getCode := by
        refine findSome?_of_first _ e.2.2 a _ (by simpa using ha) (by rw [htag, het]; simp) ?_
        intro jj a' hjj ha'
        have := h.first e he jj hjj
        rw [Array.getElem?_toList] at ha'
        rw [ha', Option.bind_some] at this
        rw [if_neg (by rw [← het]; exact this)]
      rw [hf] at hsrc
      cases hsrc
      rfl
  · have hf : cs.alts.toList.findSome? (fun a => if ctorTag? a = some t then some a.getCode else none) =
        none := by
      refine findSome?_none _ fun jj a ha => ?_
      have hjj : jj < cs.alts.size := by
        have := List.getElem?_eq_some_iff.mp ha; simpa using this.1
      rw [Array.getElem?_toList] at ha
      rw [if_neg]
      intro htag
      obtain ⟨e, he, het⟩ := h.complete jj hjj t (by rw [ha, Option.bind_some]; exact htag)
      exact hno e he het
    rw [hf, Option.orElse_none] at hsrc
    have hdf := h.dflt
    revert hdf
    cases st.2.2 with
    | some jd =>
      intro ⟨hjd, hd, hfirst⟩
      refine ⟨jd, rfl, ?_⟩
      cases ha : cs.alts[jd]? with
      | none => rw [ha] at hd; cases hd
      | some a =>
        rw [ha] at hd
        simp only [Option.map_some, Option.some.injEq] at hd
        have : cs.alts.toList.findSome? (fun a => if isDflt a then some a.getCode else none) =
            some a.getCode := by
          refine findSome?_of_first _ jd a _ (by simpa using ha) (by rw [hd]; simp) ?_
          intro jj a' hjj ha'
          have := hfirst jj hjj
          rw [Array.getElem?_toList] at ha'
          rw [ha', Option.map_some] at this
          rw [if_neg (by intro e; exact this (by rw [e]))]
        rw [this] at hsrc; cases hsrc; rfl
    | none =>
      intro hnone
      exfalso
      have : cs.alts.toList.findSome? (fun a => if isDflt a then some a.getCode else none) = none := by
        refine findSome?_none _ fun jj a ha => ?_
        have hjj : jj < cs.alts.size := by
          have := List.getElem?_eq_some_iff.mp ha; simpa using this.1
        rw [Array.getElem?_toList] at ha
        have := hnone jj hjj
        rw [ha, Option.map_some] at this
        rw [if_neg (by intro e; exact this (by rw [e]))]
      rw [this] at hsrc; cases hsrc

end PureVeir.Proof
