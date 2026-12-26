module

public import PureVeir.Proof.CTreeLink.Run
import all Init.Internal.Order.Basic
import all CTree.Defs
import all Veir.Interpreter.CTree

/-!
# Returns, UB, failure and divergence of a choice tree

The predicates are defined once, on trees with any events and choices, in the style of
lean-ctrees' `MayReturn` (`Veir/Interpreter/CTree.lean`):

* `Returns t r`: finitely many τ steps (each through some branch), then `ret r`;
* `Emits t e`: finitely many τ steps, then the visible event `e`;
* `Halts t := (∃ r, Returns t r) ∨ ∃ e, Emits t e`, and `Diverges t := ¬ Halts t`.

`BTree R` is the type of the trees of VeIR's final semantics without visible choice: events
`ErrorE ⊕ₑ UBE` (VeIR's `Tree` with the empty choice family `NoC` in place of `FreezeC`). On it,
`Fails t := Emits t (.inl _)` and `UB t := Emits t (.inr _)`, and the run `obs` under the handler
`h₀` (error ↦ `err`, UB ↦ `ub`) decides the four outcomes (`obs_eq_ret_iff`, `obs_eq_err_iff`,
`obs_eq_ub_iff`, `obs_eq_div_iff`). A diverging tree without visible choice is the silent spin
(`diverges_iff_eq_spin`). The laws of the predicates for `ret`, `bind`, `trigger`, `iter` and
`mrec` follow from the laws of the run (`Run.lean`).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

/-! ## The predicates -/

section Pred

variable {EIn CIn R : Type} {E : EIn → Type} {C : CIn → Type}

/-- `Returns t r`: after finitely many τ steps, `t` returns `r`. -/
inductive Returns : CTree E C R → R → Prop where
  | ret (r : R) : Returns (CTree.ret r) r
  | tau (c : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) c → CTree E C R) (x : (C1 ⊕ₑ C) c) {r : R} :
      Returns (k x) r → Returns (CTree.tauG c k) r

/-- `Emits t e`: after finitely many τ steps, `t` emits the visible event `e`. -/
inductive Emits : CTree E C R → EIn → Prop where
  | vis (e : EIn) (k : E e → CTree E C R) : Emits (CTree.vis e k) e
  | tau (c : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) c → CTree E C R) (x : (C1 ⊕ₑ C) c) {e : EIn} :
      Emits (k x) e → Emits (CTree.tauG c k) e

/-- `t` returns or emits an event after finitely many τ steps. -/
def Halts (t : CTree E C R) : Prop := (∃ r, Returns t r) ∨ ∃ e, Emits t e

/-- `t` diverges: it takes τ steps forever. -/
def Diverges (t : CTree E C R) : Prop := ¬ Halts t

end Pred

/-! ## Trees without visible choice -/

/-- The empty choice family: the only τ steps are the unary ones. -/
def NoC : Empty → Type := fun e => e.elim

/-- The resolver of the empty choice family. -/
def noCh : (c : Empty) → NoC c := fun c => c.elim

section NoChoice

variable {EIn R : Type} {E : EIn → Type}

theorem runH_of_returns (h : (i : EIn) → Out (E i)) {t : CTree E NoC R} {r : R}
    (hr : Returns t r) : runH h noCh t = .ret r := by
  induction hr with
  | ret r => exact runH_ret h noCh r
  | tau c k x _ ih =>
    rcases c with (c | c)
    · cases c
      rw [runH_tauG_inl]; exact ih
    · exact c.elim

theorem runH_of_emits (h : (i : EIn) → Out (E i)) {t : CTree E NoC R} {e : EIn}
    (he : Emits t e) : ∃ k, runH h noCh t = (h e >>= k) := by
  induction he with
  | vis e k => exact ⟨_, runH_vis h noCh e k⟩
  | tau c k x _ ih =>
    rcases c with (c | c)
    · cases c
      rw [runH_tauG_inl]; exact ih
    · exact c.elim

/-- A tree without visible choice that does not halt is the silent spin. -/
theorem diverges_iff_eq_spin {t : CTree E NoC R} : Diverges t ↔ t = CTree.spin := by
  constructor
  · intro hd
    ext n
    induction n generalizing t with
    | zero => congr 0
    | succ n ih =>
      cases t with
      | ret r => exact absurd (.inl ⟨r, .ret r⟩) hd
      | vis e k => exact absurd (.inr ⟨e, .vis e k⟩) hd
      | tau c k =>
        rcases c with (c | c)
        · cases c
          have hk : Diverges (k PUnit.unit) := fun hh => hd (by
            rcases hh with ⟨r, hr⟩ | ⟨e, he⟩
            · exact .inl ⟨r, .tau _ k _ hr⟩
            · exact .inr ⟨e, .tau _ k _ he⟩)
          rw [CTree.spin.eq_1]
          simp only [CTree.tau1, approx_tau_succ]
          congr 1
          funext x
          cases x
          exact ih hk
        · exact c.elim
  · rintro rfl hh
    have hsp : ∀ t : CTree E NoC R, t = CTree.spin → ¬ Halts t := by
      intro t ht hh
      rcases hh with ⟨r, hr⟩ | ⟨e, he⟩
      · induction hr with
        | ret r =>
          have := congrArg CTree.unfold ht
          rw [CTree.spin.eq_1] at this
          simp at this
        | tau c k x _ ih =>
          have := congrArg CTree.unfold ht
          rw [CTree.spin.eq_1] at this
          simp only [unfold_tauG, unfold_tau1] at this
          cases this
          exact ih rfl
      · induction he with
        | vis e k =>
          have := congrArg CTree.unfold ht
          rw [CTree.spin.eq_1] at this
          simp at this
        | tau c k x _ ih =>
          have := congrArg CTree.unfold ht
          rw [CTree.spin.eq_1] at this
          simp only [unfold_tauG, unfold_tau1] at this
          cases this
          exact ih rfl
    exact hsp _ rfl hh

end NoChoice

/-! ## Sequencing of outcomes -/

namespace Out

variable {α β : Type} {o : Out α} {f : α → Out β}

theorem bind_eq_ret_iff {r : β} : (o >>= f) = .ret r ↔ ∃ x, o = .ret x ∧ f x = .ret r := by
  cases o <;> simp [Out.bind_ret] <;> rfl

theorem bind_eq_err_iff : (o >>= f) = .err ↔ o = .err ∨ ∃ x, o = .ret x ∧ f x = .err := by
  cases o <;> simp [Out.bind_ret] <;> rfl

theorem bind_eq_ub_iff : (o >>= f) = .ub ↔ o = .ub ∨ ∃ x, o = .ret x ∧ f x = .ub := by
  cases o <;> simp [Out.bind_ret] <;> rfl

theorem bind_eq_div_iff : (o >>= f) = .div ↔ o = .div ∨ ∃ x, o = .ret x ∧ f x = .div := by
  cases o <;> simp [Out.bind_ret] <;> rfl

end Out

/-! ## VeIR's final trees -/

/-- The trees of VeIR's final semantics without visible choice: the events of VeIR's `Tree`
(ill-formed program, UB), no choice other than the unary τ step. -/
abbrev BTree (R : Type) := CTree (ErrorE ⊕ₑ UBE) NoC R

/-- The handler of VeIR's base events: the error event fails, the UB event is UB. -/
def h₀ : (i : ErrorEIn ⊕ UBEIn) → Out ((ErrorE ⊕ₑ UBE) i)
  | .inl _ => .err
  | .inr _ => .ub

/-- The outcome of a final tree. -/
def obs {R : Type} (t : BTree R) : Out R := runH h₀ noCh t

section BTree

variable {R X : Type}

/-- `t` reaches the error event (an ill-formed program). -/
def Fails (t : BTree R) : Prop := Emits t (.inl ErrorEIn.mk)

/-- `t` reaches the UB event. -/
def UB (t : BTree R) : Prop := Emits t (.inr UBEIn.mk)

theorem obs_spec (t : BTree R) : (∀ r, obs t = .ret r → Returns t r) ∧
    (obs t = .err → Fails t) ∧ (obs t = .ub → UB t) := by
  refine runH.fixpoint_induct h₀ noCh (fun f => ∀ t, (∀ r, f t = .ret r → Returns t r) ∧
      (f t = .err → Fails t) ∧ (f t = .ub → UB t))
    (Out.admissible_pi (B := fun _ => R) (fun t x => (∀ r, x = .ret r → Returns t r) ∧
      (x = .err → Fails t) ∧ (x = .ub → UB t))
      fun _ => by refine ⟨fun _ h => ?_, fun h => ?_, fun h => ?_⟩ <;> cases h) ?_ t
  intro f hf t
  cases t with
  | ret r =>
    simp only [unfold_pure]
    refine ⟨fun r' h => ?_, fun h => (by cases h), fun h => (by cases h)⟩
    cases h; exact .ret r
  | tau c k =>
    rcases c with (c | c)
    · cases c
      simp only [unfold_tauG]
      obtain ⟨h1, h2, h3⟩ := hf (k PUnit.unit)
      exact ⟨fun r h => .tau _ k _ (h1 r h), fun h => .tau _ k _ (h2 h),
        fun h => .tau _ k _ (h3 h)⟩
    · exact c.elim
  | vis i k =>
    rcases i with e | u
    · cases e
      simp only [unfold_vis, h₀, Out.bind_err]
      exact ⟨fun _ h => (by cases h), fun _ => Emits.vis _ k, fun h => (by cases h)⟩
    · cases u
      simp only [unfold_vis, h₀, Out.bind_ub]
      exact ⟨fun _ h => (by cases h), fun h => (by cases h), fun _ => Emits.vis _ k⟩

theorem obs_eq_ret_iff {t : BTree R} {r : R} : obs t = .ret r ↔ Returns t r :=
  ⟨(obs_spec t).1 r, runH_of_returns h₀⟩

theorem obs_eq_err_iff {t : BTree R} : obs t = .err ↔ Fails t := by
  refine ⟨(obs_spec t).2.1, fun hf => ?_⟩
  obtain ⟨k, hk⟩ := runH_of_emits h₀ hf
  exact hk.trans rfl

theorem obs_eq_ub_iff {t : BTree R} : obs t = .ub ↔ UB t := by
  refine ⟨(obs_spec t).2.2, fun hf => ?_⟩
  obtain ⟨k, hk⟩ := runH_of_emits h₀ hf
  exact hk.trans rfl

theorem obs_eq_div_iff {t : BTree R} : obs t = .div ↔ Diverges t := by
  constructor
  · intro hd hh
    rcases hh with ⟨r, hr⟩ | ⟨e, he⟩
    · rw [obs_eq_ret_iff.mpr hr] at hd; cases hd
    · rcases e with e | u
      · cases e; rw [obs_eq_err_iff.mpr he] at hd; cases hd
      · cases u; rw [obs_eq_ub_iff.mpr he] at hd; cases hd
  · intro hd
    cases hobs : obs t with
    | div => rfl
    | err => exact absurd (.inr ⟨_, obs_eq_err_iff.mp hobs⟩) hd
    | ub => exact absurd (.inr ⟨_, obs_eq_ub_iff.mp hobs⟩) hd
    | ret r => exact absurd (.inl ⟨r, obs_eq_ret_iff.mp hobs⟩) hd

/-- Exactly one of the four outcomes. -/
theorem trichotomy (t : BTree R) : (∃ r, Returns t r) ∨ Fails t ∨ UB t ∨ Diverges t := by
  cases hobs : obs t with
  | div => exact .inr (.inr (.inr (obs_eq_div_iff.mp hobs)))
  | err => exact .inr (.inl (obs_eq_err_iff.mp hobs))
  | ub => exact .inr (.inr (.inl (obs_eq_ub_iff.mp hobs)))
  | ret r => exact .inl ⟨r, obs_eq_ret_iff.mp hobs⟩

/-! ### Laws -/

theorem obs_pure (r : R) : obs (pure r : BTree R) = .ret r := runH_pure h₀ noCh r

theorem returns_pure_iff {r r' : R} : Returns (pure r : BTree R) r' ↔ r' = r := by
  rw [← obs_eq_ret_iff, obs_pure]
  exact ⟨fun h => (by cases h; rfl), fun h => h ▸ rfl⟩

theorem not_diverges_pure (r : R) : ¬ Diverges (pure r : BTree R) := by
  rw [← obs_eq_div_iff, obs_pure]; exact nofun

theorem obs_bind (t : BTree X) (k : X → BTree R) : obs (t >>= k) = (obs t >>= fun x => obs (k x)) :=
  runH_bind h₀ noCh t k

theorem returns_bind_iff {t : BTree X} {k : X → BTree R} {r : R} :
    Returns (t >>= k) r ↔ ∃ x, Returns t x ∧ Returns (k x) r := by
  simp only [← obs_eq_ret_iff, obs_bind, Out.bind_eq_ret_iff]

theorem fails_bind_iff {t : BTree X} {k : X → BTree R} :
    Fails (t >>= k) ↔ Fails t ∨ ∃ x, Returns t x ∧ Fails (k x) := by
  simp only [← obs_eq_err_iff, ← obs_eq_ret_iff, obs_bind, Out.bind_eq_err_iff]

theorem ub_bind_iff {t : BTree X} {k : X → BTree R} :
    UB (t >>= k) ↔ UB t ∨ ∃ x, Returns t x ∧ UB (k x) := by
  simp only [← obs_eq_ub_iff, ← obs_eq_ret_iff, obs_bind, Out.bind_eq_ub_iff]

theorem diverges_bind_iff {t : BTree X} {k : X → BTree R} :
    Diverges (t >>= k) ↔ Diverges t ∨ ∃ x, Returns t x ∧ Diverges (k x) := by
  simp only [← obs_eq_div_iff, ← obs_eq_ret_iff, obs_bind, Out.bind_eq_div_iff]

theorem obs_fail : obs (Veir.fail : BTree R) = .err := by
  simp only [Veir.fail, obs, runH_bind, CTree.trigger_def, runH_vis]; rfl

theorem obs_ub : obs (Veir.ub : BTree R) = .ub := by
  simp only [Veir.ub, obs, runH_bind, CTree.trigger_def, runH_vis]; rfl

theorem fails_fail : Fails (Veir.fail : BTree R) := obs_eq_err_iff.mp obs_fail

theorem ub_ub : UB (Veir.ub : BTree R) := obs_eq_ub_iff.mp obs_ub

theorem obs_iter {I : Type} (body : I → BTree (I ⊕ X)) (i : I) :
    obs (CTree.iter body i) = loopO (fun j => obs (body j)) i :=
  runH_iter h₀ noCh body i

/-- A loop returns iff one iteration ends the loop with `r`, or continues with `j` from which the
loop returns `r`. -/
theorem returns_iter_iff {I : Type} {body : I → BTree (I ⊕ X)} {i : I} {r : X} :
    Returns (CTree.iter body i) r ↔
      Returns (body i) (.inr r) ∨ ∃ j, Returns (body i) (.inl j) ∧ Returns (CTree.iter body j) r := by
  rw [iter_eq_bind, returns_bind_iff]
  constructor
  · rintro ⟨x, hx, hk⟩
    cases x with
    | inl j =>
      refine .inr ⟨j, hx, ?_⟩
      rw [← obs_eq_ret_iff] at hk ⊢
      simpa only [iterK, obs, runH_tau1] using hk
    | inr y =>
      rw [← obs_eq_ret_iff] at hk
      simp only [iterK, obs, runH_pure] at hk
      cases hk; exact .inl hx
  · rintro (h | ⟨j, hj, hk⟩)
    · exact ⟨.inr r, h, by rw [← obs_eq_ret_iff]; simp only [iterK, obs, runH_pure]⟩
    · exact ⟨.inl j, hj, by
        rw [← obs_eq_ret_iff] at hk ⊢; simpa only [iterK, obs, runH_tau1] using hk⟩

/-! ### Mutual recursion -/

variable {AIn : Type} {A : AIn → Type}

/-- The outcome of `mrec` is the knot of the outcomes of the bodies. -/
theorem obs_mrec (body : (a : AIn) → CTree (A ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (A a)) (a : AIn) :
    obs (CTree.mrec body a) = knotO body h₀ noCh a :=
  runH_mrec body h₀ noCh a

theorem returns_mrec_iff (body : (a : AIn) → CTree (A ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (A a)) {a : AIn}
    {r : A a} : Returns (CTree.mrec body a) r ↔ ∃ n, knotN body h₀ noCh n a = .ret r := by
  rw [← obs_eq_ret_iff, obs_mrec, knotO_eq_iff_iterate body h₀ noCh (o := .ret r) nofun]

theorem fails_mrec_iff (body : (a : AIn) → CTree (A ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (A a)) {a : AIn} :
    Fails (CTree.mrec body a) ↔ ∃ n, knotN body h₀ noCh n a = .err := by
  rw [← obs_eq_err_iff, obs_mrec, knotO_eq_iff_iterate body h₀ noCh (o := .err) nofun]

theorem ub_mrec_iff (body : (a : AIn) → CTree (A ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (A a)) {a : AIn} :
    UB (CTree.mrec body a) ↔ ∃ n, knotN body h₀ noCh n a = .ub := by
  rw [← obs_eq_ub_iff, obs_mrec, knotO_eq_iff_iterate body h₀ noCh (o := .ub) nofun]

/-- `mrec` diverges iff every Kleene iterate of the knot is the least element. -/
theorem diverges_mrec_iff (body : (a : AIn) → CTree (A ⊕ₑ (ErrorE ⊕ₑ UBE)) NoC (A a)) {a : AIn} :
    Diverges (CTree.mrec body a) ↔ ∀ n, knotN body h₀ noCh n a = .div := by
  rw [← obs_eq_div_iff, obs_mrec, knotO_eq_div_iff]

end BTree

end PureVeir.CTreeLink
