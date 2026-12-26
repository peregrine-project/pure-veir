module

public import PureVeir.Proof.CTreeLink.Out
public import Veir.Interpreter.CTree
import all Init.Internal.Order.Basic
import all CTree.Iter
import all CTree.Interp

/-!
# The run of a choice tree under a handler, and the predicates of its outcomes

As in Vellvm, a semantics is a tree whose events are interpreted by handlers one at a time.
`runH h ch t` runs the tree `t` into the outcome domain `Out` (`Out.lean`): the event `i` is
answered by the outcome `h i`, a visible choice `c` by the resolver `ch c`, and τ steps are
silent. It is a least fixpoint into the flat domain `Out`, so a tree that takes τ steps forever
runs to `div`.

The predicates on trees, in the style of lean-ctrees (`MayReturn` in `Veir/Interpreter/CTree.lean`):

* `Returns t r`: finitely many τ steps (through some branch of each choice), then `ret r`;
* `Emits t e`: finitely many τ steps, then the visible event `e`;
* `Halts t`: `t` returns or emits; `Diverges t := ¬ Halts t`.

For the trees of VeIR's final semantics (`BTree R`: events `ErrorE ⊕ₑ UBE`, no visible choice),
`Fails t := Emits t (.inl _)` and `UB t := Emits t (.inr _)`, and the run `obs t` (with the
handler `h₀` mapping the error event to `err` and the UB event to `ub`) decides them:
`obs_eq_ret_iff`, `obs_eq_err_iff`, `obs_eq_ub_iff`, `obs_eq_div_iff`. A diverging tree of this
kind is the silent spin (`diverges_iff_eq_spin`).

Laws: `runH_ret`, `runH_tau1`, `runH_vis`, `runH_trigger`, `runH_bind`, `runH_iter` (the run of
`CTree.iter` is the least fixpoint `loopO` of the run of the body), and the monotonicity of the
run in the handler (`runH_handler_mono`) and in the order of approximations of trees
(`runH_le`: `t ⊑ u` in lean-ctrees' order, whose least element is the spin).
-/

@[expose] public section

namespace PureVeir.CTreeLink

open Lean.Order CTree Veir

/-! ## The run -/

section Run

variable {EIn CIn : Type} {E : EIn → Type} {C : CIn → Type} {R X Y : Type}

/-- The run of a tree under the handler `h` of its events and the resolver `ch` of its choices. -/
def runH (h : (i : EIn) → Out (E i)) (ch : (c : CIn) → C c) (t : CTree E C R) : Out R :=
  match t.unfold with
  | .ret r => .ret r
  | .tau (.inl .c1) k => runH h ch (k PUnit.unit)
  | .tau (.inr c) k => runH h ch (k (ch c))
  | .vis i k => h i >>= fun b => runH h ch (k b)
partial_fixpoint

variable (h : (i : EIn) → Out (E i)) (ch : (c : CIn) → C c)

@[simp] theorem runH_ret (r : R) : runH h ch (CTree.ret r : CTree E C R) = .ret r := by
  rw [runH.eq_1]; simp only [unfold_ret]

@[simp] theorem runH_pure (r : R) : runH h ch (pure r : CTree E C R) = .ret r :=
  runH_ret h ch r

@[simp] theorem runH_tau1 (t : CTree E C R) : runH h ch (CTree.tau1 t) = runH h ch t := by
  rw [runH.eq_1]; simp only [unfold_tau1]

@[simp] theorem runH_tauG_inl (k : (C1 ⊕ₑ C) (.inl .c1) → CTree E C R) :
    runH h ch (CTree.tauG (.inl .c1) k) = runH h ch (k PUnit.unit) := by
  rw [runH.eq_1]; simp only [unfold_tauG]

@[simp] theorem runH_tauG_inr (c : CIn) (k : (C1 ⊕ₑ C) (.inr c) → CTree E C R) :
    runH h ch (CTree.tauG (.inr c) k) = runH h ch (k (ch c)) := by
  rw [runH.eq_1]; simp only [unfold_tauG]

@[simp] theorem runH_vis (i : EIn) (k : E i → CTree E C R) :
    runH h ch (CTree.vis i k) = (h i >>= fun b => runH h ch (k b)) := by
  rw [runH.eq_1]; simp only [unfold_vis]

theorem Out.bind_ret_right (x : Out X) : (x >>= fun a => Out.ret a) = x := by
  cases x <;> rfl

/-- Triggering an event runs to the handler's outcome. -/
@[simp] theorem runH_trigger (i : EIn) :
    runH h ch (CTree.trigger (C := C) (SubE := E) i : CTree E C (E i)) = h i := by
  simp only [CTree.trigger_def, Subeffect.mapEff, Subeffect.mapCont, Subeffect.map_eq_self,
    runH_vis, CTree.ret_pure, runH_pure]
  exact Out.bind_ret_right _

/-- The body of `runH` is monotone and `runH` is its fixpoint: below `runH`, the body stays below. -/
theorem runH_body_le {f : CTree E C R → Out R} (hf : ∀ u, f u ⊑ runH h ch u) (t : CTree E C R) :
    (match t.unfold with
      | .ret r => .ret r
      | .tau (.inl .c1) k => f (k PUnit.unit)
      | .tau (.inr c) k => f (k (ch c))
      | .vis i k => h i >>= fun b => f (k b)) ⊑ runH h ch t := by
  rw [runH.eq_1 h ch t]
  split
  · exact PartialOrder.rel_refl
  · exact hf _
  · exact hf _
  · exact Out.bind_rel PartialOrder.rel_refl fun _ => hf _

/-- **Bind law**: the run of `t >>= k` is the run of `t` followed by the run of `k`. -/
theorem runH_bind (t : CTree E C X) (k : X → CTree E C R) :
    runH h ch (t >>= k) = (runH h ch t >>= fun x => runH h ch (k x)) := by
  apply Out.le_antisymm
  · -- `⊑`: fixpoint induction on the run of `t >>= k`
    have key : (∀ u : CTree E C R, runH h ch u ⊑ runH h ch u) ∧
        ∀ t : CTree E C X, runH h ch (t >>= k) ⊑ (runH h ch t >>= fun x => runH h ch (k x)) := by
      refine runH.fixpoint_induct h ch (fun f => (∀ u, f u ⊑ runH h ch u) ∧
        ∀ t : CTree E C X, f (t >>= k) ⊑ (runH h ch t >>= fun x => runH h ch (k x))) ?_ ?_
      · exact admissible_and _ _ (Out.admissible_le_pi (B := fun _ => R) (runH h ch))
          (admissible_pi _ fun t => Out.admissible_at (t >>= k)
            (fun x => x ⊑ (runH h ch t >>= fun x => runH h ch (k x))) (Out.div_le _))
      · rintro f ⟨hf1, hf2⟩
        refine ⟨fun u => runH_body_le h ch hf1 u, fun t => ?_⟩
        cases t with
        | ret r =>
          simp only [pure_bind, runH_pure, Out.bind_ret]
          exact runH_body_le h ch hf1 (k r)
        | tau c k' =>
          rcases c with (c | c)
          · cases c
            simp only [bind_tau, unfold_tauG, runH_tauG_inl]
            exact hf2 _
          · simp only [bind_tau, unfold_tauG, runH_tauG_inr]
            exact hf2 _
        | vis i k' =>
          simp only [bind_vis, unfold_vis, runH_vis, Out.bind_assoc]
          exact Out.bind_rel PartialOrder.rel_refl fun b => hf2 _
    exact key.2 t
  · -- `⊒`: fixpoint induction on the run of `t`
    have key : ∀ t : CTree E C X,
        (runH h ch t >>= fun x => runH h ch (k x)) ⊑ runH h ch (t >>= k) := by
      refine runH.fixpoint_induct h ch (fun f => ∀ t : CTree E C X,
        (f t >>= fun x => runH h ch (k x)) ⊑ runH h ch (t >>= k)) ?_ ?_
      · exact admissible_pi_apply (β := fun _ => Out X)
          (fun t x => (x >>= fun x => runH h ch (k x)) ⊑ runH h ch (t >>= k))
          fun t => Out.admissible_of_div _ (Out.div_le _)
      · intro f hf t
        cases t with
        | ret r => simp; exact PartialOrder.rel_refl
        | tau c k' =>
          rcases c with (c | c)
          · cases c
            simp only [unfold_tauG, bind_tau, runH_tauG_inl]
            exact hf _
          · simp only [unfold_tauG, bind_tau, runH_tauG_inr]
            exact hf _
        | vis i k' =>
          simp only [unfold_vis, bind_vis, runH_vis, Out.bind_assoc]
          exact Out.bind_rel PartialOrder.rel_refl fun b => hf _
    exact key t

/-- The run is monotone in the handler. -/
theorem runH_handler_mono {h₁ h₂ : (i : EIn) → Out (E i)} (hh : ∀ i, h₁ i ⊑ h₂ i)
    (t : CTree E C R) : runH h₁ ch t ⊑ runH h₂ ch t := by
  refine runH.fixpoint_induct h₁ ch (fun f => ∀ t, f t ⊑ runH h₂ ch t)
    (Out.admissible_le_pi (B := fun _ => R) _) ?_ t
  intro f hf t
  cases t with
  | ret r => simp only [unfold_pure, runH_pure]; exact PartialOrder.rel_refl
  | tau c k =>
    rcases c with (c | c)
    · cases c
      simp only [unfold_tauG, runH_tauG_inl]; exact hf _
    · simp only [unfold_tauG, runH_tauG_inr]; exact hf _
  | vis i k =>
    simp only [unfold_vis, runH_vis]
    exact Out.bind_rel (hh i) fun _ => hf _

/-! ## Iteration -/

/-- The least fixpoint in `Out` of a loop whose body runs to `step`. -/
def loopO {I : Type} (step : I → Out (I ⊕ X)) (i : I) : Out X :=
  step i >>= fun
    | .inl j => loopO step j
    | .inr x => .ret x
partial_fixpoint

theorem runH_iter_unfold {I : Type} (body : I → CTree E C (I ⊕ X)) (i : I) :
    runH h ch (CTree.iter body i) = (runH h ch (body i) >>= fun
      | .inl j => runH h ch (CTree.iter body j)
      | .inr x => .ret x) := by
  rw [CTree.iter.eq_1, runH_bind]
  congr 1
  funext r
  cases r <;> simp

/-- The continuation of one iteration of `CTree.iter`. -/
def iterK {I : Type} (body : I → CTree E C (I ⊕ X)) : I ⊕ X → CTree E C X
  | .inl j => CTree.tau1 (CTree.iter body j)
  | .inr x => pure x

theorem iter_eq_bind {I : Type} (body : I → CTree E C (I ⊕ X)) (i : I) :
    CTree.iter body i = (body i >>= iterK body) := by
  rw [CTree.iter.eq_1]; congr 1; funext r; cases r <;> rfl

/-- The continuation of one iteration of `loopO`. -/
def loopK {I : Type} (step : I → Out (I ⊕ X)) : I ⊕ X → Out X
  | .inl j => loopO step j
  | .inr x => .ret x

theorem loopO_eq {I : Type} (step : I → Out (I ⊕ X)) (i : I) :
    loopO step i = (step i >>= loopK step) := by
  rw [loopO.eq_1]; congr 1

/-- **Iteration law**: the run of `CTree.iter body` is the least fixpoint of the run of `body`. -/
theorem runH_iter {I : Type} (body : I → CTree E C (I ⊕ X)) (i : I) :
    runH h ch (CTree.iter body i) = loopO (fun j => runH h ch (body j)) i := by
  apply Out.le_antisymm
  · have key : (∀ u : CTree E C X, runH h ch u ⊑ runH h ch u) ∧
        ∀ t : CTree E C (I ⊕ X), runH h ch (t >>= iterK body) ⊑
          (runH h ch t >>= loopK (fun j => runH h ch (body j))) := by
      refine runH.fixpoint_induct h ch (fun f => (∀ u : CTree E C X, f u ⊑ runH h ch u) ∧
        ∀ t : CTree E C (I ⊕ X), f (t >>= iterK body) ⊑
          (runH h ch t >>= loopK (fun j => runH h ch (body j)))) ?_ ?_
      · exact admissible_and _ _ (Out.admissible_le_pi (B := fun _ => X) (runH h ch))
          (admissible_pi _ fun t => Out.admissible_at _ (fun x => x ⊑ _) (Out.div_le _))
      · rintro f ⟨hf1, hf2⟩
        refine ⟨fun u => runH_body_le h ch hf1 u, fun t => ?_⟩
        cases t with
        | ret r =>
          cases r with
          | inl j =>
            simp only [pure_bind, iterK, unfold_tau1, runH_pure, Out.bind_ret, loopK]
            rw [loopO_eq, iter_eq_bind]
            exact hf2 (body j)
          | inr x =>
            simp only [pure_bind, iterK, unfold_pure, runH_pure, Out.bind_ret, loopK]
            exact PartialOrder.rel_refl
        | tau c k' =>
          rcases c with (c | c)
          · cases c
            simp only [bind_tau, unfold_tauG, runH_tauG_inl]
            exact hf2 _
          · simp only [bind_tau, unfold_tauG, runH_tauG_inr]
            exact hf2 _
        | vis i k' =>
          simp only [bind_vis, unfold_vis, runH_vis, Out.bind_assoc]
          exact Out.bind_rel PartialOrder.rel_refl fun b => hf2 _
    rw [iter_eq_bind, loopO_eq]
    exact key.2 (body i)
  · refine loopO.fixpoint_induct (fun j => runH h ch (body j))
      (fun L => ∀ i, L i ⊑ runH h ch (CTree.iter body i))
      (Out.admissible_le_pi (B := fun _ => X) _) ?_ i
    intro L hL i
    rw [iter_eq_bind, runH_bind]
    refine Out.bind_rel PartialOrder.rel_refl fun r => ?_
    cases r with
    | inl j => simp only [iterK, runH_tau1]; exact hL j
    | inr x => simp only [iterK, runH_pure]; exact PartialOrder.rel_refl

end Run

/-! ## Mutual recursion -/

section Mrec

variable {AIn EIn CIn : Type} {A : AIn → Type} {E : EIn → Type} {C : CIn → Type} {R X : Type}

/-- The handler of a tree with call events `A` and other events `E`: calls answered by `g`. -/
def callH (g : (a : AIn) → Out (A a)) (h : (i : EIn) → Out (E i)) :
    (i : AIn ⊕ EIn) → Out ((A ⊕ₑ E) i)
  | .inl a => g a
  | .inr i => h i

theorem callH_mono {g₁ g₂ : (a : AIn) → Out (A a)} (hg : ∀ a, g₁ a ⊑ g₂ a)
    (h : (i : EIn) → Out (E i)) (i : AIn ⊕ EIn) : callH g₁ h i ⊑ callH g₂ h i := by
  cases i
  · exact hg _
  · exact PartialOrder.rel_refl

variable (body : (a : AIn) → CTree (A ⊕ₑ E) C (A a)) (h : (i : EIn) → Out (E i))
  (ch : (c : CIn) → C c)

/-- **The knot of the runs of the bodies**: the least oracle `g` such that a call of `a` runs
the body of `a` with its calls answered by `g`. -/
def knotO (a : AIn) : Out (A a) := runH (callH knotO h) ch (body a)
partial_fixpoint monotonicity by
  intro g₁ g₂ hg a
  exact runH_handler_mono ch (callH_mono hg h) _

/-- The Kleene iterates of the knot. -/
def knotN : Nat → (a : AIn) → Out (A a)
  | 0 => fun _ => .div
  | n + 1 => fun a => runH (callH (knotN n) h) ch (body a)

/-- The run of a tree with its calls inlined (the outcome of `interp_mrec`), as a least fixpoint. -/
def mrecO (t : CTree (A ⊕ₑ E) C X) : Out X :=
  match t.unfold with
  | .ret r => .ret r
  | .tau (.inl .c1) k => mrecO (k PUnit.unit)
  | .tau (.inr c) k => mrecO (k (ch c))
  | .vis (.inl a) k => mrecO (body a >>= k)
  | .vis (.inr i) k => h i >>= fun b => mrecO (k b)
partial_fixpoint

@[simp] theorem callH_inl (g : (a : AIn) → Out (A a)) (a : AIn) : callH g h (.inl a) = g a := rfl
@[simp] theorem callH_inr (g : (a : AIn) → Out (A a)) (i : EIn) : callH g h (.inr i) = h i := rfl

/-! ### Unfolding `interp_mrec` -/

@[simp] theorem interp_mrec_pure (r : X) :
    CTree.interp_mrec body (pure r : CTree (A ⊕ₑ E) C X) = pure r := by
  unfold CTree.interp_mrec
  rw [CTree.iter.eq_1]
  simp

theorem interp_mrec_tauG (c : C1In ⊕ CIn) (k : (C1 ⊕ₑ C) c → CTree (A ⊕ₑ E) C X) :
    CTree.interp_mrec body (CTree.tauG c k) =
      CTree.tauG c (fun x => CTree.tau1 (CTree.interp_mrec body (k x))) := by
  unfold CTree.interp_mrec
  rw [CTree.iter.eq_1]
  simp

theorem interp_mrec_vis_inl (a : AIn) (k : A a → CTree (A ⊕ₑ E) C X) :
    CTree.interp_mrec body (CTree.vis (.inl a) k) =
      CTree.tau1 (CTree.interp_mrec body (body a >>= k)) := by
  unfold CTree.interp_mrec
  rw [CTree.iter.eq_1]
  simp

theorem interp_mrec_vis_inr (i : EIn) (k : E i → CTree (A ⊕ₑ E) C X) :
    CTree.interp_mrec body (CTree.vis (.inr i) k) =
      CTree.vis i (fun x => CTree.tau1 (CTree.interp_mrec body (k x))) := by
  unfold CTree.interp_mrec
  rw [CTree.iter.eq_1]
  simp

/-! ### Unfolding `mrecO` -/

@[simp] theorem mrecO_pure (r : X) : mrecO body h ch (pure r : CTree (A ⊕ₑ E) C X) = .ret r := by
  rw [mrecO.eq_1]; simp only [unfold_pure]

@[simp] theorem mrecO_tauG_inl (k : (C1 ⊕ₑ C) (.inl .c1) → CTree (A ⊕ₑ E) C X) :
    mrecO body h ch (CTree.tauG (.inl .c1) k) = mrecO body h ch (k PUnit.unit) := by
  rw [mrecO.eq_1]; simp only [unfold_tauG]

@[simp] theorem mrecO_tauG_inr (c : CIn) (k : (C1 ⊕ₑ C) (.inr c) → CTree (A ⊕ₑ E) C X) :
    mrecO body h ch (CTree.tauG (.inr c) k) = mrecO body h ch (k (ch c)) := by
  rw [mrecO.eq_1]; simp only [unfold_tauG]

@[simp] theorem mrecO_vis_inl (a : AIn) (k : A a → CTree (A ⊕ₑ E) C X) :
    mrecO body h ch (CTree.vis (.inl a) k) = mrecO body h ch (body a >>= k) := by
  rw [mrecO.eq_1]; simp only [unfold_vis]

@[simp] theorem mrecO_vis_inr (i : EIn) (k : E i → CTree (A ⊕ₑ E) C X) :
    mrecO body h ch (CTree.vis (.inr i) k) = (h i >>= fun b => mrecO body h ch (k b)) := by
  rw [mrecO.eq_1]; simp only [unfold_vis]

/-- The run of `interp_mrec` is `mrecO`. -/
theorem runH_interp_mrec (t : CTree (A ⊕ₑ E) C X) :
    runH h ch (CTree.interp_mrec body t) = mrecO body h ch t := by
  apply Out.le_antisymm
  · have key : (∀ u : CTree E C X, runH h ch u ⊑ runH h ch u) ∧
        ∀ t : CTree (A ⊕ₑ E) C X, runH h ch (CTree.interp_mrec body t) ⊑ mrecO body h ch t ∧
          runH h ch (CTree.tau1 (CTree.interp_mrec body t)) ⊑ mrecO body h ch t := by
      refine runH.fixpoint_induct h ch (fun f => (∀ u : CTree E C X, f u ⊑ runH h ch u) ∧
        ∀ t : CTree (A ⊕ₑ E) C X, f (CTree.interp_mrec body t) ⊑ mrecO body h ch t ∧
          f (CTree.tau1 (CTree.interp_mrec body t)) ⊑ mrecO body h ch t) ?_ ?_
      · refine admissible_and _ _ (Out.admissible_le_pi (B := fun _ => X) (runH h ch))
          (admissible_pi _ fun t => admissible_and _ _ ?_ ?_)
        · exact Out.admissible_at _ (fun x => x ⊑ _) (Out.div_le _)
        · exact Out.admissible_at _ (fun x => x ⊑ _) (Out.div_le _)
      · rintro f ⟨hf1, hf2⟩
        refine ⟨fun u => runH_body_le h ch hf1 u, fun t => ⟨?_, ?_⟩⟩
        · cases t with
          | ret r =>
            simp only [interp_mrec_pure, unfold_pure, mrecO_pure]
            exact PartialOrder.rel_refl
          | tau c k =>
            rcases c with (c | c)
            · cases c
              simp only [interp_mrec_tauG, unfold_tauG, mrecO_tauG_inl]
              exact (hf2 _).2
            · simp only [interp_mrec_tauG, unfold_tauG, mrecO_tauG_inr]
              exact (hf2 _).2
          | vis i k =>
            rcases i with a | i
            · simp only [interp_mrec_vis_inl, unfold_tau1, mrecO_vis_inl]
              exact (hf2 _).1
            · simp only [interp_mrec_vis_inr, unfold_vis, mrecO_vis_inr]
              exact Out.bind_rel PartialOrder.rel_refl fun b => (hf2 _).2
        · simp only [unfold_tau1]
          exact (hf2 t).1
    exact (key.2 t).1
  · refine mrecO.fixpoint_induct body h ch
      (fun L => ∀ t, L t ⊑ runH h ch (CTree.interp_mrec body t))
      (Out.admissible_le_pi (B := fun _ => X) _) ?_ t
    intro L hL t
    cases t with
    | ret r =>
      simp only [interp_mrec_pure, unfold_pure, runH_pure]
      exact PartialOrder.rel_refl
    | tau c k =>
      rcases c with (c | c)
      · cases c
        simp only [interp_mrec_tauG, unfold_tauG, runH_tauG_inl, runH_tau1]
        exact hL _
      · simp only [interp_mrec_tauG, unfold_tauG, runH_tauG_inr, runH_tau1]
        exact hL _
    | vis i k =>
      rcases i with a | i
      · simp only [interp_mrec_vis_inl, unfold_vis, runH_tau1]
        exact hL _
      · simp only [interp_mrec_vis_inr, unfold_vis, runH_vis, runH_tau1]
        exact Out.bind_rel PartialOrder.rel_refl fun b => hL _

/-- `mrecO` of a bind is above the bind of `mrecO`. -/
theorem mrecO_bind_le {Y : Type} (t : CTree (A ⊕ₑ E) C Y) (k : Y → CTree (A ⊕ₑ E) C X) :
    (mrecO body h ch t >>= fun y => mrecO body h ch (k y)) ⊑ mrecO body h ch (t >>= k) := by
  refine mrecO.fixpoint_induct body h ch
    (fun L => ∀ t, (L t >>= fun y => mrecO body h ch (k y)) ⊑ mrecO body h ch (t >>= k))
    (admissible_pi_apply (β := fun _ => Out Y)
      (fun t x => (x >>= fun y => mrecO body h ch (k y)) ⊑ mrecO body h ch (t >>= k))
      fun t => Out.admissible_of_div _ (Out.div_le _))
    ?_ t
  intro L hL t
  cases t with
  | ret r =>
    simp only [unfold_pure, Out.bind_ret, pure_bind]
    exact PartialOrder.rel_refl
  | tau c k' =>
    rcases c with (c | c)
    · cases c
      simp only [unfold_tauG, bind_tau, mrecO_tauG_inl]
      exact hL _
    · simp only [unfold_tauG, bind_tau, mrecO_tauG_inr]
      exact hL _
  | vis i k' =>
    rcases i with a | i
    · simp only [unfold_vis, bind_vis, mrecO_vis_inl]
      have := hL (body a >>= k')
      rwa [bind_assoc] at this
    · simp only [unfold_vis, bind_vis, mrecO_vis_inr, Out.bind_assoc]
      exact Out.bind_rel PartialOrder.rel_refl fun b => hL _

/-- `mrecO` is the run of the tree with its calls answered by the knot. -/
theorem mrecO_eq_runH_knotO (t : CTree (A ⊕ₑ E) C X) :
    mrecO body h ch t = runH (callH (knotO body h ch) h) ch t := by
  apply Out.le_antisymm
  · refine mrecO.fixpoint_induct body h ch
      (fun L => ∀ t, L t ⊑ runH (callH (knotO body h ch) h) ch t)
      (Out.admissible_le_pi (B := fun _ => X) _) ?_ t
    intro L hL t
    cases t with
    | ret r => simp only [unfold_pure, runH_pure]; exact PartialOrder.rel_refl
    | tau c k =>
      rcases c with (c | c)
      · cases c
        simp only [unfold_tauG, runH_tauG_inl]; exact hL _
      · simp only [unfold_tauG, runH_tauG_inr]; exact hL _
    | vis i k =>
      rcases i with a | i
      · simp only [unfold_vis, runH_vis, callH_inl]
        rw [knotO.eq_1, ← runH_bind]
        exact hL _
      · simp only [unfold_vis, runH_vis, callH_inr]
        exact Out.bind_rel PartialOrder.rel_refl fun b => hL _
  · -- the runs below `mrecO` under an oracle below `mrecO` of the bodies
    have step : ∀ g : (a : AIn) → Out (A a), (∀ a, g a ⊑ mrecO body h ch (body a)) →
        ∀ {Y : Type} (t : CTree (A ⊕ₑ E) C Y), runH (callH g h) ch t ⊑ mrecO body h ch t := by
      intro g hg Y t
      refine runH.fixpoint_induct (callH g h) ch (fun f => ∀ t, f t ⊑ mrecO body h ch t)
        (Out.admissible_le_pi (B := fun _ => Y) _) ?_ t
      intro f hf t
      cases t with
      | ret r => simp only [unfold_pure, mrecO_pure]; exact PartialOrder.rel_refl
      | tau c k =>
        rcases c with (c | c)
        · cases c
          simp only [unfold_tauG, mrecO_tauG_inl]; exact hf _
        · simp only [unfold_tauG, mrecO_tauG_inr]; exact hf _
      | vis i k =>
        rcases i with a | i
        · simp only [unfold_vis, callH_inl, mrecO_vis_inl]
          exact PartialOrder.rel_trans (Out.bind_rel (hg a) fun b => hf _)
            (mrecO_bind_le body h ch _ _)
        · simp only [unfold_vis, callH_inr, mrecO_vis_inr]
          exact Out.bind_rel PartialOrder.rel_refl fun b => hf _
    have hk : ∀ a, knotO body h ch a ⊑ mrecO body h ch (body a) := by
      refine knotO.fixpoint_induct body h ch (fun g => ∀ a, g a ⊑ mrecO body h ch (body a))
        (Out.admissible_le_pi _) ?_
      intro g hg a
      exact step g hg (body a)
    exact step _ hk t

/-- **Mutual-recursion law**: the run of `CTree.mrec body a` is the knot of the runs of the
bodies at `a`. -/
theorem runH_mrec (a : AIn) : runH h ch (CTree.mrec body a) = knotO body h ch a := by
  rw [CTree.mrec, runH_interp_mrec, mrecO_eq_runH_knotO, knotO.eq_1 body h ch a]

/-! ### The Kleene iterates of the knot -/

theorem knotN_le_knotO (n : Nat) (a : AIn) : knotN body h ch n a ⊑ knotO body h ch a := by
  induction n generalizing a with
  | zero => exact Out.div_le _
  | succ n ih =>
    rw [knotO.eq_1]
    exact runH_handler_mono ch (callH_mono ih h) _

theorem knotN_mono_succ (n : Nat) (a : AIn) : knotN body h ch n a ⊑ knotN body h ch (n + 1) a := by
  induction n generalizing a with
  | zero => exact Out.div_le _
  | succ n ih => exact runH_handler_mono ch (callH_mono ih h) _

theorem knotN_mono {n m : Nat} (hnm : n ≤ m) (a : AIn) :
    knotN body h ch n a ⊑ knotN body h ch m a := by
  induction hnm with
  | refl => exact PartialOrder.rel_refl
  | step _ ih => exact PartialOrder.rel_trans ih (knotN_mono_succ body h ch _ a)

/-- An outcome of a run against the knot other than `div` is reached against an iterate. -/
theorem runH_knotN_reach {g : (a : AIn) → Out (A a)}
    (hg : ∀ a, g a = .div ∨ ∃ n, knotN body h ch n a = g a) {Y : Type} (t : CTree (A ⊕ₑ E) C Y) :
    runH (callH g h) ch t = .div ∨
      ∃ n, runH (callH (knotN body h ch n) h) ch t = runH (callH g h) ch t := by
  refine runH.fixpoint_induct (callH g h) ch (fun f => ∀ t, f t = .div ∨
      ∃ n, runH (callH (knotN body h ch n) h) ch t = f t)
    (Out.admissible_pi (B := fun _ => Y)
      (fun t x => x = .div ∨ ∃ n, runH (callH (knotN body h ch n) h) ch t = x)
      fun _ => Or.inl rfl) ?_ t
  intro f hf t
  cases t with
  | ret r => exact .inr ⟨0, by simp⟩
  | tau c k =>
    rcases c with (c | c)
    · cases c
      simp only [unfold_tauG, runH_tauG_inl]; exact hf _
    · simp only [unfold_tauG, runH_tauG_inr]; exact hf _
  | vis i k =>
    simp only [unfold_vis, runH_vis]
    -- the answer of the event and the run of the continuation, each from some iterate on
    have hans : callH g h i = .div ∨ ∃ n, ∀ m, n ≤ m →
        callH (knotN body h ch m) h i = callH g h i := by
      rcases i with a | i
      · rcases hg a with hd | ⟨n, hn⟩
        · exact .inl hd
        · by_cases hd : g a = .div
          · exact .inl hd
          · refine .inr ⟨n, fun m hm => ?_⟩
            simp only [callH_inl]
            rw [← hn]
            exact (Out.eq_of_le (knotN_mono body h ch hm a) (by rw [hn]; exact hd)).symm
      · exact .inr ⟨0, fun _ _ => rfl⟩
    have hcont : ∀ b, f (k b) = .div ∨ ∃ n, ∀ m, n ≤ m →
        runH (callH (knotN body h ch m) h) ch (k b) = f (k b) := by
      intro b
      rcases hf (k b) with hd | ⟨n, hn⟩
      · exact .inl hd
      · by_cases hd : f (k b) = .div
        · exact .inl hd
        · refine .inr ⟨n, fun m hm => ?_⟩
          rw [← hn]
          exact (Out.eq_of_le (runH_handler_mono ch
            (callH_mono (knotN_mono body h ch hm) h) (k b)) (by rw [hn]; exact hd)).symm
    rcases hans with hd | ⟨n₁, hn₁⟩
    · exact .inl (by rw [hd]; rfl)
    · cases hv : callH g h i with
      | div => exact .inl rfl
      | err => exact .inr ⟨n₁, by rw [hn₁ n₁ (Nat.le_refl _), hv]; rfl⟩
      | ub => exact .inr ⟨n₁, by rw [hn₁ n₁ (Nat.le_refl _), hv]; rfl⟩
      | ret b =>
        rcases hcont b with hd | ⟨n₂, hn₂⟩
        · exact .inl (by simp only [Out.bind_ret]; exact hd)
        · refine .inr ⟨max n₁ n₂, ?_⟩
          rw [hn₁ _ (Nat.le_max_left _ _), hv]
          simp only [Out.bind_ret]
          exact hn₂ _ (Nat.le_max_right _ _)

/-- **Continuity of the knot**: an outcome of the knot other than `div` is the outcome of one of
its Kleene iterates. -/
theorem knotO_reach (a : AIn) :
    knotO body h ch a = .div ∨ ∃ n, knotN body h ch n a = knotO body h ch a := by
  refine knotO.fixpoint_induct body h ch
    (fun g => ∀ a, g a = .div ∨ ∃ n, knotN body h ch n a = g a)
    (Out.admissible_pi (fun a x => x = .div ∨ ∃ n, knotN body h ch n a = x)
      fun _ => Or.inl rfl) ?_ a
  intro g hg a
  rcases runH_knotN_reach body h ch hg (body a) with hd | ⟨n, hn⟩
  · exact .inl hd
  · exact .inr ⟨n + 1, hn⟩

/-- The knot's outcome other than `div` is the outcome of the iterates from some index on. -/
theorem knotO_eq_iff_iterate {a : AIn} {o : Out (A a)} (ho : o ≠ .div) :
    knotO body h ch a = o ↔ ∃ n, knotN body h ch n a = o := by
  constructor
  · intro he
    rcases knotO_reach body h ch a with hd | ⟨n, hn⟩
    · exact absurd (he ▸ hd) ho
    · exact ⟨n, hn.trans he⟩
  · rintro ⟨n, hn⟩
    rw [← hn]
    exact (Out.eq_of_le (knotN_le_knotO body h ch n a) (by rw [hn]; exact ho)).symm

/-- The knot diverges iff every Kleene iterate is the least element. -/
theorem knotO_eq_div_iff {a : AIn} : knotO body h ch a = .div ↔ ∀ n, knotN body h ch n a = .div := by
  constructor
  · intro hd n
    have := knotN_le_knotO body h ch n a
    rw [hd] at this
    rcases Out.rel_iff.mp this with h' | h' <;> exact h'
  · intro hall
    rcases knotO_reach body h ch a with hd | ⟨n, hn⟩
    · exact hd
    · rw [← hn]; exact hall n

end Mrec

end PureVeir.CTreeLink
