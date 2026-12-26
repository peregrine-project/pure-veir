module

public import PureVeir.Proof.DivCases.TripleS
public import PureVeir.Proof.ArgsT
import all Veir.Interpreter.Memory

/-!
# The emitter's argument generators as `TripleS`

The generators of the arguments of a jump or a self tail call (`argAs`, the lists of
`argsList_specT`) emit no call: a variable at its representation emits nothing, an erased argument
the constant `lean_box(0)` (`boxConst`, a constant and an `inttoptr`). Their triples
(`GenOps.lean`, `ArgsT.lean`) hold as `TripleS`: the operations return. The proofs are those of
pure-veir with the rules of `TripleS.lean`; the precondition of an emitted operation is that it
returns (`TripleS.emit_ok`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Rules -/

theorem TripleS.frame {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (φ : Prop) (h : TripleS ctx T call g P Q) :
    TripleS ctx T call g (fun n r m => P n r m ∧ φ) (fun a n r m => Q a n r m ∧ φ) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, h6⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨hp, hφ⟩ =>
    (h6 regs m hp).mono fun s hs => ⟨hs, hφ⟩⟩

theorem TripleS.bind_var {α : Type} {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM α}
    {P : Nat → Regs → MemoryState → Prop} {Q : α → Nat → Regs → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → TripleS ctx T call (f st) P Q) :
    TripleS ctx T call (env.var x >>= f) P Q := by
  unfold Compiler.Env.var
  split
  · rename_i st hst
    rw [pure_bind]; exact h st hst
  · intro fs ms a fs' ms' h; cases h

theorem TripleS.exists {α ι : Type} [Inhabited ι] {g : GenM α}
    {P : ι → Nat → Regs → MemoryState → Prop} {Q : ι → α → Nat → Regs → MemoryState → Prop}
    (h : ∀ i, TripleS ctx T call g (P i) (Q i)) :
    TripleS ctx T call g (fun n r m => ∃ i, P i n r m) (fun a n r m => ∃ i, Q i a n r m) := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h default fs ms a fs' ms' hr
  refine ⟨h1, h2, h3, h4, new, h5, fun regs m ⟨i, hi⟩ => ?_⟩
  obtain ⟨-, -, -, -, new', h5', h6'⟩ := h i fs ms a fs' ms' hr
  have : new' = new := by
    rw [h5] at h5'
    have := congrArg Array.toList h5'
    simpa using this.symm
  subst this
  exact (h6' regs m hi).mono fun s hs => ⟨i, hs⟩

/-! ## Constants -/

theorem constI_specS (w : Nat) (v : Int) (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (constI w v)
      (fun n r m => Q (nm "c" n) (n + 1) (r.set (nm "c" n) (cInt w v)) m) Q := by
  unfold constI
  refine TripleS.conseq (TripleS.bind (TripleS.fresh _) fun c =>
    TripleS.bind (TripleS.emit_ok _ _) fun _ => TripleS.pure c Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  exact ⟨_, rfl, h⟩

/-- `lean_box k`. -/
theorem boxConst_specS {k : Nat} (hk : boxWord k < 2 ^ 64)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (boxConst k)
      (fun n r m => Q (nm "v" (n + 1)) (n + 2)
        ((r.set (nm "c" n) (cInt 64 (boxWord k))).set (nm "v" (n + 1))
          (.addr (.val (ptrAt (boxWord k))))) m) Q := by
  unfold boxConst
  refine TripleS.conseq (TripleS.bind (constI_specS _ _ _) fun c =>
    TripleS.bind (TripleS.fresh _) fun r => TripleS.bind (TripleS.emit_ok _ _) fun _ =>
      TripleS.pure r Q) ?_ (fun _ _ _ _ h => h)
  intro n r m h
  refine ⟨((r.set (nm "c" n) (cInt 64 (boxWord k))).set (nm "v" (n + 1))
    (.addr (.val (ptrAt (boxWord k)))), m), ?_, h⟩
  simp only [execOp, Regs.set_same, castSem, dite_true]
  rw [ptrFromInt_ofInt m hk]

/-! ## Arguments -/

/-- An argument at an object parameter (`argAs env a .obj`), for an environment of objects. -/
theorem argAs_specS {env : Compiler.Env} {a : Arg .impure} (hobj : ObjArg env a)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (argAs env a .obj)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, .obj) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine TripleS.bind_var fun st hst => ?_
    obtain ⟨v, t⟩ := st
    have ht := hobj v t hst; subst ht
    simp only [coerce]
    exact TripleS.conseq (TripleS.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    simp only [argAs, argOf, bind_assoc, pure_bind, coerce, bind_pure]
    refine TripleS.conseq (boxConst_specS (k := 0) (by decide) Q) ?_ (fun _ _ _ _ h => h)
    intro n regs m h
    exact h.2 (fun x hx => by cases hx)
  | type e h => cases h

theorem argAs_specTS {env : Compiler.Env} {a : Arg .impure} {t : RTy} (hty : ArgTy env a t)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (argAs env a t)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, t) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine TripleS.bind_var fun st hst => ?_
    obtain ⟨v, t'⟩ := st
    have ht := hty.1 x rfl v t' hst; subst ht
    rw [coerce_self]
    exact TripleS.conseq (TripleS.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    have ht : t = .obj := hty.2 (fun x hx => by cases hx)
    subst ht
    exact argAs_specS (a := .erased) trivial Q
  | type e h => cases h

theorem argsList_specTS {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {n₀ : Nat} {regs₀ : Regs}
    {m₀ : MemoryState} (hvs : VarState R m₀ env ρ regs₀)
    (hnb : NamesBelow env n₀) (hfc : RhoFC ρ) :
    ∀ (l : List (Arg .impure × RTy)) (vs : List IVal) (n₁ : Nat) (regs₁ : Regs),
      (l.map (·.1)).mapM (argVal ρ) = .ok vs →
      (∀ p ∈ l, ArgTy env p.1 p.2) →
      TripleS ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n regs m => n = n₁ ∧ regs = regs₁ ∧ m = m₀ ∧ n₀ ≤ n₁ ∧ AgreeBelow n₀ regs₀ regs₁)
        (ArgsPostT R m₀ vs n₁ regs₁ (l.map (·.2)))
  | [], vs, n₁, regs₁, hv, _ => by
    simp only [List.map_nil, List.mapM_nil] at hv
    cases hv
    simp only [List.mapM_nil]
    refine TripleS.conseq (TripleS.pure [] _) ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, -, -⟩
    exact ⟨rfl, Nat.le_refl _, AgreeBelow.refl _ _, rfl, fun j h1 => absurd h1 (by simp)⟩
  | (a, t) :: l, vs, n₁, regs₁, hv, hty => by
    obtain ⟨hvl, hget⟩ := mapM_res_get (argVal ρ) _ vs hv
    obtain ⟨v, vs', rfl⟩ : ∃ v vs', vs = v :: vs' := by
      cases vs with
      | nil => simp at hvl
      | cons v vs' => exact ⟨v, vs', rfl⟩
    have hv0 : argVal ρ a = .ok v := by
      have h0 := hget 0 (by simp) (by simp)
      simp only [List.map_cons, List.getElem_cons_zero] at h0
      exact h0
    have hv' : (l.map (·.1)).mapM (argVal ρ) = .ok vs' := by
      simp only [List.map_cons, List.mapM_cons, hv0] at hv
      cases hl : (l.map (·.1)).mapM (argVal ρ) with
      | ok vs'' => rw [hl] at hv; cases hv; rfl
      | stuck => rw [hl] at hv; cases hv
      | timeout => rw [hl] at hv; cases hv
    have ih := fun n₂ regs₂ => argsList_specTS hvs hnb hfc l vs' n₂ regs₂ hv'
      (fun p hp => hty p (by simp [hp]))
    have hty0 : ArgTy env a t := hty (a, t) (by simp)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun s n regs m =>
      m = m₀ ∧ n₁ ≤ n ∧ n₀ ≤ n ∧ AgreeBelow n₁ regs₁ regs ∧ AgreeBelow n₀ regs₀ regs ∧
        OldName n s ∧ ∃ rv, regs s = some rv ∧ Rv R m₀ t v rv
    rw [List.mapM_cons]
    refine TripleS.conseq (TripleS.bind (TripleS.bind
        (argAs_specTS hty0 (fun s n r m => Mid s n r m ∧ t.mty = t.mty)) fun s =>
        TripleS.pure (s, t.mty) (fun x n r m => Mid x.1 n r m ∧ x.2 = t.mty)) fun x =>
      TripleS.bind (TripleS.conseq (TripleS.exists (ι := Nat × Regs) fun i =>
          TripleS.frame (Mid x.1 i.1 i.2 m₀ ∧ x.2 = t.mty) (ih i.1 i.2))
        (fun n regs m h => by
          obtain ⟨⟨hm, h2⟩, hx⟩ := h
          subst hm
          exact ⟨(n, regs), ⟨rfl, rfl, rfl, h2.2.1, h2.2.2.2.1⟩, ⟨rfl, h2⟩, hx⟩)
        (fun _ _ _ _ h => h)) fun xs =>
      TripleS.conseq (TripleS.pure (x :: xs) (fun names n regs m => ∃ x' xs', names = x' :: xs' ∧
        ∃ i : Nat × Regs, ArgsPostT R m₀ vs' i.1 i.2 (l.map (·.2)) xs' n regs m ∧
          (Mid x'.1 i.1 i.2 m₀ ∧ x'.2 = t.mty)))
        (fun n r m h => ⟨x, xs, rfl, h⟩) (fun _ _ _ _ h => h)) ?_ ?_
    · rintro n regs m ⟨rfl, rfl, rfl, hn0, hag0⟩
      refine ⟨fun x hx s hs => ?_, fun hnf => ?_⟩
      · subst hx
        have hfind := argVal_fvar hv0
        obtain ⟨s', t', rv, hs', hrv, hrel⟩ := hvs x _ hfind (hfc x _ hfind)
        rw [hs] at hs'; cases hs'
        have hold : OldName n₀ s := hnb x s t hs
        exact ⟨⟨rfl, Nat.le_refl _, hn0, AgreeBelow.refl _ _, hag0, hold.mono hn0, rv,
          by rw [hag0 s hold]; exact hrv, hrel⟩, rfl⟩
      · have hve : v = .erased := by
          cases a with
          | fvar x => exact absurd rfl (hnf x)
          | erased => simp only [argVal] at hv0; injection hv0 with h; exact h.symm
          | type e h => cases h
        subst hve
        have ht : t = .obj := hty0.2 hnf
        subst ht
        refine ⟨⟨rfl, by omega, by omega,
          (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _),
          hag0.trans ((AgreeBelow.set digitFree_c (by omega) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)),
          oldName_new digitFree_v, _, Regs.set_same _ _ _, ?_⟩, rfl⟩
        show RObj R m .erased (ptrAt (boxWord 0)).address.toNat
        rw [ptrAt_address (by decide), RObj]
    · rintro names n regs m ⟨x', xs', rfl, ⟨n₂, regs₂⟩, ⟨hm, hn2, hag2, hlen, hxs⟩,
        ⟨-, hn12, -, hag12, -, hold, rv, hrv, hrel⟩, hx2⟩
      refine ⟨hm, by omega, hag12.trans (hag2.mono hn12), by simp [hlen], fun j h1 h2 h3 => ?_⟩
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.map_cons]
        exact ⟨hx2, hold.mono hn2, rv, by rw [hag2 _ hold]; exact hrv, hrel⟩
      | succ j =>
        simp only [List.getElem_cons_succ, List.map_cons]
        exact hxs j (by simpa using h1) (by simpa using h2) (by simpa using h3)

/-- The shape of the argument list. -/
theorem argsList_shapeTS {env : Compiler.Env} :
    ∀ (l : List (Arg .impure × RTy)) (Q : List MArg → Nat → Regs → MemoryState → Prop),
      (∀ p ∈ l, ArgTy env p.1 p.2) →
      TripleS ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun _ _ _ => False) Q
  | [], Q, _ => by
    simp only [List.mapM_nil]
    exact TripleS.conseq (TripleS.pure [] Q) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  | (a, t) :: l, Q, hty => by
    rw [List.mapM_cons]
    exact TripleS.conseq (TripleS.bind (TripleS.bind
        (argAs_specTS (hty (a, t) (by simp)) (fun _ _ _ _ => False)) fun s =>
        TripleS.pure (s, t.mty) (fun _ _ _ _ => False)) fun x =>
      TripleS.bind (argsList_shapeTS l (fun _ _ _ _ => False) (fun p hp => hty p (by simp [hp])))
        fun xs => TripleS.conseq (TripleS.pure (x :: xs) Q) (fun _ _ _ h => h.elim)
          (fun _ _ _ _ h => h)) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)

end PureVeir.Proof
