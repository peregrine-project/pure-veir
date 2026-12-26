module

public import PureVeir.Proof.SimFap
public import PureVeir.Proof.SimBlock
public import PureVeir.Proof.SimDecl
import all Veir.Interpreter.Memory

/-!
# Argument lists at their representations

The straight-line simulation `argsList_spec` evaluates argument lists at object parameters. `argsList_specT` does the
same for an argument list whose `j`-th argument has the representation `ts[j]`: a variable of
that representation in the emitter's environment, or an erased argument at `.obj`
(`ArgTy env a t`). The registers hold values related to the λpure arguments by `Rv` at `ts[j]`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- An argument at representation `t`: a variable of the environment at `t`, or a constant
    argument at `.obj`. -/
def ArgTy (env : Compiler.Env) (a : Arg .impure) (t : RTy) : Prop :=
  (∀ x, a = .fvar x → ∀ s t', env.vars[x]? = some (s, t') → t' = t) ∧
    ((∀ x, a ≠ .fvar x) → t = .obj)

theorem ArgTy.of_obj {env : Compiler.Env} {a : Arg .impure} (h : ObjArg env a) : ArgTy env a .obj := by
  refine ⟨fun x hx s t' hs => ?_, fun _ => rfl⟩
  subst hx; exact h s t' hs

theorem coerce_self (v : String) (t : RTy) : coerce v t t = (pure v : GenM String) := by
  cases t <;> simp [coerce]

theorem argAs_specT {env : Compiler.Env} {a : Arg .impure} {t : RTy} (hty : ArgTy env a t)
    (Q : String → Nat → Regs → MemoryState → Prop) :
    Triple ctx T call (argAs env a t)
      (fun n regs m => (∀ x, a = .fvar x → ∀ s, env.vars[x]? = some (s, t) → Q s n regs m) ∧
        ((∀ x, a ≠ .fvar x) → Q (nm "v" (n + 1)) (n + 2)
          ((regs.set (nm "c" n) (cInt 64 (boxWord 0))).set (nm "v" (n + 1))
            (.addr (.val (ptrAt (boxWord 0))))) m)) Q := by
  cases a with
  | fvar x =>
    simp only [argAs, argOf]
    refine Triple.bind_var fun st hst => ?_
    obtain ⟨v, t'⟩ := st
    have ht := hty.1 x rfl v t' hst; subst ht
    rw [coerce_self]
    exact Triple.conseq (Triple.pure v Q) (fun n r m h => h.1 x rfl v hst) (fun _ _ _ _ h => h)
  | erased =>
    have ht : t = .obj := hty.2 (fun x hx => by cases hx)
    subst ht
    exact argAs_spec (a := .erased) trivial Q
  | type e h => cases h

/-- `ArgsPost` at the representations `ts`. -/
def ArgsPostT (R : RtCtx) (m₀ : MemoryState) (vs : List IVal) (n₁ : Nat) (regs₁ : Regs)
    (ts : List RTy) : List MArg → Nat → Regs → MemoryState → Prop :=
  fun names n regs m => m = m₀ ∧ n₁ ≤ n ∧ AgreeBelow n₁ regs₁ regs ∧ names.length = ts.length ∧
    ∀ j (h1 : j < names.length) (h2 : j < vs.length) (h3 : j < ts.length), names[j].2 = ts[j].mty ∧
      OldName n names[j].1 ∧ ∃ rv, regs names[j].1 = some rv ∧ Rv R m₀ ts[j] vs[j] rv

theorem argsList_specT {R : RtCtx} {env : Compiler.Env} {ρ : IEnv} {n₀ : Nat} {regs₀ : Regs}
    {m₀ : MemoryState} (hvs : VarState R m₀ env ρ regs₀)
    (hnb : NamesBelow env n₀) (hfc : RhoFC ρ) :
    ∀ (l : List (Arg .impure × RTy)) (vs : List IVal) (n₁ : Nat) (regs₁ : Regs),
      (l.map (·.1)).mapM (argVal ρ) = .ok vs →
      (∀ p ∈ l, ArgTy env p.1 p.2) →
      Triple ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun n regs m => n = n₁ ∧ regs = regs₁ ∧ m = m₀ ∧ n₀ ≤ n₁ ∧ AgreeBelow n₀ regs₀ regs₁)
        (ArgsPostT R m₀ vs n₁ regs₁ (l.map (·.2)))
  | [], vs, n₁, regs₁, hv, _ => by
    simp only [List.map_nil, List.mapM_nil] at hv
    cases hv
    simp only [List.mapM_nil]
    refine Triple.conseq (Triple.pure [] _) ?_ (fun _ _ _ _ h => h)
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
    have ih := fun n₂ regs₂ => argsList_specT hvs hnb hfc l vs' n₂ regs₂ hv'
      (fun p hp => hty p (by simp [hp]))
    have hty0 : ArgTy env a t := hty (a, t) (by simp)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun s n regs m =>
      m = m₀ ∧ n₁ ≤ n ∧ n₀ ≤ n ∧ AgreeBelow n₁ regs₁ regs ∧ AgreeBelow n₀ regs₀ regs ∧
        OldName n s ∧ ∃ rv, regs s = some rv ∧ Rv R m₀ t v rv
    rw [List.mapM_cons]
    refine Triple.conseq (Triple.bind (Triple.bind
        (argAs_specT hty0 (fun s n r m => Mid s n r m ∧ t.mty = t.mty)) fun s =>
        Triple.pure (s, t.mty) (fun x n r m => Mid x.1 n r m ∧ x.2 = t.mty)) fun x =>
      Triple.bind (Triple.conseq (Triple.exists (ι := Nat × Regs) fun i =>
          Triple.frame (Mid x.1 i.1 i.2 m₀ ∧ x.2 = t.mty) (ih i.1 i.2))
        (fun n regs m h => by
          obtain ⟨⟨hm, h2⟩, hx⟩ := h
          subst hm
          exact ⟨(n, regs), ⟨rfl, rfl, rfl, h2.2.1, h2.2.2.2.1⟩, ⟨rfl, h2⟩, hx⟩)
        (fun _ _ _ _ h => h)) fun xs =>
      Triple.conseq (Triple.pure (x :: xs) (fun names n regs m => ∃ x' xs', names = x' :: xs' ∧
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
theorem argsList_shapeT {env : Compiler.Env} :
    ∀ (l : List (Arg .impure × RTy)) (Q : List MArg → Nat → Regs → MemoryState → Prop),
      (∀ p ∈ l, ArgTy env p.1 p.2) →
      Triple ctx T call (l.mapM fun x => do return (← argAs env x.1 x.2, x.2.mty))
        (fun _ _ _ => False) Q
  | [], Q, _ => by
    simp only [List.mapM_nil]
    exact Triple.conseq (Triple.pure [] Q) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)
  | (a, t) :: l, Q, hty => by
    rw [List.mapM_cons]
    exact Triple.conseq (Triple.bind (Triple.bind
        (argAs_specT (hty (a, t) (by simp)) (fun _ _ _ _ => False)) fun s =>
        Triple.pure (s, t.mty) (fun _ _ _ _ => False)) fun x =>
      Triple.bind (argsList_shapeT l (fun _ _ _ _ => False) (fun p hp => hty p (by simp [hp])))
        fun xs => Triple.conseq (Triple.pure (x :: xs) Q) (fun _ _ _ h => h.elim)
          (fun _ _ _ _ h => h)) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h)

theorem Rv.firstClassT {R : RtCtx} {m : MemoryState} {t : RTy} {v : IVal} {rv : RuntimeValue}
    (h : Rv R m t v rv) : IVal.FirstClass v := by
  cases t with
  | obj => exact Rv.firstClass h
  | u w =>
    cases v with
    | jp => cases rv <;> simp [Rv] at h <;> rename_i x <;> cases x <;> simp [Rv] at h
    | _ => trivial

/-- `RvList` at the representations `ts`. -/
def RvListT (R : RtCtx) (m : MemoryState) (ts : List RTy) (vs : List IVal)
    (rvs : List RuntimeValue) : Prop :=
  vs.length = rvs.length ∧ ts.length = vs.length ∧
    ∀ j (h1 : j < vs.length) (h2 : j < rvs.length) (h3 : j < ts.length), Rv R m ts[j] vs[j] rvs[j]

theorem RvListT.firstClass {R : RtCtx} {m : MemoryState} {ts : List RTy} {vs : List IVal}
    {rvs : List RuntimeValue} (h : RvListT R m ts vs rvs) : ∀ v ∈ vs, IVal.FirstClass v := by
  intro v hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (h.2.2 j hj (by rw [← h.1]; exact hj) (by rw [h.2.1]; exact hj)).firstClassT

theorem RvListT.of_obj {R : RtCtx} {m : MemoryState} {ts : List RTy} {vs : List IVal}
    {rvs : List RuntimeValue} (h : RvList R m vs rvs) (ht : ∀ t ∈ ts, t = .obj)
    (hl : ts.length = vs.length) : RvListT R m ts vs rvs :=
  ⟨h.1, hl, fun j h1 h2 h3 => by rw [ht _ (List.getElem_mem h3)]; exact h.2 j h1 h2⟩

theorem RvListT.toObj {R : RtCtx} {m : MemoryState} {ts : List RTy} {vs : List IVal}
    {rvs : List RuntimeValue} (h : RvListT R m ts vs rvs) (ht : ∀ t ∈ ts, t = .obj) :
    RvList R m vs rvs :=
  ⟨h.1, fun j h1 h2 => by
    have h3 : j < ts.length := by rw [h.2.1]; exact h1
    have := h.2.2 j h1 h2 h3; rw [ht _ (List.getElem_mem h3)] at this; exact this⟩

theorem regs_mapMT {R : RtCtx} {m : MemoryState} {regs : Regs} :
    ∀ (names : List MArg) (vs : List IVal) (ts : List RTy), names.length = vs.length →
      ts.length = vs.length →
      (∀ j (h1 : j < names.length) (h2 : j < vs.length) (h3 : j < ts.length), ∃ rv,
        regs names[j].1 = some rv ∧ Rv R m ts[j] vs[j] rv) →
      ∃ rvs, names.mapM (fun a => regs a.1) = some rvs ∧ RvListT R m ts vs rvs
  | [], [], [], _, _, _ => ⟨[], rfl, rfl, rfl, fun j h1 => absurd h1 (by simp)⟩
  | a :: names, v :: vs, t :: ts, hl, htl, h => by
    obtain ⟨rv, hrv, hrel⟩ := h 0 (by simp) (by simp) (by simp)
    obtain ⟨rvs, hm, hlen, htl', hr⟩ := regs_mapMT names vs ts (by simpa using hl)
      (by simpa using htl)
      (fun j h1 h2 h3 => h (j + 1) (by simpa using h1) (by simpa using h2) (by simpa using h3))
    refine ⟨rv :: rvs, ?_, by simp [hlen], by simp [htl'], fun j h1 h2 h3 => ?_⟩
    · have hrv' : regs a.1 = some rv := hrv
      simp only [List.mapM_cons, hrv', hm]; rfl
    · cases j with
      | zero => exact hrel
      | succ j => exact hr j (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | [], _ :: _, _, hl, _, _ => by simp at hl
  | _ :: _, [], _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, htl, _ => by simp at htl
  | _ :: _, _ :: _, [], _, htl, _ => by simp at htl

theorem mapM_rtyOf_length : ∀ (l : List (Param .impure)) (tys : List RTy),
    l.mapM (fun p => rtyOf p.type) = .ok tys → tys.length = l.length
  | [], tys, h => by simp only [List.mapM_nil] at h; cases h; rfl
  | p :: l, tys, h => by
    rw [List.mapM_cons] at h
    cases hp : rtyOf p.type with
    | error e => rw [hp] at h; cases h
    | ok t =>
      rw [hp] at h
      cases hl : l.mapM (fun p => rtyOf p.type) with
      | error e => rw [hl] at h; cases h
      | ok ts =>
        rw [hl] at h
        cases h
        simp [mapM_rtyOf_length l ts hl]

theorem varState_paramsT {R : RtCtx} {m : MemoryState} {regs : Regs} :
    ∀ (ps : List (Param .impure)) (names : List String) (tys : List RTy) (vs : List IVal)
      (rvs : List RuntimeValue), names.length = ps.length → tys.length = ps.length →
      vs.length = ps.length → rvs.length = ps.length →
      (∀ j (h : j < ps.length), ∃ s rv t, names[j]? = some s ∧ rvs[j]? = some rv ∧ tys[j]? = some t ∧
        regs s = some rv ∧ ∃ v, vs[j]? = some v ∧ Rv R m t v rv) →
      ∀ (M : Std.HashMap FVarId (String × RTy)) (ρacc : IEnv),
        VarState R m { vars := M } ρacc regs →
        VarState R m { vars := foldVars (ps.zip (names.zip tys)) M }
          (((ps.map (·.fvarId)).zip vs).reverse ++ ρacc) regs
  | [], _, _, _, _, _, _, _, _, _, M, ρacc, h => by simpa [foldVars] using h
  | p :: ps, s :: names, t :: tys, v :: vs, rv :: rvs, hn, ht, hv, hr, hj, M, ρacc, h => by
    obtain ⟨s', rv', t', hs', hrv', ht', hreg, v', hv', hrel⟩ := hj 0 (by simp)
    simp at hs' hrv' hv' ht'
    subst hs' hrv' hv' ht'
    have h1 : VarState R m { vars := M.insert p.fvarId (s, t) } ((p.fvarId, v) :: ρacc) regs :=
      varState_insert (env := { vars := M }) h hreg hrel
    have := varState_paramsT ps names tys vs rvs (by simpa using hn) (by simpa using ht)
      (by simpa using hv) (by simpa using hr)
      (fun j hj' => by simpa using hj (j + 1) (by simpa using hj')) _ _ h1
    simpa [foldVars, List.reverse_cons, List.append_assoc] using this
  | _ :: _, [], _, _, _, hn, _, _, _, _, _, _, _ => by simp at hn
  | _ :: _, _ :: _, [], _, _, _, ht, _, _, _, _, _, _ => by simp at ht
  | _ :: _, _ :: _, _ :: _, [], _, _, _, hv, _, _, _, _, _ => by simp at hv
  | _ :: _, _ :: _, _ :: _, _ :: _, [], _, _, _, hr, _, _, _, _ => by simp at hr

end PureVeir.Proof
