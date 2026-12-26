module

public import PureVeir.Proof.RCDeriv
public import PureVeir.Proof.RcMain.KnotP
import all Lean.Compiler.LCNF.Basic

/-!
# Source derivations from an evaluation, with builtins, join points and closures

`RCDeriv.lean` derives the source judgment `SrcLJ` from the evaluation for programs
without number literals, builtin calls, scalars, join points, partial applications and closure
applications. This file does it for the fragment `DSynP`, which has all of these:

* `TEnv`: the types of the variables, a list; `LetOK`: the `let` values of the fragment;
  `DSynP Pg io pf Cs Bs Γ c`: the code `c` is in the fragment at the types `Γ`. The closures are
  those of the declarations `Cs`, the builtins are `Bs`.
* `CValP Cs ar`: the values of the fragment (constructors, numbers, erased values, partial
  applications of declarations of `Cs`).
* `cval_evalP` (`EvalP.lean`): calls and closure applications return values of the fragment.
* `srcLJ_of_evalP` (`EvalP.lean`): **a body of the fragment that evaluates has the source judgment**, with the
  budget `costCode` of its evaluation. The induction is on the syntax, not on the fuel: the
  derivation of a join point's body is asked for every argument list on which the body returns
  (`PreJ`), at any fuel.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-! ## Types of variables -/

/-- The types of the variables in scope, innermost first. -/
abbrev TEnv := List (FVarId × RTy)

def TEnv.find (Γ : TEnv) (x : FVarId) : Option RTy := (List.find? (·.1 == x) Γ).map (·.2)

theorem TEnv.find_cons (y : FVarId) (t : RTy) (Γ : TEnv) (x : FVarId) :
    TEnv.find ((y, t) :: Γ) x = if y == x then some t else TEnv.find Γ x := by
  unfold TEnv.find
  rw [List.find?_cons]
  split <;> simp_all

/-- `Γ` with object variables `xs`. -/
def tParams (Γ : TEnv) (xs : List FVarId) : TEnv := (xs.map fun x => (x, RTy.obj)).reverse ++ Γ

theorem tParams_cons (Γ : TEnv) (x : FVarId) (xs : List FVarId) :
    tParams Γ (x :: xs) = tParams ((x, .obj) :: Γ) xs := by
  simp [tParams]

theorem tParams_find : ∀ (xs : List FVarId) (Γ : TEnv) (z : FVarId),
    TEnv.find (tParams Γ xs) z = if z ∈ xs then some .obj else TEnv.find Γ z
  | [], Γ, z => by simp [tParams]
  | x :: xs, Γ, z => by
    rw [tParams_cons, tParams_find xs, TEnv.find_cons]
    by_cases h1 : z ∈ xs
    · simp [h1]
    · by_cases h2 : x = z
      · subst h2; simp
      · have h3 : ¬ z = x := fun h => h2 h.symm
        simp [h1, h2, h3]

/-! ## The values -/

/-- **The values of the fragment**: constructors with tags below 245, numbers, partial
    applications of declarations of `Cs` below their arity, erased values. -/
inductive CValP (Cs : List Name) (ar : Name → Nat) : IVal → Prop
  | ctor (ci : CtorInfo) (objs : List IVal) (sc : List (Nat × Nat)) :
      ci.cidx < 245 → (∀ o ∈ objs, CValP Cs ar o) → CValP Cs ar (.ctor ci objs sc)
  | num (n : Nat) : CValP Cs ar (.num n)
  | pap (g : Name) (us : List IVal) : g ∈ Cs → us.length < ar g → (∀ u ∈ us, CValP Cs ar u) →
      CValP Cs ar (.pap g us)
  | erased : CValP Cs ar .erased

variable {Cs Bs : List Name} {ar : Name → Nat}

theorem CValP.firstClass {v : IVal} (h : CValP Cs ar v) : IVal.FirstClass v := by
  cases h <;> trivial

/-- A value of the type `t`. -/
def VTy (Cs : List Name) (ar : Name → Nat) : RTy → IVal → Prop
  | .obj, v => CValP Cs ar v
  | .u _, v => ∃ n, v = .num n

theorem VTy.firstClass {t : RTy} {v : IVal} (h : VTy Cs ar t v) : IVal.FirstClass v := by
  cases t with
  | obj => exact CValP.firstClass h
  | u w => obtain ⟨n, rfl⟩ := h; trivial

/-! ## The syntax -/

/-- The `let` values of the fragment, at the types `Γ`, with the type of the result. `pf` are the
    parameter flags of the pass (`RC.Ctx.params`). -/
inductive LetOK (Pg : IProg) (pf : Name → Option (List Bool)) (Cs Bs : List Name) (Γ : TEnv) :
    LetValue .impure → RTy → Prop
  | oproj (i : Nat) (x : FVarId) : Γ.find x = some .obj → LetOK Pg pf Cs Bs Γ (.oproj i x) .obj
  | ctor (ci : CtorInfo) (args : Array (Arg .impure)) (xs : List FVarId) :
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, Γ.find x = some .obj) → xs.length = ci.size →
      ci.cidx < 245 → ci.size < 256 → 0 < ci.size → ci.usize = 0 → ci.ssize = 0 →
      LetOK Pg pf Cs Bs Γ (.ctor ci args) .obj
  | ctor0 (ci : CtorInfo) (args : Array (Arg .impure)) : args.toList = [] → ci.size = 0 →
      ci.usize = 0 → ci.ssize = 0 → ci.cidx < 245 → LetOK Pg pf Cs Bs Γ (.ctor ci args) .obj
  | erased : LetOK Pg pf Cs Bs Γ .erased .obj
  | lit (n : Nat) : n < 2 ^ 63 → LetOK Pg pf Cs Bs Γ (.lit (.nat n)) .obj
  | slit (l : LitValue) (n w : Nat) : litUInt l = some (n, w) →
      LetOK Pg pf Cs Bs Γ (.lit l) (.u w)
  | call (f : Name) (args : Array (Arg .impure)) (xs : List FVarId) (fd : Decl .impure)
      (ps : List RTy) (fl : List Bool) :
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, Γ.find x = some .obj) → SigT Pg f fd ps .obj →
      (∀ t ∈ ps, t = .obj) → xs.length = ps.length → pf f = some fl → (∀ b ∈ fl, b = true) →
      LetOK Pg pf Cs Bs Γ (.fap f args) .obj
  | prim (f : Name) (args : Array (Arg .impure)) (xs : List FVarId) (ps : List RTy) (rt : RTy) :
      args.toList = xs.map Arg.fvar → 0 < args.size → xs.map Γ.find = ps.map some → f ∈ Bs →
      PrimSig Pg f ps rt → pf f = none → LetOK Pg pf Cs Bs Γ (.fap f args) rt
  | pap (g : Name) (args : Array (Arg .impure)) (xs : List FVarId) (fd : Decl .impure)
      (ps : List RTy) :
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, Γ.find x = some .obj) → g ∈ Cs →
      SigT Pg g fd ps .obj → xs.length < ps.length → LetOK Pg pf Cs Bs Γ (.pap g args) .obj
  | app (h x : FVarId) : Γ.find h = some .obj → Γ.find x = some .obj →
      LetOK Pg pf Cs Bs Γ (.fvar h #[.fvar x]) .obj

/-- `code` jumps to the join point `j`, directly or through a join point it defines. -/
def usesJ (j : FVarId) : Code .impure → Bool
  | .let _ k => usesJ j k
  | .jp d k => d.fvarId != j && (usesJ j k || usesJ j d.value)
  | .jmp j' _ => j' == j
  | .cases cs => cs.alts.attach.toList.any fun ⟨a, _⟩ => usesJ j a.getCode
  | .return _ => false
  | _ => false
termination_by c => sizeOf c
decreasing_by
  · simp_wf; omega
  · simp_wf; omega
  · simp_wf; cases d; simp [FunDecl.value]; omega
  · rename_i hm
    have := Array.sizeOf_lt_of_mem hm; have := Alt.sizeOf_getCode_lt a
    have := Cases.sizeOf_alts_lt cs; simp_wf; omega

/-- **The fragment**: code whose `let` values are in `LetOK`, `cases` on objects and scalars, join
    points with object parameters, jumps with variables as arguments, `return` of an object. Every
    binder is new; `io` is the pass's set of object variables. -/
inductive DSynP (Pg : IProg) (io : FVarId → Bool) (pf : Name → Option (List Bool))
    (Cs Bs : List Name) : TEnv → Code .impure → Prop
  | ret (Γ : TEnv) (x : FVarId) : Γ.find x = some .obj → DSynP Pg io pf Cs Bs Γ (.return x)
  | «let» (Γ : TEnv) (d : LetDecl .impure) (k : Code .impure) (t : RTy) :
      LetOK Pg pf Cs Bs Γ d.value t → rtyOf d.type = .ok t → Γ.find d.fvarId = none →
      io d.fvarId = (t == .obj) → DSynP Pg io pf Cs Bs ((d.fvarId, t) :: Γ) k →
      DSynP Pg io pf Cs Bs Γ (.let d k)
  | casesO (Γ : TEnv) (cs : Cases .impure) : Γ.find cs.discr = some .obj →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64) →
      (∀ a ∈ cs.alts.toList, DSynP Pg io pf Cs Bs Γ a.getCode) → DSynP Pg io pf Cs Bs Γ (.cases cs)
  | casesS (Γ : TEnv) (cs : Cases .impure) (w : Nat) : Γ.find cs.discr = some (.u w) →
      (∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w) →
      (∀ a ∈ cs.alts.toList, DSynP Pg io pf Cs Bs Γ a.getCode) → DSynP Pg io pf Cs Bs Γ (.cases cs)
  | jp (Γ : TEnv) (d : FunDecl .impure) (k : Code .impure) (ps : List RTy) :
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps → (∀ t ∈ ps, t = .obj) →
      (jpParams d).Nodup → (∀ p ∈ jpParams d, io p = true) → (∀ p ∈ jpParams d, Γ.find p = none) →
      Γ.find d.fvarId = none → usesJ d.fvarId k = true →
      DSynP Pg io pf Cs Bs (tParams Γ (jpParams d)) d.value → DSynP Pg io pf Cs Bs Γ k →
      DSynP Pg io pf Cs Bs Γ (.jp d k)
  | jmp (Γ : TEnv) (j : FVarId) (args : Array (Arg .impure)) (xs : List FVarId) :
      args.toList = xs.map Arg.fvar → (∀ x ∈ xs, Γ.find x = some .obj) →
      DSynP Pg io pf Cs Bs Γ (.jmp j args)

variable {Pg : IProg} {io : FVarId → Bool} {pf : Name → Option (List Bool)}

/-! ## Free variables -/

theorem argsVars_fvar {args : Array (Arg .impure)} {xs : List FVarId}
    (h : args.toList = xs.map Arg.fvar) {z : FVarId} (hz : z ∈ RC.argsVars args) : z ∈ xs := by
  unfold RC.argsVars at hz
  rw [h] at hz
  obtain ⟨a, ha, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  simp only [RC.argVars, List.mem_singleton] at hz
  exact hz ▸ hx

theorem mem_of_map_find {Γ : TEnv} : ∀ {xs : List FVarId} {ps : List RTy},
    xs.map Γ.find = ps.map some → ∀ z ∈ xs, Γ.find z ≠ none
  | [], _, _, _, hz => by cases hz
  | x :: xs, [], h, _, _ => by simp at h
  | x :: xs, p :: ps, h, z, hz => by
    simp only [List.map_cons, List.cons.injEq] at h
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [h.1]; simp
    · exact mem_of_map_find h.2 z hz

theorem LetOK.vars {Γ : TEnv} {v : LetValue .impure} {t : RTy} (h : LetOK Pg pf Cs Bs Γ v t) :
    ∀ z ∈ RC.letVars v, Γ.find z ≠ none := by
  intro z hz
  cases h with
  | oproj i x hx => simp only [RC.letVars, List.mem_singleton] at hz; subst hz; rw [hx]; simp
  | ctor ci args xs ha hx => rw [hx z (argsVars_fvar ha hz)]; simp
  | ctor0 ci args ha =>
    have := argsVars_fvar (xs := []) (by simpa using ha) hz
    cases this
  | erased => simp [RC.letVars] at hz
  | lit n => simp [RC.letVars] at hz
  | slit l n w => simp [RC.letVars] at hz
  | call f args xs fd ps fl ha hx => rw [hx z (argsVars_fvar ha hz)]; simp
  | prim f args xs ps rt ha _ hx => exact mem_of_map_find hx z (argsVars_fvar ha hz)
  | pap g args xs fd ps ha hx => rw [hx z (argsVars_fvar ha hz)]; simp
  | app h x hh hx =>
    simp only [RC.letVars, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rw [hh]; simp
    · have := argsVars_fvar (xs := [x]) (by simp) hz
      simp only [List.mem_singleton] at this
      subst this; rw [hx]; simp

/-- The free variables of code of the fragment are in scope, when those of the join points are. -/
theorem fv_sub {Γ : TEnv} {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) :
    ∀ (J : FVarId → List FVarId), (∀ j, ∀ z ∈ J j, Γ.find z ≠ none) → ∀ z ∈ RC.fv J c, Γ.find z ≠ none := by
  induction hd with
  | ret Γ x hx =>
    intro J _ z hz
    rw [RC.fv] at hz; simp only [List.mem_singleton] at hz; subst hz; rw [hx]; simp
  | «let» Γ d k t hv _ hy _ _ ih =>
    intro J hJ z hz
    rw [RC.fv] at hz
    rcases List.mem_append.1 hz with hz | hz
    · exact hv.vars z hz
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hz
      have := ih J (fun j u hu => by
        rw [TEnv.find_cons]; split
        · simp
        · exact hJ j u hu) z h1
      rw [TEnv.find_cons] at this
      have hne : (d.fvarId == z) = false := by
        simp only [bne_iff_ne] at h2; exact beq_false_of_ne (Ne.symm h2)
      simpa [hne] using this
  | casesO Γ cs hx _ _ ih | casesS Γ cs w hx _ _ ih =>
    intro J hJ z hz
    rw [RC.fv] at hz
    rcases List.mem_cons.1 hz with rfl | hz
    · rw [hx]; simp
    · obtain ⟨⟨a, h⟩, -, hz⟩ := List.mem_flatMap.1 hz
      exact ih a (by simpa using h) J hJ z hz
  | jp Γ d k ps _ _ _ _ _ _ _ _ _ ihb ihk =>
    intro J hJ z hz
    rw [RC.fv] at hz
    refine ihk _ (fun j u hu => ?_) z hz
    split at hu
    · obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
      have := ihb J (fun j u hu => by
        rw [tParams_find]; split
        · simp
        · exact hJ j u hu) u h1
      rw [tParams_find] at this
      have hne : u ∉ jpParams d := by
        rw [← any_fvarId_iff]; simpa using h2
      simpa [hne] using this
    · exact hJ j u hu
  | jmp Γ j args xs ha hx =>
    intro J hJ z hz
    rw [RC.fv] at hz
    rcases List.mem_append.1 hz with hz | hz
    · rw [hx z (argsVars_fvar ha hz)]; simp
    · exact hJ j z hz

/-- The free variables of a join point the code jumps to are free in the code. -/
theorem fv_usesJ {Γ : TEnv} {c : Code .impure} (hd : DSynP Pg io pf Cs Bs Γ c) :
    ∀ (J : FVarId → List FVarId) (j z : FVarId), usesJ j c = true → z ∈ J j → Γ.find z ≠ none →
      z ∈ RC.fv J c := by
  induction hd with
  | ret Γ x hx => intro J j z h; rw [usesJ] at h; cases h
  | «let» Γ d k t hv _ hy _ _ ih =>
    intro J j z h hz hΓ
    rw [usesJ] at h
    have hne : d.fvarId ≠ z := fun e => hΓ (e ▸ hy)
    rw [RC.fv]
    refine List.mem_append_right _ (List.mem_filter.2 ⟨ih J j z h hz ?_, by simpa using Ne.symm hne⟩)
    rw [TEnv.find_cons]; simp [hne, hΓ]
  | casesO Γ cs hx _ _ ih | casesS Γ cs w hx _ _ ih =>
    intro J j z h hz hΓ
    rw [usesJ] at h
    obtain ⟨⟨a, ha⟩, hm, h⟩ := List.any_eq_true.1 h
    rw [RC.fv]
    exact List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨⟨a, ha⟩, hm, ih a (by simpa using ha) J j z h hz hΓ⟩)
  | jp Γ d k ps _ _ _ _ hpn _ hu _ _ ihb ihk =>
    intro J j z h hz hΓ
    rw [usesJ] at h
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at h
    obtain ⟨hne, h | h⟩ := h
    · rw [RC.fv]
      refine ihk _ j z h ?_ hΓ
      rw [if_neg (by simpa using Ne.symm hne)]; exact hz
    · rw [RC.fv]
      refine ihk _ d.fvarId z hu ?_ hΓ
      have hzp : z ∉ jpParams d := fun e => hΓ (hpn z e)
      rw [if_pos (by simp)]
      refine List.mem_filter.2 ⟨ihb J j z h hz ?_, ?_⟩
      · rw [tParams_find]; simp [hzp, hΓ]
      · rw [← any_fvarId_iff] at hzp; simpa using hzp
  | jmp Γ j' args xs ha hx =>
    intro J j z h hz _
    rw [usesJ] at h
    simp only [beq_iff_eq] at h; subst h
    rw [RC.fv]; exact List.mem_append_right _ hz

/-! ## Evaluation of a `let` and of arguments -/

theorem let_inv {P : IProg} {n : Nat} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {w : IVal}
    (he : evalCode P n ρ (.let d k) = .ok w) :
    ∃ n' v, evalLet P (n' + 1) ρ d.value = .ok v ∧
      evalCode P (n' + 1) ((d.fvarId, v) :: ρ) k = .ok w ∧
      costCode P n ρ (.let d k) =
        costLet P (n' + 1) ρ d + costCode P (n' + 1) ((d.fvarId, v) :: ρ) k ∧ n = n' + 2 := by
  cases n with
  | zero => simp [evalCode] at he
  | succ n =>
    simp only [evalCode] at he
    cases hl : evalLet P n ρ d.value with
    | stuck => rw [hl] at he; cases he
    | timeout => rw [hl] at he; cases he
    | ok v =>
      rw [hl, Res.bind_ok] at he
      cases n with
      | zero => simp [evalLet] at hl
      | succ n => exact ⟨n, v, hl, he, by rw [costCode_let]; simp only [hl], rfl⟩

theorem bind_ok_inv {α β : Type} {x : PureVeir.Res α} {f : α → PureVeir.Res β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

end PureVeir.Proof.RcMain
