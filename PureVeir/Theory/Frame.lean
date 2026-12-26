module

public import PureVeir.Theory.Equations
import all Lean.Expr

/-!
# The environment-extension (frame) lemma of the λpure interpreter

Evaluation in an environment is unchanged by binding a variable `x` that does not occur in the
code (`evalCode_extend`). The result is unchanged up to the bindings of `x` in the environments
captured by join-point values (`IVal.jp`), which may appear in results: two values are related by
`VRel x` when they are equal except for the captured environments of join points, which must
agree on every variable other than `x`, and also on `x` when the body of the join point mentions
`x`. On values without join points `VRel x` is equality (`VRel.eq_of_noJp`).

The lemma is proved for all four functions at once (`frame_aux`), for environments related by
`EnvRel x F` (agreement on every variable except `x`, and on `x` too when `F` holds), under one
hypothesis on the builtins of the program: they map related arguments to related results
(`FrameHyp.prims`). Builtins are arbitrary functions in `IProg`, so this is a hypothesis; for the
builtins of `impurePrims` it is not proved here.

`NotIn x c`: `x` occurs in no argument, discriminant, projection, `return`, `jmp` target or scalar
update of `c` (including join-point bodies and the alternatives of `cases`); binders are not
constrained. It is defined for the constructs that `toImpure` produces (and `unreach`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir

instance : LawfulMonad Res := LawfulMonad.mk'
  (id_map := fun x => by cases x <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x _ _ => by cases x <;> rfl)

/-- Two results related by `R`: both `ok` with related values, both stuck, or both timeouts. -/
inductive RRel {α β} (R : α → β → Prop) : Res α → Res β → Prop
  | ok {a b} : R a b → RRel R (.ok a) (.ok b)
  | stuck : RRel R .stuck .stuck
  | timeout : RRel R .timeout .timeout

theorem RRel.bind {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {x : Res α} {y : Res β}
    {f : α → Res γ} {g : β → Res δ} (h : RRel R x y) (hf : ∀ a b, R a b → RRel S (f a) (g b)) :
    RRel S (x >>= f) (y >>= g) := by
  cases h with
  | ok hab => exact hf _ _ hab
  | stuck => exact .stuck
  | timeout => exact .timeout

end PureVeir

namespace PureVeir.Impure

/-- `BEq FVarId` (derived) is lawful. -/
theorem FVarId.eq_of_beq' {x y : FVarId} (h : (x == y) = true) : x = y := by
  cases x with
  | mk a =>
    cases y with
    | mk b =>
      have h' : (a == b) = true := h
      rw [eq_of_beq h']

theorem FVarId.beq_false_of_ne {x y : FVarId} (h : x ≠ y) : (x == y) = false := by
  cases hb : x == y with
  | false => rfl
  | true => exact absurd (FVarId.eq_of_beq' hb) h

theorem IEnv.find?_nil (y : FVarId) : IEnv.find? [] y = none := rfl

theorem IEnv.find?_cons (z : FVarId) (v : IVal) (ρ : IEnv) (y : FVarId) :
    IEnv.find? ((z, v) :: ρ) y = if z == y then some v else IEnv.find? ρ y := by
  unfold IEnv.find?
  rw [List.find?_cons]
  split <;> simp_all

/-! ## Occurrence -/

/-- The code of an alternative. (`Alt.getCode` of `Lean.Compiler.LCNF.Basic` is not exposed by
the module system of v4.36, so it does not unfold in proofs.) -/
def altCode : Alt .impure → Code .impure
  | .alt _ _ c _ => c
  | .ctorAlt _ c _ => c
  | .default c => c

/-- `x` is not the variable of any argument. -/
def ArgsNotIn (x : FVarId) (args : Array (Arg .impure)) : Prop :=
  ∀ y, Arg.fvar y ∈ args.toList → y ≠ x

/-- `x` does not occur in a `let` value. -/
inductive NotInL (x : FVarId) : LetValue .impure → Prop
  | lit (l : LitValue) : NotInL x (.lit l)
  | erased : NotInL x .erased
  | ctor (i : CtorInfo) (args : Array (Arg .impure)) : ArgsNotIn x args → NotInL x (.ctor i args)
  | oproj (i : Nat) (y : FVarId) : y ≠ x → NotInL x (.oproj i y)
  | uproj (i : Nat) (y : FVarId) : y ≠ x → NotInL x (.uproj i y)
  | sproj (m off : Nat) (y : FVarId) : y ≠ x → NotInL x (.sproj m off y)
  | fap (f : Name) (args : Array (Arg .impure)) : ArgsNotIn x args → NotInL x (.fap f args)
  | pap (f : Name) (args : Array (Arg .impure)) : ArgsNotIn x args → NotInL x (.pap f args)
  | fvar (f : FVarId) (args : Array (Arg .impure)) :
      f ≠ x → ArgsNotIn x args → NotInL x (.fvar f args)

/-- `x` does not occur in code (as a use; binders are not constrained). -/
inductive NotIn (x : FVarId) : Code .impure → Prop
  | let (d : LetDecl .impure) (k : Code .impure) : NotInL x d.value → NotIn x k → NotIn x (.let d k)
  | jp (d : FunDecl .impure) (k : Code .impure) : NotIn x d.value → NotIn x k → NotIn x (.jp d k)
  | jmp (j : FVarId) (args : Array (Arg .impure)) : j ≠ x → ArgsNotIn x args → NotIn x (.jmp j args)
  | cases (cs : Cases .impure) :
      cs.discr ≠ x → (∀ a ∈ cs.alts.toList, NotIn x (altCode a)) → NotIn x (.cases cs)
  | return (y : FVarId) : y ≠ x → NotIn x (.return y)
  | unreach (ty : Expr) : NotIn x (.unreach ty)
  | uset (y : FVarId) (i : Nat) (z : FVarId) (k : Code .impure) :
      y ≠ x → z ≠ x → NotIn x k → NotIn x (.uset y i z k)
  | sset (y : FVarId) (i off : Nat) (z : FVarId) (ty : Expr) (k : Code .impure) :
      y ≠ x → z ≠ x → NotIn x k → NotIn x (.sset y i off z ty k)

/-! ## Related values -/

mutual
  /-- Values equal up to the bindings of `x` in the environments of join points. -/
  inductive VRel (x : FVarId) : IVal → IVal → Prop
    | erased : VRel x .erased .erased
    | num (n : Nat) : VRel x (.num n) (.num n)
    | str (s : String) : VRel x (.str s) (.str s)
    | ctor (i : CtorInfo) (as bs : List IVal) (sc : List (Nat × Nat)) :
        VRels x as bs → VRel x (.ctor i as sc) (.ctor i bs sc)
    | pap (f : Name) (as bs : List IVal) : VRels x as bs → VRel x (.pap f as) (.pap f bs)
    | jp (ρa ρb : IEnv) (ps : List FVarId) (b : Code .impure) :
        (∀ y, (y ≠ x ∨ ¬ NotIn x b) → ORel x (ρa.find? y) (ρb.find? y)) →
        VRel x (.jp ρa ps b) (.jp ρb ps b)
  /-- Pointwise `VRel x`. -/
  inductive VRels (x : FVarId) : List IVal → List IVal → Prop
    | nil : VRels x [] []
    | cons {a b : IVal} {as bs : List IVal} : VRel x a b → VRels x as bs → VRels x (a :: as) (b :: bs)
  /-- `VRel x` on optional values. -/
  inductive ORel (x : FVarId) : Option IVal → Option IVal → Prop
    | none : ORel x none none
    | some {a b : IVal} : VRel x a b → ORel x (some a) (some b)
end

/-- Environments that agree on every variable other than `x`, and on `x` when `F` holds. -/
def EnvRel (x : FVarId) (F : Prop) (ρa ρb : IEnv) : Prop :=
  ∀ y, (y ≠ x ∨ F) → ORel x (ρa.find? y) (ρb.find? y)

/-- The hypothesis of the frame lemma: the builtins respect `VRel x`. -/
structure FrameHyp (x : FVarId) (P : IProg) : Prop where
  prims : ∀ f ar g, P.prim? f = some (ar, g) → ∀ vs ws, VRels x vs ws → ORel x (g vs) (g ws)

section
variable {x : FVarId}

mutual
  theorem VRel.refl (x : FVarId) : (v : IVal) → VRel x v v
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
    | .ctor i as sc => .ctor i as as sc (VRels.refl x as)
    | .pap f as => .pap f as as (VRels.refl x as)
    | .jp ρ ps b => .jp ρ ρ ps b (fun y _ => ORel.refl_find x ρ y)
  theorem VRels.refl (x : FVarId) : (l : List IVal) → VRels x l l
    | [] => .nil
    | v :: l => .cons (VRel.refl x v) (VRels.refl x l)
  theorem ORel.refl_find (x : FVarId) : (ρ : IEnv) → (y : FVarId) → ORel x (ρ.find? y) (ρ.find? y)
    | [], _ => .none
    | (z, v) :: ρ, y => by
      rw [IEnv.find?_cons]
      split
      · exact .some (VRel.refl x v)
      · exact ORel.refl_find x ρ y
end

theorem VRels.length {vs ws : List IVal} (h : VRels x vs ws) : vs.length = ws.length := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons a vs ih => cases h with | cons _ h' => simp [ih h']

theorem VRels.getElem? {vs ws : List IVal} (h : VRels x vs ws) (i : Nat) :
    ORel x vs[i]? ws[i]? := by
  induction vs generalizing ws i with
  | nil => cases h; exact .none
  | cons a vs ih =>
    cases h with
    | cons hab h' =>
      cases i with
      | zero => exact .some hab
      | succ i => exact ih h' i

theorem VRels.append {as bs cs ds : List IVal} (h₁ : VRels x as bs) (h₂ : VRels x cs ds) :
    VRels x (as ++ cs) (bs ++ ds) := by
  induction as generalizing bs with
  | nil => cases h₁; exact h₂
  | cons a as ih => cases h₁ with | cons hab h' => exact .cons hab (ih h')

theorem VRels.take {vs ws : List IVal} (h : VRels x vs ws) (k : Nat) :
    VRels x (vs.take k) (ws.take k) := by
  induction vs generalizing ws k with
  | nil => cases h; simpa using VRels.nil
  | cons a vs ih =>
    cases h with
    | cons hab h' =>
      cases k with
      | zero => exact .nil
      | succ k => exact .cons hab (ih h' k)

theorem VRels.drop {vs ws : List IVal} (h : VRels x vs ws) (k : Nat) :
    VRels x (vs.drop k) (ws.drop k) := by
  induction vs generalizing ws k with
  | nil => cases h; simpa using VRels.nil
  | cons a vs ih =>
    cases h with
    | cons hab h' =>
      cases k with
      | zero => exact .cons hab h'
      | succ k => exact ih h' k

theorem RRel.ofOption {oa ob : Option IVal} (h : ORel x oa ob) :
    RRel (VRel x) (Res.ofOption oa) (Res.ofOption ob) := by
  cases h with
  | none => exact .stuck
  | some hab => exact .ok hab

theorem EnvRel.weaken {F G : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) (hGF : G → F) :
    EnvRel x G ρa ρb := fun y hy => h y (hy.imp id hGF)

theorem EnvRel.cons {F : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) (z : FVarId) {va vb : IVal}
    (hv : VRel x va vb) : EnvRel x F ((z, va) :: ρa) ((z, vb) :: ρb) := by
  intro y hy
  rw [IEnv.find?_cons, IEnv.find?_cons]
  split
  · exact .some hv
  · exact h y hy

theorem EnvRel.nil (F : Prop) : EnvRel x F [] [] := fun _ _ => .none

theorem bindParams_nil_left (ρ : IEnv) (vs : List IVal) : bindParams ρ [] vs = ρ := rfl

theorem bindParams_cons (ρ : IEnv) (p : FVarId) (ps : List FVarId) (v : IVal) (vs : List IVal) :
    bindParams ρ (p :: ps) (v :: vs) = bindParams ((p, v) :: ρ) ps vs := by
  simp [bindParams]

theorem EnvRel.bindParams {F : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) (ps : List FVarId)
    {vs ws : List IVal} (hv : VRels x vs ws) :
    EnvRel x F (bindParams ρa ps vs) (bindParams ρb ps ws) := by
  induction ps generalizing ρa ρb vs ws with
  | nil => exact h
  | cons p ps ih =>
    cases hv with
    | nil => simpa [Impure.bindParams] using h
    | cons hab hrest =>
      rw [bindParams_cons, bindParams_cons]
      exact ih (h.cons p hab) hrest

theorem tagOf_rel {a b : IVal} (h : VRel x a b) : tagOf a = tagOf b := by
  cases h <;> rfl

theorem bind_tagOf_rel {oa ob : Option IVal} (h : ORel x oa ob) : oa.bind tagOf = ob.bind tagOf := by
  cases h with
  | none => rfl
  | some hab => exact tagOf_rel hab

theorem scalarAt_rel {oa ob : Option IVal} (h : ORel x oa ob) (key : Nat) :
    RRel (VRel x) (scalarAt oa key) (scalarAt ob key) := by
  cases h with
  | none => exact .stuck
  | some hab =>
    cases hab with
    | ctor i as bs sc _ =>
      simp only [scalarAt]
      cases sc.find? (·.1 == key) with
      | none => exact .stuck
      | some p => exact .ok (.num _)
    | _ => exact .stuck

/-- The side condition of a use of a variable `y` in code `c`. -/
theorem use_side {y : FVarId} {Q : Prop} (h : Q → y ≠ x) : y ≠ x ∨ ¬ Q := by
  by_cases hq : Q
  · exact .inl (h hq)
  · exact .inr hq

theorem setScalar_rel {F : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) {y z : FVarId}
    (hy : y ≠ x ∨ F) (hz : z ≠ x ∨ F) (key : Nat) :
    RRel (EnvRel x F) (setScalar ρa y z key) (setScalar ρb y z key) := by
  have h1 := h y hy
  have h2 := h z hz
  unfold setScalar
  generalize ρa.find? y = oa at h1 ⊢
  generalize ρb.find? y = ob at h1 ⊢
  generalize ρa.find? z = oc at h2 ⊢
  generalize ρb.find? z = od at h2 ⊢
  cases h1 with
  | none => exact .stuck
  | some hab =>
    cases hab with
    | ctor i as bs sc hs =>
      cases h2 with
      | none => exact .stuck
      | some hcd =>
        cases hcd with
        | num m => exact .ok (h.cons y (.ctor i as bs _ hs))
        | _ => exact .stuck
    | _ => cases h2 <;> exact .stuck

theorem argVal_rel {F : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) (a : Arg .impure)
    (ha : ∀ y, a = .fvar y → y ≠ x ∨ F) : RRel (VRel x) (argVal ρa a) (argVal ρb a) := by
  cases a with
  | erased => exact .ok .erased
  | fvar y => exact RRel.ofOption (h y (ha y rfl))
  | type _ hp => cases hp

theorem argVals_rel {F : Prop} {ρa ρb : IEnv} (h : EnvRel x F ρa ρb) (args : Array (Arg .impure))
    (ha : ArgsNotIn x args ∨ F) : RRel (VRels x) (argVals ρa args) (argVals ρb args) := by
  unfold argVals
  have : ∀ y, Arg.fvar y ∈ args.toList → y ≠ x ∨ F := by
    intro y hy
    rcases ha with ha | ha
    · exact .inl (ha y hy)
    · exact .inr ha
  generalize args.toList = l at this
  induction l with
  | nil => exact .ok .nil
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons]
    refine RRel.bind (argVal_rel h a (fun y hy => this y (by simp [hy]))) (fun va vb hab => ?_)
    refine RRel.bind (ih (fun y hy => this y (by simp [hy]))) (fun vs ws hvs => ?_)
    exact .ok (.cons hab hvs)

theorem orElse_findSome_mem {alts : List (Alt .impure)} {code : Code .impure}
    {F G : Alt .impure → Option (Code .impure)}
    (hF : ∀ a c, F a = some c → altCode a = c) (hG : ∀ a c, G a = some c → altCode a = c)
    (h : (alts.findSome? F).orElse (fun _ => alts.findSome? G) = some code) :
    ∃ a ∈ alts, altCode a = code := by
  cases h1 : alts.findSome? F with
  | some c =>
    rw [h1] at h
    cases h
    obtain ⟨a, ha, hfa⟩ := List.exists_of_findSome?_eq_some h1
    exact ⟨a, ha, hF a _ hfa⟩
  | none =>
    rw [h1] at h
    obtain ⟨a, ha, hga⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨a, ha, hG a _ hga⟩

theorem altForTag_mem {alts : List (Alt .impure)} {t : Nat} {code : Code .impure}
    (h : altForTag alts t = some code) : ∃ a ∈ alts, altCode a = code := by
  unfold altForTag at h
  refine orElse_findSome_mem ?_ ?_ h
  · intro a c hc
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c' _ =>
      simp only at hc
      split at hc
      · cases hc; rfl
      · cases hc
    | default c' => simp at hc
  · intro a c hc
    cases a with
    | alt _ _ _ hp => cases hp
    | ctorAlt i c' _ => simp at hc
    | default c' => simp only at hc; cases hc; rfl

end

/-! ## The frame lemma -/

theorem frame_aux (x : FVarId) (P : IProg) (hP : FrameHyp x P) : ∀ n,
    (∀ ρa ρb c, EnvRel x (¬ NotIn x c) ρa ρb →
      RRel (VRel x) (evalCode P n ρa c) (evalCode P n ρb c)) ∧
    (∀ ρa ρb v, EnvRel x (¬ NotInL x v) ρa ρb →
      RRel (VRel x) (evalLet P n ρa v) (evalLet P n ρb v)) ∧
    (∀ f vs ws, VRels x vs ws → RRel (VRel x) (callDecl P n f vs) (callDecl P n f ws)) ∧
    (∀ v w vs ws, VRel x v w → VRels x vs ws →
      RRel (VRel x) (applyVal P n v vs) (applyVal P n w ws)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros <;>
      simp only [evalCode_zero, evalLet_zero, callDecl_zero, applyVal_zero] <;> exact .timeout
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρa ρb c hE
      cases c with
      | «let» d k =>
        rw [evalCode_let, evalCode_let]
        refine RRel.bind (ihL _ _ _ (hE.weaken ?_)) (fun a b hab => ihC _ _ _ ?_)
        · intro hn hc; cases hc; contradiction
        · exact (hE.weaken (fun hn hc => by cases hc; contradiction)).cons _ hab
      | jp d k =>
        rw [evalCode_jp, evalCode_jp]
        refine ihC _ _ _ ((hE.weaken ?_).cons _ (.jp _ _ _ _ (hE.weaken ?_)))
        · intro hn hc; cases hc; contradiction
        · intro hn hc; cases hc; contradiction
      | jmp j args =>
        rw [evalCode_jmp, evalCode_jmp]
        refine RRel.bind (argVals_rel hE args ?_) (fun vs ws hvs => ?_)
        · by_cases hc : NotIn x (.jmp j args)
          · cases hc; exact .inl ‹_›
          · exact .inr hc
        have hj := hE j (use_side (fun hc => by cases hc; assumption))
        generalize ρa.find? j = oa at hj ⊢
        generalize ρb.find? j = ob at hj ⊢
        cases hj with
        | none => exact .stuck
        | some hab =>
          cases hab with
          | jp ρa' ρb' ps b henv =>
            simp only
            rw [hvs.length]
            split
            · exact ihC _ _ _ (EnvRel.bindParams henv ps hvs)
            · exact .stuck
          | _ => exact .stuck
      | cases cs =>
        rw [evalCode_cases, evalCode_cases]
        have hd := hE cs.discr (use_side (fun hc => by cases hc; assumption))
        rw [bind_tagOf_rel hd]
        split
        · split
          · rename_i code hcode
            refine ihC _ _ _ (hE.weaken ?_)
            intro hn hc
            cases hc with
            | cases _ _ halts =>
              obtain ⟨a, ha, rfl⟩ := altForTag_mem hcode
              exact hn (halts a ha)
          · exact .stuck
        · exact .stuck
      | «return» y =>
        rw [evalCode_return, evalCode_return]
        exact RRel.ofOption (hE y (use_side (fun hc => by cases hc; assumption)))
      | uset y i z k =>
        rw [evalCode_uset, evalCode_uset]
        refine RRel.bind (setScalar_rel hE (use_side (fun hc => by cases hc; assumption))
          (use_side (fun hc => by cases hc; assumption)) i) (fun ρa' ρb' h' => ihC _ _ _ ?_)
        exact h'.weaken (fun hn hc => by cases hc; contradiction)
      | sset y i off z ty k =>
        rw [evalCode_sset, evalCode_sset]
        refine RRel.bind (setScalar_rel hE (use_side (fun hc => by cases hc; assumption))
          (use_side (fun hc => by cases hc; assumption)) (i + off)) (fun ρa' ρb' h' => ihC _ _ _ ?_)
        exact h'.weaken (fun hn hc => by cases hc; contradiction)
      | inc y m c p k =>
        rw [evalCode_inc, evalCode_inc]
        exact ihC _ _ _ (hE.weaken (fun _ hc => by cases hc))
      | dec y m c p o k =>
        rw [evalCode_dec, evalCode_dec]
        exact ihC _ _ _ (hE.weaken (fun _ hc => by cases hc))
      | _ => simp only [evalCode]; exact .stuck
    · intro ρa ρb v hE
      have side : ∀ {y : FVarId}, (NotInL x v → y ≠ x) → (y ≠ x ∨ ¬ NotInL x v) := use_side
      have sideA : ∀ {args : Array (Arg .impure)}, (NotInL x v → ArgsNotIn x args) →
          (ArgsNotIn x args ∨ ¬ NotInL x v) := by
        intro args h
        by_cases hq : NotInL x v
        · exact .inl (h hq)
        · exact .inr hq
      cases v with
      | lit l =>
        rw [evalLet_lit, evalLet_lit]
        cases l <;> exact .ok (by first | exact .num _ | exact .str _)
      | erased => rw [evalLet_erased, evalLet_erased]; exact .ok .erased
      | ctor i args =>
        rw [evalLet_ctor, evalLet_ctor]
        refine RRel.bind (argVals_rel hE args (sideA (fun hc => by cases hc; assumption)))
          (fun vs ws hvs => ?_)
        rw [hvs.length]
        split
        · exact .ok (.ctor _ _ _ _ hvs)
        · exact .stuck
      | oproj i y =>
        rw [evalLet_oproj, evalLet_oproj]
        have hy := hE y (side (fun hc => by cases hc; assumption))
        generalize ρa.find? y = oa at hy ⊢
        generalize ρb.find? y = ob at hy ⊢
        cases hy with
        | none => exact .stuck
        | some hab =>
          cases hab with
          | ctor _ as bs _ hs => exact RRel.ofOption (hs.getElem? i)
          | _ => exact .stuck
      | uproj i y =>
        rw [evalLet_uproj, evalLet_uproj]
        exact scalarAt_rel (hE y (side (fun hc => by cases hc; assumption))) i
      | sproj m off y =>
        rw [evalLet_sproj, evalLet_sproj]
        exact scalarAt_rel (hE y (side (fun hc => by cases hc; assumption))) (m + off)
      | fap f args =>
        rw [evalLet_fap, evalLet_fap]
        exact RRel.bind (argVals_rel hE args (sideA (fun hc => by cases hc; assumption)))
          (fun vs ws hvs => ihD f vs ws hvs)
      | pap f args =>
        rw [evalLet_pap, evalLet_pap]
        refine RRel.bind (argVals_rel hE args (sideA (fun hc => by cases hc; assumption)))
          (fun vs ws hvs => ?_)
        rw [hvs.length]
        split
        · split
          · exact .ok (.pap _ _ _ hvs)
          · exact .stuck
        · exact .stuck
      | fvar f args =>
        rw [evalLet_fvar, evalLet_fvar]
        refine RRel.bind (argVals_rel hE args (sideA (fun hc => by cases hc; assumption)))
          (fun vs ws hvs => ?_)
        have hf := hE f (side (fun hc => by cases hc; assumption))
        generalize ρa.find? f = oa at hf ⊢
        generalize ρb.find? f = ob at hf ⊢
        cases hf with
        | none => exact .stuck
        | some hab => exact ihA _ _ _ _ hab hvs
      | _ => simp only [evalLet]; exact .stuck
    · intro f vs ws hvs
      rw [callDecl_succ, callDecl_succ, ← hvs.length]
      split
      · split
        · split
          · exact ihC _ _ _ (EnvRel.bindParams (EnvRel.nil _) _ hvs)
          · exact .stuck
        · exact .stuck
      · split
        · split
          · rename_i ar g hp _
            exact RRel.ofOption (hP.prims f ar g hp vs ws hvs)
          · exact .stuck
        · exact .stuck
    · intro v w vs ws hv hvs
      cases hvs with
      | nil => rw [applyVal_nil, applyVal_nil]; exact .ok hv
      | cons hab hrest =>
        cases hv with
        | pap f us us' hus =>
          rw [applyVal_cons, applyVal_cons]
          have hall := hus.append (VRels.cons hab hrest)
          split
          · rw [← hall.length]
            split
            · exact .ok (.pap _ _ _ hall)
            · rename_i ar _ _
              exact RRel.bind (ihD _ _ _ (hall.take ar)) (fun r s hrs => ihA _ _ _ _ hrs (hall.drop ar))
          · exact .stuck
        | _ => simp only [applyVal]; exact .stuck

/-- The environment-extension lemma: binding a variable `x` that does not occur in `c` does not
change the result of `c`, up to the bindings of `x` in the environments of join points. -/
theorem evalCode_extend {x : FVarId} {P : IProg} (hP : FrameHyp x P) {c : Code .impure}
    (hc : NotIn x c) (n : Nat) (ρ : IEnv) (v : IVal) :
    RRel (VRel x) (evalCode P n ((x, v) :: ρ) c) (evalCode P n ρ c) := by
  refine (frame_aux x P hP n).1 _ _ c ?_
  intro y hy
  have hyx : y ≠ x := hy.resolve_right (fun h => h hc)
  rw [IEnv.find?_cons]
  have : (x == y) = false := FVarId.beq_false_of_ne (Ne.symm hyx)
  rw [this]
  exact ORel.refl_find x ρ y

/-- `evalCode_extend` for `let` values. -/
theorem evalLet_extend {x : FVarId} {P : IProg} (hP : FrameHyp x P) {v : LetValue .impure}
    (hv : NotInL x v) (n : Nat) (ρ : IEnv) (w : IVal) :
    RRel (VRel x) (evalLet P n ((x, w) :: ρ) v) (evalLet P n ρ v) := by
  refine (frame_aux x P hP n).2.1 _ _ v ?_
  intro y hy
  have hyx : y ≠ x := hy.resolve_right (fun h => h hv)
  rw [IEnv.find?_cons]
  have : (x == y) = false := FVarId.beq_false_of_ne (Ne.symm hyx)
  rw [this]
  exact ORel.refl_find x ρ y

/-! ## Values without join points -/

mutual
  /-- A value that contains no join point. -/
  inductive NoJp : IVal → Prop
    | erased : NoJp .erased
    | num (n : Nat) : NoJp (.num n)
    | str (s : String) : NoJp (.str s)
    | ctor (i : CtorInfo) (as : List IVal) (sc : List (Nat × Nat)) : NoJps as → NoJp (.ctor i as sc)
    | pap (f : Name) (as : List IVal) : NoJps as → NoJp (.pap f as)
  inductive NoJps : List IVal → Prop
    | nil : NoJps []
    | cons {a : IVal} {as : List IVal} : NoJp a → NoJps as → NoJps (a :: as)
end

mutual
  /-- On values without join points, `VRel x` is equality. -/
  theorem VRel.eq_of_noJp {x : FVarId} : (a : IVal) → ∀ {b : IVal}, VRel x a b → NoJp a → a = b
    | .erased, _, h, _ => by cases h; rfl
    | .num _, _, h, _ => by cases h; rfl
    | .str _, _, h, _ => by cases h; rfl
    | .ctor _ as _, _, h, hn => by
      cases h with
      | ctor _ _ bs _ hs =>
        cases hn with
        | ctor _ _ _ hn' => rw [VRels.eq_of_noJp as hs hn']
    | .pap _ as, _, h, hn => by
      cases h with
      | pap _ _ bs hs =>
        cases hn with
        | pap _ _ hn' => rw [VRels.eq_of_noJp as hs hn']
    | .jp .., _, _, hn => by cases hn
  theorem VRels.eq_of_noJp {x : FVarId} : (as : List IVal) → ∀ {bs : List IVal}, VRels x as bs →
      NoJps as → as = bs
    | [], _, h, _ => by cases h; rfl
    | a :: as, _, h, hn => by
      cases h with
      | cons hab hs =>
        cases hn with
        | cons ha has => rw [VRel.eq_of_noJp a hab ha, VRels.eq_of_noJp as hs has]
end

/-- Related results: an `ok` value without join points is the same on both sides. -/
theorem RRel.eq_ok_of_noJp {x : FVarId} {ra rb : Res IVal} (h : RRel (VRel x) ra rb) {a : IVal}
    (ha : ra = .ok a) (hn : NoJp a) : rb = .ok a := by
  subst ha
  cases h with
  | ok hab => rw [VRel.eq_of_noJp _ hab hn]

theorem RRel.stuck_iff {α β} {R : α → β → Prop} {ra : Res α} {rb : Res β} (h : RRel R ra rb) :
    ra = .stuck ↔ rb = .stuck := by
  cases h <;> simp

theorem RRel.timeout_iff {α β} {R : α → β → Prop} {ra : Res α} {rb : Res β} (h : RRel R ra rb) :
    ra = .timeout ↔ rb = .timeout := by
  cases h <;> simp

/-- The environment-extension lemma for results without join points: equality. -/
theorem evalCode_extend_eq {x : FVarId} {P : IProg} (hP : FrameHyp x P) {c : Code .impure}
    (hc : NotIn x c) (n : Nat) (ρ : IEnv) (v a : IVal) (ha : evalCode P n ((x, v) :: ρ) c = .ok a)
    (hn : NoJp a) : evalCode P n ρ c = .ok a :=
  RRel.eq_ok_of_noJp (evalCode_extend hP hc n ρ v) ha hn

end PureVeir.Impure
