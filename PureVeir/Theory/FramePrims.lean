module

public import PureVeir.Theory.Frame
public import PureVeir.Semantics.Program

/-!
# The builtins of `impurePrims` respect `VRel`

`FrameHyp.prims` for the builtin table of the impure semantics: every builtin of `impurePrims`
maps arguments related by `VRels x` to results related by `ORel x` (`impurePrims_ok`). Hence the
frame lemma holds without hypothesis for the programs `progOfMap m` that the tests run
(`frameHyp_progOfMap`, `evalCode_extend_progOfMap`).
-/

@[expose] public section

open Lean Lean.Compiler.LCNF

namespace PureVeir.Impure

variable {x : FVarId}

/-- A builtin that respects `VRel x`. -/
def PrimOk (x : FVarId) (g : List IVal → Option IVal) : Prop :=
  ∀ vs ws, VRels x vs ws → ORel x (g vs) (g ws)

theorem ORel.refl (x : FVarId) : (o : Option IVal) → ORel x o o
  | Option.none => .none
  | Option.some v => .some (VRel.refl x v)

theorem optRel_map {α β γ δ} {R : α → β → Prop} {S : γ → δ → Prop} {o : Option α} {o' : Option β}
    (h : Option.Rel R o o') {f : α → γ} {g : β → δ} (hf : ∀ a b, R a b → S (f a) (g b)) :
    Option.Rel S (f <$> o) (g <$> o') := by
  cases h with
  | none => exact .none
  | some hab => exact .some (hf _ _ hab)

/-- Close a goal `ORel x (g vs) (g ws)` in which both sides reduce to `none` once the shapes of the
related arguments are known: split the relations of the arguments until `none` reduces. -/
syntax "orel_none" : tactic
set_option hygiene false in
macro_rules
  | `(tactic| orel_none) =>
    `(tactic| first
      | exact ORel.none
      | (cases h1 <;> exact ORel.none)
      | (cases h2 <;> exact ORel.none)
      | (cases h3 <;> exact ORel.none)
      | (cases h4 <;> exact ORel.none)
      | (cases h1 <;> cases h2 <;> exact ORel.none)
      | (cases h2 <;> cases h3 <;> exact ORel.none)
      | (cases h3 <;> cases h4 <;> exact ORel.none))

theorem ORel.map {α β} {R : α → β → Prop} {o : Option α} {o' : Option β} (h : Option.Rel R o o')
    {f : α → IVal} {f' : β → IVal} (hf : ∀ a b, R a b → VRel x (f a) (f' b)) :
    ORel x (o.map f) (o'.map f') := by
  cases h with
  | none => exact .none
  | some hab => exact .some (hf _ _ hab)

theorem ORel.bind {α β} {R : α → β → Prop} {o : Option α} {o' : Option β} (h : Option.Rel R o o')
    {f : α → Option IVal} {f' : β → Option IVal} (hf : ∀ a b, R a b → ORel x (f a) (f' b)) :
    ORel x (o.bind f) (o'.bind f') := by
  cases h with
  | none => exact .none
  | some hab => exact hf _ _ hab

theorem ORel.getD {o o' : Option IVal} (h : ORel x o o') {d d' : IVal} (hd : VRel x d d') :
    VRel x (o.getD d) (o'.getD d') := by
  cases h with
  | none => exact hd
  | some hab => exact hab

theorem ORel.toRel {o o' : Option IVal} (h : ORel x o o') : Option.Rel (VRel x) o o' := by
  cases h with
  | none => exact .none
  | some hab => exact .some hab

/-! ## Lists -/

theorem VRels.set {vs ws : List IVal} (h : VRels x vs ws) (i : Nat) {v w : IVal} (hv : VRel x v w) :
    VRels x (vs.set i v) (ws.set i w) := by
  induction vs generalizing ws i with
  | nil => cases h; exact .nil
  | cons a vs ih =>
    cases h with
    | cons hab h' =>
      cases i with
      | zero => exact .cons hv h'
      | succ i => exact .cons hab (ih h' i)

theorem VRels.dropLast {vs ws : List IVal} (h : VRels x vs ws) : VRels x vs.dropLast ws.dropLast := by
  induction vs generalizing ws with
  | nil => cases h; exact .nil
  | cons a vs ih =>
    cases h with
    | cons hab h' =>
      cases vs with
      | nil => cases h'; exact .nil
      | cons b vs =>
        cases h' with
        | cons hb h'' =>
          simp only [List.dropLast_cons_cons]
          exact .cons hab (ih (.cons hb h''))

theorem VRels.replicate (n : Nat) {v w : IVal} (hv : VRel x v w) :
    VRels x (List.replicate n v) (List.replicate n w) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact .cons hv ih

theorem listI_rel {l l' : List IVal} (h : VRels x l l') : VRel x (listI l) (listI l') := by
  induction l generalizing l' with
  | nil => cases h; exact .ctor _ _ _ _ .nil
  | cons a l ih =>
    cases h with
    | cons hab h' => exact .ctor _ _ _ _ (.cons hab (.cons (ih h') .nil))

theorem arrI_rel {l l' : List IVal} (h : VRels x l l') : VRel x (arrI l) (arrI l') :=
  .ctor _ _ _ _ (.cons (listI_rel h) .nil)

theorem listOfI?_rel : (a : IVal) → ∀ {b : IVal}, VRel x a b →
    Option.Rel (VRels x) (listOfI? a) (listOfI? b)
  | .erased, _, h => by cases h; exact .none
  | .num _, _, h => by cases h; exact .none
  | .str _, _, h => by cases h; exact .none
  | .pap .., _, h => by cases h; exact .none
  | .jp .., _, h => by cases h; exact .none
  | .ctor i [] sc, _, h => by
    cases h with
    | ctor _ _ bs _ hs =>
      cases hs
      simp only [listOfI?]
      split
      · exact .some .nil
      · exact .none
  | .ctor i [_] sc, _, h => by
    cases h with
    | ctor _ _ bs _ hs =>
      match bs, hs with
      | [_], .cons _ .nil => simp only [listOfI?]; exact .none
  | .ctor i [y, ys] sc, _, h => by
    cases h with
    | ctor _ _ bs _ hs =>
      match bs, hs with
      | [z, zs], .cons hyz (.cons hys .nil) =>
        simp only [listOfI?]
        split
        · exact optRel_map (listOfI?_rel ys hys) (fun a b hab => VRels.cons hyz hab)
        · exact .none
  | .ctor i (_ :: _ :: _ :: _) sc, _, h => by
    cases h with
    | ctor _ _ bs _ hs =>
      match bs, hs with
      | _ :: _ :: _ :: _, .cons _ (.cons _ (.cons _ _)) => simp only [listOfI?]; exact .none
termination_by a => sizeOf a
decreasing_by simp_wf; omega

theorem arrOfI?_rel {a b : IVal} (h : VRel x a b) : Option.Rel (VRels x) (arrOfI? a) (arrOfI? b) := by
  cases h with
  | ctor i as bs sc hs =>
    match as, bs, hs with
    | [], [], .nil => simp only [arrOfI?]; exact .none
    | [l], [l'], .cons hl .nil =>
      simp only [arrOfI?]
      split
      · exact listOfI?_rel l hl
      · exact .none
    | _ :: _ :: _, _ :: _ :: _, .cons _ (.cons _ _) => simp only [arrOfI?]; exact .none
  | _ => exact .none

theorem Option.Rel.length {o o' : Option (List IVal)} (h : Option.Rel (VRels x) o o') :
    Option.Rel (fun l l' : List IVal => l.length = l'.length) o o' := by
  cases h with
  | none => exact .none
  | some hl => exact .some hl.length

/-! ## The mono builtins through `ofMono` -/

theorem toMono?_rel {a b : IVal} (h : VRel x a b) : toMono? a = toMono? b := by
  cases h with
  | ctor i as bs sc hs =>
    match as, bs, hs with
    | [], [], .nil => rfl
    | [_], [_], .cons hab .nil => cases hab <;> rfl
    | _ :: _ :: _, _ :: _ :: _, .cons hab (.cons _ _) => cases hab <;> rfl
  | _ => rfl

theorem mapM_toMono?_rel {vs ws : List IVal} (h : VRels x vs ws) :
    vs.mapM toMono? = ws.mapM toMono? := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons a vs ih =>
    cases h with
    | cons hab h' => rw [List.mapM_cons, List.mapM_cons, toMono?_rel hab, ih h']

theorem ofMono_ok (b : Nat × (List Val → Option Val)) : PrimOk x (ofMono b).2 := by
  intro vs ws h
  simp only [ofMono]
  rw [mapM_toMono?_rel h]
  exact ORel.refl x _

/-! ## The tables -/

theorem tagOf_num_rel {a b : IVal} (h : VRel x a b) : (tagOf a).map IVal.num = (tagOf b).map IVal.num := by
  rw [tagOf_rel h]

theorem v436PrimsI_ok (c : Name) (ar : Nat) (g : List IVal → Option IVal)
    (h : v436PrimsI c = some (ar, g)) : PrimOk x g := by
  unfold v436PrimsI at h
  split at h
  · cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · simp only
      rw [tagOf_rel h2]
      exact ORel.refl x _
    · orel_none
  · cases h

theorem numOfI?_rel {a b : IVal} (h : VRel x a b) : numOfI? a = numOfI? b := by cases h <;> rfl

theorem mapM_numOfI?_rel {vs ws : List IVal} (h : VRels x vs ws) : vs.mapM numOfI? = ws.mapM numOfI? := by
  induction vs generalizing ws with
  | nil => cases h; rfl
  | cons a vs ih =>
    cases h with
    | cons hab h' => rw [List.mapM_cons, List.mapM_cons, numOfI?_rel hab, ih h']

theorem bytesOfI?_rel {a b : IVal} (h : VRel x a b) : bytesOfI? a = bytesOfI? b := by
  cases h with
  | ctor i as bs sc hs => simp only [bytesOfI?, mapM_numOfI?_rel hs]
  | _ => rfl

theorem bytePrimsI_ok (c : Name) (ar : Nat) (g : List IVal → Option IVal)
    (h : bytePrimsI c = some (ar, g)) : PrimOk x g := by
  unfold bytePrimsI bytSem at h
  split at h
  · -- size
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
    · orel_none
    · simp only [bytesOfI?_rel h1]; exact ORel.refl x _
    · orel_none
  · -- get!
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · cases h2 <;> first | orel_none | (simp only [bytesOfI?_rel h1]; exact ORel.refl x _)
    · orel_none
  · -- set!
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · cases h2 <;> cases h3 <;> first | orel_none | (simp only [bytesOfI?_rel h1]; exact ORel.refl x _)
    · orel_none
  · -- push
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · cases h2 <;> first | orel_none | (simp only [bytesOfI?_rel h1]; exact ORel.refl x _)
    · orel_none
  · -- emptyWithCapacity
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
    · orel_none
    · cases h1 <;> first | orel_none | exact ORel.refl x _
    · orel_none
  · -- append
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · simp only [bytesOfI?_rel h1, bytesOfI?_rel h2]; exact ORel.refl x _
    · orel_none
  · -- extract
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · cases h2 <;> cases h3 <;> first | orel_none | (simp only [bytesOfI?_rel h1]; exact ORel.refl x _)
    · orel_none
  · -- decEq
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · simp only [bytesOfI?_rel h1, bytesOfI?_rel h2]; exact ORel.refl x _
    · orel_none
  · cases h

theorem miscPrimsI_ok (c : Name) (ar : Nat) (g : List IVal → Option IVal)
    (h : miscPrimsI c = some (ar, g)) : PrimOk x g := by
  unfold miscPrimsI at h
  split at h
  · -- String.decEq
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · cases h1 <;> cases h2 <;> first | orel_none | exact ORel.refl x _
    · orel_none
  · -- Quot.mk
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · exact .some h3
    · orel_none
  · -- Quot.lcInv
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · exact .some h3
    · orel_none
  · -- Int.ofNat
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
    · orel_none
    · cases h1 <;> first | orel_none | exact ORel.refl x _
    · orel_none
  · -- Int.negSucc
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, h3⟩⟩
    · orel_none
    · cases h1 <;> first | orel_none | exact ORel.refl x _
    · orel_none
  · exact bytePrimsI_ok _ ar g h

theorem arrayPrimsI_ok (c : Name) (ar : Nat) (g : List IVal → Option IVal)
    (h : arrayPrimsI c = some (ar, g)) : PrimOk x g := by
  unfold arrayPrimsI at h
  split at h
  · -- Array.size
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · exact ORel.map (Option.Rel.length (arrOfI?_rel h2)) (fun a b hab => by
        simp only [hab]; exact .num _)
    · orel_none
  · -- Array.mkEmpty, Array.emptyWithCapacity
    cases h
    intro vs ws _
    exact ORel.refl x _
  · cases h
    intro vs ws _
    exact ORel.refl x _
  · -- Array.mkArray0
    cases h
    intro vs ws _
    exact ORel.refl x _
  · -- Array.mk
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · exact ORel.map (listOfI?_rel _ h2) (fun a b hab => arrI_rel hab)
    · orel_none
  · -- Array.push
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel (hab.append (.cons h3 .nil)))
    · orel_none
  · -- Array.toList
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · exact ORel.map (arrOfI?_rel h2) (fun a b hab => listI_rel hab)
    · orel_none
  · -- Array.pop
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, h4⟩⟩⟩
    · orel_none
    · orel_none
    · exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel hab.dropLast)
    · orel_none
  · -- Array.replicate
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, h5⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · cases h2 <;> first | orel_none | exact .some (arrI_rel (VRels.replicate _ h3))
    · orel_none
  · -- Array.uget, Array.getInternal
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none | exact ORel.bind (arrOfI?_rel h2) (fun a b hab => hab.getElem? _)
    · orel_none
  · cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none | exact ORel.bind (arrOfI?_rel h2) (fun a b hab => hab.getElem? _)
    · orel_none
  · -- Array.get!Internal
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h4 <;> first | orel_none |
        exact ORel.map (arrOfI?_rel h3) (fun a b hab => ORel.getD (hab.getElem? _) h2)
    · orel_none
  · -- Array.set, Array.uset
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, h7⟩⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none |
        exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel (hab.set _ h4))
    · orel_none
  · cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, h7⟩⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none |
        exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel (hab.set _ h4))
    · orel_none
  · -- Array.set!, Array.setIfInBounds
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none |
        exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel (hab.set _ h4))
    · orel_none
  · cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, h6⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> first | orel_none |
        exact ORel.map (arrOfI?_rel h2) (fun a b hab => arrI_rel (hab.set _ h4))
    · orel_none
  · -- Array.swap
    cases h
    intro vs ws hvs
    rcases hvs with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _ | ⟨h6, _ | ⟨h7, h8⟩⟩⟩⟩⟩⟩⟩
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · orel_none
    · cases h3 <;> cases h4 <;> first | orel_none | skip
      refine ORel.bind (arrOfI?_rel h2) (fun a b hab => ?_)
      refine ORel.bind (hab.getElem? _).toRel (fun u u' hu => ?_)
      refine ORel.bind (hab.getElem? _).toRel (fun v v' hv => ?_)
      exact .some (arrI_rel ((hab.set _ hv).set _ hu))
    · orel_none
  · cases h

theorem orElse_some {α} {o : Option α} {f : Unit → Option α} {a : α} (h : o.orElse f = some a) :
    o = some a ∨ (o = none ∧ f () = some a) := by
  cases o with
  | some b => exact .inl h
  | none => exact .inr ⟨rfl, h⟩

/-- Every builtin of `impurePrims` respects `VRel x`. -/
theorem impurePrims_ok (perturb : Bool) (c : Name) (ar : Nat) (g : List IVal → Option IVal)
    (h : impurePrims perturb c = some (ar, g)) : PrimOk x g := by
  unfold impurePrims at h
  rcases orElse_some h with h | ⟨_, h⟩
  · exact arrayPrimsI_ok c ar g h
  rcases orElse_some h with h | ⟨_, h⟩
  · exact miscPrimsI_ok c ar g h
  rcases orElse_some h with h | ⟨_, h⟩
  · exact v436PrimsI_ok c ar g h
  cases hm : Mono.monoPrims perturb c with
  | none => rw [hm] at h; cases h
  | some b =>
    rw [hm] at h
    cases h
    exact ofMono_ok b

theorem frameHyp_progOfMap (x : FVarId) (m : NameMap (Decl .impure)) (perturb : Bool) :
    FrameHyp x (progOfMap m perturb) :=
  ⟨fun f ar g h => impurePrims_ok perturb f ar g h⟩

/-- The environment-extension lemma for the programs of the tests, without hypothesis. -/
theorem evalCode_extend_progOfMap {x : FVarId} (m : NameMap (Decl .impure)) (perturb : Bool)
    {c : Code .impure} (hc : NotIn x c) (n : Nat) (ρ : IEnv) (v : IVal) :
    RRel (VRel x) (evalCode (progOfMap m perturb) n ((x, v) :: ρ) c)
      (evalCode (progOfMap m perturb) n ρ c) :=
  evalCode_extend (frameHyp_progOfMap x m perturb) hc n ρ v

end PureVeir.Impure
