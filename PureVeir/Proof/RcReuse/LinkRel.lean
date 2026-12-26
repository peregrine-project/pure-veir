module

public import PureVeir.Proof.RcReuse.Sem
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program and its source: the relations

`PSim ds dr ss`: the counted program `dr` is the source `ds` with these changes only: increments and
decrements; `let`s of token variables (`isTok`: the names that the pass gives them); a constructor replaced
by a reuse for the same tag and number of fields, with any first argument. `CSim` for code, `VSim` for
values, `ESim` for environments. `Link.lean` has the simulation.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The token variables of the pass. -/
def isTok (x : FVarId) : Bool :=
  match x.name with
  | .str _ s => s == "rcbw"
  | _ => false

/-- An argument that is no token variable. -/
def argNT : Arg .impure → Bool
  | .fvar x => !isTok x
  | .erased => true
  | _ => false

/-- The names that a call of the source may use. -/
structure NameOK (ds dr : List (Decl .impure)) (ss : List Sk) (f : Name) : Prop where
  ok : f ∈ ds.map (·.name) ∨ (f ∈ natPrimsC ∧ (progC ds).decl? f = none ∧ (progR dr ss).decl? f = none)

/-- The value of a `let` of the source and that of the counted program. -/
inductive LSim (ds dr : List (Decl .impure)) (ss : List Sk) : LetValue .impure → LetValue .impure → Prop
  | oproj (i : Nat) (x : FVarId) : isTok x = false → LSim ds dr ss (.oproj i x) (.oproj i x)
  | erased : LSim ds dr ss .erased .erased
  | lit (l : LitValue) : LSim ds dr ss (.lit l) (.lit l)
  | ctor (ci : CtorInfo) (args : Array (Arg .impure)) : args.toList.all argNT = true →
      LSim ds dr ss (.ctor ci args) (.ctor ci args)
  | reuse (ci : CtorInfo) (args args' : Array (Arg .impure)) (a : Arg .impure) (s : Sk) :
      args.toList.all argNT = true → args'.toList = a :: args.toList → s ∈ ss → semOK dr ss s = true →
      (s = .reuse ci.cidx ci.size ∨ s = .reuseD ci.cidx ci.size) →
      LSim ds dr ss (.ctor ci args) (.fap (skName s) args')
  | fap (f : Name) (args : Array (Arg .impure)) : args.toList.all argNT = true → NameOK ds dr ss f →
      LSim ds dr ss (.fap f args) (.fap f args)
  | pap (f : Name) (args : Array (Arg .impure)) : args.toList.all argNT = true → f ∈ ds.map (·.name) →
      LSim ds dr ss (.pap f args) (.pap f args)
  | app (h : FVarId) (args : Array (Arg .impure)) : isTok h = false → args.toList.all argNT = true →
      LSim ds dr ss (.fvar h args) (.fvar h args)

/-- The tag of an alternative (`some none`: the default). -/
def altKind : Alt .impure → Option (Option Nat)
  | .ctorAlt i _ _ => some (some i.cidx)
  | .default _ => some none
  | _ => none

/-- **The counted code `c'` is the source code `c`** with increments, decrements and `let`s of tokens. -/
inductive CSim (ds dr : List (Decl .impure)) (ss : List Sk) : Code .impure → Code .impure → Prop
  | ret (x : FVarId) : isTok x = false → CSim ds dr ss (.return x) (.return x)
  | jmp (j : FVarId) (args : Array (Arg .impure)) : isTok j = false → args.toList.all argNT = true →
      CSim ds dr ss (.jmp j args) (.jmp j args)
  | inc (c : Code .impure) (x : FVarId) (n : Nat) (cc pp : Bool) (k' : Code .impure)
      (h : Purity.impure = .impure) : CSim ds dr ss c k' → CSim ds dr ss c (.inc x n cc pp k' h)
  | dec (c : Code .impure) (x : FVarId) (n : Nat) (cc pp : Bool) (o : Option Nat) (k' : Code .impure)
      (h : Purity.impure = .impure) : CSim ds dr ss c k' → CSim ds dr ss c (.dec x n cc pp o k' h)
  | tok (c : Code .impure) (d' : LetDecl .impure) (k' : Code .impure) : isTok d'.fvarId = true →
      CSim ds dr ss c k' → CSim ds dr ss c (.let d' k')
  | «let» (d d' : LetDecl .impure) (k k' : Code .impure) : d'.fvarId = d.fvarId →
      LSim ds dr ss d.value d'.value → CSim ds dr ss k k' → CSim ds dr ss (.let d k) (.let d' k')
  | jp (d d' : FunDecl .impure) (k k' : Code .impure) : d'.fvarId = d.fvarId → jpParams d' = jpParams d →
      CSim ds dr ss d.value d'.value → CSim ds dr ss k k' → CSim ds dr ss (.jp d k) (.jp d' k')
  | cases (cs cs' : Cases .impure) : cs'.discr = cs.discr → isTok cs.discr = false →
      cs'.alts.toList.map altKind = cs.alts.toList.map altKind →
      (∀ (i : Nat) (a a' : Alt .impure), cs.alts.toList[i]? = some a → cs'.alts.toList[i]? = some a' →
        CSim ds dr ss a.getCode a'.getCode) → CSim ds dr ss (.cases cs) (.cases cs')

mutual
/-- Values equal up to the names of constructors. -/
inductive VSim (ds dr : List (Decl .impure)) (ss : List Sk) : IVal → IVal → Prop
  | erased : VSim ds dr ss .erased .erased
  | num (n : Nat) : VSim ds dr ss (.num n) (.num n)
  | str (s : String) : VSim ds dr ss (.str s) (.str s)
  | ctor (ci ci' : CtorInfo) (os os' : List IVal) : ci'.cidx = ci.cidx → os.length = os'.length →
      (∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VSim ds dr ss o o') →
      VSim ds dr ss (.ctor ci os []) (.ctor ci' os' [])
  | pap (f : Name) (us us' : List IVal) : f ∈ ds.map (·.name) → us.length = us'.length →
      (∀ (i : Nat) (o o' : IVal), us[i]? = some o → us'[i]? = some o' → VSim ds dr ss o o') →
      VSim ds dr ss (.pap f us) (.pap f us')
  | jp (ρ ρ' : List (FVarId × IVal)) (ps : List FVarId) (b b' : Code .impure) : ESim ds dr ss ρ ρ' →
      CSim ds dr ss b b' → VSim ds dr ss (.jp ρ ps b) (.jp ρ' ps b')

/-- The environments: the counted one has token variables more. -/
inductive ESim (ds dr : List (Decl .impure)) (ss : List Sk) :
    List (FVarId × IVal) → List (FVarId × IVal) → Prop
  | nil : ESim ds dr ss [] []
  | val (ρ ρ' : List (FVarId × IVal)) (y : FVarId) (v v' : IVal) : ESim ds dr ss ρ ρ' → VSim ds dr ss v v' →
      ESim ds dr ss ((y, v) :: ρ) ((y, v') :: ρ')
  | tok (ρ ρ' : List (FVarId × IVal)) (y : FVarId) (v' : IVal) : ESim ds dr ss ρ ρ' → isTok y = true →
      ESim ds dr ss ρ ((y, v') :: ρ')
end

/-- Lists of values, one by one. -/
abbrev VSims (ds dr : List (Decl .impure)) (ss : List Sk) : List IVal → List IVal → Prop :=
  ListRel (VSim ds dr ss)

variable {ds dr : List (Decl .impure)} {ss : List Sk}

theorem vsims_of : ∀ {os os' : List IVal}, os.length = os'.length →
    (∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VSim ds dr ss o o') →
      VSims ds dr ss os os'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | o :: os, o' :: os', h, hr => .cons (hr 0 o o' rfl rfl)
      (vsims_of (by simpa using h) fun i a a' h1 h2 => hr (i + 1) a a' (by simpa using h1) (by simpa using h2))

theorem VSims.get : ∀ {os os' : List IVal}, VSims ds dr ss os os' →
    ∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VSim ds dr ss o o'
  | [], [], .nil, i, _, _, h, _ => by simp at h
  | o :: os, o' :: os', .cons h hr, 0, a, a', h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact h
  | o :: os, o' :: os', .cons h hr, i + 1, a, a', h1, h2 =>
    VSims.get hr i a a' (by simpa using h1) (by simpa using h2)

theorem VSims.append : ∀ {os os' us us' : List IVal}, VSims ds dr ss os os' → VSims ds dr ss us us' →
    VSims ds dr ss (os ++ us) (os' ++ us')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h hr, h' => .cons h (VSims.append hr h')

theorem VSims.take : ∀ (n : Nat) {os os' : List IVal}, VSims ds dr ss os os' →
    VSims ds dr ss (os.take n) (os'.take n)
  | 0, _, _, _ => by simpa using ListRel.nil
  | n + 1, [], [], .nil => by simpa using ListRel.nil
  | n + 1, _ :: _, _ :: _, .cons h hr => by simpa using ListRel.cons h (VSims.take n hr)

theorem VSims.drop : ∀ (n : Nat) {os os' : List IVal}, VSims ds dr ss os os' →
    VSims ds dr ss (os.drop n) (os'.drop n)
  | 0, _, _, h => by simpa using h
  | n + 1, [], [], .nil => by simpa using ListRel.nil
  | n + 1, _ :: _, _ :: _, .cons _ hr => by simpa using VSims.drop n hr

theorem ESim.look : ∀ {ρ ρ' : IEnv}, ESim ds dr ss ρ ρ' → ∀ {x : FVarId}, isTok x = false → ∀ {v' : IVal},
    ρ'.find? x = some v' → ∃ v, ρ.find? x = some v ∧ VSim ds dr ss v v'
  | _, [], h, x, _, v', hv => by cases hv
  | ρ, (y, u) :: ρ', h, x, hx, v', hv => by
    rw [IEnv.find?_cons] at hv
    cases h with
    | val ρ _ _ v _ h hu =>
      rw [IEnv.find?_cons]
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv ⊢; subst hv; exact ⟨v, rfl, hu⟩
      · simp only [hy] at hv ⊢; exact ESim.look h hx hv
    | tok _ _ _ _ h hy =>
      have hne : (y == x) = false := beq_false_of_ne fun e => by rw [e, hx] at hy; cases hy
      rw [hne] at hv; exact ESim.look h hx hv

theorem ESim.params : ∀ {ps : List FVarId} {vs vs' : List IVal} {ρ ρ' : IEnv}, ESim ds dr ss ρ ρ' →
    VSims ds dr ss vs vs' → ESim ds dr ss (bindParams ρ ps vs) (bindParams ρ' ps vs')
  | [], vs, vs', ρ, ρ', h, _ => by simpa [bindParams] using h
  | p :: ps, [], [], ρ, ρ', h, _ => by simpa [bindParams] using h
  | p :: ps, v :: vs, v' :: vs', ρ, ρ', h, .cons hv hr => by
    rw [bindParams_cons, bindParams_cons]
    exact ESim.params (.val ρ ρ' p v v' h hv) hr

theorem ESim.args {ρ ρ' : IEnv} (h : ESim ds dr ss ρ ρ') : ∀ {as : List (Arg .impure)} {vs' : List IVal},
    as.all argNT = true → as.mapM (argVal ρ') = .ok vs' →
      ∃ vs, as.mapM (argVal ρ) = .ok vs ∧ VSims ds dr ss vs vs'
  | [], vs', _, hv => by simp only [List.mapM_nil] at hv ⊢; cases hv; exact ⟨[], rfl, .nil⟩
  | a :: as, vs', ha, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [List.mapM_cons] at hv
    obtain ⟨u', hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us', hus, hv⟩ := bind_ok_inv hv
    cases hv
    obtain ⟨us, h1, h2⟩ := ESim.args h ha.2 hus
    have hu' : ∃ u, argVal ρ a = .ok u ∧ VSim ds dr ss u u' := by
      cases a with
      | erased => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, .erased⟩
      | fvar x =>
        simp only [argVal] at hu ⊢
        cases hx : IEnv.find? ρ' x with
        | none => rw [hx] at hu; cases hu
        | some v =>
          rw [hx] at hu; cases hu
          obtain ⟨u, hu, hs⟩ := h.look (by simpa [argNT] using ha.1) hx
          exact ⟨u, by rw [hu]; rfl, hs⟩
      | type => simp [argNT] at ha
    obtain ⟨u, hu1, hu2⟩ := hu'
    exact ⟨u :: us, by rw [List.mapM_cons, hu1, h1]; rfl, .cons hu2 h2⟩

theorem VSim.tag {v v' : IVal} (h : VSim ds dr ss v v') : tagOf v' = tagOf v := by
  cases h with
  | ctor ci ci' os os' hc => simp [tagOf, hc]
  | _ => rfl

/-! ## The alternatives -/

theorem altForTag_sim (t : Nat) : ∀ {l l' : List (Alt .impure)}, l'.map altKind = l.map altKind →
    ∀ {c' : Code .impure}, altForTag l' t = some c' →
      ∃ (i : Nat) (a a' : Alt .impure), l[i]? = some a ∧ l'[i]? = some a' ∧ a'.getCode = c' ∧
        altForTag l t = some a.getCode := by
  have key : ∀ (p : Alt .impure → Option (Code .impure))
      (_ : ∀ a c, p a = some c → c = a.getCode) (_ : ∀ a a', altKind a = altKind a' → ((p a).isSome = (p a').isSome)),
      ∀ {l l' : List (Alt .impure)}, l'.map altKind = l.map altKind →
      (∀ {c'}, l'.findSome? p = some c' → ∃ (i : Nat) (a a' : Alt .impure), l[i]? = some a ∧
        l'[i]? = some a' ∧ a'.getCode = c' ∧ l.findSome? p = some a.getCode) ∧
      (l'.findSome? p = none → l.findSome? p = none) := by
    intro p h1 h2 l
    induction l with
    | nil => intro l' h; cases l' with
      | nil => exact ⟨fun h => (by cases h), fun _ => rfl⟩
      | cons => simp at h
    | cons a l ih =>
      intro l' h
      cases l' with
      | nil => simp at h
      | cons a' l' =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨i1, i2⟩ := ih h.2
        have hs := h2 a a' h.1.symm
        cases hp' : p a' with
        | some c =>
          rw [hp'] at hs
          obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (by simpa using hs)
          simp only [List.findSome?_cons, hp', hc0]
          refine ⟨fun h => ?_, fun h => by cases h⟩
          cases h
          exact ⟨0, a, a', rfl, rfl, (h1 _ _ hp').symm, by rw [h1 _ _ hc0]⟩
        | none =>
          rw [hp'] at hs
          have hp : p a = none := by simpa using hs
          simp only [List.findSome?_cons, hp', hp]
          refine ⟨fun h => ?_, i2⟩
          obtain ⟨i, b, b', q1, q2, q3, q4⟩ := i1 h
          exact ⟨i + 1, b, b', by simpa using q1, by simpa using q2, q3, q4⟩
  intro l l' h c' hc
  let p : Alt .impure → Option (Code .impure) := fun
    | .ctorAlt i code _ => if i.cidx == t then some code else none
    | _ => none
  let q : Alt .impure → Option (Code .impure) := fun
    | .default code => some code
    | _ => none
  obtain ⟨p1, p2⟩ := key p (fun a c h => by
      cases a with
      | ctorAlt i code => simp only [p] at h; split at h <;> cases h; rfl
      | default => cases h
      | alt => cases h)
    (fun a a' h => by
      cases a <;> cases a' <;> simp_all [altKind, p] <;> split <;> rfl) h
  obtain ⟨q1, q2⟩ := key q (fun a c h => by
      cases a with
      | ctorAlt i code => cases h
      | default => cases h; rfl
      | alt => cases h)
    (fun a a' h => by cases a <;> cases a' <;> simp_all [altKind, q]) h
  have e : ∀ l, altForTag l t = (l.findSome? p).orElse fun _ => l.findSome? q := fun _ => rfl
  rw [e] at hc ⊢
  cases hp : l'.findSome? p with
  | some c =>
    rw [hp] at hc; cases hc
    obtain ⟨i, a, a', r1, r2, r3, r4⟩ := p1 hp
    exact ⟨i, a, a', r1, r2, r3, by rw [r4]; rfl⟩
  | none =>
    rw [hp] at hc
    obtain ⟨i, a, a', r1, r2, r3, r4⟩ := q1 hc
    exact ⟨i, a, a', r1, r2, r3, by rw [p2 hp, r4]; rfl⟩

/-! ## The simulation -/

/-- The programs: every declaration of the source has a counted one with the same parameters. -/
structure PSim (ds dr : List (Decl .impure)) (ss : List Sk) : Prop where
  decl : ∀ f ∈ ds.map (·.name), ∃ d d' b b', (progC ds).decl? f = some d ∧ (progR dr ss).decl? f = some d' ∧
    d.value = .code b ∧ d'.value = .code b' ∧ declParams d' = declParams d ∧ d'.params.size = d.params.size ∧
    CSim ds dr ss b b'

/-- The builtins compute on numbers. -/
theorem primRes_nums {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : (∃ ns : List Nat, vs = ns.map IVal.num) ∧ ∃ m, w = .num m := by
  refine ⟨?_, primRes_num hf h⟩
  rcases primRes_shape hf h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨[a, b], rfl⟩
  · exact ⟨[a], rfl⟩

end PureVeir.Proof.RcMain.Live.Reu
