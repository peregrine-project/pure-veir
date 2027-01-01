module

public import PureVeir.Proof.RcRlink.Size
public import PureVeir.Proof.RcReuse.LinkB
public import PureVeir.Proof.RCCost
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program returns when the source does: the relations

`CF ds dr ss Γ T cr c c'`: the counted code `c'` is the source code `c` with counting code, and every
reset and reuse has a meaning:

* `Γ`: what is known of variables (`Szs`): `(x, 0)`: the value of `x` is a constructor or a box of a constructor tag;
  `(x, i + 1)`: it has the field `i`. An alternative for a constructor adds the first for its discriminant, a
  projection adds the second. A reset with the mask `M` needs the fields in `M`, no size: the emitted function
  reads the size from the header;
* `T`: the tokens in scope: a reuse takes one of them;
* `cr`: the resets that are still allowed; an alternative with fields allows one more. The budget of the
  source pays for each alternative, so the number of resets of a run is bounded;
* `J`: the resets in the body of each join point in scope that no alternative of the body pays for. A jump needs
  that many allowed resets.

`CF` is stronger than `CSim` of the reuse development, which says nothing about the arguments of a reset.
`VS`, `ES`: values and environments. `FSim`: the programs.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Reu

/-- What is known of variables: `(x, 0)`: a constructor or a box of a constructor tag; `(x, i + 1)`: the field `i` exists. -/
abbrev Szs := List (FVarId × Nat)

/-- The meaning of an entry of `Szs` for the value of the variable. -/
def KnowV : Nat → IVal → Prop
  | 0, v => skArg 0 0 v = true
  | i + 1, v => ∃ ci os sc, v = .ctor ci os sc ∧ i < os.length

/-- A projection of the field `i` of `x` shows that the field exists. -/
def ProjV (l : LetValue .impure) (q : FVarId × Nat) : Prop := ∃ i h, l = .oproj i q.1 h ∧ q.2 = i + 1

/-- The tag and the size of an alternative (`some none`: the default). -/
def altKS : Alt .impure → Option (Option (Nat × Nat))
  | .ctorAlt i _ _ => some (some (i.cidx, i.size))
  | .default _ => some none
  | _ => none

/-- The value of a `let` of the source and that of the counted program. -/
inductive LF (ds dr : List (Decl .impure)) (ss : List Sk) (Γ : Szs) (T : List FVarId) :
    LetValue .impure → LetValue .impure → Prop
  | oproj (i : Nat) (x : FVarId) : isTok x = false → LF ds dr ss Γ T (.oproj i x) (.oproj i x)
  | erased : LF ds dr ss Γ T .erased .erased
  | lit (l : LitValue) : LF ds dr ss Γ T (.lit l) (.lit l)
  | ctor (ci : CtorInfo) (args : Array (Arg .impure)) : args.toList.all argNT = true →
      LF ds dr ss Γ T (.ctor ci args) (.ctor ci args)
  | reuse (ci : CtorInfo) (args args' : Array (Arg .impure)) (w : FVarId) :
      args.toList.all argNT = true → args'.toList = .fvar w :: args.toList → w ∈ T →
      semOK dr ss (.reuse ci.cidx ci.size) = true →
      LF ds dr ss Γ T (.ctor ci args) (.fap (skName (.reuse ci.cidx ci.size)) args')
  | reuseD (ci : CtorInfo) (args args' : Array (Arg .impure)) (x : FVarId) :
      args.toList.all argNT = true → args'.toList = .fvar x :: args.toList → (x, 0) ∈ Γ →
      semOK dr ss (.reuseD ci.cidx ci.size) = true →
      LF ds dr ss Γ T (.ctor ci args) (.fap (skName (.reuseD ci.cidx ci.size)) args')
  | fap (f : Name) (args : Array (Arg .impure)) : args.toList.all argNT = true → NameOK ds dr ss f →
      LF ds dr ss Γ T (.fap f args) (.fap f args)
  | pap (f : Name) (args : Array (Arg .impure)) : args.toList.all argNT = true → f ∈ ds.map (·.name) →
      LF ds dr ss Γ T (.pap f args) (.pap f args)
  | app (h : FVarId) (args : Array (Arg .impure)) : isTok h = false → args.toList.all argNT = true →
      LF ds dr ss Γ T (.fvar h args) (.fvar h args)

/-- The resets that the bodies of the join points in scope need. -/
abbrev Crd := FVarId → Nat

/-- No join point in scope needs a reset. -/
def noC : Crd := fun _ => 0

/-- `J` after a binding of `y`: `m` resets for a join point, `0` for a value. -/
def upC (J : Crd) (y : FVarId) (m : Nat) : Crd := fun x => if x == y then m else J x

/-- `J` in the body of a join point with the parameters `ps`. -/
def zpC (J : Crd) (ps : List FVarId) : Crd := fun x => if ps.contains x then 0 else J x

theorem upC_self (J : Crd) (y : FVarId) (m : Nat) : upC J y m y = m := by simp [upC]

theorem upC_ne (J : Crd) {x y : FVarId} (m : Nat) (h : x ≠ y) : upC J y m x = J x := by simp [upC, h]

theorem zpC_nil (J : Crd) : zpC J [] = J := by funext x; simp [zpC]

theorem zpC_noC (ps : List FVarId) : zpC noC ps = noC := by funext x; simp [zpC, noC]

theorem zpC_cons (J : Crd) (p : FVarId) (ps : List FVarId) : zpC (upC J p 0) ps = zpC J (p :: ps) := by
  funext x
  by_cases h : x = p
  · simp [zpC, upC, h]
  · simp [zpC, upC, h]

/-- **The counted code `c'` is the source code `c`** with counting code whose resets and reuses have a
    meaning. `J` has the resets that the bodies of the join points need: a jump needs that many. -/
inductive CF (ds dr : List (Decl .impure)) (ss : List Sk) :
    Crd → Szs → List FVarId → Nat → Code .impure → Code .impure → Prop
  | ret {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (x : FVarId) : isTok x = false → J x = 0 →
      CF ds dr ss J Γ T cr (.return x) (.return x)
  | jmp {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (j : FVarId) (args : Array (Arg .impure)) :
      isTok j = false → args.toList.all argNT = true → (∀ x ∈ RC.argsVars args, J x = 0) → J j ≤ cr →
      CF ds dr ss J Γ T cr (.jmp j args) (.jmp j args)
  | inc {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (c : Code .impure) (x : FVarId) (n : Nat) (cc pp : Bool)
      (k' : Code .impure) (h : Purity.impure = .impure) : CF ds dr ss J Γ T cr c k' →
      CF ds dr ss J Γ T cr c (.inc x n cc pp k' h)
  | dec {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (c : Code .impure) (x : FVarId) (n : Nat) (cc pp : Bool)
      (o : Option Nat) (k' : Code .impure) (h : Purity.impure = .impure) : CF ds dr ss J Γ T cr c k' →
      CF ds dr ss J Γ T cr c (.dec x n cc pp o k' h)
  | tok {J : Crd} (Γ Γ' : Szs) (T : List FVarId) (cr : Nat) (c : Code .impure) (d' : LetDecl .impure)
      (k' : Code .impure) (x : FVarId) (n M : Nat) (args : Array (Arg .impure)) :
      isTok d'.fvarId = true → d'.value = .fap (skName (.reset n M)) args → args.toList = [.fvar x] →
      semOK dr ss (.reset n M) = true → (x, 0) ∈ Γ → (∀ i, i < n → M.testBit i = true → (x, i + 1) ∈ Γ) →
      (∀ q ∈ Γ', q ∈ Γ ∧ q.1 ≠ d'.fvarId) →
      CF ds dr ss J Γ' (d'.fvarId :: T) cr c k' → CF ds dr ss J Γ T (cr + 1) c (.let d' k')
  | «let» {J : Crd} (Γ Γ' : Szs) (T : List FVarId) (cr : Nat) (d d' : LetDecl .impure) (k k' : Code .impure) :
      d'.fvarId = d.fvarId → LF ds dr ss Γ T d.value d'.value → (∀ x ∈ RC.letVars d.value, J x = 0) →
      (∀ q ∈ Γ', (q ∈ Γ ∨ ProjV d.value q) ∧ q.1 ≠ d.fvarId) → CF ds dr ss (upC J d.fvarId 0) Γ' T cr k k' →
      CF ds dr ss J Γ T cr (.let d k) (.let d' k')
  | jp {J : Crd} (Γ Γb Γk : Szs) (T : List FVarId) (cr m : Nat) (d d' : FunDecl .impure) (k k' : Code .impure) :
      d'.fvarId = d.fvarId → jpParams d' = jpParams d → (∀ q ∈ Γb, q ∈ Γ ∧ q.1 ∉ jpParams d) →
      (∀ q ∈ Γk, q ∈ Γ ∧ q.1 ≠ d.fvarId) → CF ds dr ss (zpC J (jpParams d)) Γb T m d.value d'.value →
      CF ds dr ss (upC J d.fvarId m) Γk T cr k k' → CF ds dr ss J Γ T cr (.jp d k) (.jp d' k')
  | cases {J : Crd} (Γ : Szs) (T : List FVarId) (cr : Nat) (cs cs' : Cases .impure) (Γs : Nat → Szs)
      (crs : Nat → Nat) : cs'.discr = cs.discr → isTok cs.discr = false → J cs.discr = 0 →
      cs'.alts.toList.map altKS = cs.alts.toList.map altKS →
      (∀ (i : Nat) (a : Alt .impure), cs.alts.toList[i]? = some a →
        (∀ q ∈ Γs i, q ∈ Γ ∨ (altTg a = true ∧ q = (cs.discr, 0))) ∧ 2 * crs i ≤ 2 * cr + altCr a) →
      (∀ (i : Nat) (a a' : Alt .impure), cs.alts.toList[i]? = some a → cs'.alts.toList[i]? = some a' →
        CF ds dr ss J (Γs i) T (crs i) a.getCode a'.getCode) → CF ds dr ss J Γ T cr (.cases cs) (.cases cs')

/-- What `Γ` states holds in the environment of the counted program, which has the tokens of `T`. -/
structure GOK (Γ : Szs) (T : List FVarId) (ρ' : IEnv) : Prop where
  obj : ∀ q ∈ Γ, ∃ v, ρ'.find? q.1 = some v ∧ KnowV q.2 v
  tok : ∀ w ∈ T, ∃ v, ρ'.find? w = some v

mutual
/-- Values equal up to the names of constructors, with equal sizes. -/
inductive VS (ds dr : List (Decl .impure)) (ss : List Sk) : IVal → IVal → Prop
  | erased : VS ds dr ss .erased .erased
  | num (n : Nat) : VS ds dr ss (.num n) (.num n)
  | str (s : String) : VS ds dr ss (.str s) (.str s)
  | ctor (ci ci' : CtorInfo) (os os' : List IVal) : ci'.cidx = ci.cidx → ci'.size = ci.size →
      os.length = os'.length →
      (∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VS ds dr ss o o') →
      VS ds dr ss (.ctor ci os []) (.ctor ci' os' [])
  | pap (f : Name) (us us' : List IVal) : f ∈ ds.map (·.name) → us.length = us'.length →
      (∀ (i : Nat) (o o' : IVal), us[i]? = some o → us'[i]? = some o' → VS ds dr ss o o') →
      VS ds dr ss (.pap f us) (.pap f us')
  | jp {J : Crd} (ρ ρ' : List (FVarId × IVal)) (ps : List FVarId) (b b' : Code .impure) (Γ : Szs)
      (T : List FVarId) : ES ds dr ss J ρ ρ' → GOK Γ T ρ' → (∀ q ∈ Γ, q.1 ∉ ps) →
      CF ds dr ss (zpC J ps) Γ T 0 b b' → VS ds dr ss (.jp ρ ps b) (.jp ρ' ps b')

/-- The environments: the counted one has token variables more. `J` bounds the resets that the bodies of the
    join points need. -/
inductive ES (ds dr : List (Decl .impure)) (ss : List Sk) :
    Crd → List (FVarId × IVal) → List (FVarId × IVal) → Prop
  | nil {J : Crd} : ES ds dr ss J [] []
  | val {J : Crd} (ρ ρ' : List (FVarId × IVal)) (y : FVarId) (v v' : IVal) : ES ds dr ss J ρ ρ' → VS ds dr ss v v' →
      ES ds dr ss (upC J y 0) ((y, v) :: ρ) ((y, v') :: ρ')
  | jp {J : Crd} (ρ ρ' : List (FVarId × IVal)) (y : FVarId) (ps : List FVarId) (b b' : Code .impure) (Γ : Szs)
      (T : List FVarId) (m : Nat) : ES ds dr ss J ρ ρ' → GOK Γ T ρ' → (∀ q ∈ Γ, q.1 ∉ ps) →
      CF ds dr ss (zpC J ps) Γ T m b b' → ES ds dr ss (upC J y m) ((y, .jp ρ ps b) :: ρ) ((y, .jp ρ' ps b') :: ρ')
  | tok {J : Crd} (ρ ρ' : List (FVarId × IVal)) (y : FVarId) (v' : IVal) : ES ds dr ss J ρ ρ' → isTok y = true →
      ES ds dr ss J ρ ((y, v') :: ρ')
end

/-- Lists of values, one by one. -/
abbrev VSl (ds dr : List (Decl .impure)) (ss : List Sk) : List IVal → List IVal → Prop :=
  ListRel (VS ds dr ss)

variable {ds dr : List (Decl .impure)} {ss : List Sk}

theorem vsl_of : ∀ {os os' : List IVal}, os.length = os'.length →
    (∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VS ds dr ss o o') → VSl ds dr ss os os'
  | [], [], _, _ => .nil
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | o :: os, o' :: os', h, hr => .cons (hr 0 o o' rfl rfl)
      (vsl_of (by simpa using h) fun i a a' h1 h2 => hr (i + 1) a a' (by simpa using h1) (by simpa using h2))

theorem VSl.get : ∀ {os os' : List IVal}, VSl ds dr ss os os' →
    ∀ (i : Nat) (o o' : IVal), os[i]? = some o → os'[i]? = some o' → VS ds dr ss o o'
  | [], [], .nil, i, _, _, h, _ => by simp at h
  | o :: os, o' :: os', .cons h hr, 0, a, a', h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2; subst h1 h2; exact h
  | o :: os, o' :: os', .cons h hr, i + 1, a, a', h1, h2 =>
    VSl.get hr i a a' (by simpa using h1) (by simpa using h2)

theorem VSl.append : ∀ {os os' us us' : List IVal}, VSl ds dr ss os os' → VSl ds dr ss us us' →
    VSl ds dr ss (os ++ us) (os' ++ us')
  | [], [], _, _, .nil, h => h
  | _ :: _, _ :: _, _, _, .cons h hr, h' => .cons h (VSl.append hr h')

theorem VSl.take : ∀ (n : Nat) {os os' : List IVal}, VSl ds dr ss os os' →
    VSl ds dr ss (os.take n) (os'.take n)
  | 0, _, _, _ => by simpa using ListRel.nil
  | n + 1, [], [], .nil => by simpa using ListRel.nil
  | n + 1, _ :: _, _ :: _, .cons h hr => by simpa using ListRel.cons h (VSl.take n hr)

theorem VSl.drop : ∀ (n : Nat) {os os' : List IVal}, VSl ds dr ss os os' →
    VSl ds dr ss (os.drop n) (os'.drop n)
  | 0, _, _, h => by simpa using h
  | n + 1, [], [], .nil => by simpa using ListRel.nil
  | n + 1, _ :: _, _ :: _, .cons _ hr => by simpa using VSl.drop n hr

/-- **A value in the environments**: a variable that is not a join point with resets. -/
theorem ES.look : ∀ {J : Crd} {ρ ρ' : IEnv}, ES ds dr ss J ρ ρ' → ∀ {x : FVarId}, isTok x = false → J x = 0 → ∀ {v : IVal},
    ρ.find? x = some v → ∃ v', ρ'.find? x = some v' ∧ VS ds dr ss v v'
  | J, ρ, [], h, x, _, _, v, hv => by cases h; cases hv
  | J, ρ, (y, u) :: ρ', h, x, hx, hJ, v, hv => by
    rw [IEnv.find?_cons]
    cases h with
    | val ρ _ _ v0 _ h hu =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv ⊢; subst hv; exact ⟨u, rfl, hu⟩
      · simp only [hy] at hv ⊢
        exact ES.look h hx (by rwa [upC_ne _ _ (fun e => hy (by simp [e]))] at hJ) hv
    | jp ρ ρ' _ ps b b' Γ T m h hG hn hb =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · obtain rfl := beq_iff_eq.1 hy
        rw [upC_self] at hJ; subst hJ
        simp only [hy, ite_true, Option.some.injEq] at hv ⊢; subst hv
        exact ⟨_, rfl, .jp ρ ρ' ps b b' Γ T h hG hn hb⟩
      · simp only [hy] at hv ⊢
        exact ES.look h hx (by rwa [upC_ne _ _ (fun e => hy (by simp [e]))] at hJ) hv
    | tok _ _ _ _ h hy =>
      have hne : (y == x) = false := beq_false_of_ne fun e => by rw [e, hx] at hy; cases hy
      rw [hne]; exact ES.look h hx hJ hv

/-- **A join point in the environments**: its body needs at most the resets that `J` states. -/
theorem ES.lookJ : ∀ {J : Crd} {ρ ρ' : IEnv}, ES ds dr ss J ρ ρ' → ∀ {x : FVarId}, isTok x = false →
    ∀ {ρ₁ : List (FVarId × IVal)} {ps : List FVarId} {b : Code .impure}, ρ.find? x = some (.jp ρ₁ ps b) →
      ∃ J₁ ρ₁' b' Γ T m, ρ'.find? x = some (.jp ρ₁' ps b') ∧ ES ds dr ss J₁ ρ₁ ρ₁' ∧ GOK Γ T ρ₁' ∧
        (∀ q ∈ Γ, q.1 ∉ ps) ∧ CF ds dr ss (zpC J₁ ps) Γ T m b b' ∧ m ≤ J x
  | J, ρ, [], h, x, _, _, _, _, hv => by cases h; cases hv
  | J, ρ, (y, u) :: ρ', h, x, hx, ρ₁, ps, b, hv => by
    rw [IEnv.find?_cons]
    cases h with
    | val ρ _ _ v0 _ h hu =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv ⊢; subst hv
        cases hu with
        | jp _ ρ' _ _ b' Γ T h1 h2 h3 h4 => exact ⟨_, ρ', b', Γ, T, 0, rfl, h1, h2, h3, h4, Nat.zero_le _⟩
      · simp only [hy] at hv ⊢
        rw [upC_ne _ _ (fun e => hy (by simp [e]))]
        exact ES.lookJ h hx hv
    | jp ρ ρ' _ ps b b' Γ T m h hG hn hb =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · obtain rfl := beq_iff_eq.1 hy
        rw [upC_self]
        simp only [hy, ite_true, Option.some.injEq] at hv ⊢
        cases hv
        exact ⟨_, ρ', b', Γ, T, m, rfl, h, hG, hn, hb, Nat.le_refl _⟩
      · simp only [hy] at hv ⊢
        rw [upC_ne _ _ (fun e => hy (by simp [e]))]
        exact ES.lookJ h hx hv
    | tok _ _ _ _ h hy =>
      have hne : (y == x) = false := beq_false_of_ne fun e => by rw [e, hx] at hy; cases hy
      rw [hne]; exact ES.lookJ h hx hv

theorem ES.params : ∀ {ps : List FVarId} {vs vs' : List IVal} {J : Crd} {ρ ρ' : IEnv}, ES ds dr ss J ρ ρ' →
    ps.length = vs.length → VSl ds dr ss vs vs' → ES ds dr ss (zpC J ps) (bindParams ρ ps vs) (bindParams ρ' ps vs')
  | [], vs, vs', J, ρ, ρ', h, _, _ => by rw [zpC_nil]; simpa [bindParams] using h
  | p :: ps, [], [], J, ρ, ρ', h, hl, _ => by simp at hl
  | p :: ps, v :: vs, v' :: vs', J, ρ, ρ', h, hl, .cons hv hr => by
    rw [Impure.bindParams_cons, Impure.bindParams_cons, ← zpC_cons]
    exact ES.params (.val ρ ρ' p v v' h hv) (by simpa using hl) hr

/-- The environments of a call. -/
theorem ES.call {d : Decl .impure} {vs vs' : List IVal} (hl : (d.params.size == vs.length) = true)
    (h : VSl ds dr ss vs vs') :
    ES ds dr ss noC (bindParams [] (declParams d) vs) (bindParams [] (declParams d) vs') := by
  have := ES.params (ps := declParams d) (.nil (J := noC)) (by simpa [declParams] using hl) h
  rwa [zpC_noC] at this

theorem mem_argsVars{args : Array (Arg .impure)} {x : FVarId} (h : Arg.fvar x ∈ args.toList) : x ∈ RC.argsVars args :=
  List.mem_flatMap.2 ⟨_, h, List.mem_singleton.2 rfl⟩

theorem ES.args {J : Crd} {ρ ρ' : IEnv} (h : ES ds dr ss J ρ ρ') : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.all argNT = true → (∀ x, Arg.fvar x ∈ as → J x = 0) → as.mapM (argVal ρ) = .ok vs →
      ∃ vs', as.mapM (argVal ρ') = .ok vs' ∧ VSl ds dr ss vs vs'
  | [], vs, _, _, hv => by simp only [List.mapM_nil] at hv ⊢; cases hv; exact ⟨[], rfl, .nil⟩
  | a :: as, vs, ha, hJ, hv => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    rw [List.mapM_cons] at hv
    obtain ⟨u, hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us, hus, hv⟩ := bind_ok_inv hv
    cases hv
    obtain ⟨us', h1, h2⟩ := ES.args h ha.2 (fun x hx => hJ x (List.mem_cons_of_mem _ hx)) hus
    have hu' : ∃ u', argVal ρ' a = .ok u' ∧ VS ds dr ss u u' := by
      cases a with
      | erased => simp only [argVal] at hu ⊢; cases hu; exact ⟨_, rfl, .erased⟩
      | fvar x =>
        simp only [argVal] at hu ⊢
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at hu; cases hu
        | some v =>
          rw [hx] at hu; cases hu
          obtain ⟨u, hu, hs⟩ := h.look (by simpa [argNT] using ha.1) (hJ x List.mem_cons_self) hx
          exact ⟨u, by rw [hu]; rfl, hs⟩
      | type => simp [argNT] at ha
    obtain ⟨u', hu1, hu2⟩ := hu'
    exact ⟨u' :: us', by rw [List.mapM_cons, hu1, h1]; rfl, .cons hu2 h2⟩

theorem VS.tag {v v' : IVal} (h : VS ds dr ss v v') : tagOf v' = tagOf v := by
  cases h with
  | ctor ci ci' os os' hc => simp [tagOf, hc]
  | _ => rfl

/-! ## The environment of the counted program -/

theorem GOK.cons {Γ Γ' : Szs} {T : List FVarId} {ρ' : IEnv} (h : GOK Γ T ρ') {y : FVarId} {v : IVal}
    (hΓ : ∀ q ∈ Γ', q ∈ Γ ∧ q.1 ≠ y) : GOK Γ' T ((y, v) :: ρ') where
  obj q hq := by
    obtain ⟨h1, h2⟩ := hΓ q hq
    obtain ⟨u, h3, h4⟩ := h.obj q h1
    exact ⟨u, by rw [IEnv.find?_cons, beq_false_of_ne (fun e => h2 e.symm)]; exact h3, h4⟩
  tok w hw := by
    obtain ⟨u, hu⟩ := h.tok w hw
    rw [IEnv.find?_cons]
    split
    · exact ⟨v, rfl⟩
    · exact ⟨u, hu⟩

theorem GOK.tokCons {Γ : Szs} {T : List FVarId} {ρ' : IEnv} {y : FVarId} {v : IVal}
    (h : GOK Γ T ((y, v) :: ρ')) : GOK Γ (y :: T) ((y, v) :: ρ') where
  obj := h.obj
  tok w hw := by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact ⟨v, by rw [IEnv.find?_cons]; simp⟩
    · exact h.tok w hw

theorem GOK.params {Γ : Szs} {T : List FVarId} : ∀ {ps : List FVarId} {vs : List IVal} {ρ' : IEnv},
    GOK Γ T ρ' → (∀ q ∈ Γ, q.1 ∉ ps) → GOK Γ T (bindParams ρ' ps vs)
  | [], vs, ρ', h, _ => by simpa [bindParams] using h
  | p :: ps, [], ρ', h, _ => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ', h, hn => by
    rw [Impure.bindParams_cons]
    exact GOK.params (h.cons fun q hq => ⟨hq, fun e => hn q hq (by rw [e]; exact List.mem_cons_self)⟩)
      fun q hq hm => hn q hq (List.mem_cons_of_mem _ hm)

/-- **The argument of a reset has a meaning**: a constructor or a box, with the fields in the mask. -/
theorem GOK.reset {Γ : Szs} {T : List FVarId} {ρ' : IEnv} (h : GOK Γ T ρ') {x : FVarId} {n M : Nat} (h0 : (x, 0) ∈ Γ)
    (hM : ∀ i, i < n → M.testBit i = true → (x, i + 1) ∈ Γ) : ∃ v, ρ'.find? x = some v ∧ skArg n M v = true := by
  obtain ⟨v, h1, h2⟩ := h.obj _ h0
  have h3 : ∀ i, i < n → M.testBit i = true → ∃ ci os sc, v = .ctor ci os sc ∧ i < os.length := fun i hi hb => by
    obtain ⟨u, h4, h5⟩ := h.obj _ (hM i hi hb)
    rw [h1] at h4; cases h4; exact h5
  refine ⟨v, h1, ?_⟩
  cases v with
  | ctor ci os sc =>
    simp only [skArg, decide_eq_true_eq]
    intro i hi hb
    obtain ⟨_, _, _, e, h6⟩ := h3 i hi hb
    cases e; exact h6
  | num k =>
    simp only [KnowV, skArg, Bool.and_eq_true, decide_eq_true_eq] at h2 ⊢
    refine ⟨h2.1, fun i hi hb => ?_⟩
    obtain ⟨_, _, _, e, -⟩ := h3 i hi hb
    cases e
  | _ => cases h2

/-- The entry that an alternative adds. -/
theorem KnowV.alt {v v' : IVal} (h : VS ds dr ss v v') {l : List (Alt .impure)} {t : Nat} {a : Alt .impure}
    (ht : tagOf v = some t) (ha : altOf l t = some a) (hT : altTg a = true) : KnowV 0 v' := by
  cases a with
  | ctorAlt i c h' =>
    have e := altOf_tag ha
    simp only [altTg, decide_eq_true_eq] at hT
    rw [← h.tag] at ht
    cases v' with
    | ctor => simp only [KnowV, skArg, decide_eq_true_eq]; exact fun i hi _ => absurd hi (Nat.not_lt_zero i)
    | num k =>
      simp only [tagOf, Option.some.injEq] at ht
      simp only [KnowV, skArg, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, fun i hi _ => hi⟩
    | _ => simp [tagOf] at ht
  | _ => cases hT

/-- The environment after a `let`: a projection shows that the field exists. -/
theorem GOK.letK {J : Crd} {Γ Γ' : Szs} {T : List FVarId} {ρ ρ' : IEnv} (h : GOK Γ T ρ') (he : ES ds dr ss J ρ ρ')
    {l l' : LetValue .impure} (hl : LF ds dr ss Γ T l l') (hJ : ∀ x ∈ RC.letVars l, J x = 0) {P : IProg} {n : Nat} {r : IVal × Nat}
    (hu : evalLetS P n ρ l = .ok r) {y : FVarId} {v : IVal}
    (hΓ : ∀ q ∈ Γ', (q ∈ Γ ∨ ProjV l q) ∧ q.1 ≠ y) : GOK Γ' T ((y, v) :: ρ') := by
  refine ⟨fun q hq => ?_, (h.cons (Γ' := []) fun _ h => by cases h).tok⟩
  obtain ⟨h1, h2⟩ := hΓ q hq
  rw [IEnv.find?_cons, beq_false_of_ne (fun e => h2 e.symm)]
  rcases h1 with h1 | ⟨i, _, rfl, h4⟩
  · exact h.obj q h1
  · cases hl with
    | oproj _ _ hx =>
    cases n with
    | zero => simp [evalLetS] at hu
    | succ n =>
    simp only [evalLetS] at hu
    split at hu
    · rename_i ci objs sc hr
      split at hu
      · rename_i w hw
        obtain ⟨u', h5, h6⟩ := he.look hx (hJ _ (List.mem_singleton.2 rfl)) hr
        cases h6 with
        | ctor _ ci' _ os' _ _ hlen _ =>
          refine ⟨_, h5, ?_⟩
          rw [h4]
          exact ⟨_, _, _, rfl, by rw [← hlen]; exact (List.getElem?_eq_some_iff.1 hw).1⟩
      · cases hu
    · cases hu

/-! ## The alternatives -/

theorem altSz_kind {a a' : Alt .impure} (h : altKS a' = altKS a) : altSz a' = altSz a := by
  cases a <;> cases a' <;> simp_all [altKS, altSz]

theorem find_kind {p : Alt .impure → Bool} (hp : ∀ a a', altKS a' = altKS a → p a' = p a) :
    ∀ {l l' : List (Alt .impure)}, l'.map altKS = l.map altKS →
      (∀ {a}, l.find? p = some a → ∃ (i : Nat) (a' : Alt .impure), l[i]? = some a ∧ l'[i]? = some a' ∧
        l'.find? p = some a') ∧ (l.find? p = none → l'.find? p = none)
  | [], [], _ => ⟨fun h => (by cases h), fun _ => rfl⟩
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: l, b' :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨i1, i2⟩ := find_kind hp h.2
    rw [List.find?_cons, List.find?_cons, hp b b' h.1]
    cases hb : p b with
    | true => exact ⟨fun h => (by cases h; exact ⟨0, b', rfl, rfl, rfl⟩), fun h => (by cases h)⟩
    | false =>
      refine ⟨fun h => ?_, i2⟩
      obtain ⟨i, a', h1, h2, h3⟩ := i1 h
      exact ⟨i + 1, a', by simpa using h1, by simpa using h2, h3⟩

theorem altOf_sim {l l' : List (Alt .impure)} (h : l'.map altKS = l.map altKS) {t : Nat} {a : Alt .impure}
    (ha : altOf l t = some a) : ∃ (i : Nat) (a' : Alt .impure), l[i]? = some a ∧ l'[i]? = some a' ∧
      altOf l' t = some a' := by
  obtain ⟨p1, p2⟩ := find_kind (p := isTag t)
    (fun a a' h => by cases a <;> cases a' <;> simp_all [altKS, isTag]) h
  obtain ⟨q1, q2⟩ := find_kind (p := isDflt)
    (fun a a' h => by cases a <;> cases a' <;> simp_all [altKS, isDflt]) h
  unfold altOf at ha ⊢
  rcases Option.or_eq_some_iff.1 ha with h1 | ⟨h1, h2⟩
  · obtain ⟨i, a', e1, e2, e3⟩ := p1 h1
    exact ⟨i, a', e1, e2, by rw [e3]; rfl⟩
  · obtain ⟨i, a', e1, e2, e3⟩ := q1 h2
    exact ⟨i, a', e1, e2, by rw [p2 h1, e3]; rfl⟩

/-- The programs: every declaration of the source has a counted one with the same parameters. -/
structure FSim (ds dr : List (Decl .impure)) (ss : List Sk) : Prop where
  decl : ∀ f ∈ ds.map (·.name), ∃ d d' b b', (progC ds).decl? f = some d ∧ (progR dr ss).decl? f = some d' ∧
    d.value = .code b ∧ d'.value = .code b' ∧ declParams d' = declParams d ∧ d'.params.size = d.params.size ∧
    CF ds dr ss noC [] [] 0 b b'

end PureVeir.Proof.RcRlink
