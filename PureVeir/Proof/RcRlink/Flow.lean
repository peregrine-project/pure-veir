module

public import PureVeir.Proof.RcRlink.Size
public import PureVeir.Proof.RCCode
import all Lean.Compiler.LCNF.Basic

/-!
# A computed table of the values of each variable

The gate of the programs without arrays does not use this file: the emitted reset and reuse read the number of fields from
the header, so no size must be known, and `Total.lean` gives the budget of a run. The array route (`ArrFront/FlowA`) uses
the definitions of the table and of the instances.

`A : Tab` states for each variable and each function result which values it can have: numbers, the
objects of a constructor application (`It.obj`, with the variables of its fields), the partial
applications of a function (`It.clo`, with the number of the captured arguments), a join point.
`genC` lists what a code demands of `A`; `flowB A fuel ds` checks all demands of the program. A demand
for `Tg.bad` cannot be met: it stands for code outside the fragment.

`sizes_of_flow`: if `flowB` holds, then the values of a run are in the table, and the run is one of the evaluator with a
budget. The table `A` is found by a computation that needs no proof (`solve`).

**Instances**. `flowB` has one set for each variable. `flowK` takes a table with instances of the
functions, one for each context of a call (`solveK`); `sizes_of_flowK` is its soundness.
-/

@[expose] public section

namespace PureVeir.Proof.RcRlink

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

instance decEqFVar : DecidableEq FVarId := fun a b =>
  decidable_of_iff (a.name = b.name) ⟨fun h => by cases a; cases b; cases h; rfl, fun h => by rw [h]⟩

/-- An abstract value. -/
inductive It
  /-- a number -/
  | num
  /-- an object built in the function `g`, with its tag, its size and the variables of its fields -/
  | obj (g : Name) (tag size : Nat) (as : List (Option FVarId))
  /-- the function `g` applied to `k` arguments -/
  | clo (g : Name) (k : Nat)
  /-- a join point of the function `g` with its parameters -/
  | jps (g : Name) (ps : List FVarId)
  deriving DecidableEq

/-- What has a set of abstract values: a variable of a function, the result of a function. Nothing is in
    the set of `bad`. -/
inductive Tg
  | var (g : Name) (x : FVarId)
  | res (g : Name)
  | bad
  /-- no variable: the function of which `i` is an instance (`It.clo`); no entry: `i` itself -/
  | base (i : Name)
  /-- no variable: the instance that the `let` of `y` in the instance `f` calls (`It.clo`); no entry: the called
      function itself -/
  | site (f : Name) (y : FVarId)
  /-- no variable: the instances (`It.clo`); no entry: every function is its one instance -/
  | insts
  deriving DecidableEq, Hashable

/-- The abstract values of each target. -/
abbrev Tab := Tg → List It

/-- The function of which `i` is an instance. -/
def fnOf (A : Tab) (i : Name) : Name :=
  match A (.base i) with
  | .clo g _ :: _ => g
  | _ => i

/-- The instance of `g` that the `let` of `y` in the instance `f` calls. -/
def siteOf (A : Tab) (f : Name) (y : FVarId) (g : Name) : Name :=
  match A (.site f y) with
  | .clo i _ :: _ => i
  | _ => g

/-- `i` is one of the instances of the table. -/
def instB (A : Tab) (i : Name) : Bool := (A .insts).isEmpty || decide (.clo i 0 ∈ A .insts)

/-- The table without instances. -/
def mono (A : Tab) : Tab
  | .base _ => []
  | .site _ _ => []
  | .insts => []
  | .var g x => A (.var g x)
  | .res g => A (.res g)
  | .bad => A .bad

/-- Demands: the abstract value is in the set of the target. -/
abbrev Gen := List (Tg × It)

/-- The table meets the demands. -/
def Holds (A : Tab) (G : Gen) : Prop := ∀ q ∈ G, q.2 ∈ A q.1

/-- The set `S` flows to `t`. -/
def toG (t : Tg) (S : List It) : Gen := S.map fun i => (t, i)

/-- A demand that is not met. -/
def badG : Gen := [(.bad, .num)]

/-- The parameters of a declared function. -/
def prms (P : IProg) (g : Name) : List FVarId :=
  match P.decl? g with
  | some d => declParams d
  | none => []

/-- The result of a builtin is a number. `i` is the instance of `g`. -/
def primG (P : IProg) (g i : Name) : Gen :=
  match P.decl? g with
  | some _ => []
  | none => [(.res i, .num)]

/-- `i` is an instance of `g`. -/
def callG (A : Tab) (i g : Name) : Gen := if instB A i = true ∧ fnOf A i = g then [] else badG

/-- The sets of the arguments flow to the parameters. -/
def flow (g : Name) : List FVarId → List (List It) → Gen
  | p :: ps, S :: Ss => toG (.var g p) S ++ flow g ps Ss
  | [], _ => []
  | _ :: _, [] => []

/-- The set of an argument. -/
def argS (A : Tab) (f : Name) : Arg .impure → List It
  | .fvar x => A (.var f x)
  | _ => []

/-- The variable of a field. -/
def argV : Arg .impure → Option FVarId
  | .fvar x => some x
  | _ => none

/-- The demands of the application of the values `S` to arguments, with the result in `t`. -/
def genA (P : IProg) (A : Tab) : Nat → List It → List (List It) → Tg → Gen
  | _, S, [], t => toG t S
  | 0, _, _ :: _, _ => badG
  | n + 1, S, Sa :: Ss, t => S.flatMap fun
    | .clo i k => match P.arity? (fnOf A i) with
      | some ar => flow i ((prms P (fnOf A i)).drop k) (Sa :: Ss) ++
          if k + (Ss.length + 1) < ar then [(t, .clo i (k + (Ss.length + 1)))]
          else primG P (fnOf A i) i ++ genA P A n (A (.res i)) ((Sa :: Ss).drop (ar - k)) t
      | none => []
    | _ => []

/-- The variables whose tag is known: the discriminants of the alternatives around the code. -/
abbrev Tags := List (FVarId × Nat)

/-- An object in `x` can have the tag `t`. -/
def tagIn (K : Tags) (x : FVarId) (t : Nat) : Bool := K.all fun q => q.1 != x || q.2 == t

/-- The known tags in an alternative. -/
def tagsA (K : Tags) (x : FVarId) : Alt .impure → Tags
  | .ctorAlt i _ _ => (x, i.cidx) :: K
  | _ => K

/-- The demands of the value of a `let` that binds `y`. -/
def genL (P : IProg) (A : Tab) (f : Name) (K : Tags) (y : FVarId) : LetValue .impure → Gen
  | .lit _ => [(.var f y, .num)]
  | .erased => []
  | .ctor ci as _ => [(.var f y, .obj f ci.cidx ci.size (as.toList.map argV))]
  | .oproj i x _ => (A (.var f x)).flatMap fun
    | .obj g t _ as => if tagIn K x t then match as[i]? with
        | some (some z) => toG (.var f y) (A (.var g z))
        | _ => []
      else []
    | _ => []
  | .fap g as _ => callG A (siteOf A f y g) g ++ (flow (siteOf A f y g) (prms P g) (as.toList.map (argS A f)) ++
      primG P g (siteOf A f y g) ++ toG (.var f y) (A (.res (siteOf A f y g))))
  | .pap g as _ => callG A (siteOf A f y g) g ++ (flow (siteOf A f y g) (prms P g) (as.toList.map (argS A f)) ++
      [(.var f y, .clo (siteOf A f y g) as.size)])
  | .fvar h as => genA P A 16 (A (.var f h)) (as.toList.map (argS A f)) (.var f y)
  | _ => badG

/-- The demands of a code of the function `f`. -/
def genC (P : IProg) (A : Tab) (f : Name) : Nat → Tags → Code .impure → Gen
  | n + 1, K, .let d k => genL P A f K d.fvarId d.value ++
      genC P A f n (K.filter fun q => q.1 != d.fvarId) k
  | n + 1, K, .jp d k => (.var f d.fvarId, .jps f (jpParams d)) ::
      (genC P A f n (K.filter fun q => !(jpParams d).contains q.1) d.value ++
        genC P A f n (K.filter fun q => q.1 != d.fvarId) k)
  | _ + 1, _, .jmp j as => (A (.var f j)).flatMap fun
    | .jps g ps => if g = f then flow f ps (as.toList.map (argS A f)) else badG
    | _ => []
  | n + 1, K, .cases cs => cs.alts.toList.flatMap fun a =>
      genC P A f n (tagsA K cs.discr a) a.getCode
  | _ + 1, _, .return x => toG (.res f) (A (.var f x))
  | _, _, _ => badG

/-- The demands of the program. -/
def flowG (P : IProg) (A : Tab) (fuel : Nat) (ds : List (Decl .impure)) : Gen :=
  ds.flatMap fun d => match d.value with
    | .code b => genC P A d.name fuel [] b
    | .extern _ => []

/-- **The check of the table**, with one set for each variable. -/
def flowB (A : Tab) (fuel : Nat) (ds : List (Decl .impure)) : Bool :=
  (A .bad).isEmpty && (flowG (progC ds) (mono A) fuel ds).all fun q => decide (q.2 ∈ mono A q.1)

/-- The demands of the instances of the table. -/
def flowI (P : IProg) (A : Tab) (fuel : Nat) : Gen :=
  (A .insts).flatMap fun
    | .clo i _ => match P.decl? (fnOf A i) with
      | some d => match d.value with
        | .code b => genC P A i fuel [] b
        | .extern _ => []
      | none => []
    | _ => []

/-- **The check of a table with instances**: a variable has one set for each instance of its function. An instance is a
    name; the table says of which function (`Tg.base`), and which instance a call uses (`Tg.site`). So a function that is
    used at two types can have an instance for each. -/
def flowK (A : Tab) (fuel : Nat) (root : Name) (ds : List (Decl .impure)) : Bool :=
  (A .bad).isEmpty && !(A .insts).isEmpty && instB A root && decide (fnOf A root = root) &&
    (flowI (progC ds) A fuel).all fun q => decide (q.2 ∈ A q.1)

/-! ## The meaning of the table -/

/-- The table meets the demands of the code. -/
def COK (P : IProg) (A : Tab) (f : Name) (K : Tags) (b : Code .impure) : Prop :=
  ∃ n, Holds A (genC P A f n K b)

/-- The objects of the environment have the known tags. -/
def KOK (K : Tags) (ρ : List (FVarId × IVal)) : Prop :=
  ∀ q ∈ K, ∀ ci os sc, IEnv.find? ρ q.1 = some (.ctor ci os sc) → ci.cidx = q.2

mutual
/-- The value is one of the set. -/
inductive VOK (P : IProg) (A : Tab) : List It → IVal → Prop
  | erased (S : List It) : VOK P A S .erased
  | str (S : List It) (s : String) : VOK P A S (.str s)
  | num (S : List It) (n : Nat) : It.num ∈ S → VOK P A S (.num n)
  | ctor (S : List It) (ci : CtorInfo) (os : List IVal) (g : Name) (as : List (Option FVarId)) :
      It.obj g ci.cidx ci.size as ∈ S → os.length = as.length →
      (∀ (i : Nat) (o : IVal), os[i]? = some o → as[i]? = some none → o = .erased) →
      (∀ (i : Nat) (o : IVal) (z : FVarId), os[i]? = some o → as[i]? = some (some z) →
        VOK P A (A (.var g z)) o) → VOK P A S (.ctor ci os [])
  | pap (S : List It) (j g : Name) (us : List IVal) (ar : Nat) : It.clo j us.length ∈ S →
      instB A j = true → fnOf A j = g → P.arity? g = some ar → us.length < ar →
      (∀ (i : Nat) (o : IVal) (z : FVarId), us[i]? = some o → (prms P g)[i]? = some z →
        VOK P A (A (.var j z)) o) → VOK P A S (.pap g us)
  | jp (S : List It) (g : Name) (ρ : List (FVarId × IVal)) (ps : List FVarId) (b : Code .impure)
      (K : Tags) : It.jps g ps ∈ S → EOK P A g ρ → KOK K ρ → (∀ q ∈ K, q.1 ∉ ps) → COK P A g K b →
      VOK P A S (.jp ρ ps b)

/-- Each variable of the environment has a value of its set. -/
inductive EOK (P : IProg) (A : Tab) : Name → List (FVarId × IVal) → Prop
  | nil (g : Name) : EOK P A g []
  | cons (g : Name) (y : FVarId) (v : IVal) (ρ : List (FVarId × IVal)) : VOK P A (A (.var g y)) v →
      EOK P A g ρ → EOK P A g ((y, v) :: ρ)
end

/-- The values are in the sets of the parameters. -/
def PsOK (P : IProg) (A : Tab) (g : Name) (ps : List FVarId) (vs : List IVal) : Prop :=
  ∀ (i : Nat) (o : IVal) (z : FVarId), vs[i]? = some o → ps[i]? = some z → VOK P A (A (.var g z)) o

variable {P : IProg} {A : Tab}

theorem Holds.left {G G' : Gen} (h : Holds A (G ++ G')) : Holds A G :=
  fun q hq => h q (List.mem_append_left _ hq)
theorem Holds.right {G G' : Gen} (h : Holds A (G ++ G')) : Holds A G' :=
  fun q hq => h q (List.mem_append_right _ hq)
theorem Holds.flat {α : Type} {l : List α} {F : α → Gen} (h : Holds A (l.flatMap F)) {a : α} (ha : a ∈ l) :
    Holds A (F a) := fun q hq => h q (List.mem_flatMap.2 ⟨a, ha, hq⟩)
theorem Holds.sub {t : Tg} {S : List It} (h : Holds A (toG t S)) : ∀ i ∈ S, i ∈ A t :=
  fun i hi => h (t, i) (List.mem_map.2 ⟨i, hi, rfl⟩)
theorem Holds.bad (hA : A .bad = []) (h : Holds A badG) : False := by
  have := h _ List.mem_cons_self
  simp only [hA] at this; cases this

theorem VOK.mono {S S' : List It} {v : IVal} (h : VOK P A S v) (hs : ∀ i ∈ S, i ∈ S') : VOK P A S' v := by
  cases h with
  | erased => exact .erased _
  | str => exact .str _ _
  | num _ _ h => exact .num _ _ (hs _ h)
  | ctor _ _ _ g as h h1 h2 h3 => exact .ctor _ _ _ g as (hs _ h) h1 h2 h3
  | pap _ j _ _ ar h i1 i2 h1 h2 h3 => exact .pap _ j _ _ ar (hs _ h) i1 i2 h1 h2 h3
  | jp _ g _ _ _ K h h1 h2 h3 h4 => exact .jp _ g _ _ _ K (hs _ h) h1 h2 h3 h4

theorem KOK.cons {K : Tags} {ρ : IEnv} (h : KOK K ρ) (y : FVarId) (v : IVal) :
    KOK (K.filter fun q => q.1 != y) ((y, v) :: ρ) := by
  intro q hq ci os sc hf
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hq
  have hne : (y == q.1) = false := beq_false_of_ne fun e => by simp [e] at h2
  rw [IEnv.find?_cons, hne] at hf
  exact h q h1 ci os sc hf

theorem KOK.params {K : Tags} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, KOK K ρ →
    (∀ q ∈ K, q.1 ∉ ps) → KOK K (bindParams ρ ps vs)
  | [], vs, ρ, h, _ => by simpa [bindParams] using h
  | p :: ps, [], ρ, h, _ => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ, h, hn => by
    rw [Impure.bindParams_cons]
    refine KOK.params (fun q hq ci os sc hf => ?_) fun q hq hm => hn q hq (List.mem_cons_of_mem _ hm)
    have hne : (p == q.1) = false := beq_false_of_ne fun e => hn q hq (by rw [e]; exact List.mem_cons_self)
    rw [IEnv.find?_cons, hne] at hf
    exact h q hq ci os sc hf

theorem KOK.alt {K : Tags} {ρ : IEnv} (h : KOK K ρ) {x : FVarId} {v : IVal} (hx : ρ.find? x = some v)
    {t : Nat} (ht : tagOf v = some t) {l : List (Alt .impure)} {a : Alt .impure}
    (ha : altOf l t = some a) : KOK (tagsA K x a) ρ := by
  cases a with
  | ctorAlt i code =>
    intro q hq ci os sc hf
    rcases List.mem_cons.1 hq with rfl | hq
    · rw [hx] at hf; cases hf; cases ht
      unfold altOf at ha
      rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩
      · have h2 : isTag ci.cidx (.ctorAlt i code _) = true := List.find?_some h1
        exact (beq_iff_eq.1 h2).symm
      · have := List.find?_some h1; cases this
    · exact h q hq ci os sc hf
  | default code => exact h
  | alt _ _ _ h' => cases h'

theorem KOK.tagIn {K : Tags} {ρ : IEnv} (h : KOK K ρ) {x : FVarId} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} (hx : ρ.find? x = some (.ctor ci os sc)) : tagIn K x ci.cidx = true := by
  refine List.all_eq_true.2 fun q hq => ?_
  by_cases hq' : q.1 = x
  · have := h q hq ci os sc (by rw [hq']; exact hx)
    simp [this]
  · simp [hq']

theorem EOK.look {g : Name} : ∀ {ρ : IEnv}, EOK P A g ρ → ∀ {x : FVarId} {v : IVal}, ρ.find? x = some v →
    VOK P A (A (.var g x)) v
  | [], _, _, _, h => by cases h
  | (y, u) :: ρ, h, x, v, hv => by
    cases h with
    | cons _ _ _ _ h1 h2 =>
      rw [IEnv.find?_cons] at hv
      by_cases hy : (y == x) = true
      · simp only [hy, ite_true, Option.some.injEq] at hv
        subst hv; rw [← beq_iff_eq.1 hy]; exact h1
      · simp only [hy] at hv; exact EOK.look h2 hv

theorem EOK.arg {g : Name} {ρ : IEnv} (h : EOK P A g ρ) {a : Arg .impure} {v : IVal}
    (hv : argVal ρ a = .ok v) : VOK P A (argS A g a) v := by
  cases a with
  | erased => simp only [argVal] at hv; cases hv; exact .erased _
  | fvar x => simp only [argVal] at hv; exact h.look (ofOption_ok hv)
  | type => simp only [argVal] at hv; cases hv; exact .erased _

theorem EOK.args {g : Name} {ρ : IEnv} (h : EOK P A g ρ) : ∀ {as : List (Arg .impure)} {vs : List IVal},
    as.mapM (argVal ρ) = .ok vs → ListRel (VOK P A) (as.map (argS A g)) vs
  | [], vs, hv => by simp only [List.mapM_nil] at hv; cases hv; exact .nil
  | a :: as, vs, hv => by
    rw [List.mapM_cons] at hv
    obtain ⟨u, hu, hv⟩ := bind_ok_inv hv
    obtain ⟨us, hus, hv⟩ := bind_ok_inv hv
    cases hv
    exact .cons (h.arg hu) (EOK.args h hus)

theorem psOK_nil {g : Name} {vs : List IVal} : PsOK P A g [] vs := fun i o z _ h => by simp at h

theorem PsOK.cons {g : Name} {p : FVarId} {ps : List FVarId} {v : IVal} {vs : List IVal}
    (h : VOK P A (A (.var g p)) v) (hr : PsOK P A g ps vs) : PsOK P A g (p :: ps) (v :: vs) := by
  intro i o z h1 h2
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2; exact h
  | succ i => exact hr i o z (by simpa using h1) (by simpa using h2)

theorem flow_ok {g : Name} : ∀ {ps : List FVarId} {Ss : List (List It)} {vs : List IVal},
    ListRel (VOK P A) Ss vs → Holds A (flow g ps Ss) → PsOK P A g ps vs
  | [], _, _, _, _ => psOK_nil
  | _ :: _, [], [], .nil, _ => fun i o z h _ => by simp at h
  | p :: ps, S :: Ss, v :: vs, .cons h hr, hh => by
    simp only [flow] at hh
    exact .cons (h.mono hh.left.sub) (flow_ok hr hh.right)

theorem PsOK.app {g : Name} : ∀ {us vs : List IVal} {ps : List FVarId}, PsOK P A g ps us →
    PsOK P A g (ps.drop us.length) vs → PsOK P A g ps (us ++ vs)
  | [], _, _, _, h => by simpa using h
  | u :: us, vs, [], _, _ => psOK_nil
  | u :: us, vs, p :: ps, h, h' => by
    refine PsOK.cons (h 0 u p rfl rfl) (PsOK.app (fun i o z h1 h2 => ?_) (by simpa using h'))
    exact h (i + 1) o z (by simpa using h1) (by simpa using h2)

theorem PsOK.take {g : Name} {ps : List FVarId} {vs : List IVal} (h : PsOK P A g ps vs) (n : Nat) :
    PsOK P A g ps (vs.take n) := by
  intro i o z h1 h2
  refine h i o z ?_ h2
  rw [List.getElem?_take] at h1
  split at h1
  · exact h1
  · cases h1

theorem PsOK.bind {g : Name} : ∀ {ps : List FVarId} {vs : List IVal} {ρ : IEnv}, PsOK P A g ps vs →
    EOK P A g ρ → EOK P A g (bindParams ρ ps vs)
  | [], vs, ρ, _, h => by simpa [bindParams] using h
  | p :: ps, [], ρ, _, h => by simpa [bindParams] using h
  | p :: ps, v :: vs, ρ, hp, h => by
    rw [Impure.bindParams_cons]
    exact PsOK.bind (fun i o z h1 h2 => hp (i + 1) o z (by simpa using h1) (by simpa using h2))
      (.cons g p v ρ (hp 0 v p rfl rfl) h)

theorem listRel_drop {α β : Type} {r : α → β → Prop} : ∀ (n : Nat) {as : List α} {bs : List β},
    ListRel r as bs → ListRel r (as.drop n) (bs.drop n)
  | 0, _, _, h => by simpa using h
  | n + 1, [], [], .nil => by simpa using ListRel.nil
  | n + 1, _ :: _, _ :: _, .cons _ hr => by simpa using listRel_drop n hr

theorem listRel_len {α β : Type} {r : α → β → Prop} : ∀ {as : List α} {bs : List β},
    ListRel r as bs → as.length = bs.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [listRel_len h]

/-! ## The evaluator with sizes returns -/

/-- What the induction says at the fuel `n`. -/
structure FlowN (P : IProg) (A : Tab) (n : Nat) : Prop where
  code : ∀ f K ρ c v, EOK P A f ρ → KOK K ρ → COK P A f K c → evalCode P n ρ c = .ok v →
    VOK P A (A (.res f)) v ∧ ∃ b, evalCodeS P n ρ c = .ok (v, b)
  call : ∀ i g vs v, instB A i = true → fnOf A i = g → PsOK P A i (prms P g) vs → Holds A (primG P g i) →
    callDecl P n g vs = .ok v → VOK P A (A (.res i)) v ∧ ∃ b, callDeclS P n g vs = .ok (v, b)
  app : ∀ k S v Ss vs t w, VOK P A S v → ListRel (VOK P A) Ss vs → Holds A (genA P A k S Ss t) →
    applyVal P n v vs = .ok w → VOK P A (A t) w ∧ ∃ b, applyValS P n v vs = .ok (w, b)

theorem mapM_get {ρ : IEnv} : ∀ {as : List (Arg .impure)} {vs : List IVal}, as.mapM (argVal ρ) = .ok vs →
    vs.length = as.length ∧ ∀ (i : Nat) (o : IVal) (a : Arg .impure), vs[i]? = some o → as[i]? = some a →
      argVal ρ a = .ok o
  | [], vs, h => by
    simp only [List.mapM_nil] at h; cases h
    exact ⟨rfl, fun i o a h => by simp at h⟩
  | a :: as, vs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨u, hu, h⟩ := bind_ok_inv h
    obtain ⟨us, hus, h⟩ := bind_ok_inv h
    cases h
    obtain ⟨h1, h2⟩ := mapM_get hus
    refine ⟨by simp [h1], fun i o a' h3 h4 => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h3 h4
      subst h3 h4; exact hu
    | succ i => exact h2 i o a' (by simpa using h3) (by simpa using h4)

theorem Holds.inst (hA : A .bad = []) {i g : Name} (h : Holds A (callG A i g)) :
    instB A i = true ∧ fnOf A i = g := by
  unfold callG at h
  split at h
  · assumption
  · exact (Holds.bad hA h).elim

/-- The value of a `let`. -/
theorem flow_let {n : Nat} (hA : A .bad = []) (ih : ∀ m, m < n → FlowN P A m) {f : Name} {ρ : IEnv}
    {K : Tags} {y : FVarId} {l : LetValue .impure} {v : IVal} (he : EOK P A f ρ) (hk : KOK K ρ)
    (hg : Holds A (genL P A f K y l))
    (hv : evalLet P n ρ l = .ok v) :
    VOK P A (A (.var f y)) v ∧ ∃ b, evalLetS P n ρ l = .ok (v, b) := by
  cases n with
  | zero => simp [evalLet] at hv
  | succ n =>
  have ihm := ih n (Nat.lt_succ_self n)
  cases l with
  | lit l =>
    simp only [evalLet] at hv; cases hv
    refine ⟨?_, _, by simp only [evalLetS]; rfl⟩
    have h := hg _ List.mem_cons_self
    cases l <;> first | exact .num _ _ h | exact .str _ _
  | erased =>
    simp only [evalLet] at hv; cases hv
    exact ⟨.erased _, _, by simp only [evalLetS]; rfl⟩
  | ctor ci as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    split at hv
    · rename_i hl
      cases hv
      obtain ⟨h1, h2⟩ := mapM_get hvs
      refine ⟨.ctor _ ci vs f (as.toList.map argV) (hg _ List.mem_cons_self) (by simp [h1])
        (fun i o h3 h4 => ?_) (fun i o z h3 h4 => ?_), _, by simp only [evalLetS, hvs, bind, Res.bind, hl, ite_true]; rfl⟩
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => simp only [argVal] at h7; cases h7; rfl
        | fvar x => cases h6
        | type => simp only [argVal] at h7; cases h7; rfl
      · rw [List.getElem?_map] at h4
        obtain ⟨a, h5, h6⟩ := Option.map_eq_some_iff.1 h4
        have h7 := h2 i o a h3 h5
        cases a with
        | erased => cases h6
        | fvar x => cases h6; simp only [argVal] at h7; exact he.look (ofOption_ok h7)
        | type => cases h6
    · cases hv
  | oproj i x =>
    simp only [evalLet] at hv
    split at hv
    · rename_i ci os sc hx
      have hi := ofOption_ok hv
      refine ⟨?_, _, by simp only [evalLetS, hx, hi]; rfl⟩
      have h1 := he.look hx
      cases h1 with
      | ctor _ _ _ g as h2 h3 h4 h5 =>
        have h6 := Holds.flat hg h2
        simp only [hk.tagIn hx, ite_true] at h6
        have h7 : i < as.length := by rw [← h3]; exact (List.getElem?_eq_some_iff.1 hi).1
        have h8 := List.getElem?_eq_getElem h7
        cases h9 : as[i] with
        | none => rw [h9] at h8; rw [h4 i v hi h8]; exact .erased _
        | some z =>
          rw [h9] at h8
          simp only [h8] at h6
          exact (h5 i v z hi h8).mono h6.sub
    · cases hv
  | fap g as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    simp only [genL] at hg
    obtain ⟨i1, i2⟩ := hg.left.inst hA
    replace hg := hg.right
    obtain ⟨h1, b, h2⟩ := ihm.call _ g vs v i1 i2 (flow_ok (he.args hvs) hg.left.left) hg.left.right hv
    exact ⟨h1.mono hg.right.sub, _, by simp only [evalLetS, hvs, bind, Res.bind, h2]; rfl⟩
  | pap g as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    simp only [genL] at hg
    obtain ⟨i1, i2⟩ := hg.left.inst hA
    replace hg := hg.right
    split at hv
    · rename_i ar har
      split at hv
      · rename_i hl
        cases hv
        have hlen : vs.length = as.size := by rw [(mapM_get hvs).1, Array.length_toList]
        exact ⟨.pap _ _ g vs ar (by rw [hlen]; exact hg.right _ List.mem_cons_self) i1 i2 har hl
          (flow_ok (he.args hvs) hg.left), _,
          by simp only [evalLetS, hvs, bind, Res.bind, har, hl, ite_true]; rfl⟩
      · cases hv
    · cases hv
  | fvar h as =>
    simp only [evalLet] at hv
    obtain ⟨vs, hvs, hv⟩ := bind_ok_inv hv
    split at hv
    · rename_i u hu
      obtain ⟨h1, b, h2⟩ := ihm.app 16 _ u _ vs _ v (he.look hu) (he.args hvs) hg hv
      exact ⟨h1, _, by simp only [evalLetS, hvs, bind, Res.bind, hu, h2]; rfl⟩
    · cases hv
  | _ => exact (Holds.bad hA hg).elim

/-- **The values of a run are in the table**, and the run is one of the evaluator with a budget. -/
theorem flowN (hA : A .bad = []) (hpr : PrimNum P)
    (hG : ∀ i d b, instB A i = true → P.decl? (fnOf A i) = some d → d.value = .code b → COK P A i [] b) :
    ∀ n, FlowN P A n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
  cases n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n =>
    have ihn := ih n (Nat.lt_succ_self n)
    refine ⟨?_, ?_, ?_⟩
    · intro f K ρ c v he hk ⟨m, hm⟩ hev
      cases m with
      | zero => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
      | succ m =>
      cases c with
      | «let» d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨u, hu, hev⟩ := bind_ok_inv hev
        obtain ⟨h1, b, h2⟩ := flow_let hA (fun j hj => ih j (by omega)) he hk hm.left hu
        obtain ⟨h3, b', h4⟩ := ihn.code f _ _ k v (.cons f d.fvarId u ρ h1 he) (hk.cons d.fvarId u)
          ⟨m, hm.right⟩ hev
        exact ⟨h3, _, by simp only [evalCodeS, h2, bind, Res.bind, h4]; rfl⟩
      | jp d k =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        have h0 := hm _ List.mem_cons_self
        have h1 : Holds A (genC P A f m (K.filter fun q => !(jpParams d).contains q.1) d.value ++
            genC P A f m (K.filter fun q => q.1 != d.fvarId) k) :=
          fun q hq => hm q (List.mem_cons_of_mem _ hq)
        obtain ⟨h3, b', h4⟩ := ihn.code f _ _ k v
          (.cons f d.fvarId _ ρ (.jp _ f ρ (jpParams d) d.value _ h0 he
            (fun q hq => hk q (List.mem_filter.1 hq).1)
            (fun q hq => by simpa using (List.mem_filter.1 hq).2) ⟨m, h1.left⟩) he)
          (hk.cons d.fvarId _) ⟨m, h1.right⟩ hev
        exact ⟨h3, _, by simp only [evalCodeS]; exact h4⟩
      | jmp j as =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        obtain ⟨vs, hvs, hev⟩ := bind_ok_inv hev
        split at hev
        · rename_i ρ' ps b hj
          split at hev
          · rename_i hl
            have h1 := he.look hj
            cases h1 with
            | jp _ g _ _ _ K' h2 h3 hk' hn h4 =>
              have h5 := Holds.flat hm h2
              by_cases hgf : g = f
              · subst hgf
                simp only [ite_true] at h5
                obtain ⟨h6, b', h7⟩ := ihn.code g _ _ b v ((flow_ok (he.args hvs) h5).bind h3)
                  (hk'.params hn) h4 hev
                exact ⟨h6, _, by simp only [evalCodeS, hvs, bind, Res.bind, hj, hl, ite_true, h7]; rfl⟩
              · simp only [hgf, ite_false] at h5
                exact (Holds.bad hA h5).elim
          · cases hev
        · cases hev
      | cases cs =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        split at hev
        · rename_i t ht
          obtain ⟨u, hu, ht'⟩ := Option.bind_eq_some_iff.1 ht
          rw [altOf_code] at hev
          cases ha : altOf cs.alts.toList t with
          | none => rw [ha] at hev; cases hev
          | some a =>
            rw [ha] at hev
            have hmem : a ∈ cs.alts.toList := by
              unfold altOf at ha
              rcases Option.or_eq_some_iff.1 ha with h1 | ⟨-, h1⟩ <;> exact List.mem_of_find?_eq_some h1
            have h1 := Holds.flat hm hmem
            obtain ⟨h3, b', h4⟩ := ihn.code f _ ρ a.getCode v he (hk.alt hu ht' ha) ⟨m, h1⟩ hev
            exact ⟨h3, _, by
              simp only [evalCodeS, hu, ht', Option.bind_some, ha, h4, bind, Res.bind]; rfl⟩
        · cases hev
      | «return» x =>
        simp only [genC] at hm
        simp only [evalCode] at hev
        have hx := ofOption_ok hev
        exact ⟨(he.look hx).mono hm.sub, _, by simp only [evalCodeS, hx]; rfl⟩
      | _ => exact (Holds.bad hA (by simpa only [genC] using hm)).elim
    · intro i g vs v i1 i2 hps hpg hev
      simp only [callDecl] at hev
      split at hev
      · rename_i d hd
        split at hev
        · rename_i b hb
          split at hev
          · rename_i hl
            have hp : prms P g = declParams d := by simp only [prms, hd]
            rw [hp] at hps
            obtain ⟨h1, b', h2⟩ := ihn.code i [] _ b v (hps.bind (.nil i))
              (fun q hq => by cases hq) (hG i d b i1 (by rw [i2]; exact hd) hb) hev
            exact ⟨h1, b', by simp only [callDeclS, hd, hb, hl, ite_true]; exact h2⟩
          · cases hev
        · cases hev
      · rename_i hd
        split at hev
        · rename_i ar q hp
          split at hev
          · rename_i hl
            have hq := ofOption_ok hev
            obtain ⟨-, m, rfl⟩ := hpr g ar q hp vs v hq
            refine ⟨.num _ _ (hpg _ (by simp only [primG, hd]; exact List.mem_cons_self)), 0, ?_⟩
            simp only [callDeclS, hd, hp, hl, ite_true, hq]
          · cases hev
        · cases hev
    · intro k S v Ss vs t w hv hrel hg hev
      cases hrel with
      | nil =>
        simp only [applyVal] at hev; cases hev
        have hg' : Holds A (toG t S) := by cases k <;> simpa only [genA] using hg
        exact ⟨hv.mono hg'.sub, _, by simp only [applyValS]; rfl⟩
      | cons h1 hr =>
        rename_i Sa u Ss us
        cases k with
        | zero => exact (Holds.bad hA (by simpa only [genA] using hg)).elim
        | succ k =>
        cases hv with
        | pap _ j g ps ar hc i1 i2 har hlt hps =>
          simp only [genA] at hg
          have h2 := Holds.flat hg hc
          simp only [i2, har] at h2
          have hrel : ListRel (VOK P A) (Sa :: Ss) (u :: us) := .cons h1 hr
          have hall : PsOK P A j (prms P g) (ps ++ u :: us) := PsOK.app hps (flow_ok hrel h2.left)
          have hlen : (ps ++ u :: us).length = ps.length + (Ss.length + 1) := by
            simp [listRel_len hr]
          simp only [applyVal, har] at hev
          split at hev
          · rename_i hl
            cases hev
            rw [hlen] at hl
            have h3 := h2.right
            rw [ite_eq_left hl] at h3
            refine ⟨.pap _ j g _ ar (by rw [hlen]; exact h3 _ List.mem_cons_self) i1 i2 har (by rw [hlen]; exact hl)
              hall, _, by simp only [applyValS, har, hlen, hl, ite_true]; rfl⟩
          · rename_i hl
            obtain ⟨r, hr', hev⟩ := bind_ok_inv hev
            have hl' := hl
            rw [hlen] at hl'
            have h3 := h2.right
            rw [ite_eq_right hl'] at h3
            obtain ⟨h4, b, h5⟩ := ihn.call j g _ r i1 i2 (hall.take ar) h3.left hr'
            have hdrop : (ps ++ u :: us).drop ar = (u :: us).drop (ar - ps.length) := by
              rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
            have h6 := listRel_drop (ar - ps.length) hrel
            rw [← hdrop] at h6
            obtain ⟨h7, b', h8⟩ := ihn.app k _ r _ _ t w h4 h6 h3.right hev
            exact ⟨h7, _, by simp only [applyValS, har, hl, ite_false, bind, Res.bind, h5, h8]; rfl⟩
        | _ => simp [applyVal] at hev

/-- A declared function has no demand of a builtin. -/
theorem primG_root {ds : List (Decl .impure)} {root i : Name} (hroot : root ∈ ds.map (·.name)) :
    Holds A (primG (progC ds) root i) := by
  intro q hq
  unfold primG at hq
  split at hq
  · cases hq
  · rename_i hn
    obtain ⟨d, hd, he⟩ := List.mem_map.1 hroot
    exact absurd he (by simpa using List.find?_eq_none.1 hn d hd)

/-- **The sizes agree in a program that passes the check**: every result of the evaluator is a result
    of the evaluator with sizes. -/
theorem sizes_of_flow {ds : List (Decl .impure)} {fuel : Nat} (h : flowB A fuel ds = true) {n : Nat}
    {root : Name} (hroot : root ∈ ds.map (·.name)) {v : IVal}
    (hev : callDecl (progC ds) n root [] = .ok v) :
    ∃ b, callDeclS (progC ds) n root [] = .ok (v, b) := by
  simp only [flowB, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hA, h⟩ := h
  have hG : ∀ g d b, instB (mono A) g = true → (progC ds).decl? (fnOf (mono A) g) = some d →
      d.value = .code b → COK (progC ds) (mono A) g [] b := by
    intro g d b _ hd hb
    obtain ⟨hm, hn⟩ := IProg.ofDecls_decl hd
    refine ⟨fuel, fun q hq => h q (List.mem_flatMap.2 ⟨d, hm, ?_⟩)⟩
    rw [hb, hn]; exact hq
  exact ((flowN (A := mono A) hA (primNum_progC ds) hG n).call root root [] v rfl rfl
    (fun i o z h _ => by simp at h) (primG_root hroot) hev).2

/-- **The same with instances.** -/
theorem sizes_of_flowK {ds : List (Decl .impure)} {fuel : Nat} {root : Name} (h : flowK A fuel root ds = true)
    {n : Nat} (hroot : root ∈ ds.map (·.name)) {v : IVal} (hev : callDecl (progC ds) n root [] = .ok v) :
    ∃ b, callDeclS (progC ds) n root [] = .ok (v, b) := by
  simp only [flowK, Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hA, hI⟩, h1⟩, h2⟩, h⟩ := h
  have hG : ∀ i d b, instB A i = true → (progC ds).decl? (fnOf A i) = some d → d.value = .code b →
      COK (progC ds) A i [] b := by
    intro i d b hi hd hb
    have hm : It.clo i 0 ∈ A .insts := by
      rcases Bool.or_eq_true_iff.1 hi with h | h
      · rw [h] at hI; cases hI
      · exact of_decide_eq_true h
    refine ⟨fuel, fun q hq => h q (List.mem_flatMap.2 ⟨_, hm, ?_⟩)⟩
    simp only [hd, hb]; exact hq
  exact ((flowN hA (primNum_progC ds) hG n).call root root [] v h1 h2
    (fun i o z h _ => by simp at h) (primG_root hroot) hev).2

/-! ## The table -/

/-- A table as a list. -/
def tabOf (l : List (Tg × List It)) : Tab := fun t => (l.lookup t).getD []

/-- One round: the demands `G` that are not met are added. -/
def step (G : Tab → Gen) (m : Std.HashMap Tg (List It)) : Std.HashMap Tg (List It) × Bool :=
  (G (fun t => m.getD t [])).foldl (fun (r : Std.HashMap Tg (List It) × Bool) q =>
    let S := r.1.getD q.1 []
    if decide (q.2 ∈ S) || q.1 = .bad then r else (r.1.insert q.1 (q.2 :: S), true)) (m, false)

/-- The rounds, at most `n`. -/
def rounds (G : Tab → Gen) : Nat → Std.HashMap Tg (List It) → Std.HashMap Tg (List It)
  | 0, m => m
  | n + 1, m => let r := step G m; if r.2 then rounds G n r.1 else r.1

/-- The table without instances, from the map `m`. -/
def solve (P : IProg) (fuel : Nat) (ds : List (Decl .impure)) (n : Nat) (m : Std.HashMap Tg (List It)) :
    Std.HashMap Tg (List It) := rounds (fun A => flowG P A fuel ds) n m

/-- The table of a map. The map is an argument, so that compiled code computes it once and not at each
    lookup. -/
def tabM (m : Std.HashMap Tg (List It)) : Tab := fun t => m.getD t []

/-! ### The instances

A call within a group of functions that call each other stays in the context of the caller; every other call has a context
of its own. There are finitely many contexts; `lim` bounds their number, and after that a call uses the instance that has the
name of the function. Nothing of this needs a proof: `flowK` checks the table. -/

/-- The calls of a code: the bound variable and the function. -/
def callsC : Nat → Code .impure → List (FVarId × Name)
  | n + 1, .let d k => (match d.value with
      | .fap g _ _ => [(d.fvarId, g)]
      | .pap g _ _ => [(d.fvarId, g)]
      | _ => []) ++ callsC n k
  | n + 1, .jp d k => callsC n d.value ++ callsC n k
  | n + 1, .cases cs => cs.alts.toList.flatMap fun a => callsC n a.getCode
  | _, _ => []

/-- The calls of each declared function. -/
def callsM (fuel : Nat) (ds : List (Decl .impure)) : Std.HashMap Name (List (FVarId × Name)) :=
  ds.foldl (fun m d => match d.value with
    | .code b => m.insert d.name (callsC fuel b)
    | .extern _ => m) {}

/-- The functions that the functions `w` reach. -/
def reach (m : Std.HashMap Name (List (FVarId × Name))) : Nat → List Name → Std.HashSet Name → Std.HashSet Name
  | 0, _, s => s
  | _, [], s => s
  | n + 1, g :: w, s => if s.contains g then reach m n w s
      else reach m n ((m.getD g []).map (·.2) ++ w) (s.insert g)

/-- The state of the search: the contexts so far, the entries of the table. -/
structure InstS where
  next : Nat := 1
  seen : Std.HashSet Name := {}
  tab : Std.HashMap Tg (List It) := {}

/-- The instance of `g` in the context `c`. The context 0 has the functions themselves. -/
def instN (g : Name) (c : Nat) : Name := if c = 0 then g else .num (.str g "@") c

/-- The instances from the work list `w` of functions with their contexts. -/
def instsW (m : Std.HashMap Name (List (FVarId × Name))) (rs : Std.HashMap Name (Std.HashSet Name)) (lim : Nat) :
    Nat → List (Name × Nat) → InstS → InstS
  | 0, _, s => s
  | _, [], s => s
  | n + 1, (g, c) :: w, s =>
    let i := instN g c
    if s.seen.contains i then instsW m rs lim n w s else
    let s := { s with
      seen := s.seen.insert i
      tab := (s.tab.insert (.base i) [.clo g 0]).insert .insts (.clo i 0 :: s.tab.getD .insts []) }
    let (w', s) := (m.getD g []).foldl (fun (r : List (Name × Nat) × InstS) q =>
      let (c', s) := if !(m.contains q.2) then (0, r.2)
        else if (rs.getD q.2 {}).contains g then (c, r.2)
        else if r.2.next < lim then (r.2.next, { r.2 with next := r.2.next + 1 })
        else (0, r.2)
      ((q.2, c') :: r.1, { s with tab := s.tab.insert (.site i q.1) [.clo (instN q.2 c') 0] })) ([], s)
    instsW m rs lim n (w' ++ w) s

/-- The table with instances, from the function `root`. -/
def solveK (P : IProg) (fuel : Nat) (root : Name) (ds : List (Decl .impure)) (n : Nat) : Std.HashMap Tg (List It) :=
  let m := callsM fuel ds
  let rs := ds.foldl (fun (r : Std.HashMap Name (Std.HashSet Name)) d => r.insert d.name (reach m 1000000 [d.name] {})) {}
  rounds (fun A => flowI P A fuel) n (instsW m rs 4000 1000000 [(root, 0)] {}).tab

/-- The table for a program: without instances if that one passes, else with instances. -/
def tabS (fuel rounds : Nat) (root : Name) (ds : List (Decl .impure)) : Std.HashMap Tg (List It) :=
  let m := solve (progC ds) fuel ds rounds {}
  if flowB (tabM m) fuel ds then m else solveK (progC ds) fuel root ds rounds

/-- **The computed check that the sizes agree.** -/
def sizeB (fuel rounds : Nat) (ds : List (Decl .impure)) : Bool :=
  flowB (tabM (solve (progC ds) fuel ds rounds {})) fuel ds

theorem sizeB_sound {ds : List (Decl .impure)} {fuel rounds : Nat} (h : sizeB fuel rounds ds = true)
    {n : Nat} {root : Name} (hroot : root ∈ ds.map (·.name)) {v : IVal}
    (hev : callDecl (progC ds) n root [] = .ok v) :
    ∃ b, callDeclS (progC ds) n root [] = .ok (v, b) := sizes_of_flow h hroot hev

end PureVeir.Proof.RcRlink
