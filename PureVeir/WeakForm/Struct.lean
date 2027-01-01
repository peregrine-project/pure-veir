module

public import Init

/-!
# Application structures with worlds

`AppStr`, `AppMor`, `RunStr`, `RunMor` are the definitions of `Asm/AppStr.lean`, `Asm/Assembly.lean` and
`Asm/WeakForm.lean` of the repository `lean-to-lambdabox`, repeated here so that the passes of this tree can be instances.

Below λpure a value has a meaning only in a memory, and an application changes the memory. For such a target:

* `KStr`: worlds with an order, values, and application as a predicate transformer. `app w B f a Q` says: each run of `f` on
  `a` from the world `w`, with the cost `B`, that succeeds ends in a world and a value with `Q`. A run may fail, so this is
  partial correctness; whether a run returns is not stated.
* `KMor A K`: a relation between source values and target values at a world. It is kept in later worlds, and it is
  compatible with application. `cost` says which cost a source application needs; an instance without costs ignores it.
* `KRunMor P K`: the same with a main program.
* `RunMor.compK`: a pass between application structures, then a pass to worlds.
* `KRunMor.realises`, `KMor.realises_app`: a source program that realises something compiles to a program each of whose results
  realises it, and a result of function type can be applied, in each later world, to each realizer of an argument.
-/

@[expose] public section

namespace PureVeir.WeakForm

universe u v w

/-- An application structure: values and a partial application, as a result relation. -/
structure AppStr where
  V : Type u
  /-- `app f a v`: `f` applied to `a` returns `v`. -/
  app : V → V → V → Prop

/-- Application is deterministic. -/
def AppStr.Det (A : AppStr.{u}) : Prop := ∀ {f a v v' : A.V}, A.app f a v → A.app f a v' → v = v'

/-- An applicative morphism. -/
structure AppMor (A : AppStr.{u}) (B : AppStr.{v}) where
  γ : A.V → B.V → Prop
  compat : ∀ {f f' a a' r}, γ f f' → γ a a' → A.app f a r → ∃ r', B.app f' a' r' ∧ γ r r'

/-- Each result of the target on related values is related to a result of the source. -/
def AppMor.Reflects {A : AppStr.{u}} {B : AppStr.{v}} (m : AppMor A B) : Prop :=
  ∀ {f f' a a' r'}, m.γ f f' → m.γ a a' → B.app f' a' r' → ∃ r, A.app f a r ∧ m.γ r r'

def AppMor.comp {A : AppStr.{u}} {B : AppStr.{v}} {C : AppStr.{w}} (m : AppMor A B) (n : AppMor B C) : AppMor A C where
  γ a c := ∃ b, m.γ a b ∧ n.γ b c
  compat := by
    rintro f f'' a a'' r ⟨f', hf, hf'⟩ ⟨a', ha, ha'⟩ h
    obtain ⟨r', h', hr⟩ := m.compat hf ha h
    obtain ⟨r'', h'', hr'⟩ := n.compat hf' ha' h'
    exact ⟨r'', h'', r', hr, hr'⟩

/-- An application structure with a program, given by the results of its main term. -/
structure RunStr where
  str : AppStr.{u}
  Res : str.V → Prop

/-- A pass in the weak form. -/
structure RunMor (P : RunStr.{u}) (Q : RunStr.{v}) extends AppMor P.str Q.str where
  run : ∀ {f}, P.Res f → ∃ w, Q.Res w ∧ γ f w

/-- No pass. -/
def RunMor.refl (P : RunStr.{u}) : RunMor P P where
  γ := Eq
  compat := by rintro f _ a _ r rfl rfl h; exact ⟨r, h, rfl⟩
  run := fun h => ⟨_, h, rfl⟩

/-! ## Targets with worlds -/

/-- Worlds, values, and application as a predicate transformer on the runs that succeed. -/
structure KStr where
  W : Type u
  V : Type v
  /-- `le w w'`: `w'` is later than `w`. -/
  le : W → W → Prop
  refl : ∀ w, le w w
  trans : ∀ {w w' w''}, le w w' → le w' w'' → le w w''
  /-- `app w B f a Q`: each run of `f` on `a` from `w` with the cost `B` that succeeds ends in `Q`. -/
  app : W → Nat → V → V → (W → V → Prop) → Prop
  mono : ∀ {w B f a} {Q Q' : W → V → Prop}, (∀ w' r, Q w' r → Q' w' r) → app w B f a Q → app w B f a Q'

/-- **An applicative morphism to a structure with worlds.** -/
structure KMor (A : AppStr.{u}) (K : KStr.{v, w}) where
  /-- `γ w a b`: at the world `w`, `b` represents `a`. -/
  γ : K.W → A.V → K.V → Prop
  /-- A representation is kept in later worlds. -/
  later : ∀ {w w' a b}, K.le w w' → γ w a b → γ w' a b
  /-- `cost f a B`: the source application of `f` to `a` needs the cost `B`. -/
  cost : A.V → A.V → Nat → Prop
  compat : ∀ {w f f' a a' r}, γ w f f' → γ w a a' → A.app f a r →
    ∃ B, cost f a B ∧ K.app w B f' a' fun w' r' => K.le w w' ∧ γ w' r r'

/-- A structure with worlds and a main program. -/
structure KRun where
  str : KStr.{v, w}
  /-- `main w B Q`: each run of the program from `w` with the cost `B` that succeeds ends in `Q`. -/
  main : str.W → Nat → (str.W → str.V → Prop) → Prop
  mono : ∀ {w B} {Q Q' : str.W → str.V → Prop}, (∀ w' r, Q w' r → Q' w' r) → main w B Q → main w B Q'

/-- **A pass in the weak form to a target with a memory.** -/
structure KRunMor (P : RunStr.{u}) (K : KRun.{v, w}) extends KMor P.str K.str where
  costMain : P.str.V → Nat → Prop
  run : ∀ {f}, P.Res f → ∀ w, ∃ B, costMain f B ∧ K.main w B fun w' r => K.str.le w w' ∧ γ w' f r

/-- A morphism of application structures, then one to worlds. -/
def AppMor.compK {A : AppStr.{u}} {B : AppStr.{u}} {K : KStr.{v, w}} (m : AppMor A B) (n : KMor B K) : KMor A K where
  γ w a c := ∃ b, m.γ a b ∧ n.γ w b c
  later := fun h ⟨b, h1, h2⟩ => ⟨b, h1, n.later h h2⟩
  cost f a c := ∃ f₁ a₁, m.γ f f₁ ∧ m.γ a a₁ ∧ n.cost f₁ a₁ c
  compat := by
    rintro w f f'' a a'' r ⟨f', hf, hf'⟩ ⟨a', ha, ha'⟩ h
    obtain ⟨r', h', hr⟩ := m.compat hf ha h
    obtain ⟨c, hc, hk⟩ := n.compat hf' ha' h'
    exact ⟨c, ⟨f', a', hf, ha, hc⟩, K.mono (fun w' r'' ⟨h1, h2⟩ => ⟨h1, r', hr, h2⟩) hk⟩

/-- **Composition of passes**: down to λpure, then to a target with a memory. -/
def RunMor.compK {P : RunStr.{u}} {Q : RunStr.{u}} {K : KRun.{v, w}} (m : RunMor P Q) (n : KRunMor Q K) : KRunMor P K where
  toKMor := m.toAppMor.compK n.toKMor
  costMain f c := ∃ f₁, m.γ f f₁ ∧ n.costMain f₁ c
  run := by
    intro f hf w
    obtain ⟨g, hg, hγ⟩ := m.run hf
    obtain ⟨c, hc, hk⟩ := n.run hg w
    exact ⟨c, ⟨g, hγ, hc⟩, K.mono (fun w' r ⟨h1, h2⟩ => ⟨h1, g, hγ, h2⟩) hk⟩

/-! ## Realizers in the target -/

/-- The source value `f` maps realizers of `X` to realizers of `Y`. -/
def Arrow (A : AppStr.{u}) (X Y : A.V → Prop) (f : A.V) : Prop := ∀ a, X a → ∃ r, A.app f a r ∧ Y r

/-- At the world `w`, the target value `r` represents a source value with `X`. -/
def KMor.Realises {A : AppStr.{u}} {K : KStr.{v, w}} (m : KMor A K) (X : A.V → Prop) (w : K.W) (r : K.V) : Prop :=
  ∃ f, X f ∧ m.γ w f r

theorem KMor.Realises.later {A : AppStr.{u}} {K : KStr.{v, w}} {m : KMor A K} {X : A.V → Prop} {w w' : K.W} {r : K.V}
    (h : m.Realises X w r) (hw : K.le w w') : m.Realises X w' r :=
  let ⟨f, h1, h2⟩ := h
  ⟨f, h1, m.later hw h2⟩

/-- **Application**: a target realizer `g` of a function can be applied to each target realizer `a` of an argument at the same
    world; each run that succeeds gives a realizer of the result. A realizer from an earlier world is one at this world
    (`KMor.Realises.later`). The cost `B` is that of the source application of `f` to `b`, which `g` and `a` represent. Without this
    clause the conclusion would hold for each `g` and `a` of a structure where no world has the cost `B`. -/
theorem KMor.realises_app {A : AppStr.{u}} {K : KStr.{v, w}} (m : KMor A K) {X Y : A.V → Prop} {w : K.W} {g a : K.V}
    (hg : m.Realises (Arrow A X Y) w g) (ha : m.Realises X w a) :
    ∃ f b B, Arrow A X Y f ∧ X b ∧ m.γ w f g ∧ m.γ w b a ∧ m.cost f b B ∧
      K.app w B g a fun w' r => K.le w w' ∧ m.Realises Y w' r := by
  obtain ⟨f, hf, hγ⟩ := hg
  obtain ⟨b, hb, hγ'⟩ := ha
  obtain ⟨r, hr, hY⟩ := hf b hb
  obtain ⟨c, hc, hk⟩ := m.compat hγ hγ' hr
  exact ⟨f, b, c, hf, hb, hγ, hγ', hc, K.mono (fun w' r' ⟨h1, h2⟩ => ⟨h1, r, hY, h2⟩) hk⟩

/-- **The weak form for a pass to a target with a memory**: if the source program returns a realizer, each result of the
    target program is a realizer. -/
theorem KRunMor.realises {P : RunStr.{u}} {K : KRun.{v, w}} (m : KRunMor P K) {X : P.str.V → Prop} {f : P.str.V}
    (hf : P.Res f) (hX : X f) (w : K.str.W) :
    ∃ B, m.costMain f B ∧ K.main w B fun w' r => K.str.le w w' ∧ m.toKMor.Realises X w' r := by
  obtain ⟨c, hc, hk⟩ := m.run hf w
  exact ⟨c, hc, K.mono (fun w' r ⟨h1, h2⟩ => ⟨h1, f, hX, h2⟩) hk⟩

end PureVeir.WeakForm
