module

public import PureVeir.Proof.ArrFront.Phi
public import PureVeir.Compiler.ArrMain
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The operations on byte arrays respect relations

`bytSem dec enc` are the operations on byte arrays for values that `dec` reads and `enc` makes. They look at a value only
as a number or through `dec`. **`bytSem_rel`**: so on related arguments they return related results, for every relation
under which a number is related to itself only and `dec` gives the same bytes. The passes and the programs over opaque
values use this one lemma.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.ArrF

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- A relation of the values of `dec`, `enc` to those of `dec'`, `enc'`. -/
structure RelB (dec dec' : IVal → Option (List Nat)) (enc enc' : List Nat → IVal) (R : IVal → IVal → Prop) : Prop where
  num : ∀ {n : Nat} {v : IVal}, R (.num n) v → v = .num n
  numI : ∀ n : Nat, R (.num n) (.num n)
  dec : ∀ {v v' : IVal} {bs : List Nat}, R v v' → dec v = some bs → dec' v' = some bs
  enc : ∀ bs : List Nat, R (enc bs) (enc' bs)

variable {dec dec' : IVal → Option (List Nat)} {enc enc' : List Nat → IVal} {R : IVal → IVal → Prop}

/-- **An operation on byte arrays on related arguments** returns related results. -/
theorem bytSem_rel (hR : RelB dec dec' enc enc' R) {f : Name} {ar : Nat} {g : List IVal → Option IVal}
    (h : bytSem dec enc f = some (ar, g)) : ∃ g', bytSem dec' enc' f = some (ar, g') ∧
      ∀ {vs vs' : List IVal} {w : IVal}, ListRel R vs vs' → g vs = some w → ∃ w', g' vs' = some w' ∧ R w w' := by
  unfold bytSem at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, fun {vs vs' w} hv hw => ?_⟩
    simp only at hw ⊢
    split at hw <;> first | (cases hw; done) | skip
  -- `size`
  · cases hv with | cons h1 hv => cases hv with | nil =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, Option.map_some], hR.numI _⟩
  -- `get!`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    cases hR.num h2
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, Option.map_some], hR.numI _⟩
  -- `set!`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    cases hR.num h2
    cases hR.num h3
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, Option.map_some], hR.enc _⟩
  -- `push`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    cases hR.num h2
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, Option.map_some], hR.enc _⟩
  -- `emptyWithCapacity`
  · cases hv with | cons h1 hv => cases hv with | nil =>
    cases hR.num h1
    cases hw
    exact ⟨_, rfl, hR.enc _⟩
  -- `append`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, hR.dec h2 hy, Option.bind_some, Option.map_some], hR.enc _⟩
  -- `extract`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    cases hR.num h2
    cases hR.num h3
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, Option.map_some], hR.enc _⟩
  -- `decEq`
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hw
    exact ⟨_, by simp only [hR.dec h1 hx, hR.dec h2 hy, Option.bind_some, Option.map_some]; rfl, hR.numI _⟩

/-- The operations that return a byte array; the others return a number. -/
def bytRes (f : Name) : Bool :=
  f == ``ByteArray.set! || f == ``ByteArray.push || f == ``ByteArray.emptyWithCapacity || f == ``ByteArray.append ||
    f == ``ByteArray.extract

/-- **The shape of a result.** -/
theorem bytSem_shape {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : bytSem dec enc f = some (ar, g))
    {vs : List IVal} {w : IVal} (hw : g vs = some w) :
    vs.length = ar ∧ if bytRes f then ∃ bs, w = enc bs else ∃ n, w = .num n := by
  unfold bytSem at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only at hw
    split at hw <;> first | (cases hw; done) | skip
    refine ⟨rfl, ?_⟩
  all_goals simp only [bytRes, beq_iff_eq, Bool.or_eq_true, Name.str.injEq, String.reduceEq, and_false, or_false,
    or_true, ite_true, ite_false, or_self]
  all_goals first
    | (cases hw; exact ⟨_, rfl⟩)
    | (obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw; exact ⟨_, rfl⟩)
    | (obtain ⟨x, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
       obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hw
       exact ⟨_, rfl⟩)

/-- Each name of `bytNames` has a meaning, with as many parameters for all `dec` and `enc`. -/
theorem bytSem_names {f : Name} (h : f ∈ bytNames) : ∃ ar g, bytSem dec enc f = some (ar, g) := by
  simp only [bytNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, rfl⟩

theorem bytCalls_names : ∀ e ∈ bytCalls, e.name ∈ bytNames := by simp [bytCalls, bytNames]

/-- The number of parameters of an operation on byte arrays. -/
theorem bytCalls_arity : ∀ e ∈ bytCalls,
    ∀ {ar : Nat} {g : List IVal → Option IVal}, bytSem dec enc e.name = some (ar, g) → ar = e.ps.length := by
  intro e he ar g h
  simp only [bytCalls, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases h <;> rfl

/-- An operation on byte arrays is this builtin of λpure. -/
theorem impurePrims_byt {f : Name} (h : f ∈ bytNames) : impurePrims false f = bytSem bytesOfI? bytesI f := by
  simp only [bytNames, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem primRes_byt {f : Name} (h : f ∈ bytNames) {ar : Nat} {g : List IVal → Option IVal}
    (hs : bytSem bytesOfI? bytesI f = some (ar, g)) {vs : List IVal} {w : IVal} : primRes f vs = some w ↔ g vs = some w := by
  simp only [primRes, impurePrims_byt h, hs]
  constructor
  · intro h1
    split at h1
    · exact h1
    · cases h1
  · intro h1
    rw [ite_eq_left (bytSem_shape hs h1).1.symm]; exact h1

/-- The numbers of a list of number values. -/
theorem mapM_numOfI? (bs : List Nat) : (bs.map IVal.num).mapM numOfI? = some bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [List.map_cons, List.mapM_cons, ih]; rfl

theorem mapM_numOfI?_inv : ∀ {us : List IVal} {bs : List Nat}, us.mapM numOfI? = some bs → us = bs.map IVal.num
  | [], bs, h => by rw [List.mapM_nil] at h; cases h; rfl
  | u :: us, bs, h => by
    rw [List.mapM_cons] at h
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ns, hns, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    rw [mapM_numOfI?_inv hns, List.map_cons]
    cases u <;> cases hn
    rfl

theorem bytesOfI?_bytesI (bs : List Nat) : bytesOfI? (bytesI bs) = some bs := by
  simp only [bytesOfI?, bytesI, bytesInfo, beq_self_eq_true, ite_true, mapM_numOfI?]

/-- A byte array as a constructor application. -/
theorem bytesOfI?_inv {v : IVal} {bs : List Nat} (h : bytesOfI? v = some bs) :
    ∃ i sc, v = .ctor i (bs.map .num) sc ∧ (i.name == ``ByteArray.mk) = true := by
  unfold bytesOfI? at h
  split at h
  · split at h
    · rename_i i os sc hi; exact ⟨i, sc, by rw [mapM_numOfI?_inv h], hi⟩
    · cases h
  · cases h

/-! ## Opaque byte arrays -/

/-- The bytes of an opaque byte array. -/
def opqB? : IVal → Option (List Nat)
  | .pap g us => if g = bytN then us.mapM numOfI? else none
  | _ => none

theorem opqB?_some {v : IVal} {bs : List Nat} (h : opqB? v = some bs) : v = bytO bs := by
  unfold opqB? at h
  split at h
  · split at h
    · rename_i hg; rw [mapM_numOfI?_inv h, hg]
    · cases h
  · cases h

theorem opqB?_bytO (bs : List Nat) : opqB? (bytO bs) = some bs := by simp only [opqB?, ite_true, mapM_numOfI?]

/-- From opaque byte arrays to those of λpure. -/
theorem relB_phi : RelB opqB? bytesOfI? bytO bytesI (fun v v' => v' = phi v) where
  num h := by simpa using h
  numI n := by simp
  dec h hx := by cases opqB?_some hx; rw [h, phi_byt, bytesOfI?_bytesI]
  enc bs := by simp

theorem listRel_phi (vs : List IVal) : ListRel (fun v v' => v' = phi v) vs (vs.map phi) := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons rfl ih

end PureVeir.Proof.RcMain.ArrF
