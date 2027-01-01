module

public import PureVeir.Proof.Gate.Uniq
public import PureVeir.Proof.ArrFront.Opq
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The passes on names and on applications change no result, with the full table of builtins

`callDecl_nmP` is about the builtins on numbers. Here is the same for the λpure program with all builtins (`progFull`) and for
the program over opaque arrays (`progV`): these are the runs that the program theorems start from. So a program theorem for
`nmP ds` is one for `ds`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq PureVeir.Proof
open PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront.Fl (isA opqOf?_arr)

/-! ## Lists and arrays -/

theorem listOfI?_VU : ∀ (v : IVal) {v' : IVal} {xs : List IVal}, VU v v' → listOfI? v = some xs →
    ∃ xs', listOfI? v' = some xs' ∧ ListRel VU xs xs'
  | .ctor i [] sc, _, xs, h, hx => by
    cases h with | ctor _ _ _ _ h => cases h with | nil =>
    simp only [listOfI?] at hx ⊢
    split at hx
    · rename_i hi; cases hx; exact ⟨[], by simp only [hi, ite_true], .nil⟩
    · cases hx
  | .ctor i [x, l] sc, _, xs, h, hx => by
    cases h with | ctor _ _ _ _ h => cases h with | cons h1 h => cases h with | cons h2 h => cases h with | nil =>
    simp only [listOfI?] at hx ⊢
    split at hx
    · rename_i hi
      obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨ys', h3, h4⟩ := listOfI?_VU l h2 hy
      exact ⟨_, by simp only [hi, ite_true, h3]; rfl, .cons h1 h4⟩
    · cases hx
  | .ctor _ [_] _, _, _, _, hx => by simp [listOfI?] at hx
  | .ctor _ (_ :: _ :: _ :: _) _, _, _, _, hx => by simp [listOfI?] at hx
  | .num _, _, _, _, hx => by simp [listOfI?] at hx
  | .str _, _, _, _, hx => by simp [listOfI?] at hx
  | .erased, _, _, _, hx => by simp [listOfI?] at hx
  | .pap _ _, _, _, _, hx => by simp [listOfI?] at hx
  | .jp _ _ _, _, _, _, hx => by simp [listOfI?] at hx

theorem listI_VU {xs xs' : List IVal} (h : ListRel VU xs xs') : VU (listI xs) (listI xs') := by
  induction h with
  | nil => exact .ctor _ _ _ _ .nil
  | cons h1 _ ih => exact .ctor _ _ _ _ (.cons h1 (.cons ih .nil))

theorem nums_VU : ∀ bs : List Nat, ListRel VU (bs.map .num) (bs.map .num)
  | [] => .nil
  | b :: bs => .cons (.num b) (nums_VU bs)

theorem vu_numL {bs : List Nat} {vs : List IVal} (h : ListRel VU (bs.map .num) vs) : vs = bs.map .num :=
  vu_nums h fun v hv => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hv; exact ⟨n, rfl⟩

theorem relA_VU : RelA VU where
  byt h hx := by
    obtain ⟨i, sc, rfl, hi⟩ := bytesOfI?_inv hx
    cases h with | ctor _ _ _ _ h =>
    rw [vu_numL h]
    simp only [bytesOfI?, hi, ite_true, mapM_numOfI?]
  bytI bs := .ctor _ _ _ _ (nums_VU bs)
  num h := by cases h; rfl
  numI n := .num n
  arr h hx := by
    obtain ⟨i, l, sc, rfl, hi, hl⟩ := arrOfI?_inv hx
    cases h with | ctor _ _ _ _ h => cases h with | cons h1 h => cases h with | nil =>
    obtain ⟨xs', h2, h3⟩ := listOfI?_VU l h1 hl
    exact ⟨xs', by simp only [arrOfI?, hi, ite_true, h2], h3⟩
  arrI h := .ctor _ _ _ _ (.cons (listI_VU h) .nil)

theorem relO_VU : RelO VU where
  num h := by cases h; rfl
  numI n := .num n
  arr h hx := by
    obtain rfl := opqOf?_some hx
    cases h with | pap _ _ us' h => exact ⟨us', opqOf?_arr us', h⟩
  arrI h := .pap _ _ _ h
  byt h hx := by
    obtain rfl := opqB?_some hx
    cases h with | pap _ _ us' h => rw [vu_numL h, ← hx]
  bytI bs := .pap _ _ _ (nums_VU bs)

/-! ## The builtins of the mono phase -/

theorem toMono_VU {v v' : IVal} {u : Val} (h : VU v v') (hu : toMono? v = some u) : toMono? v' = some u := by
  cases h with
  | ctor ci os os' sc h =>
    match os, h, hu with
    | [.num n], .cons h1 .nil, hu => cases h1; exact hu
  | jp => simp [toMono?] at hu
  | pap => simp [toMono?] at hu
  | _ => exact hu

theorem toMonoL_VU {vs vs' : List IVal} (h : ListRel VU vs vs') : ∀ {us : List Val}, vs.mapM toMono? = some us →
    vs'.mapM toMono? = some us := by
  induction h with
  | nil => exact fun h => h
  | cons h1 _ ih =>
    intro us hu
    rw [List.mapM_cons] at hu ⊢
    obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨as, has, hu⟩ := Option.bind_eq_some_iff.1 hu
    rw [toMono_VU h1 ha, ih has]; exact hu

theorem intI_VU (i : Int) : VU (intI i) (intI i) := by
  cases i <;> exact .ctor _ _ _ _ (.cons (.num _) .nil)

theorem ofMono_VU {u : Val} {w : IVal} (h : ofMono? u = some w) : VU w w := by
  unfold ofMono? at h
  split at h
  · cases h; exact .erased
  · cases h; exact .num _
  · cases h; exact .str _
  · split at h
    · cases h; exact .num _
    · split at h <;> cases h
      exact .num _
  · split at h
    · cases h; exact intI_VU _
    · split at h <;> cases h
      exact intI_VU _
  · cases h

/-! ## The full table -/

/-- What the table says of a builtin: on related arguments it returns related results. -/
def GVU (g : List IVal → Option IVal) : Prop := ∀ vs vs' w, ListRel VU vs vs' → g vs = some w → ∃ w', g vs' = some w' ∧ VU w w'

theorem gvu_ofMono (p : Nat × (List Val → Option Val)) : GVU (ofMono p).2 := by
  intro vs vs' w hv hw
  simp only [ofMono, Option.bind_eq_bind] at hw ⊢
  obtain ⟨us, h1, hw⟩ := Option.bind_eq_some_iff.1 hw
  obtain ⟨u, h2, h3⟩ := Option.bind_eq_some_iff.1 hw
  exact ⟨w, by rw [toMonoL_VU hv h1]; simp only [Option.bind_some, h2, h3], ofMono_VU h3⟩

theorem gvu_array {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : arrayPrimsI f = some (ar, g)) : GVU g := by
  have hR := relA_VU
  unfold arrayPrimsI at h
  split at h <;> first | (cases h; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro vs vs' w hv hw
  -- `size`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h3, h4⟩ := hR.arr h2 hx
      exact ⟨.num xs'.length, by simp only [h3, Option.map_some], by rw [relL_len h4]; exact .num _⟩
    · cases hw
  -- `mkEmpty`, `emptyWithCapacity`
  · cases hw; exact ⟨_, rfl, hR.arrI .nil⟩
  · cases hw; exact ⟨_, rfl, hR.arrI .nil⟩
  -- `mkArray0`
  · cases hw; exact ⟨_, rfl, hR.arrI .nil⟩
  -- `mk`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h3, h4⟩ := listOfI?_VU _ h2 hx
      exact ⟨_, by simp only [h3, Option.map_some], hR.arrI h4⟩
    · cases hw
  -- `push`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_app h7 (.cons h3 .nil))⟩
    · cases hw
  -- `toList`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h3, h4⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h3, Option.map_some], listI_VU h4⟩
    · cases hw
  -- `pop`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_dropLast h7)⟩
    · cases hw
  -- `replicate`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      cases hR.num h2
      cases hw
      exact ⟨_, rfl, hR.arrI (relL_replicate h3 _)⟩
    · cases hw
  -- `uget`, `getInternal`
  iterate 2
    · dsimp only at hw
      split at hw
      · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
        | cons h4 hv => cases hv with | nil =>
        cases hR.num h3
        obtain ⟨xs, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
        obtain ⟨xs', h5, h6⟩ := hR.arr h2 hx
        rcases relL_at h6 ‹Nat› with ⟨h7, -⟩ | ⟨v, v', h7, h8, h9⟩
        · rw [h7] at hw; cases hw
        · rw [h7] at hw; cases hw
          exact ⟨v', by simp only [h5, Option.bind_some, h8], h9⟩
      · cases hw
  -- `get!Internal`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h4
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨xs', h5, h6⟩ := hR.arr h3 hx
      simp only [h5, Option.map_some]
      refine ⟨_, rfl, ?_⟩
      rcases relL_at h6 ‹Nat› with ⟨h7, h8⟩ | ⟨v, v', h7, h8, h9⟩
      · rw [h7, h8]; exact h2
      · rw [h7, h8]; exact h9
    · cases hw
  -- `set`, `uset`
  iterate 2
    · dsimp only at hw
      split at hw
      · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
        | cons h4 hv => cases hv with | cons h5 hv => cases hv with | nil =>
        cases hR.num h3
        obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
        exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_set h7 h4 _)⟩
      · cases hw
  -- `set!`, `setIfInBounds`
  iterate 2
    · dsimp only at hw
      split at hw
      · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
        | cons h4 hv => cases hv with | nil =>
        cases hR.num h3
        obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
        exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_set h7 h4 _)⟩
      · cases hw
  -- `swap`
  · dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | cons h5 hv => cases hv with | cons h6 hv => cases hv with | nil =>
      cases hR.num h3
      cases hR.num h4
      obtain ⟨xs, hx, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨x, hi, hw⟩ := Option.bind_eq_some_iff.1 hw
      obtain ⟨y, hj, hw⟩ := Option.bind_eq_some_iff.1 hw
      cases hw
      obtain ⟨xs', h7, h8⟩ := hR.arr h2 hx
      obtain ⟨x', i1, i2⟩ := vu_at h8 hi
      obtain ⟨y', j1, j2⟩ := vu_at h8 hj
      exact ⟨arrI ((xs'.set _ y').set _ x'), by simp only [h7, i1, j1, Option.bind_eq_bind, Option.bind_some],
        hR.arrI (relL_set (relL_set h8 j2 _) i2 _)⟩
    · cases hw

theorem gvu_byt {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : bytePrimsI f = some (ar, g)) : GVU g := by
  obtain ⟨g', h1, h2⟩ := bytSem_rel relA_VU.toB h
  rw [show bytSem bytesOfI? bytesI f = some (ar, g) from h] at h1
  cases h1
  exact fun vs vs' w hv hw => h2 hv hw

theorem gvu_misc {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : miscPrimsI f = some (ar, g)) : GVU g := by
  unfold miscPrimsI at h
  split at h
  case h_6 => exact gvu_byt h
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro vs vs' w hv hw
    dsimp only at hw
    split at hw <;> cases hw
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
    cases h1; cases h2; exact ⟨_, rfl, .num _⟩
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    exact ⟨_, rfl, h3⟩
  · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
    exact ⟨_, rfl, h3⟩
  · cases hv with | cons h1 hv => cases hv with | nil => cases h1; exact ⟨_, rfl, intI_VU _⟩
  · cases hv with | cons h1 hv => cases hv with | nil => cases h1; exact ⟨_, rfl, intI_VU _⟩

theorem gvu_v436 {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : v436PrimsI f = some (ar, g)) : GVU g := by
  unfold v436PrimsI at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    intro vs vs' w hv hw
    dsimp only at hw
    split at hw
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hw
      exact ⟨.num t, by simp only [tagOf_VU h2, ht, Option.map_some], .num _⟩
    · cases hw
  · cases h

/-- **Every builtin respects the relation of the pass.** -/
theorem gvu_impure {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : impurePrims false f = some (ar, g)) : GVU g := by
  unfold impurePrims at h
  cases h1 : arrayPrimsI f with
  | some p => rw [h1] at h; cases h; exact gvu_array h1
  | none =>
  cases h2 : miscPrimsI f with
  | some p => rw [h1, h2] at h; cases h; exact gvu_misc h2
  | none =>
  cases h3 : v436PrimsI f with
  | some p => rw [h1, h2, h3] at h; cases h; exact gvu_v436 h3
  | none =>
    rw [h1, h2, h3] at h
    obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 h
    have := gvu_ofMono p
    rw [hp] at this; exact this

/-! ## The runs -/

/-- **The passes change no numeric result of the λpure program** with the full table of builtins. -/
theorem callDecl_nmF {ds : List (Decl .impure)} {n : Nat} {f : Name} {k : Nat}
    (h : callDecl (progFull ds) n f [] = .ok (.num k)) : ∃ N, callDecl (progFull (nmP ds)) N f [] = .ok (.num k) := by
  obtain ⟨N, v', h1, h2⟩ := (uq_aux (Q := progFull ds) (Q' := progFull (nmP ds)) (nmP_decl ds) rfl
    (fun f ar g hp => gvu_impure hp) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact ⟨N, h1⟩

/-- **The passes change no numeric result of the program over opaque arrays.** -/
theorem callDecl_nmV {ds : List (Decl .impure)} {n : Nat} {f : Name} {k : Nat}
    (h : callDecl (progV ds) n f [] = .ok (.num k)) : ∃ N, callDecl (progV (nmP ds)) N f [] = .ok (.num k) := by
  obtain ⟨N, v', h1, h2⟩ := (uq_aux (Q := progV ds) (Q' := progV (nmP ds)) (nmP_decl ds) rfl (fun f ar g hp => by
    simp only [progV] at hp
    split at hp
    · obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 hp
      cases hp
      exact fun vs vs' w hv hw => arrO_rel relO_VU hv hw
    · exact gvu_impure hp) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact ⟨N, h1⟩

end PureVeir.Proof.RcMain.Gate
