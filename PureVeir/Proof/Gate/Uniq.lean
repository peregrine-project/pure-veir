module

public import PureVeir.Compiler.Uniq
public import PureVeir.Proof.RcMain.ErasedP
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The passes on names and on applications change no result

`callDecl_nmP`: a program and its form after `nmP` (one argument at a time, then distinct names) give the same numbers. There is
no condition on the program. The proof is one simulation for both passes: `VU v v'` relates the values, and a join
point keeps its names `σ` and its next number.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq

/-! ## The next number does not become smaller -/

mutual
theorem uqC_le (σ : Rn) (n : Nat) : ∀ c : Code .impure, n ≤ (uqC σ n c).2
  | .let d k => by rw [uqC]; exact Nat.le_trans (Nat.le_succ n) (uqC_le _ (n + 1) k)
  | .jp (.mk j b ps t v) k => by
    rw [uqC]
    exact Nat.le_trans (Nat.le_trans (by omega) (uqC_le _ (n + 1 + ps.size) v)) (uqC_le _ _ k)
  | .jmp _ _ => by rw [uqC]; exact Nat.le_refl _
  | .cases (.mk _ _ _ alts) => by rw [uqC]; exact uqAs_le σ n alts
  | .return _ => by rw [uqC]; exact Nat.le_refl _
  | .uset _ _ _ k _ => by rw [uqC]; exact uqC_le σ n k
  | .sset _ _ _ _ _ k _ => by rw [uqC]; exact uqC_le σ n k
  | .inc _ _ _ _ k _ => by rw [uqC]; exact uqC_le σ n k
  | .dec _ _ _ _ _ k _ => by rw [uqC]; exact uqC_le σ n k
  | .unreach _ => by rw [uqC]; exact Nat.le_succ n
  | .oset .. => by rw [uqC] <;> first | exact Nat.le_refl _ | simp
  | .setTag .. => by rw [uqC] <;> first | exact Nat.le_refl _ | simp
  | .del .. => by rw [uqC] <;> first | exact Nat.le_refl _ | simp
  | .fun _ _ h => by cases h

theorem uqAs_le (σ : Rn) (n : Nat) : ∀ as : Array (Alt .impure), n ≤ (uqAs σ n as).2
  | ⟨l⟩ => by rw [uqAs]; exact uqAl_le σ n l

theorem uqAl_le (σ : Rn) (n : Nat) : ∀ l : List (Alt .impure), n ≤ (uqAl σ n l).2
  | [] => by rw [uqAl]; exact Nat.le_refl _
  | a :: l => by rw [uqAl]; exact Nat.le_trans (uqA_le σ n a) (uqAl_le σ _ l)

theorem uqA_le (σ : Rn) (n : Nat) : ∀ a : Alt .impure, n ≤ (uqA σ n a).2
  | .ctorAlt _ c _ => by rw [uqA]; exact uqC_le σ n c
  | .default c => by rw [uqA]; exact uqC_le σ n c
  | .alt _ _ _ h => by cases h
end

/-! ## Names -/

theorem uN_inj {m n : Nat} (h : uN m = uN n) : m = n := by
  unfold uN at h; cases h; rfl

theorem ap_cons (x y : FVarId) (σ : Rn) (z : FVarId) : Rn.ap ((x, y) :: σ) z = if x == z then y else σ.ap z := by
  unfold Rn.ap
  rw [List.find?_cons]
  cases h : x == z <;> simp [h]

/-- The numbers from `n` on as variables. -/
def uNs : Nat → Nat → List FVarId
  | 0, _ => []
  | k + 1, n => uN n :: uNs k (n + 1)

theorem rnPl_ids : ∀ (ps : List (Param .impure)) (n : Nat), (rnPl ps n).map (·.fvarId) = uNs ps.length n
  | [], _ => rfl
  | p :: ps, n => by rw [rnPl, List.map_cons, rnPl_ids ps]; rfl

theorem uNs_length : ∀ k n : Nat, (uNs k n).length = k
  | 0, _ => rfl
  | k + 1, n => by rw [uNs, List.length_cons, uNs_length k]

theorem mem_uNs {x : FVarId} : ∀ {k n : Nat}, x ∈ uNs k n ↔ ∃ m, n ≤ m ∧ m < n + k ∧ x = uN m
  | 0, n => by simp only [uNs, List.not_mem_nil, false_iff]; rintro ⟨m, h1, h2, -⟩; omega
  | k + 1, n => by
    rw [uNs, List.mem_cons, mem_uNs]
    constructor
    · rintro (rfl | ⟨m, h1, h2, rfl⟩)
      · exact ⟨n, by omega, by omega, rfl⟩
      · exact ⟨m, by omega, by omega, rfl⟩
    · rintro ⟨m, h1, h2, rfl⟩
      by_cases h : m = n
      · subst h; exact .inl rfl
      · exact .inr ⟨m, by omega, by omega, rfl⟩

theorem uNs_nodup : ∀ k n : Nat, (uNs k n).Nodup
  | 0, _ => List.nodup_nil
  | k + 1, n => by
    rw [uNs, List.nodup_cons]
    refine ⟨fun h => ?_, uNs_nodup k _⟩
    obtain ⟨m, h1, -, h3⟩ := mem_uNs.1 h
    have := uN_inj h3; omega

/-! ## The relation of values -/

/-- `v'` is `v` with the pass applied to the code of its join points. -/
inductive VU : IVal → IVal → Prop
  | num (n : Nat) : VU (.num n) (.num n)
  | str (s : String) : VU (.str s) (.str s)
  | erased : VU .erased .erased
  | ctor (ci : CtorInfo) (os os' : List IVal) (sc : List (Nat × Nat)) :
      ListRel VU os os' → VU (.ctor ci os sc) (.ctor ci os' sc)
  | pap (f : Name) (us us' : List IVal) : ListRel VU us us' → VU (.pap f us) (.pap f us')
  | jp (D : List FVarId) (σ : Rn) (n : Nat) (ρ ρ' : List (FVarId × IVal)) (ps : List FVarId) (c : Code .impure)
      (g : FVarId → IVal) :
      (∀ x v, IEnv.find? ρ x = some v → σ.ap x ∉ D → IEnv.find? ρ' (σ.ap x) = some (g x)) →
      (∀ x v, IEnv.find? ρ x = some v → σ.ap x ∉ D → VU v (g x)) →
      (∀ m, n ≤ m → uN m ∉ D ∧ IEnv.find? ρ' (uN m) = none) →
      (∀ x y v w, IEnv.find? ρ x = some v → IEnv.find? ρ y = some w → σ.ap x = σ.ap y → x = y) →
      (∀ d ∈ D, occC d (uqC (rnB σ ps n) (n + ps.length) (apC c)).1 = false) →
      VU (.jp ρ ps c) (.jp ρ' (uNs ps.length n) (uqC (rnB σ ps n) (n + ps.length) (apC c)).1)

/-- The relation of environments: `σ` has the new names, `n` is the next number, `D` the names of the join points that
    are left out. -/
structure RU (D : List FVarId) (σ : Rn) (n : Nat) (ρ ρ' : IEnv) : Prop where
  rel : ∀ x v, ρ.find? x = some v → σ.ap x ∉ D → ∃ v', ρ'.find? (σ.ap x) = some v' ∧ VU v v'
  new : ∀ m, n ≤ m → uN m ∉ D ∧ ρ'.find? (uN m) = none
  inj : ∀ x y v w, ρ.find? x = some v → ρ.find? y = some w → σ.ap x = σ.ap y → x = y

variable {D : List FVarId} {σ : Rn} {n : Nat} {ρ ρ' : IEnv}

theorem RU.nil : RU [] [] 0 [] [] :=
  ⟨fun _ _ h => (by cases h), fun _ _ => ⟨List.not_mem_nil, rfl⟩, fun _ _ _ _ h => (by cases h)⟩

theorem RU.mono (h : RU D σ n ρ ρ') {m : Nat} (hm : n ≤ m) : RU D σ m ρ ρ' :=
  ⟨h.rel, fun k hk => h.new k (Nat.le_trans hm hk), h.inj⟩

/-- The next name is not in use. -/
theorem RU.ne (h : RU D σ n ρ ρ') {y : FVarId} {w : IVal} (hy : ρ.find? y = some w) : uN n ≠ σ.ap y := fun he => by
  by_cases hm : σ.ap y ∈ D
  · rw [← he] at hm; exact (h.new n (Nat.le_refl _)).1 hm
  · obtain ⟨w', h1, -⟩ := h.rel y w hy hm
    rw [← he, (h.new n (Nat.le_refl _)).2] at h1; cases h1

theorem RU.inj_cons (h : RU D σ n ρ ρ') (x : FVarId) (v : IVal) : ∀ y z u w, IEnv.find? ((x, v) :: ρ) y = some u →
    IEnv.find? ((x, v) :: ρ) z = some w → Rn.ap ((x, uN n) :: σ) y = Rn.ap ((x, uN n) :: σ) z → y = z := by
  intro y z u w hu hw he
  rw [IEnv.find?_cons] at hu hw
  rw [ap_cons, ap_cons] at he
  cases hxy : x == y <;> cases hxz : x == z <;> rw [hxy] at hu he <;> rw [hxz] at hw he
  · exact h.inj y z u w hu hw he
  · exact absurd he.symm (h.ne hu)
  · exact absurd he (h.ne hw)
  · rw [← beq_iff_eq.1 hxy, ← beq_iff_eq.1 hxz]

theorem RU.insert (h : RU D σ n ρ ρ') (x : FVarId) {v v' : IVal} (hv : VU v v') :
    RU D ((x, uN n) :: σ) (n + 1) ((x, v) :: ρ) ((uN n, v') :: ρ') := by
  refine ⟨fun y u hu hy => ?_, fun m hm => ⟨(h.new m (by omega)).1, ?_⟩, h.inj_cons x v⟩
  · rw [IEnv.find?_cons] at hu
    rw [ap_cons] at hy ⊢
    rw [IEnv.find?_cons]
    cases hxy : x == y with
    | true => rw [hxy] at hu; cases hu; exact ⟨v', by simp, hv⟩
    | false =>
      rw [hxy] at hu hy
      have := h.ne hu
      obtain ⟨w', h1, h2⟩ := h.rel y u hu hy
      exact ⟨w', by simpa [this] using h1, h2⟩
  · rw [IEnv.find?_cons]
    have : (uN n == uN m) = false := beq_eq_false_iff_ne.2 fun he => by have := uN_inj he; omega
    rw [this]; exact (h.new m (by omega)).2

/-- A join point that is left out. -/
theorem RU.drop (h : RU D σ n ρ ρ') (x : FVarId) (v : IVal) :
    RU (uN n :: D) ((x, uN n) :: σ) (n + 1) ((x, v) :: ρ) ρ' := by
  refine ⟨fun y u hu hy => ?_, fun m hm => ⟨fun hd => ?_, (h.new m (by omega)).2⟩, h.inj_cons x v⟩
  · rw [IEnv.find?_cons] at hu
    rw [ap_cons] at hy ⊢
    cases hxy : x == y with
    | true => rw [hxy] at hy; exact absurd List.mem_cons_self hy
    | false =>
      rw [hxy] at hu hy
      exact h.rel y u hu fun h => hy (List.mem_cons_of_mem _ h)
  · rcases List.mem_cons.1 hd with he | hd
    · have := uN_inj he; omega
    · exact (h.new m (by omega)).1 hd

theorem RU.params : ∀ {ps : List FVarId} {vs vs' : List IVal} {σ : Rn} {n : Nat} {ρ ρ' : IEnv}, RU D σ n ρ ρ' →
    ps.length = vs.length → ListRel VU vs vs' →
    RU D (rnB σ ps n) (n + ps.length) (bindParams ρ ps vs) (bindParams ρ' (uNs ps.length n) vs')
  | [], _, _, _, _, _, _, h, hl, .nil => by simpa [bindParams, rnB, uNs] using h
  | p :: ps, _, _, σ, n, _, _, h, hl, .cons hv hvs => by
    rw [bindParams_cons, List.length_cons, uNs, bindParams_cons, rnB]
    have := RU.params (h.insert p hv) (by simpa using hl) hvs
    rwa [show n + 1 + ps.length = n + (ps.length + 1) by omega] at this
  | [], _, _, _, _, _, _, _, hl, .cons _ _ => by cases hl
  | _ :: _, _, _, _, _, _, _, _, hl, .nil => by cases hl

/-- The value of a join point. -/
theorem RU.jp (h : RU D σ n ρ ρ') (ps : List FVarId) (c : Code .impure) {m : Nat} (hm : n ≤ m)
    (hc : ∀ d ∈ D, occC d (uqC (rnB σ ps m) (m + ps.length) (apC c)).1 = false) :
    VU (.jp ρ ps c) (.jp ρ' (uNs ps.length m) (uqC (rnB σ ps m) (m + ps.length) (apC c)).1) := by
  refine .jp D σ m ρ ρ' ps c (fun x => (IEnv.find? ρ' (σ.ap x)).getD .erased) (fun x v hv hd => ?_)
    (fun x v hv hd => ?_) (fun k hk => h.new k (Nat.le_trans hm hk)) h.inj hc
  · obtain ⟨v', h1, -⟩ := h.rel x v hv hd
    rw [h1]; rfl
  · obtain ⟨v', h1, h2⟩ := h.rel x v hv hd
    rw [h1]; exact h2

theorem vu_len {l l' : List IVal} (h : ListRel VU l l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem vu_app {l l' m m' : List IVal} (h : ListRel VU l l') (hm : ListRel VU m m') : ListRel VU (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hv _ ih => exact .cons hv ih

theorem vu_take {l l' : List IVal} (h : ListRel VU l l') : ∀ k, ListRel VU (l.take k) (l'.take k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv _ ih => intro k; cases k with
    | zero => exact .nil
    | succ k => exact .cons hv (ih k)

theorem vu_drop {l l' : List IVal} (h : ListRel VU l l') : ∀ k, ListRel VU (l.drop k) (l'.drop k) := by
  induction h with
  | nil => intro k; simp; exact .nil
  | cons hv hl ih => intro k; cases k with
    | zero => exact .cons hv hl
    | succ k => exact ih k

theorem vu_at {l l' : List IVal} (h : ListRel VU l l') :
    ∀ {i : Nat} {v : IVal}, l[i]? = some v → ∃ v', l'[i]? = some v' ∧ VU v v' := by
  induction h with
  | nil => intro i v hi; simp at hi
  | cons hv _ ih => intro i v hi; cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; exact ⟨_, rfl, hv⟩
    | succ i => simpa using ih (by simpa using hi)

theorem vu_nums {l l' : List IVal} (h : ListRel VU l l') : (∀ v ∈ l, ∃ n, v = .num n) → l' = l := by
  induction h with
  | nil => intro _; rfl
  | cons hv _ ih =>
    intro hn
    obtain ⟨n, rfl⟩ := hn _ List.mem_cons_self
    cases hv
    rw [ih fun v hv => hn v (List.mem_cons_of_mem _ hv)]

/-- A variable that is not read is not `d`. -/
theorem notD {f : FVarId → Bool} {y : FVarId} (h : ∀ d ∈ D, f d = false) (hy : ∀ d, f d = false → (y == d) = false) : y ∉ D :=
  fun hd => by have := hy y (h y hd); simp at this

theorem argVals_uq (h : RU D σ n ρ ρ') {args : Array (Arg .impure)} {vs : List IVal} (hv : argVals ρ args = .ok vs)
    (hD : ∀ d ∈ D, (args.map (rnA σ)).toList.any (occA d) = false) :
    ∃ vs', argVals ρ' (args.map (rnA σ)) = .ok vs' ∧ ListRel VU vs vs' := by
  unfold argVals at hv ⊢
  rw [Array.toList_map] at hD ⊢
  generalize args.toList = l at hv hD
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at hv; cases hv; exact ⟨[], by rw [List.map_nil, List.mapM_nil]; rfl, .nil⟩
  | cons a l ih =>
    rw [List.mapM_cons] at hv
    obtain ⟨v, hv1, hv2⟩ := RCPass.Res.bind_eq_ok' hv
    obtain ⟨vs1, hv3, hv4⟩ := RCPass.Res.bind_eq_ok' hv2
    cases hv4
    simp only [List.map_cons, List.any_cons, Bool.or_eq_false_iff] at hD
    obtain ⟨vs', h1, h2⟩ := ih hv3 fun d hd => (hD d hd).2
    have key : ∃ v', argVal ρ' (rnA σ a) = .ok v' ∧ VU v v' := by
      cases a with
      | fvar x =>
        simp only [argVal] at hv1
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at hv1; cases hv1
        | some u =>
          rw [hx] at hv1; cases hv1
          obtain ⟨v', h1, h2⟩ := h.rel x _ hx (notD (fun d hd => (hD d hd).1) fun d hd => hd)
          exact ⟨v', by simp only [rnA, argVal, h1]; rfl, h2⟩
      | erased => cases hv1; exact ⟨.erased, rfl, .erased⟩
      | type t => cases hv1; exact ⟨.erased, rfl, .erased⟩
    obtain ⟨v', h3, h4⟩ := key
    refine ⟨v' :: vs', ?_, .cons h4 h2⟩
    rw [List.map_cons, List.mapM_cons, h3, Res.bind_ok, h1, Res.bind_ok]; rfl

theorem tagOf_VU {v v' : IVal} (h : VU v v') : tagOf v' = tagOf v := by cases h <;> rfl

theorem scalarAt_VU {v v' : IVal} (h : VU v v') (k : Nat) : scalarAt (some v') k = scalarAt (some v) k := by
  cases h <;> rfl

/-! ## The alternatives -/

/-- The code that a selection finds in the alternatives after the pass. -/
theorem findSome_uq {f : Alt .impure → Option (Code .impure)}
    (hf : ∀ (a : Alt .impure) (n : Nat), f (uqA σ n (apA a)).1 = (f a).map fun c => (uqC σ n (apC c)).1) :
    ∀ (l : List (Alt .impure)) (n : Nat), (l.findSome? f = none → (uqAl σ n (apAl l)).1.findSome? f = none) ∧
      ∀ c, l.findSome? f = some c → ∃ m, n ≤ m ∧ (uqAl σ n (apAl l)).1.findSome? f = some (uqC σ m (apC c)).1
  | [], n => by rw [apAl, uqAl]; exact ⟨fun _ => rfl, fun _ h => by cases h⟩
  | a :: l, n => by
    have ih := findSome_uq hf l (uqA σ n (apA a)).2
    rw [apAl, uqAl]
    simp only [List.findSome?_cons, hf]
    cases f a with
    | some c1 =>
      exact ⟨fun h => (by cases h), fun c h => by cases h; exact ⟨n, Nat.le_refl _, rfl⟩⟩
    | none =>
      refine ⟨ih.1, fun c h => ?_⟩
      obtain ⟨m, h1, h2⟩ := ih.2 c h
      exact ⟨m, Nat.le_trans (uqA_le σ n (apA a)) h1, h2⟩

def tagAlt (t : Nat) : Alt .impure → Option (Code .impure)
  | .ctorAlt i code _ => if i.cidx == t then some code else none
  | _ => none

def defAlt : Alt .impure → Option (Code .impure)
  | .default code => some code
  | _ => none

theorem altForTag_def (l : List (Alt .impure)) (t : Nat) :
    altForTag l t = (l.findSome? (tagAlt t)).orElse fun _ => l.findSome? defAlt := rfl

theorem altForTag_uq (l : List (Alt .impure)) (n t : Nat) {c : Code .impure} (h : altForTag l t = some c) :
    ∃ m, n ≤ m ∧ altForTag (uqAl σ n (apAl l)).1 t = some (uqC σ m (apC c)).1 := by
  rw [altForTag_def] at h ⊢
  have h1 := findSome_uq (σ := σ) (f := tagAlt t)
    (fun a n => by
      cases a with
      | ctorAlt i c h => rw [apA, uqA]; unfold tagAlt; dsimp only; split <;> rfl
      | default c => rw [apA, uqA]; rfl
      | alt _ _ _ h => cases h) l n
  have h2 := findSome_uq (σ := σ) (f := defAlt)
    (fun a n => by
      cases a with
      | ctorAlt i c h => rw [apA, uqA]; rfl
      | default c => rw [apA, uqA]; rfl
      | alt _ _ _ h => cases h) l n
  cases hs : l.findSome? (tagAlt t) with
  | some c1 =>
    rw [hs] at h; cases h
    obtain ⟨m, h3, h4⟩ := h1.2 c hs
    exact ⟨m, h3, by rw [h4]; rfl⟩
  | none =>
    rw [hs] at h
    obtain ⟨m, h3, h4⟩ := h2.2 c h
    exact ⟨m, h3, by rw [h1.1 hs]; exact h4⟩

/-- An alternative that is selected does not read `d` if none does. -/
theorem occ_altForTag {d : FVarId} {t : Nat} {c : Code .impure} : ∀ {l : List (Alt .impure)}, occAl d l = false →
    altForTag l t = some c → occC d c = false := by
  intro l h hs
  obtain ⟨a, ha, rfl⟩ := altForTag_mem hs
  clear hs
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [occAl, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.1 ha with rfl | ha
    · cases a with
      | ctorAlt i c hh => exact h.1
      | default c => exact h.1
      | alt _ _ _ hh => cases hh
    · exact ih h.2 ha

/-! ## The simulation -/

theorem uqD_name (d : Decl .impure) : (uqD d).name = d.name := by
  unfold uqD; split <;> rfl

theorem uqD_size (d : Decl .impure) : (uqD d).params.size = d.params.size := by
  unfold uqD
  split
  · show (rnPl d.params.toList 0).toArray.size = _
    have := congrArg List.length (rnPl_ids d.params.toList 0)
    rw [List.length_map, uNs_length] at this
    simpa using this
  · rfl

theorem apD_name (d : Decl .impure) : (apD d).name = d.name := by unfold apD; split <;> rfl

theorem apD_params (d : Decl .impure) : (apD d).params = d.params := by unfold apD; split <;> rfl

/-- Both passes on a declaration. -/
def nmD (d : Decl .impure) : Decl .impure := uqD (apD d)

theorem arity_uq {Q Q' : IProg} (hd : ∀ f, Q'.decl? f = (Q.decl? f).map nmD) (hp : Q'.prim? = Q.prim?) (f : Name) :
    Q'.arity? f = Q.arity? f := by
  unfold IProg.arity?
  rw [hd, hp]
  cases h : Q.decl? f with
  | none => rfl
  | some d => simp only [Option.map_some, nmD, uqD_size, apD_params]

/-- The builtins respect the relation of values. -/
def PrimVU (P : IProg) : Prop := ∀ f ar g, P.prim? f = some (ar, g) → ∀ vs vs' w,
  ListRel VU vs vs' → g vs = some w → ∃ w', g vs' = some w' ∧ VU w w'

theorem primVU_num {P : IProg} (h : PrimNum P) : PrimVU P := by
  intro f ar g hp vs vs' w hvs hg
  obtain ⟨h1, m, rfl⟩ := h f ar g hp vs w hg
  exact ⟨.num m, by rw [vu_nums hvs h1, hg], .num m⟩

theorem setScalar_uq (h : RU D σ n ρ ρ') {x y : FVarId} {k : Nat} {ρ1 : IEnv} (he : setScalar ρ x y k = .ok ρ1)
    (hxD : σ.ap x ∉ D) (hyD : σ.ap y ∉ D) :
    ∃ ρ1', setScalar ρ' (σ.ap x) (σ.ap y) k = .ok ρ1' ∧ RU D σ n ρ1 ρ1' := by
  unfold setScalar at he ⊢
  cases hx : IEnv.find? ρ x with
  | none => rw [hx] at he; cases he
  | some u =>
    cases hy : IEnv.find? ρ y with
    | none => rw [hx, hy] at he; cases u <;> cases he
    | some w =>
      obtain ⟨u', hu1, hu2⟩ := h.rel x u hx hxD
      obtain ⟨w', hw1, hw2⟩ := h.rel y w hy hyD
      rw [hx, hy] at he
      rw [hu1, hw1]
      cases hu2 with
      | ctor ci os os' sc hos =>
        cases hw2 with
        | num m =>
          cases he
          refine ⟨_, rfl, ⟨fun z v hz hzD => ?_, fun m' hm' => ⟨(h.new m' hm').1, ?_⟩, fun a b v w ha hb => ?_⟩⟩
          · rw [IEnv.find?_cons] at hz ⊢
            cases hxz : x == z with
            | true =>
              rw [hxz] at hz; cases hz
              rw [← beq_iff_eq.1 hxz, beq_self_eq_true]
              exact ⟨_, rfl, .ctor ci os os' _ hos⟩
            | false =>
              rw [hxz] at hz
              have : (σ.ap x == σ.ap z) = false := beq_eq_false_iff_ne.2 fun e =>
                (beq_eq_false_iff_ne.1 hxz) (h.inj x z _ _ hx hz e)
              rw [this]; exact h.rel z v hz hzD
          · rw [IEnv.find?_cons]
            have : (σ.ap x == uN m') = false := beq_eq_false_iff_ne.2 fun e => by
              rw [e, (h.new m' hm').2] at hu1; cases hu1
            rw [this]; exact (h.new m' hm').2
          · have key : ∀ a v, IEnv.find? ((x, IVal.ctor ci os ((k, m) :: sc)) :: ρ) a = some v →
                ∃ v', IEnv.find? ρ a = some v' := fun a v ha => by
              rw [IEnv.find?_cons] at ha
              cases hxa : x == a with
              | true => rw [← beq_iff_eq.1 hxa]; exact ⟨_, hx⟩
              | false => rw [hxa] at ha; exact ⟨v, ha⟩
            obtain ⟨v', ha'⟩ := key a v ha
            obtain ⟨w', hb'⟩ := key b w hb
            exact h.inj a b v' w' ha' hb'
        | _ => cases he
      | _ => cases he

/-! ## One argument at a time -/

/-- An application in two steps, with the same fuel. -/
theorem applyVal_split {Q : IProg} : ∀ (n : Nat) (u : IVal) (xs ys : List IVal) (w : IVal),
    applyVal Q n u (xs ++ ys) = .ok w → ∃ c, applyVal Q n u xs = .ok c ∧ applyVal Q n c ys = .ok w
  | 0, _, _, _, _, h => by simp [applyVal] at h
  | n + 1, u, [], ys, w, h => ⟨u, applyVal_nil _ _ _, h⟩
  | n + 1, u, x :: xs, ys, w, h => by
    cases u with
    | pap f us =>
      rw [List.cons_append, applyVal_cons] at h
      rw [applyVal_cons]
      cases ha : Q.arity? f with
      | none => rw [ha] at h; cases h
      | some ar =>
        rw [ha] at h
        simp only at h ⊢
        have e : us ++ x :: (xs ++ ys) = (us ++ x :: xs) ++ ys := by simp
        by_cases hl : (us ++ x :: xs).length < ar
        · rw [if_pos hl]
          refine ⟨_, rfl, ?_⟩
          cases ys with
          | nil =>
            rw [e, List.append_nil, if_pos hl] at h
            rw [applyVal_nil]; exact h
          | cons y ys => rw [applyVal_cons, ha]; simp only; rw [← e]; exact h
        · rw [if_neg hl]
          have hle : ar ≤ (us ++ x :: xs).length := Nat.le_of_not_lt hl
          rw [e, if_neg (by rw [List.length_append]; omega), List.take_append_of_le_length hle,
            List.drop_append_of_le_length hle] at h
          obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
          obtain ⟨c, h1, h2⟩ := applyVal_split n r _ ys w hk
          exact ⟨c, by rw [hr, Res.bind_ok]; exact h1, applyVal_mono _ h2 (by simp) (Nat.le_succ n)⟩
    | _ => simp [applyVal] at h

theorem let_run {Q : IProg} {ρ : IEnv} {d : LetDecl .impure} {k : Code .impure} {a v : IVal} {n m : Nat}
    (h1 : evalLet Q n ρ d.value = .ok a) (h2 : evalCode Q m ((d.fvarId, a) :: ρ) k = .ok v) :
    evalCode Q (max n m + 1) ρ (.let d k) = .ok v := by
  rw [evalCode_let, evalLet_mono _ h1 (by simp) (Nat.le_max_left n m), Res.bind_ok]
  exact evalCode_mono _ h2 (by simp) (Nat.le_max_right n m)

/-- The relation depends on the values of the variables only. -/
theorem RU.congr {ρ1 : IEnv} (h : RU D σ n ρ ρ') (he : ∀ y, ρ1.find? y = ρ.find? y) : RU D σ n ρ1 ρ' :=
  ⟨fun x v hx => h.rel x v (by rw [← he]; exact hx), h.new,
    fun x y v w hx hy => h.inj x y v w (by rw [← he]; exact hx) (by rw [← he]; exact hy)⟩

theorem argVal_skip {x : FVarId} {u : IVal} {ρ : IEnv} {a : Arg .impure} (h : occA x a = false) :
    argVal ((x, u) :: ρ) a = argVal ρ a := by
  cases a with
  | fvar y =>
    have : (x == y) = false := beq_eq_false_iff_ne.2 fun e => by rw [e] at h; simp [occA] at h
    simp only [argVal, IEnv.find?_cons, this]; rfl
  | _ => rfl

theorem argVals_skip {x : FVarId} {u : IVal} {ρ : IEnv} {as : List (Arg .impure)} (h : as.any (occA x) = false) :
    as.mapM (argVal ((x, u) :: ρ)) = as.mapM (argVal ρ) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.any_cons, Bool.or_eq_false_iff] at h
    rw [List.mapM_cons, List.mapM_cons, argVal_skip h.1, ih h.2]

/-- **The chain of applications** gives the value of the application to all arguments. -/
theorem chA_run {Q Q' : IProg} {n : Nat} {D : List FVarId} {d : LetDecl .impure} {k : Code .impure} {ρ0 : IEnv}
    {a v : IVal}
    (hA : ∀ u u' vs vs' v, VU u u' → ListRel VU vs vs' → applyVal Q n u vs = .ok v →
      ∃ N v', applyVal Q' N u' vs' = .ok v' ∧ VU v v')
    (hK : ∀ σ m ρ', RU D σ m ((d.fvarId, a) :: ρ0) ρ' → (∀ x ∈ D, occC x (uqC σ m k).1 = false) →
      ∃ N v', evalCode Q' N ρ' (uqC σ m k).1 = .ok v' ∧ VU v v') :
    ∀ (as : List (Arg .impure)) (vs : List IVal) (σ : Rn) (m : Nat) (ρ ρ' : IEnv) (f : FVarId) (u : IVal), as ≠ [] →
      RU D σ m ρ ρ' → (∀ y, IEnv.find? ((d.fvarId, a) :: ρ) y = IEnv.find? ((d.fvarId, a) :: ρ0) y) →
      as.any (occA d.fvarId) = false → (∀ x ∈ D, occC x (uqC σ m (chA d k f as)).1 = false) →
      ρ.find? f = some u → as.mapM (argVal ρ) = .ok vs → applyVal Q n u vs = .ok a →
      ∃ N v', evalCode Q' N ρ' (uqC σ m (chA d k f as)).1 = .ok v' ∧ VU v v'
  | [], _, _, _, _, _, _, _, h, _, _, _, _, _, _, _ => absurd rfl h
  | b :: as, vs, σ, m, ρ, ρ', f, u, _, hE, h0, ho, hD, hf, hvs, happ => by
    rw [List.any_cons, Bool.or_eq_false_iff] at ho
    rw [chA, uqC] at hD ⊢
    simp only [occC, rnL, occL, Bool.or_eq_false_iff] at hD
    rw [List.mapM_cons] at hvs
    obtain ⟨w, hw, hvs⟩ := RCPass.Res.bind_eq_ok' hvs
    obtain ⟨ws, hws, hvs⟩ := RCPass.Res.bind_eq_ok' hvs
    cases hvs
    obtain ⟨c, hc1, hc2⟩ := applyVal_split n u [w] ws a happ
    obtain ⟨ws', h1, h2⟩ := argVals_uq (args := #[b]) (vs := [w]) hE
      (by unfold argVals; rw [List.mapM_cons, hw]; rfl) fun d hd => (hD d hd).1.2
    obtain ⟨u', hu1, hu2⟩ := hE.rel _ _ hf (notD (fun d hd => (hD d hd).1.1) fun d hd => hd)
    obtain ⟨N1, c', h3, h4⟩ := hA u u' _ _ _ hu2 h2 hc1
    have hL : evalLet Q' (N1 + 1) ρ' (rnL σ (.fvar f #[b])) = .ok c' := by
      rw [rnL, Impure.evalLet_fvar, h1, Res.bind_ok, hu1]; exact h3
    have hE' := hE.insert d.fvarId h4
    have key : ∃ N v', evalCode Q' N ((uN m, c') :: ρ') (uqC ((d.fvarId, uN m) :: σ) (m + 1) (chA d k d.fvarId as)).1 =
        .ok v' ∧ VU v v' := by
      cases as with
      | nil =>
        rw [chA]
        obtain rfl : ws = [] := by cases hws; rfl
        have hn : c = a := by
          cases n with
          | zero => simp [applyVal] at hc2
          | succ n => rw [applyVal_nil] at hc2; cases hc2; rfl
        subst hn
        exact hK _ _ _ (hE'.congr fun y => (h0 y).symm) fun x hx => by have := (hD x hx).2; rwa [chA] at this
      | cons b2 as =>
        refine chA_run hA hK (b2 :: as) ws _ _ _ _ d.fvarId c (by simp) hE' (fun y => ?_) ho.2
          (fun x hx => (hD x hx).2) (by rw [IEnv.find?_cons]; simp) (by rw [argVals_skip ho.2]; exact hws) hc2
        rw [← h0 y, IEnv.find?_cons, IEnv.find?_cons, IEnv.find?_cons]
        cases d.fvarId == y <;> rfl
    obtain ⟨N2, v', h5, h6⟩ := key
    exact ⟨_, v', let_run hL h5, h6⟩

theorem uq_aux {Q Q' : IProg} (hd : ∀ f, Q'.decl? f = (Q.decl? f).map nmD) (hp : Q'.prim? = Q.prim?)
    (hnum : PrimVU Q) : ∀ n,
    (∀ D σ m ρ ρ' c v, RU D σ m ρ ρ' → (∀ d ∈ D, occC d (uqC σ m (apC c)).1 = false) → evalCode Q n ρ c = .ok v →
      ∃ N v', evalCode Q' N ρ' (uqC σ m (apC c)).1 = .ok v' ∧ VU v v') ∧
    (∀ D σ m ρ ρ' l v, RU D σ m ρ ρ' → (∀ d ∈ D, occL d (rnL σ l) = false) → evalLet Q n ρ l = .ok v →
      ∃ N v', evalLet Q' N ρ' (rnL σ l) = .ok v' ∧ VU v v') ∧
    (∀ f vs vs' v, ListRel VU vs vs' → callDecl Q n f vs = .ok v →
      ∃ N v', callDecl Q' N f vs' = .ok v' ∧ VU v v') ∧
    (∀ u u' vs vs' v, VU u u' → ListRel VU vs vs' → applyVal Q n u vs = .ok v →
      ∃ N v', applyVal Q' N u' vs' = .ok v' ∧ VU v v') := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ _ _ _ _ _ _ _ _ h; simp [evalCode] at h
    · intro _ _ _ _ _ _ _ _ _ h; simp [evalLet] at h
    · intro _ _ _ _ _ h; simp [callDecl] at h
    · intro _ _ _ _ _ _ _ h; simp [applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro D σ m ρ ρ' c v hE hD h
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        have plain : (∀ x ∈ D, occC x (uqC σ m (.let d (apC k))).1 = false) →
            ∃ N v', evalCode Q' N ρ' (uqC σ m (.let d (apC k))).1 = .ok v' ∧ VU v v' := fun hD => by
          rw [uqC] at hD ⊢
          simp only [occC, Bool.or_eq_false_iff] at hD
          obtain ⟨N1, a', h1, h2⟩ := ihL D σ m ρ ρ' _ _ hE (fun d hd => (hD d hd).1) ha
          obtain ⟨N2, v', h3, h4⟩ := ihC _ _ _ _ _ k v (hE.insert d.fvarId h2) (fun d hd => (hD d hd).2) hk
          exact ⟨_, v', let_run h1 h3, h4⟩
        rw [apC] at hD ⊢
        unfold apL at hD ⊢
        split at hD
        · rename_i f as hv
          split at hD
          · rename_i hc
            rw [if_pos hc]
            rw [hv] at ha
            cases n with
            | zero => simp [evalLet] at ha
            | succ n =>
              rw [Impure.evalLet_fvar] at ha
              obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' ha
              cases hf : IEnv.find? ρ f with
              | none => rw [hf] at hb; cases hb
              | some u =>
                rw [hf] at hb
                refine chA_run ihA (fun σ2 m2 ρ2 hE2 hD2 => ihC _ _ _ _ _ k v hE2 hD2 hk) as.toList vs σ m ρ ρ' f u
                  (fun h0 => ?_) hE (fun _ => rfl) hc.2 hD hf hvs (applyVal_mono _ hb (by simp) (Nat.le_succ n))
                have := congrArg List.length h0
                rw [Array.length_toList, List.length_nil] at this; omega
          · rename_i hc
            rw [if_neg hc]; exact plain hD
        · exact plain hD
      | jp d k =>
        obtain ⟨j, b, ps, t, w⟩ := d
        rw [evalCode_jp] at h
        have hle := Nat.le_trans (Nat.le_add_right (m + 1) ps.size)
          (uqC_le (rnB σ (ps.toList.map (·.fvarId)) (m + 1)) (m + 1 + ps.size) (apC w))
        rw [apC, uqC] at hD ⊢
        dsimp only at hD ⊢
        split at hD
        case isFalse ho =>
          have ho' := Bool.eq_false_iff.2 ho
          rw [if_neg ho]
          exact ihC _ _ _ _ _ k v ((hE.drop j _).mono hle)
            (fun d hd => (List.mem_cons.1 hd).elim (fun e => e ▸ ho') (hD d)) h
        rename_i ho
        rw [if_pos ho]
        simp only [occC, Bool.or_eq_false_iff] at hD
        have h1 := hE.jp (ps.toList.map (·.fvarId)) w (Nat.le_succ m) (fun d hd => by
          rw [List.length_map, Array.length_toList]; exact (hD d hd).1)
        have h2 := (hE.insert j h1).mono hle
        obtain ⟨N, v', h3, h4⟩ := ihC _ _ _ _ _ k v h2 (fun d hd => (hD d hd).2) h
        refine ⟨N + 1, v', ?_, h4⟩
        rw [evalCode_jp]
        have e1 : jpParams (FunDecl.mk (uN m) b (rnPl ps.toList (m + 1)).toArray t
            (uqC (rnB σ (ps.toList.map (·.fvarId)) (m + 1)) (m + 1 + ps.size) (apC w)).1) =
            uNs (ps.toList.map (·.fvarId)).length (m + 1) := by
          rw [List.length_map]; exact rnPl_ids ps.toList (m + 1)
        rw [e1]
        rw [List.length_map, Array.length_toList] at h3 ⊢
        exact h3
      | jmp j args =>
        rw [apC, uqC] at hD ⊢
        any_goals simp
        simp only [occC, Bool.or_eq_false_iff] at hD
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_uq hE hvs fun d hd => (hD d hd).2
        cases hj : IEnv.find? ρ j with
        | none => rw [hj] at hb; cases hb
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel j w hj (notD (fun d hd => (hD d hd).1) fun d hd => hd)
          rw [hj] at hb
          cases hw2 with
          | jp D1 σ1 m1 ρ1 ρ1' ps c g hg1 hg2 hnew hinj hD1 =>
            simp only at hb
            split at hb
            · rename_i hl
              have hE' : RU D1 σ1 m1 ρ1 ρ1' :=
                ⟨fun x v hx hx' => ⟨g x, hg1 x v hx hx', hg2 x v hx hx'⟩, hnew, hinj⟩
              obtain ⟨N, v', h3, h4⟩ := ihC _ _ _ _ _ c v (hE'.params (beq_iff_eq.1 hl) h2) hD1 hb
              refine ⟨N + 1, v', ?_, h4⟩
              rw [evalCode_jmp, h1, Res.bind_ok, hw1]
              simp only
              rw [if_pos (by rw [uNs_length, vu_len h2]; exact hl)]
              exact h3
            · cases hb
          | _ => cases hb
      | cases cs =>
        obtain ⟨tn, t, x, alts⟩ := cs
        obtain ⟨alts⟩ := alts
        rw [apC, apAs, uqC, uqAs] at hD ⊢
        simp only [occC, occAs, Bool.or_eq_false_iff] at hD
        rw [evalCode_cases] at h
        replace h : (match (IEnv.find? ρ x).bind tagOf with
          | some t => (match altForTag alts t with
            | some code => evalCode Q n ρ code
            | none => .stuck)
          | none => .stuck) = .ok v := h
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ w hx (notD (fun d hd => (hD d hd).1) fun d hd => hd)
          rw [hx] at h
          simp only [Option.bind_some] at h
          cases ht : tagOf w with
          | none => rw [ht] at h; cases h
          | some t =>
            rw [ht] at h
            simp only at h
            cases ha : altForTag alts t with
            | none => rw [ha] at h; cases h
            | some code =>
              rw [ha] at h
              obtain ⟨m', h1, h2⟩ := altForTag_uq (σ := σ) alts m t ha
              obtain ⟨N, v', h3, h4⟩ := ihC _ _ _ _ _ code v (hE.mono h1)
                (fun d hd => occ_altForTag (hD d hd).2 h2) h
              refine ⟨N + 1, v', ?_, h4⟩
              rw [evalCode_cases]
              show (match (IEnv.find? ρ' (σ.ap x)).bind tagOf with
                | some t => (match altForTag (uqAl σ m (apAl alts)).1 t with
                  | some code => evalCode Q' N ρ' code
                  | none => .stuck)
                | none => .stuck) = .ok v'
              rw [hw1]
              simp only [Option.bind_some, tagOf_VU hw2, ht, h2]
              exact h3
      | «return» x =>
        rw [show apC (.return x) = .return x by rw [apC] <;> simp, uqC] at hD ⊢
        simp only [occC] at hD
        rw [evalCode_return] at h
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          rw [hx] at h; cases h
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx (notD hD fun d hd => hd)
          exact ⟨1, w', by rw [evalCode_return, hw1]; rfl, hw2⟩
      | uset x i y k hh =>
        rw [apC, uqC] at hD ⊢
        simp only [occC, Bool.or_eq_false_iff] at hD
        rw [evalCode] at h
        obtain ⟨ρ1, h1, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨ρ1', h2, h3⟩ := setScalar_uq hE h1 (notD (fun d hd => (hD d hd).1.1) fun d hd => hd)
          (notD (fun d hd => (hD d hd).1.2) fun d hd => hd)
        obtain ⟨N, v', h4, h5⟩ := ihC _ _ _ _ _ k v h3 (fun d hd => (hD d hd).2) hk
        exact ⟨N + 1, v', by rw [evalCode, h2, Res.bind_ok]; exact h4, h5⟩
      | sset x i o y t k hh =>
        rw [apC, uqC] at hD ⊢
        simp only [occC, Bool.or_eq_false_iff] at hD
        rw [evalCode] at h
        obtain ⟨ρ1, h1, hk⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨ρ1', h2, h3⟩ := setScalar_uq hE h1 (notD (fun d hd => (hD d hd).1.1) fun d hd => hd)
          (notD (fun d hd => (hD d hd).1.2) fun d hd => hd)
        obtain ⟨N, v', h4, h5⟩ := ihC _ _ _ _ _ k v h3 (fun d hd => (hD d hd).2) hk
        exact ⟨N + 1, v', by rw [evalCode, h2, Res.bind_ok]; exact h4, h5⟩
      | inc x a b c k hh =>
        rw [apC, uqC] at hD ⊢
        simp only [occC, Bool.or_eq_false_iff] at hD
        rw [evalCode] at h
        obtain ⟨N, v', h4, h5⟩ := ihC _ _ _ _ _ k v hE (fun d hd => (hD d hd).2) h
        exact ⟨N + 1, v', by rw [evalCode]; exact h4, h5⟩
      | dec x a b c o k hh =>
        rw [apC, uqC] at hD ⊢
        simp only [occC, Bool.or_eq_false_iff] at hD
        rw [evalCode] at h
        obtain ⟨N, v', h4, h5⟩ := ihC _ _ _ _ _ k v hE (fun d hd => (hD d hd).2) h
        exact ⟨N + 1, v', by rw [evalCode]; exact h4, h5⟩
      | _ => simp [evalCode] at h
    · intro D σ m ρ ρ' l v hE hD h
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h; cases h
        refine ⟨1, _, by rw [rnL, Impure.evalLet_lit] <;> simp, ?_⟩
        cases l <;> constructor
      | erased =>
        rw [Impure.evalLet_erased] at h; cases h
        exact ⟨1, _, by rw [rnL, Impure.evalLet_erased] <;> simp, .erased⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_uq hE hvs hD
        refine ⟨1, ?_⟩
        rw [rnL, Impure.evalLet_ctor, h1, Res.bind_ok, vu_len h2]
        split at hb
        · cases hb; rw [if_pos ‹_›]; exact ⟨_, rfl, .ctor i vs vs' [] h2⟩
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h
        refine ⟨1, ?_⟩
        rw [rnL, Impure.evalLet_oproj]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx (notD hD fun d hd => hd)
          rw [hx] at h
          rw [hw1]
          cases hw2 with
          | ctor ci os os' sc hos =>
            simp only at h ⊢
            cases ho : os[i]? with
            | none => rw [ho] at h; cases h
            | some u =>
              rw [ho] at h; cases h
              obtain ⟨u', hu1, hu2⟩ := vu_at hos ho
              exact ⟨u', by rw [hu1]; rfl, hu2⟩
          | _ => cases h
      | uproj i x =>
        rw [evalLet] at h
        refine ⟨1, ?_⟩
        rw [rnL, evalLet]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx (notD hD fun d hd => hd)
          rw [hx] at h
          rw [hw1, scalarAt_VU hw2]
          refine ⟨v, h, ?_⟩
          unfold scalarAt at h
          split at h
          · rename_i sc _
            cases hs : List.find? (fun q : Nat × Nat => q.1 == i) sc with
            | none => rw [hs] at h; cases h
            | some q => rw [hs] at h; cases h; exact .num _
          · cases h
      | sproj a o x =>
        rw [evalLet] at h
        refine ⟨1, ?_⟩
        rw [rnL, evalLet]
        cases hx : IEnv.find? ρ x with
        | none => rw [hx] at h; cases h
        | some w =>
          obtain ⟨w', hw1, hw2⟩ := hE.rel _ _ hx (notD hD fun d hd => hd)
          rw [hx] at h
          rw [hw1, scalarAt_VU hw2]
          refine ⟨v, h, ?_⟩
          unfold scalarAt at h
          split at h
          · rename_i sc _
            cases hs : List.find? (fun q : Nat × Nat => q.1 == a + o) sc with
            | none => rw [hs] at h; cases h
            | some q => rw [hs] at h; cases h; exact .num _
          · cases h
      | fap f args =>
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_uq hE hvs hD
        obtain ⟨N, v', h3, h4⟩ := ihD f vs vs' v h2 hb
        exact ⟨N + 1, v', by rw [rnL, Impure.evalLet_fap, h1, Res.bind_ok]; exact h3, h4⟩
      | pap f args =>
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_uq hE hvs hD
        refine ⟨1, ?_⟩
        rw [rnL, Impure.evalLet_pap, h1, Res.bind_ok, arity_uq hd hp, vu_len h2]
        cases ha : Q.arity? f with
        | none => rw [ha] at hb; cases hb
        | some ar =>
          rw [ha] at hb
          simp only at hb ⊢
          split at hb
          · cases hb; rw [if_pos ‹_›]; exact ⟨_, rfl, .pap f vs vs' h2⟩
          · cases hb
      | fvar f args =>
        simp only [rnL, occL, Bool.or_eq_false_iff] at hD
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨vs', h1, h2⟩ := argVals_uq hE hvs fun d hd => (hD d hd).2
        cases hx : IEnv.find? ρ f with
        | none => rw [hx] at hb; cases hb
        | some u =>
          obtain ⟨u', hu1, hu2⟩ := hE.rel _ _ hx (notD (fun d hd => (hD d hd).1) fun d hd => hd)
          rw [hx] at hb
          obtain ⟨N, v', h3, h4⟩ := ihA u u' vs vs' v hu2 h2 hb
          exact ⟨N + 1, v', by rw [rnL, Impure.evalLet_fvar, h1, Res.bind_ok, hu1]; exact h3, h4⟩
      | _ => simp [evalLet] at h
    · intro f vs vs' v hvs h
      rw [callDecl_succ] at h
      cases hdf : Q.decl? f with
      | some d =>
        rw [hdf] at h
        simp only at h
        cases hv : d.value with
        | extern _ => simp only [hv] at h; cases h
        | code body =>
          simp only [hv] at h
          split at h
          next hl =>
            have hl' : d.params.size = vs.length := beq_iff_eq.1 hl
            have e0 : (declParams d).length = d.params.size := by simp [declParams]
            have e1 : declParams { d with
                params := (rnPl d.params.toList 0).toArray
                value := .code (uqC (rnB [] (declParams d) 0) d.params.size (apC body)).1 } =
                uNs (declParams d).length 0 := by
              rw [e0]; exact rnPl_ids d.params.toList 0
            have e2 : (rnPl d.params.toList 0).toArray.size = vs'.length := by
              have := congrArg List.length (rnPl_ids d.params.toList 0)
              rw [List.length_map, uNs_length] at this
              rw [vu_len hvs, ← hl', List.size_toArray, this, Array.length_toList]
            have hE := RU.nil.params (ps := declParams d) (by rw [e0]; exact hl') hvs
            rw [Nat.zero_add, e0] at hE
            obtain ⟨N, v', h3, h4⟩ := ihC _ _ _ _ _ body v hE (fun _ hd => (by cases hd)) h
            have e3 : nmD d = { d with
                params := (rnPl d.params.toList 0).toArray
                value := .code (uqC (rnB [] (declParams d) 0) d.params.size (apC body)).1 } := by
              unfold nmD uqD apD
              simp only [hv]; rfl
            refine ⟨N + 1, v', ?_, h4⟩
            rw [callDecl_succ, hd, hdf, Option.map_some, e3]
            simp only
            rw [if_pos (beq_iff_eq.2 e2), e1, e0]
            exact h3
          next => cases h
      | none =>
        refine ⟨1, ?_⟩
        rw [callDecl_succ, hd, hp]
        rw [hdf] at h ⊢
        simp only [Option.map_none] at h ⊢
        cases hpf : Q.prim? f with
        | none => rw [hpf] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hpf] at h
          simp only at h ⊢
          split at h
          · cases hg : g vs with
            | none => rw [hg] at h; cases h
            | some w =>
              rw [hg] at h; cases h
              obtain ⟨w', h1, h2⟩ := hnum f ar g hpf vs vs' _ hvs hg
              rw [if_pos (by rw [vu_len hvs]; assumption), h1]
              exact ⟨w', rfl, h2⟩
          · cases h
    · intro u u' vs vs' v hu hvs h
      cases hvs with
      | nil => rw [applyVal_nil] at h; cases h; exact ⟨1, u', applyVal_nil _ _ _, hu⟩
      | cons hw hws =>
        cases hu with
        | pap f us us' hus =>
          rw [applyVal_cons] at h
          have hall := vu_app hus (.cons hw hws)
          cases ha : Q.arity? f with
          | none => rw [ha] at h; cases h
          | some ar =>
            rw [ha] at h
            simp only at h
            split at h
            · rename_i hl
              cases h
              refine ⟨1, _, ?_, .pap f _ _ hall⟩
              rw [applyVal_cons, arity_uq hd hp, ha]
              simp only [vu_len hall]
              rw [if_pos hl]
            · rename_i hl
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨N1, r', h1, h2⟩ := ihD f _ _ r (vu_take hall ar) hr
              obtain ⟨N2, v', h3, h4⟩ := ihA r r' _ _ v h2 (vu_drop hall ar) hk
              refine ⟨max N1 N2 + 1, v', ?_, h4⟩
              rw [applyVal_cons, arity_uq hd hp, ha]
              simp only [vu_len hall]
              rw [if_neg hl, callDecl_mono _ h1 (by simp) (Nat.le_max_left N1 N2), Res.bind_ok]
              exact applyVal_mono _ h3 (by simp) (Nat.le_max_right N1 N2)
        | _ => simp [applyVal] at h

/-! ## Programs -/

theorem uqP_decl (ds : List (Decl .impure)) (f : Name) : (progC (uqP ds)).decl? f = ((progC ds).decl? f).map uqD := by
  show (ds.map uqD).find? _ = (ds.find? _).map _
  rw [List.find?_map]
  congr 2
  funext d
  simp [uqD_name]

theorem nmP_eq (ds : List (Decl .impure)) : nmP ds = ds.map nmD := by
  unfold nmP uqP apP; rw [List.map_map]; rfl

theorem nmP_decl (ds : List (Decl .impure)) (f : Name) : (progC (nmP ds)).decl? f = ((progC ds).decl? f).map nmD := by
  rw [nmP_eq]
  show (ds.map nmD).find? _ = (ds.find? _).map _
  rw [List.find?_map]
  congr 2
  funext d
  simp [nmD, uqD_name, apD_name]

/-- **The two passes change no numeric result.** -/
theorem callDecl_nmP {ds : List (Decl .impure)} {n : Nat} {f : Name} {k : Nat}
    (h : callDecl (progC ds) n f [] = .ok (.num k)) : ∃ N, callDecl (progC (nmP ds)) N f [] = .ok (.num k) := by
  obtain ⟨N, v', h1, h2⟩ := (uq_aux (nmP_decl ds) rfl (primVU_num (primNum_progC ds)) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact ⟨N, h1⟩

end PureVeir.Proof.RcMain.Gate
