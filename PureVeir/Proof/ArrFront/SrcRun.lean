module

public import PureVeir.Proof.ArrFront.Sem
public import PureVeir.Proof.RcRlink.FrontR
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The source of a program with arrays

`progL ds`: the declarations `ds` with the builtins `natPrimsC` on numbers and the array functions `arrMem`, over λpure
arrays. `callDecl_srcA`: a run of the λpure program with the full table of builtins is a run of the declarations that `root`
reaches, after the pass `subD e` for erased arguments. This is `callDecl_srcD` for programs with arrays.

`prim_rel`: an array function respects every relation of values that goes through arrays by their elements (`RelA`).
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcRlink (srcD)

/-! ## The array functions respect relations -/

/-- A relation of values that relates arrays by their elements and a number to itself only. -/
structure RelA (R : IVal → IVal → Prop) : Prop where
  num : ∀ {n : Nat} {v : IVal}, R (.num n) v → v = .num n
  numI : ∀ n : Nat, R (.num n) (.num n)
  arr : ∀ {v v' : IVal} {xs : List IVal}, R v v' → arrOfI? v = some xs → ∃ xs', arrOfI? v' = some xs' ∧ ListRel R xs xs'
  arrI : ∀ {xs xs' : List IVal}, ListRel R xs xs' → R (arrI xs) (arrI xs')
  byt : ∀ {v v' : IVal} {bs : List Nat}, R v v' → bytesOfI? v = some bs → bytesOfI? v' = some bs
  bytI : ∀ bs : List Nat, R (bytesI bs) (bytesI bs)

section
variable {R : IVal → IVal → Prop}

theorem RelA.toB (hR : RelA R) : RelB bytesOfI? bytesOfI? bytesI bytesI R := ⟨hR.num, hR.numI, hR.byt, hR.bytI⟩

theorem relL_len {l l' : List IVal} (h : ListRel R l l') : l'.length = l.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem relL_at {l l' : List IVal} (h : ListRel R l l') : ∀ i : Nat,
    (l[i]? = none ∧ l'[i]? = none) ∨ ∃ v v', l[i]? = some v ∧ l'[i]? = some v' ∧ R v v' := by
  induction h with
  | nil => exact fun i => .inl ⟨rfl, rfl⟩
  | cons hv _ ih =>
    intro i
    cases i with
    | zero => exact .inr ⟨_, _, rfl, rfl, hv⟩
    | succ i => simpa using ih i

theorem relL_app {l l' m m' : List IVal} (h : ListRel R l l') (hm : ListRel R m m') : ListRel R (l ++ m) (l' ++ m') := by
  induction h with
  | nil => exact hm
  | cons hv _ ih => exact .cons hv ih

theorem relL_set {l l' : List IVal} {v v' : IVal} (h : ListRel R l l') (hv : R v v') : ∀ i : Nat,
    ListRel R (l.set i v) (l'.set i v') := by
  induction h with
  | nil => exact fun i => .nil
  | cons h1 h2 ih =>
    intro i
    cases i with
    | zero => exact .cons hv h2
    | succ i => exact .cons h1 (ih i)

theorem relL_dropLast {l l' : List IVal} (h : ListRel R l l') : ListRel R l.dropLast l'.dropLast := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 ih =>
    cases h2 with
    | nil => exact .nil
    | cons h3 h4 => exact .cons h1 ih

theorem relL_replicate {v v' : IVal} (h : R v v') : ∀ n : Nat, ListRel R (List.replicate n v) (List.replicate n v')
  | 0 => .nil
  | n + 1 => .cons h (relL_replicate h n)

/-- **An array function on related arguments** returns related results. -/
theorem prim_rel (hR : RelA R) {e : MemCall} (he : e ∈ arrMem) {vs vs' : List IVal} {w : IVal} (hv : ListRel R vs vs')
    (h : primRes e.name vs = some w) : ∃ w', primRes e.name vs' = some w' ∧ R w w' := by
  rcases arrMem_cases he with he | he
  case inr =>
    have hn := bytCalls_names e he
    obtain ⟨ar, g, hs⟩ := bytSem_names (dec := bytesOfI?) (enc := bytesI) hn
    obtain ⟨g', h1, h2⟩ := bytSem_rel hR.toB hs
    obtain ⟨w', h3, h4⟩ := h2 hv ((primRes_byt hn hs).1 h)
    exact ⟨w', (primRes_byt hn h1).2 h3, h4⟩
  simp only [arrMemA, arrMCalls, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil] at he
  simp only [decide_true, Bool.and_self, ite_true, reduceCtorEq, decide_false, Bool.false_and, Bool.and_false, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
  have hl := relL_len hv
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [primRes, impurePrims, arrayPrimsI, Option.orElse, hl] at h ⊢ <;>
    split at h <;> try (cases h; done)
  all_goals rename_i hlen; simp only [hlen, ite_true]
  -- `size`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h3, h4⟩ := hR.arr h2 hx
      exact ⟨.num xs'.length, by simp only [h3, Option.map_some], by rw [relL_len h4]; exact hR.numI _⟩
    · cases h
  -- `getInternal`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨xs', h5, h6⟩ := hR.arr h2 hx
      rcases relL_at h6 ‹Nat› with ⟨h7, -⟩ | ⟨v, v', h7, h8, h9⟩
      · rw [h7] at h; cases h
      · rw [h7] at h; cases h
        exact ⟨v', by simp only [h5, Option.bind_some, h8], h9⟩
    · cases h
  -- `get!Internal`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h4
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h5, h6⟩ := hR.arr h3 hx
      simp only [h5, Option.map_some]
      refine ⟨_, rfl, ?_⟩
      rcases relL_at h6 ‹Nat› with ⟨h7, h8⟩ | ⟨v, v', h7, h8, h9⟩
      · rw [h7, h8]; exact h2
      · rw [h7, h8]; exact h9
    · cases h
  -- `set`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | cons h5 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_set h7 h4 _)⟩
    · cases h
  -- `set!`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with
      | cons h4 hv => cases hv with | nil =>
      cases hR.num h3
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_set h7 h4 _)⟩
    · cases h
  -- `push`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_app h7 (.cons h3 .nil))⟩
    · cases h
  -- `pop`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | nil =>
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨xs', h6, h7⟩ := hR.arr h2 hx
      exact ⟨_, by simp only [h6, Option.map_some], hR.arrI (relL_dropLast h7)⟩
    · cases h
  -- `replicate`
  · split at h
    · cases hv with | cons h1 hv => cases hv with | cons h2 hv => cases hv with | cons h3 hv => cases hv with | nil =>
      cases hR.num h2
      cases h
      exact ⟨_, rfl, hR.arrI (relL_replicate h3 _)⟩
    · cases h
  -- `mkEmpty`
  · cases h; exact ⟨_, rfl, hR.arrI .nil⟩
  -- `emptyWithCapacity`
  · cases h; exact ⟨_, rfl, hR.arrI .nil⟩
end

/-- The builtin of an array function returns on the right number of arguments only, or it returns the empty array. -/
theorem primRes_arr {e : MemCall} (he : e ∈ arrMem) {ar : Nat} {g : List IVal → Option IVal}
    (hp : impurePrims false e.name = some (ar, g)) {vs : List IVal} {w : IVal} (h : g vs = some w) :
    primRes e.name vs = some w ∨ (w = arrI [] ∧ ∀ vs, g vs = some w) := by
  rcases arrMem_cases he with he | he
  case inr =>
    have hn := bytCalls_names e he
    exact .inl ((primRes_byt hn ((impurePrims_byt hn).symm.trans hp)).2 h)
  have key : ar = vs.length ∨ (w = arrI [] ∧ ∀ vs, g vs = some w) := by
    simp only [arrMemA, arrMCalls, List.filter_cons, List.filter_nil, List.all_cons, List.all_nil] at he
    simp only [decide_true, Bool.and_self, ite_true, reduceCtorEq, decide_false, Bool.false_and, Bool.and_false, ite_false,
      Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [impurePrims, arrayPrimsI, Option.orElse, Option.some.injEq, Prod.mk.injEq] at hp <;>
      obtain ⟨rfl, rfl⟩ := hp <;> simp only at h <;>
      first
        | (split at h <;> first | exact .inl rfl | cases h; done)
        | (cases h; exact .inr ⟨rfl, fun _ => rfl⟩)
  rcases key with key | key
  · exact .inl (by simp only [primRes, hp, key, ite_true, h])
  · exact .inr key

/-! ## Two relations -/

theorem listOfI?_VR {e : FVarId} : ∀ (v : IVal) {v' : IVal} {xs : List IVal}, VR e v v' → listOfI? v = some xs →
    ∃ xs', listOfI? v' = some xs' ∧ ListRel (VR e) xs xs'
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
      obtain ⟨ys', h3, h4⟩ := listOfI?_VR l h2 hy
      exact ⟨_, by simp only [hi, ite_true, h3]; rfl, .cons h1 h4⟩
    · cases hx
  | .ctor _ [_] _, _, _, _, hx => by simp [listOfI?] at hx
  | .ctor _ (_ :: _ :: _ :: _) _, _, _, _, hx => by simp [listOfI?] at hx
  | .num _, _, _, _, hx => by simp [listOfI?] at hx
  | .str _, _, _, _, hx => by simp [listOfI?] at hx
  | .erased, _, _, _, hx => by simp [listOfI?] at hx
  | .pap _ _, _, _, _, hx => by simp [listOfI?] at hx
  | .jp _ _ _, _, _, _, hx => by simp [listOfI?] at hx

theorem listI_VR {e : FVarId} {xs xs' : List IVal} (h : ListRel (VR e) xs xs') : VR e (listI xs) (listI xs') := by
  induction h with
  | nil => exact .ctor _ _ _ _ .nil
  | cons h1 _ ih => exact .ctor _ _ _ _ (.cons h1 (.cons ih .nil))

/-- An array as a constructor application. -/
theorem arrOfI?_inv {v : IVal} {xs : List IVal} (h : arrOfI? v = some xs) :
    ∃ i l sc, v = .ctor i [l] sc ∧ (i.name == ``Array.mk) = true ∧ listOfI? l = some xs := by
  unfold arrOfI? at h
  split at h
  · split at h
    · rename_i i l sc hi; exact ⟨i, l, sc, rfl, hi, h⟩
    · cases h
  · cases h

theorem nums_VR {e : FVarId} : ∀ {bs : List Nat} {vs : List IVal}, ListRel (VR e) (bs.map .num) vs → vs = bs.map .num
  | [], _, .nil => rfl
  | b :: bs, _, .cons h h' => by cases h; rw [nums_VR h']; rfl

theorem nums_VR_refl {e : FVarId} : ∀ bs : List Nat, ListRel (VR e) (bs.map .num) (bs.map .num)
  | [] => .nil
  | b :: bs => .cons (.num b) (nums_VR_refl bs)

theorem relA_VR (e : FVarId) : RelA (VR e) where
  byt h hx := by
    obtain ⟨i, sc, rfl, hi⟩ := bytesOfI?_inv hx
    cases h with | ctor _ _ _ _ h =>
    rw [nums_VR h]
    simp only [bytesOfI?, hi, ite_true, mapM_numOfI?]
  bytI bs := .ctor _ _ _ _ (nums_VR_refl bs)
  num h := by cases h; rfl
  numI n := .num n
  arr h hx := by
    obtain ⟨i, l, sc, rfl, hi, hl⟩ := arrOfI?_inv hx
    cases h with | ctor _ _ _ _ h => cases h with | cons h1 h => cases h with | nil =>
    obtain ⟨xs', h2, h3⟩ := listOfI?_VR l h1 hl
    exact ⟨xs', by simp only [arrOfI?, hi, ite_true, h2], h3⟩
  arrI h := .ctor _ _ _ _ (.cons (listI_VR h) .nil)

section
variable {S : Name → Prop}

theorem listOfI?_in : ∀ (v : IVal) {xs : List IVal}, VIn S v → listOfI? v = some xs → ∀ x ∈ xs, VIn S x
  | .ctor i [] sc, xs, _, hx => by
    simp only [listOfI?] at hx
    split at hx
    · cases hx; intro x h; cases h
    · cases hx
  | .ctor i [x, l] sc, xs, h, hx => by
    cases h with | ctor _ _ _ h =>
    simp only [listOfI?] at hx
    split at hx
    · obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
      intro y hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact h _ (by simp)
      · exact listOfI?_in l (h l (by simp)) hy y hm
    · cases hx
  | .ctor _ [_] _, _, _, hx => by simp [listOfI?] at hx
  | .ctor _ (_ :: _ :: _ :: _) _, _, _, hx => by simp [listOfI?] at hx
  | .num _, _, _, hx => by simp [listOfI?] at hx
  | .str _, _, _, hx => by simp [listOfI?] at hx
  | .erased, _, _, hx => by simp [listOfI?] at hx
  | .pap _ _, _, _, hx => by simp [listOfI?] at hx
  | .jp _ _ _, _, _, hx => by simp [listOfI?] at hx

theorem listI_in {xs : List IVal} (h : ∀ x ∈ xs, VIn S x) : VIn S (listI xs) := by
  induction xs with
  | nil => exact .ctor _ _ _ fun _ h => by cases h
  | cons x xs ih =>
    refine .ctor _ _ _ fun u hu => ?_
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h _ List.mem_cons_self
    · cases List.mem_singleton.1 hu
      exact ih fun x hx => h x (List.mem_cons_of_mem _ hx)

theorem relL_diag {l : List IVal} (h : ∀ v ∈ l, VIn S v) : ListRel (fun v v' => v = v' ∧ VIn S v) l l := by
  induction l with
  | nil => exact .nil
  | cons v l ih => exact .cons ⟨rfl, h v List.mem_cons_self⟩ (ih fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem relL_diag_in {l l' : List IVal} (h : ListRel (fun v v' => v = v' ∧ VIn S v) l l') : l = l' ∧ ∀ v ∈ l, VIn S v := by
  induction h with
  | nil => exact ⟨rfl, fun _ h => by cases h⟩
  | cons h1 _ ih =>
    refine ⟨by rw [h1.1, ih.1], fun v hv => ?_⟩
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h1.2
    · exact ih.2 v hv

theorem relA_in (S : Name → Prop) : RelA (fun v v' => v = v' ∧ VIn S v) where
  byt h hx := h.1 ▸ hx
  bytI bs := ⟨rfl, .ctor _ _ _ fun u hu => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hu; exact .num n⟩
  num h := h.1.symm
  numI n := ⟨rfl, .num n⟩
  arr {v v' xs} h hx := by
    obtain ⟨rfl, hv⟩ := h
    refine ⟨xs, hx, relL_diag ?_⟩
    obtain ⟨i, l, sc, rfl, -, hl⟩ := arrOfI?_inv hx
    cases hv with | ctor _ _ _ h => exact listOfI?_in l (h l (by simp)) hl
  arrI h := by
    obtain ⟨rfl, hin⟩ := relL_diag_in h
    refine ⟨rfl, .ctor _ _ _ fun u hu => ?_⟩
    cases List.mem_singleton.1 hu
    exact listI_in hin
end

/-! ## The source -/

/-- The builtins of a program with arrays. -/
def arrPrims : List Name := natPrimsC ++ arrMem.map (·.name)

/-- The declarations with the builtins on numbers and the array functions, over λpure arrays. -/
def progL (ds : List (Decl .impure)) : IProg :=
  { decl? := (IProg.ofDecls ds).decl?, prim? := fun f => if f ∈ arrPrims then impurePrims false f else none }

theorem primVR_progL (e : FVarId) (ds : List (Decl .impure)) : PrimVR e (progL ds) := by
  intro f ar g h vs vs' w hv hw
  simp only [progL] at h
  split at h
  · rename_i hf
    rcases List.mem_append.1 hf with hf | hf
    · exact (primNum_progC ds).rel f ar g (by simp only [progC, hf, ite_true]; exact h) vs vs' w hv hw
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
      rcases primRes_arr hc h hw with hr | ⟨rfl, hr⟩
      case inr => exact ⟨_, hr vs', (relA_VR e).arrI .nil⟩
      obtain ⟨w', h1, h2⟩ := prim_rel (relA_VR e) hc hv hr
      refine ⟨w', ?_, h2⟩
      simp only [primRes, h] at h1
      split at h1
      · exact h1
      · cases h1
  · cases h

/-- **The pass for erased arguments changes no numeric result** of a program with arrays. -/
theorem callDecl_subL {e : FVarId} {ds : List (Decl .impure)} (hok : ds.all (okD e) = true) {n : Nat} {f : Name}
    {k : Nat} (h : callDecl (progL ds) n f [] = .ok (.num k)) :
    callDecl (progL (ds.map (subD e))) (2 * n) f [] = .ok (.num k) := by
  have hd : ∀ f, (progL (ds.map (subD e))).decl? f = ((progL ds).decl? f).map (subD e) := by
    intro f
    show (ds.map (subD e)).find? _ = (ds.find? _).map _
    rw [List.find?_map]
    congr 2
    funext d
    simp [subD_name]
  obtain ⟨v', h1, h2⟩ := (sub_aux hd rfl (primVR_progL e ds)
    (fun f d hf => List.all_eq_true.1 hok d (IProg.ofDecls_decl hf).1) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact h1

theorem agree_progL {S : Name → Prop} {ds ds' : List (Decl .impure)}
    (hd : ∀ f, S f → (progC ds).decl? f = (progC ds').decl? f)
    (hcl : ∀ f d b, S f → (progC ds).decl? f = some d → d.value = .code b → CodeIn S b)
    (hb : ∀ f, S f → (progC ds).decl? f = none → f ∈ arrPrims) : Agree S (progFull ds) (progL ds') where
  decl := hd
  prim f hf hn := by
    have := hb f hf hn
    simp only [progFull, progL, this, ite_true]
  closed := hcl
  res f hf hn ar g hp vs w hvs hw := by
    rcases List.mem_append.1 (hb f hf hn) with hm | hm
    · obtain ⟨-, m, rfl⟩ := primNum_progC ds f ar g (by simp only [progC, hm, ite_true]; exact hp) vs w hw
      exact .num m
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hm
      rcases primRes_arr hc hp hw with hr | ⟨rfl, -⟩
      case inr => exact ((relA_in S).arrI .nil).2
      obtain ⟨w', -, h2⟩ := prim_rel (relA_in S) hc (relL_diag hvs) hr
      exact h2.2

/-- **The check of the λpure program**: the reached names are closed, `subD e` applies, and the builtins are those on numbers
    and the array functions. -/
def srcA (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let R := reachD root ds
  closedB root R ds && (keep R ds).all (okD e) && (bsOf R ds).all (fun f => decide (f ∈ arrPrims)) &&
  decide (root ∈ (dsOf e R ds).map (·.name))

/-- **A run of the λpure program** with all builtins is a run of the source of the passes. -/
theorem callDecl_srcA {e : FVarId} {root : Name} {ds : List (Decl .impure)} (h : srcA e root ds = true) {n k : Nat}
    (hr : callDecl (progFull ds) n root [] = .ok (.num k)) :
    callDecl (progL (srcD e root ds)) (2 * n) root [] = .ok (.num k) := by
  simp only [srcA, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  refine callDecl_subL (List.all_eq_true.2 h3) (callDecl_agree (S := (· ∈ reachD root ds))
    (agree_progL (fun f hf => (keep_decl hf).symm) (fun f d b hf hd hv g hg => ?_)
      fun f hf hn => h4 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)) (by simpa using h1) hr)
  have := h2 f hf g (by unfold refsN; rw [hd]; exact (mem_refsD hv).2 hg)
  simpa using this

end PureVeir.Proof.ArrFront
