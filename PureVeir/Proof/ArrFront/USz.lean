module

public import PureVeir.Compiler.ArrUSize
public import PureVeir.Proof.ArrFront.PartA
import all PureVeir.Semantics.Builtins
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Indices of the type `USize` as numbers: the proof

`callDecl_usz`: a run of the source `progSrc ds` with a numeric result is a run of `progFull (uszDs ds)`. Both programs compute the same
values; only the code of join points and the names of closures differ (`uV`). The added functions take a fixed number of
steps, so the depth of the run grows by a constant.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront.USz

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-! ## The values of the new program -/

mutual
  /-- The value in the new program. -/
  def uV : IVal → IVal
    | .erased => .erased
    | .num n => .num n
    | .str s => .str s
    | .ctor i os sc => .ctor i (uVs os) sc
    | .pap g us => .pap (uszRen g) (uVs us)
    | .jp env ps b => .jp (uVE env) ps (uszK b)
  def uVs : List IVal → List IVal
    | [] => []
    | v :: vs => uV v :: uVs vs
  def uVE : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | p :: ρ => uVQ p :: uVE ρ
  def uVQ : FVarId × IVal → FVarId × IVal
    | (x, v) => (x, uV v)
end

theorem uVs_eq (vs : List IVal) : uVs vs = vs.map uV := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [uVs, ih]

abbrev uE (ρ : IEnv) : IEnv := ρ.map fun p => (p.1, uV p.2)

theorem uVE_eq (ρ : IEnv) : uVE ρ = uE ρ := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [uVE, uVQ, ih]

@[simp] theorem uV_num (n : Nat) : uV (.num n) = .num n := by simp [uV]
@[simp] theorem uV_str (s : String) : uV (.str s) = .str s := by simp [uV]
@[simp] theorem uV_erased : uV .erased = .erased := by simp [uV]
@[simp] theorem uV_ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
    uV (.ctor i os sc) = .ctor i (os.map uV) sc := by simp [uV, uVs_eq]
@[simp] theorem uV_pap (g : Name) (us : List IVal) : uV (.pap g us) = .pap (uszRen g) (us.map uV) := by simp [uV, uVs_eq]
@[simp] theorem uV_jp (ρ : IEnv) (ps : List FVarId) (b : Code .impure) :
    uV (.jp ρ ps b) = .jp (uE ρ) ps (uszK b) := by simp [uV, uVE_eq]

theorem find_uE (ρ : IEnv) (x : FVarId) : IEnv.find? (uE ρ) x = (IEnv.find? ρ x).map uV := by
  unfold IEnv.find?
  rw [List.find?_map, Option.map_map, Option.map_map]
  rfl

theorem bind_uE (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    uE (bindParams ρ ps vs) = bindParams (uE ρ) ps (vs.map uV) := by
  simp only [uE, bindParams, List.map_append, List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => rfl
  | cons p ps ih => cases vs with
    | nil => rfl
    | cons v vs => simp [ih]

theorem argVals_uE {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal} (h : argVals ρ args = .ok vs) :
    argVals (uE ρ) args = .ok (vs.map uV) := by
  unfold argVals at h ⊢
  generalize args.toList = l at h
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at h ⊢; cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h⟩ := RCPass.Res.bind_eq_ok' h
    obtain ⟨ws, h2, h⟩ := RCPass.Res.bind_eq_ok' h
    cases h
    have key : argVal (uE ρ) a = .ok (uV v) := by
      cases a with
      | fvar x => simp only [argVal, find_uE]; rw [ofOption_ok h1]; rfl
      | erased => cases h1; simp [argVal]
      | type t => cases h1; simp [argVal]
    rw [key, Res.bind_ok, ih h2, Res.bind_ok]; rfl

theorem tagOf_uV (v : IVal) : tagOf (uV v) = tagOf v := by cases v <;> simp [tagOf]

theorem scalarAt_uV {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) :
    scalarAt (v.map uV) k = .ok (uV w) := by
  unfold scalarAt at h
  split at h
  · have := ofOption_ok h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 this
    simp only [Option.map_some, uV_ctor, scalarAt, hp, uV_num]; rfl
  · cases h

theorem setScalar_uV {ρ ρ' : IEnv} {x y : FVarId} {k : Nat} (h : setScalar ρ x y k = .ok ρ') :
    setScalar (uE ρ) x y k = .ok (uE ρ') := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m hx hy
    cases h
    simp [setScalar, find_uE, hx, hy]
  · cases h

theorem altForTag_usz (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (uszK a.getCode)) t = (altForTag alts t).map uszK := by
  unfold altForTag
  refine RCPass.orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h => simp only [RC.altWith, Alt.getCode]; split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem uszF_value (d : FunDecl .impure) (c : Code .impure) : (uszF d c).value = c := by cases d; rfl
theorem uszF_id (d : FunDecl .impure) (c : Code .impure) : (uszF d c).fvarId = d.fvarId := by cases d; rfl
theorem uszF_params (d : FunDecl .impure) (c : Code .impure) : jpParams (uszF d c) = jpParams d := by
  cases d; simp [jpParams, uszF, FunDecl.params, uszP]
theorem uszD_params (d : Decl .impure) : declParams (uszD d) = declParams d := by simp [declParams, uszD, uszP]
theorem uszD_size (d : Decl .impure) : (uszD d).params.size = d.params.size := by simp [uszD]

/-! ## The simulation -/

/-- The steps that an added function takes at most. -/
def cU : Nat := 30

/-- **The premises on the two programs.** -/
structure Sim (Q Q' : IProg) : Prop where
  decl : ∀ f d, Q.decl? f = some d → uszRen f = f ∧ Q'.decl? f = some (uszD d)
  arity : ∀ f ar g, Q.decl? f = none → Q.prim? f = some (ar, g) → Q'.arity? (uszRen f) = some ar
  prim : ∀ f ar g, Q.decl? f = none → Q.prim? f = some (ar, g) → ∀ vs w, vs.length = ar → g vs = some w →
    callDecl Q' cU (uszRen f) (vs.map uV) = .ok (uV w)

variable {Q Q' : IProg}

theorem Sim.ar (h : Sim Q Q') {f : Name} {ar : Nat} (hf : Q.arity? f = some ar) : Q'.arity? (uszRen f) = some ar := by
  unfold IProg.arity? at hf
  cases hd : Q.decl? f with
  | some d =>
    rw [hd] at hf; cases hf
    obtain ⟨h1, h2⟩ := h.decl f d hd
    rw [h1]; unfold IProg.arity?; rw [h2]; simp only [uszD_size]
  | none =>
    rw [hd] at hf
    obtain ⟨⟨ar', g⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact h.arity f _ g hd hp

theorem sim_aux (hS : Sim Q Q') : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v → evalCode Q' (cU + n) (uE ρ) (uszK c) = .ok (uV v)) ∧
    (∀ ρ l v, evalLet Q n ρ l = .ok v → evalLet Q' (cU + n) (uE ρ) (uszLV l) = .ok (uV v)) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v → callDecl Q' (cU + n) (uszRen f) (vs.map uV) = .ok (uV v)) ∧
    (∀ u vs v, applyVal Q n u vs = .ok v → applyVal Q' (cU + n) (uV u) (vs.map uV) = .ok (uV v)) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      show evalCode Q' (cU + n + 1) (uE ρ) (uszK c) = _
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        rw [uszK, evalCode_let, ihL _ _ _ ha, Res.bind_ok]
        exact ihC _ _ _ hk
      | jp d k =>
        rw [evalCode_jp] at h
        rw [uszK, evalCode_jp, uszF_value, uszF_id, uszF_params, ← uV_jp]
        exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show uszK (.jmp j args) = .jmp j args by rw [uszK] <;> simp, evalCode_jmp, argVals_uE hvs, Res.bind_ok, find_uE]
        revert hb
        cases hj : IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only [Option.map_some, uV_jp, List.length_map] at hb ⊢
            split at hb
            · rw [ite_eq_left ‹_›, ← bind_uE]; exact ihC _ _ _ hb
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h
        have e1 : (cs.alts.attach.map fun (x : {a // a ∈ cs.alts}) => RC.altWith x.1 (uszK x.1.getCode)).toList =
            cs.alts.toList.map fun a => RC.altWith a (uszK a.getCode) := by simp
        rw [uszK, evalCode_cases, RCPass.updateAlts_discr, RCPass.updateAlts_alts, e1, find_uE]
        have e2 : ((IEnv.find? ρ cs.discr).map uV).bind tagOf = (IEnv.find? ρ cs.discr).bind tagOf := by
          cases IEnv.find? ρ cs.discr with
          | none => rfl
          | some w => exact tagOf_uV w
        rw [e2]
        revert h
        cases (IEnv.find? ρ cs.discr).bind tagOf with
        | none => intro h; cases h
        | some t =>
          simp only [altForTag_usz]
          cases altForTag cs.alts.toList t with
          | none => intro h; cases h
          | some code => exact ihC _ _ _
      | «return» x =>
        rw [evalCode_return] at h
        rw [show uszK (.return x) = .return x by rw [uszK] <;> simp, evalCode_return, find_uE, ofOption_ok h]; rfl
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [uszK, evalCode_uset, setScalar_uV h1, Res.bind_ok]
        exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        rw [uszK, evalCode_sset, setScalar_uV h1, Res.bind_ok]
        exact ihC _ _ _ h2
      | inc x m c p k => rw [evalCode_inc] at h; rw [uszK, evalCode_inc]; exact ihC _ _ _ h
      | dec x m c p o k => rw [evalCode_dec] at h; rw [uszK, evalCode_dec]; exact ihC _ _ _ h
      | _ => simp [evalCode] at h
    · intro ρ l v h
      show evalLet Q' (cU + n + 1) (uE ρ) (uszLV l) = _
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h; cases h
        cases l <;> simp [uszLV, Impure.evalLet_lit, litVal]
      | erased => rw [Impure.evalLet_erased] at h; cases h; rw [uszLV, Impure.evalLet_erased] <;> simp
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show uszLV (.ctor i args) = .ctor i args from rfl, Impure.evalLet_ctor, argVals_uE hvs, Res.bind_ok, List.length_map]
        split at hb
        · cases hb; rw [ite_eq_left ‹_›, uV_ctor]
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h
        rw [show uszLV (.oproj i x) = .oproj i x from rfl, Impure.evalLet_oproj, find_uE]
        revert h
        cases IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            simp only [Option.map_some, uV_ctor, List.getElem?_map, ofOption_ok h]; rfl
          | _ => intro h; cases h
      | uproj i x =>
        rw [Impure.evalLet_uproj] at h
        rw [show uszLV (.uproj i x) = .uproj i x from rfl, Impure.evalLet_uproj, find_uE]; exact scalarAt_uV h
      | sproj m off x =>
        rw [Impure.evalLet_sproj] at h
        rw [show uszLV (.sproj m off x) = .sproj m off x from rfl, Impure.evalLet_sproj, find_uE]; exact scalarAt_uV h
      | fap f args =>
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show uszLV (.fap f args) = .fap (uszRen f) args from rfl, Impure.evalLet_fap, argVals_uE hvs, Res.bind_ok]
        exact ihD _ _ _ hb
      | pap f args =>
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show uszLV (.pap f args) = .pap (uszRen f) args from rfl, Impure.evalLet_pap, argVals_uE hvs, Res.bind_ok]
        revert hb
        cases ha : Q.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only [hS.ar ha, List.length_map] at hb ⊢
          split at hb
          · cases hb; rw [ite_eq_left ‹_›, uV_pap]
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        rw [show uszLV (.fvar f args) = .fvar f args from rfl, Impure.evalLet_fvar, argVals_uE hvs, Res.bind_ok, find_uE]
        revert hb
        cases IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u => exact ihA _ _ _
      | _ => simp [evalLet] at h
    · intro f vs v h
      cases hd : Q.decl? f with
      | some d =>
        obtain ⟨h1, h2⟩ := hS.decl f d hd
        show callDecl Q' (cU + n + 1) _ _ = _
        rw [callDecl_succ, hd] at h
        rw [h1, callDecl_succ, h2]
        cases hv : d.value with
        | code body =>
          have hv' : (uszD d).value = .code (uszK body) := by simp [uszD, hv]
          simp only [hv, hv', uszD_size, uszD_params, List.length_map] at h ⊢
          split at h
          · rw [ite_eq_left ‹_›]
            have := ihC _ _ _ h
            rwa [bind_uE] at this
          · cases h
        | extern e => simp only [hv] at h; cases h
      | none =>
        rw [callDecl_succ, hd] at h
        simp only at h
        cases hp : Q.prim? f with
        | none => rw [hp] at h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          rw [hp] at h
          simp only at h
          split at h
          · rename_i hl
            exact callDecl_mono _ (hS.prim f ar g hd hp vs v (beq_iff_eq.1 hl).symm (ofOption_ok h)) (by simp) (Nat.le_add_right _ _)
          · cases h
    · intro u vs v h
      show applyVal Q' (cU + n + 1) _ _ = _
      cases vs with
      | nil => rw [applyVal_nil] at h; cases h; exact applyVal_nil _ _ _
      | cons w ws =>
        cases u with
        | pap f us =>
          rw [applyVal_cons] at h
          rw [uV_pap, List.map_cons, applyVal_cons, ← List.map_cons, ← List.map_append]
          revert h
          cases ha : Q.arity? f with
          | none => intro h; cases h
          | some ar =>
            intro h
            simp only [hS.ar ha, List.length_map] at h ⊢
            split at h
            · cases h; rw [ite_eq_left ‹_›, uV_pap]
            · rw [ite_eq_right ‹_›]
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              have h1 := ihD _ _ _ hr
              rw [List.map_take] at h1
              rw [h1, Res.bind_ok, ← List.map_drop]
              exact ihA _ _ _ hk
        | _ => simp [applyVal] at h

/-! ## The builtins on the values of the new program -/

theorem listOfI?_uV : ∀ v : IVal, listOfI? (uV v) = (listOfI? v).map (·.map uV)
  | .ctor i [] sc => by simp only [uV_ctor, List.map_nil, listOfI?]; split <;> rfl
  | .ctor i [x, l] sc => by
    simp only [uV_ctor, List.map_cons, List.map_nil, listOfI?, listOfI?_uV l]
    split
    · cases listOfI? l <;> rfl
    · rfl
  | .ctor _ [_] _ => by simp [listOfI?]
  | .ctor _ (_ :: _ :: _ :: _) _ => by simp [listOfI?]
  | .num _ => by simp [listOfI?]
  | .str _ => by simp [listOfI?]
  | .erased => by simp [listOfI?]
  | .pap _ _ => by simp [listOfI?]
  | .jp _ _ _ => by simp [listOfI?]

theorem arrOfI?_uV (v : IVal) : arrOfI? (uV v) = (arrOfI? v).map (·.map uV) := by
  cases v with
  | ctor i os sc =>
    match os with
    | [l] => simp only [uV_ctor, List.map_cons, List.map_nil, arrOfI?, listOfI?_uV]; split <;> rfl
    | [] => simp [arrOfI?]
    | _ :: _ :: _ => simp [arrOfI?]
  | _ => simp [arrOfI?]

theorem uV_listI (xs : List IVal) : uV (listI xs) = listI (xs.map uV) := by
  induction xs with
  | nil => simp [listI]
  | cons x xs ih => simp [listI, ih]

theorem uV_arrI (xs : List IVal) : uV (arrI xs) = arrI (xs.map uV) := by simp [arrI, uV_listI]

theorem toMono?_uV (v : IVal) : toMono? (uV v) = toMono? v := by
  cases v with
  | ctor i os sc =>
    match os with
    | [] => simp [toMono?]
    | [x] => cases x <;> simp [toMono?]
    | _ :: _ :: _ => simp [toMono?]
  | _ => simp [toMono?]

theorem ofMono?_uV {x : Val} {w : IVal} (h : ofMono? x = some w) : uV w = w := by
  unfold ofMono? at h
  split at h <;> (try split at h) <;> (try split at h) <;> first | (cases h; done) | (cases h; simp [intI])

theorem mapM_uV (vs : List IVal) : (vs.map uV).mapM toMono? = vs.mapM toMono? := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.mapM_cons, toMono?_uV, ih]

theorem array_uV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : arrayPrimsI f = some (ar, g)) {vs : List IVal}
    {w : IVal} (h : g vs = some w) : g (vs.map uV) = some (uV w) := by
  unfold arrayPrimsI at hp
  split at hp <;> first | (cases hp; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
  all_goals first
    | (cases h; simp [uV_arrI]; done)
    | (split at h <;> first
        | (cases h; done)
        | (obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
           simp [arrOfI?_uV, listOfI?_uV, hx, uV_arrI, uV_listI, List.map_set]; done)
        | (cases h; simp [uV_arrI]; done)
        | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
           simp only [List.map_cons, List.map_nil, uV_num, arrOfI?_uV, hx, Option.map_some, Option.bind_some, List.getElem?_map, h]
           done)
        | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
           obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
           obtain ⟨y, h2, h⟩ := Option.bind_eq_some_iff.1 h
           cases h
           simp [arrOfI?_uV, hx, h1, h2, uV_arrI, List.map_set]))

theorem numOfI?_uV (v : IVal) : numOfI? (uV v) = numOfI? v := by cases v <;> simp [numOfI?]

theorem mapM_numOfI?_uV (vs : List IVal) : (vs.map uV).mapM numOfI? = vs.mapM numOfI? := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [List.map_cons, List.mapM_cons, numOfI?_uV, ih]

theorem bytesOfI?_uV (v : IVal) : bytesOfI? (uV v) = bytesOfI? v := by
  cases v <;> simp only [bytesOfI?, mapM_numOfI?_uV, uV_ctor, uV_num, uV_str, uV_erased, uV_pap, uV_jp]

theorem uV_bytesI (bs : List Nat) : uV (bytesI bs) = bytesI bs := by simp [bytesI, Function.comp_def]

theorem bytes_uV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : bytePrimsI f = some (ar, g)) {vs : List IVal}
    {w : IVal} (h : g vs = some w) : g (vs.map uV) = some (uV w) := by
  unfold bytePrimsI bytSem at hp
  split at hp <;> first | (cases hp; done) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
    split at h <;> first | (cases h; done) | skip
  all_goals first
    | (cases h; simp [uV_bytesI]; done)
    | (obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 h
       simp [bytesOfI?_uV, hx, uV_bytesI]; done)
    | (obtain ⟨xs, hx, h⟩ := Option.bind_eq_some_iff.1 h
       obtain ⟨ys, hy, rfl⟩ := Option.map_eq_some_iff.1 h
       simp [bytesOfI?_uV, hx, hy, uV_bytesI, boolI])

theorem misc_uV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : miscPrimsI f = some (ar, g)) {vs : List IVal}
    {w : IVal} (h : g vs = some w) : g (vs.map uV) = some (uV w) := by
  unfold miscPrimsI at hp
  split at hp <;> first | (cases hp; done) | (exact bytes_uV hp h) | skip
  all_goals
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    obtain ⟨-, rfl⟩ := hp
    simp only at h ⊢
    split at h <;> first | (cases h; done) | skip
    cases h
    simp [boolI, intI]

theorem prim_uV {f : Name} {ar : Nat} {g : List IVal → Option IVal} (hp : impurePrims false f = some (ar, g))
    {vs : List IVal} {w : IVal} (h : g vs = some w) : g (vs.map uV) = some (uV w) := by
  unfold impurePrims at hp
  cases h1 : arrayPrimsI f with
  | some p => rw [h1] at hp; cases hp; exact array_uV h1 h
  | none =>
    rw [h1] at hp
    simp only [Option.orElse] at hp
    cases h2 : miscPrimsI f with
    | some p => rw [h2] at hp; cases hp; exact misc_uV h2 h
    | none =>
      rw [h2] at hp
      simp only at hp
      cases h3 : v436PrimsI f with
      | some p =>
        rw [h3] at hp; cases hp
        unfold v436PrimsI at h3
        split at h3
        · cases h3
          simp only at h
          split at h
          · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
            simp [tagOf_uV, ht]
          · cases h
        · cases h3
      | none =>
        rw [h3] at hp
        simp only at hp
        obtain ⟨b, -, hb⟩ := Option.map_eq_some_iff.1 hp
        cases hb
        simp only [mapM_uV] at h ⊢
        rw [h]
        obtain ⟨us, -, h⟩ := Option.bind_eq_some_iff.1 h
        obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
        rw [ofMono?_uV h]

/-! ## The two programs -/

local macro "uprim" : tactic =>
  `(tactic| (rw [srcPrims, ite_eq_right (by simp)]; exact impurePrims_uint rfl rfl rfl rfl (by simp [Mono.uintPrims, Mono.uintTypes, Mono.uintOp])))

theorem s_decLt : srcPrims ``USize.decLt = some (ofMono (Mono.ub fun a b => decide (a < b))) := by uprim
theorem s_decLe : srcPrims ``USize.decLe = some (ofMono (Mono.ub fun a b => decide (a ≤ b))) := by uprim
theorem s_decEq : srcPrims ``USize.decEq = some (ofMono (Mono.ub (· == ·))) := by uprim
theorem s_ofNat : srcPrims ``USize.ofNat = some (ofMono (Mono.u1 System.Platform.numBits id)) := by uprim
theorem s_toNat : srcPrims ``USize.toNat = some (ofMono (Mono.u1 System.Platform.numBits id)) := by uprim
theorem s_add : srcPrims ``USize.add = some (ofMono (Mono.u2 System.Platform.numBits (· + ·))) := by uprim
theorem s_mul : srcPrims ``USize.mul = some (ofMono (Mono.u2 System.Platform.numBits (· * ·))) := by uprim
theorem s_sub : srcPrims ``USize.sub = some (ofMono (Mono.u2 System.Platform.numBits fun a b => a + (2 ^ System.Platform.numBits - b))) := by
  uprim
theorem s_uget : srcPrims ``Array.uget = impurePrims false ``Array.getInternal := by
  rw [srcPrims, ite_eq_right (by simp)]; rfl
theorem s_uset : srcPrims ``Array.uset = impurePrims false ``Array.set := by
  rw [srcPrims, ite_eq_right (by simp)]; rfl

theorem ren_self {f : Name} (h : srcPrims f = none) : uszRen f = f := by
  unfold uszRen
  split <;> first
    | rfl
    | (exfalso
       first
        | (rw [s_decLt] at h; cases h) | (rw [s_decLe] at h; cases h) | (rw [s_decEq] at h; cases h) | (rw [s_ofNat] at h; cases h)
        | (rw [s_toNat] at h; cases h) | (rw [s_add] at h; cases h) | (rw [s_mul] at h; cases h) | (rw [s_sub] at h; cases h)
        | (rw [s_uget] at h; cases h) | (rw [s_uset] at h; cases h) | (rw [srcPrims, ite_eq_left rfl] at h; cases h))

/-! ### The builtins on `USize` take numbers -/

theorem dec_bool (b : Bool) : ofMono? (boolV b) = some (boolI b) := by cases b <;> simp [boolV, ofMono?, boolI]

theorem toMono?_nat {v : IVal} {n : Nat} (h : toMono? v = some (.nat n)) : v = .num n := by
  unfold toMono? at h
  split at h <;> (try split at h) <;> cases h
  rfl

theorem mapM_nats : ∀ {vs : List IVal} {l : List Nat}, vs.mapM toMono? = some (l.map .nat) → vs = l.map .num
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | v :: vs, l, h => by
    rw [List.mapM_cons] at h
    obtain ⟨x, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨xs, h2, h⟩ := Option.bind_eq_some_iff.1 h
    cases l with
    | nil => cases h
    | cons n l =>
      simp only [List.map_cons, Option.pure_def, Option.some.injEq, List.cons.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [toMono?_nat h1, mapM_nats h2]; rfl

theorem mono_inv {b : Nat × (List Val → Option Val)} {vs : List IVal} {w : IVal} (h : (ofMono b).2 vs = some w) :
    ∃ us x, vs.mapM toMono? = some us ∧ b.2 us = some x ∧ ofMono? x = some w := by
  obtain ⟨us, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨x, h2, h⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨us, x, h1, h2, h⟩

theorem ub_inv {f : Nat → Nat → Bool} {vs : List IVal} {w : IVal} (h : (ofMono (Mono.ub f)).2 vs = some w) :
    ∃ a b, vs = [.num a, .num b] ∧ w = boolI (f a b) := by
  obtain ⟨us, x, h1, h2, h3⟩ := mono_inv h
  simp only [Mono.ub] at h2
  split at h2 <;> cases h2
  rw [dec_bool] at h3; cases h3
  exact ⟨_, _, mapM_nats (l := [_, _]) h1, rfl⟩

theorem u2_inv {n : Nat} {f : Nat → Nat → Nat} {vs : List IVal} {w : IVal} (h : (ofMono (Mono.u2 n f)).2 vs = some w) :
    ∃ a b, vs = [.num a, .num b] ∧ w = .num (f a b % 2 ^ n) := by
  obtain ⟨us, x, h1, h2, h3⟩ := mono_inv h
  simp only [Mono.u2] at h2
  split at h2 <;> cases h2
  cases h3
  exact ⟨_, _, mapM_nats (l := [_, _]) h1, rfl⟩

theorem u1_inv {n : Nat} {f : Nat → Nat} {vs : List IVal} {w : IVal} (h : (ofMono (Mono.u1 n f)).2 vs = some w) :
    ∃ a, vs = [.num a] ∧ w = .num (f a % 2 ^ n) := by
  obtain ⟨us, x, h1, h2, h3⟩ := mono_inv h
  simp only [Mono.u1] at h2
  split at h2 <;> cases h2
  cases h3
  exact ⟨_, mapM_nats (l := [_]) h1, rfl⟩

/-! ### The added functions -/

/-- What the added functions need of the program. -/
structure Fns (Q : IProg) : Prop where
  nat : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod],
    Q.decl? f = none ∧ Q.prim? f = impurePrims false f
  fns : ∀ d ∈ uszFns, Q.decl? d.name = some d

theorem find_hd (ρ : IEnv) (i : Nat) (v : IVal) : IEnv.find? ((uszV i, v) :: ρ) (uszV i) = some v := by
  simp [IEnv.find?]
theorem find_tl {ρ : IEnv} {i j : Nat} {v : IVal} (h : i ≠ j) : IEnv.find? ((uszV i, v) :: ρ) (uszV j) = IEnv.find? ρ (uszV j) := by
  rw [IEnv.find?_cons, ite_eq_right (by simp [uszV, h])]

section
variable {Q : IProg} {ρ : IEnv} {n i j : Nat} {a b : Nat}

theorem op_nat {f : Name} {g : List IVal → Option IVal} {va vb w : IVal} (hd : Q.decl? f = none) (hp : Q.prim? f = some (2, g))
    (hi : IEnv.find? ρ (uszV i) = some va) (hj : IEnv.find? ρ (uszV j) = some vb) (hg : g [va, vb] = some w) :
    evalLet Q (n + 2) ρ (uszOp f i j) = .ok w := by
  rw [uszOp, Impure.evalLet_fap]
  have : argVals ρ #[.fvar (uszV i), .fvar (uszV j)] = .ok [va, vb] := by
    simp only [argVals, List.mapM_cons, List.mapM_nil, argVal, hi, hj]; rfl
  rw [this, Res.bind_ok, callDecl_succ, hd]
  simp only [hp, List.length_cons, List.length_nil, hg]; rfl

variable (hQ : Fns Q) (hi : IEnv.find? ρ (uszV i) = some (.num a)) (hj : IEnv.find? ρ (uszV j) = some (.num b))
include hQ hi hj

theorem op_add : evalLet Q (n + 2) ρ (uszOp ``Nat.add i j) = .ok (.num (a + b)) :=
  have h := hQ.nat ``Nat.add (by simp); op_nat h.1 (h.2.trans rfl) hi hj rfl
theorem op_sub : evalLet Q (n + 2) ρ (uszOp ``Nat.sub i j) = .ok (.num (a - b)) :=
  have h := hQ.nat ``Nat.sub (by simp); op_nat h.1 (h.2.trans rfl) hi hj rfl
theorem op_mul : evalLet Q (n + 2) ρ (uszOp ``Nat.mul i j) = .ok (.num (a * b)) :=
  have h := hQ.nat ``Nat.mul (by simp); op_nat h.1 (h.2.trans rfl) hi hj rfl
theorem op_mod : evalLet Q (n + 2) ρ (uszOp ``Nat.mod i j) = .ok (.num (a % b)) :=
  have h := hQ.nat ``Nat.mod (by simp); op_nat h.1 (h.2.trans rfl) hi hj rfl
omit hi hj in
theorem call_dec {f : Name} (hf : f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod])
    {g : List IVal → Option IVal} {va vb w : IVal} (hp : impurePrims false f = some (2, g)) (hg : g [va, vb] = some w) :
    callDecl Q (n + 1) f [va, vb] = .ok w := by
  have h := hQ.nat f hf
  rw [callDecl_succ, h.1]
  simp only [h.2, hp, List.length_cons, List.length_nil, hg]; rfl

omit hi hj in
theorem call_decLt : callDecl Q (n + 1) ``Nat.decLt [.num a, .num b] = .ok (boolI (decide (a < b))) :=
  call_dec hQ (by simp) rfl (dec_bool (decide (a < b)))
omit hi hj in
theorem call_decLe : callDecl Q (n + 1) ``Nat.decLe [.num a, .num b] = .ok (boolI (decide (a ≤ b))) :=
  call_dec hQ (by simp) rfl (dec_bool (decide (a ≤ b)))
omit hi hj in
theorem call_decEq : callDecl Q (n + 1) ``Nat.decEq [.num a, .num b] = .ok (boolI (a == b)) :=
  call_dec hQ (by simp) rfl (dec_bool (a == b))

theorem op_decLt : evalLet Q (n + 2) ρ (uszOp ``Nat.decLt i j) = .ok (boolI (decide (a < b))) :=
  have h := hQ.nat ``Nat.decLt (by simp); op_nat h.1 (h.2.trans rfl) hi hj (dec_bool (decide (a < b)))
theorem op_decLe : evalLet Q (n + 2) ρ (uszOp ``Nat.decLe i j) = .ok (boolI (decide (a ≤ b))) :=
  have h := hQ.nat ``Nat.decLe (by simp); op_nat h.1 (h.2.trans rfl) hi hj (dec_bool (decide (a ≤ b)))
end

/-- A quarter of the modulus, four times. -/
theorem uszQ_mul : uszQ * 4 = 2 ^ System.Platform.numBits := by
  unfold uszQ
  rcases System.Platform.numBits_eq with h | h <;> rw [h]

section
variable {Q : IProg} {ρ : IEnv} {n i x : Nat} {k a b q : Nat}

theorem let_ok {i : Nat} {v : LetValue .impure} {ty : Expr} {w : IVal} {c : Code .impure} (h : evalLet Q n ρ v = .ok w) :
    evalCode Q (n + 1) ρ (.let (uszLet i v ty) c) = evalCode Q n ((uszV i, w) :: ρ) c := by
  rw [evalCode_let]
  simp only [uszLet, h, Res.bind_ok]

theorem if_ok {no yes : Code .impure} {c : Bool} (h : IEnv.find? ρ (uszV x) = some (boolI c)) :
    evalCode Q (n + 1) ρ (uszIf x no yes) = evalCode Q n ρ (if c then yes else no) := by
  refine evalCode_cases_alt _ _ _ _ (if c then 1 else 0) _ ?_ ?_
  · show (IEnv.find? ρ (uszV x)).bind tagOf = _
    rw [h]; rfl
  · cases c <;> rfl

theorem lit_ok (m : Nat) : evalLet Q (n + 1) ρ (.lit (.nat m)) = .ok (.num m) := Impure.evalLet_lit _ _ _ _

theorem wrap_ok (hQ : Fns Q) (hx : IEnv.find? ρ (uszV x) = some (.num k)) (hlt : x < i) :
    evalCode Q (n + 10) ρ (uszWrap x i) = .ok (.num (k % 2 ^ System.Platform.numBits)) := by
  unfold uszWrap
  have hx1 : ∀ v, IEnv.find? ((uszV i, v) :: ρ) (uszV x) = some (.num k) := fun v => by rw [find_tl (by omega)]; exact hx
  rw [let_ok (n := n + 9) (lit_ok _), let_ok (n := n + 8) (op_decLt hQ (hx1 _) (find_hd _ _ _)), if_ok (n := n + 7) (find_hd _ _ _)]
  by_cases h : k < uszQ
  · rw [decide_eq_true h, ite_eq_left rfl, evalCode_return, find_tl (by omega), hx1, Nat.mod_eq_of_lt (by rw [← uszQ_mul]; omega)]; rfl
  · rw [decide_eq_false h, ite_eq_right (by simp)]
    rw [let_ok (n := n + 6) (lit_ok _),
      let_ok (n := n + 5) (op_mul hQ (a := uszQ) (by rw [find_tl (by omega), find_tl (by omega), find_hd]) (find_hd _ _ _)),
      let_ok (n := n + 4) (op_mod hQ (a := k) (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), hx1]) (find_hd _ _ _)),
      evalCode_return, find_hd, uszQ_mul]
    rfl

theorem subSlow_ok (hQ : Fns Q) {xa xb xq : Nat} (ha : IEnv.find? ρ (uszV xa) = some (.num a))
    (hb : IEnv.find? ρ (uszV xb) = some (.num b)) (hq : IEnv.find? ρ (uszV xq) = some (.num uszQ))
    (h1 : xa < i) (h2 : xb < i) (h3 : xq < i) :
    evalCode Q (n + 7) ρ (uszSubSlow xa xb xq i) =
      .ok (.num ((a + (2 ^ System.Platform.numBits - b)) % 2 ^ System.Platform.numBits)) := by
  unfold uszSubSlow
  rw [let_ok (n := n + 6) (lit_ok _),
    let_ok (n := n + 5) (op_mul hQ (a := uszQ) (by rw [find_tl (by omega), hq]) (find_hd _ _ _)),
    let_ok (n := n + 4) (op_sub hQ (b := b) (find_hd _ _ _) (by rw [find_tl (by omega), find_tl (by omega), hb])),
    let_ok (n := n + 3) (op_add hQ (a := a) (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), ha]) (find_hd _ _ _)),
    let_ok (n := n + 2) (op_mod hQ (b := uszQ * 4) (find_hd _ _ _) (by rw [find_tl (by omega), find_tl (by omega), find_hd])),
    evalCode_return, find_hd, uszQ_mul]
  rfl

/-- A call of an added function. -/
theorem fn_call (hQ : Fns Q) {d : Decl .impure} (hd : d ∈ uszFns) {body : Code .impure} (hv : d.value = .code body)
    {vs : List IVal} (hl : d.params.size = vs.length) :
    callDecl Q (n + 1) d.name vs = evalCode Q n (bindParams [] (declParams d) vs) body := by
  rw [callDecl_succ, hQ.fns d hd]
  simp only [hv, hl, BEq.rfl, ite_true]

theorem call_ofNat (hQ : Fns Q) : callDecl Q 30 (uszN 0) [.num a] = .ok (.num (a % 2 ^ System.Platform.numBits)) :=
  (fn_call (n := 29) hQ (d := uszOfNat) (by simp [uszFns]) rfl rfl).trans (wrap_ok (n := 19) hQ (find_hd _ _ _) (by omega))
theorem call_add (hQ : Fns Q) : callDecl Q 30 (uszN 1) [.num a, .num b] = .ok (.num ((a + b) % 2 ^ System.Platform.numBits)) :=
  (fn_call (n := 29) hQ (d := uszAdd) (by simp [uszFns]) rfl rfl).trans <|
    (let_ok (n := 28) (op_add hQ ((find_tl (by omega)).trans (find_hd _ _ _)) (find_hd _ _ _))).trans <|
      wrap_ok (n := 18) hQ (find_hd _ _ _) (by omega)
theorem call_mul (hQ : Fns Q) : callDecl Q 30 (uszN 2) [.num a, .num b] = .ok (.num ((a * b) % 2 ^ System.Platform.numBits)) :=
  (fn_call (n := 29) hQ (d := uszMul) (by simp [uszFns]) rfl rfl).trans <|
    (let_ok (n := 28) (op_mul hQ ((find_tl (by omega)).trans (find_hd _ _ _)) (find_hd _ _ _))).trans <|
      wrap_ok (n := 18) hQ (find_hd _ _ _) (by omega)
theorem call_size (hQ : Fns Q) {v u : IVal} {g : List IVal → Option IVal} (hd : Q.decl? ``Array.size = none)
    (hp : Q.prim? ``Array.size = some (2, g)) (h : g [u, v] = some (.num k)) :
    callDecl Q 30 (uszN 4) [u, v] = .ok (.num (k % 2 ^ System.Platform.numBits)) :=
  (fn_call (n := 29) hQ (d := uszSize) (by simp [uszFns]) rfl rfl).trans <|
    (let_ok (n := 28) (op_nat hd hp ((find_tl (by omega)).trans (find_hd _ _ _)) (find_hd _ _ _) h)).trans <|
      wrap_ok (n := 18) hQ (find_hd _ _ _) (by omega)
theorem call_sub (hQ : Fns Q) : callDecl Q 30 (uszN 3) [.num a, .num b] =
    .ok (.num ((a + (2 ^ System.Platform.numBits - b)) % 2 ^ System.Platform.numBits)) := by
  refine (fn_call (n := 29) hQ (d := uszSub) (by simp [uszFns]) rfl rfl).trans ?_
  show evalCode Q 29 [(uszV 31, .num b), (uszV 30, .num a)] _ = _
  have ha : IEnv.find? [(uszV 31, .num b), (uszV 30, .num a)] (uszV 30) = some (.num a) := (find_tl (by omega)).trans (find_hd _ _ _)
  rw [let_ok (n := 28) (lit_ok _),
    let_ok (n := 27) (op_decLt hQ (a := a) (by rw [find_tl (by omega), ha]) (find_hd _ _ _)), if_ok (n := 26) (find_hd _ _ _)]
  by_cases h : a < uszQ
  · rw [decide_eq_true h, ite_eq_left rfl,
      let_ok (n := 25) (op_decLe hQ (a := b) (b := a) (by rw [find_tl (by omega), find_tl (by omega), find_hd])
        (by rw [find_tl (by omega), find_tl (by omega), ha])), if_ok (n := 24) (find_hd _ _ _)]
    by_cases h' : b ≤ a
    · rw [decide_eq_true h', ite_eq_left rfl,
        let_ok (n := 23) (op_sub hQ (a := a) (b := b) (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), ha])
          (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), find_hd])), evalCode_return, find_hd]
      have hW := uszQ_mul
      rw [show a + (2 ^ System.Platform.numBits - b) = (a - b) + 2 ^ System.Platform.numBits by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      rfl
    · rw [decide_eq_false h', ite_eq_right (by simp)]
      exact subSlow_ok (n := 17) hQ (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), ha])
        (by rw [find_tl (by omega), find_tl (by omega), find_tl (by omega), find_hd])
        (by rw [find_tl (by omega), find_tl (by omega), find_hd]) (by omega) (by omega) (by omega)
  · rw [decide_eq_false h, ite_eq_right (by simp)]
    exact subSlow_ok (n := 19) hQ (by rw [find_tl (by omega), find_tl (by omega), ha])
      (by rw [find_tl (by omega), find_tl (by omega), find_hd]) (by rw [find_tl (by omega), find_hd]) (by omega) (by omega) (by omega)
end

/-! ## The theorem -/

section
variable {ds : List (Decl .impure)}

theorem fns_name {d : Decl .impure} (h : d ∈ uszFns) : ∀ g ∈ uszFns, (g.name == d.name) = true → g = d := by
  simp only [uszFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> intro g hg <;>
    simp only [uszFns, List.mem_cons, List.not_mem_nil, or_false] at hg <;>
    rcases hg with rfl | rfl | rfl | rfl | rfl <;> intro h <;>
    first | rfl | (exfalso; simp [uszOfNat, uszAdd, uszMul, uszSub, uszSize, uszDecl, uszN] at h)

/-- The declaration of a name in the new program. -/
theorem decl_usz (f : Name) : (progFull (uszDs ds)).decl? f =
    (((ds.filter fun d => (srcPrims d.name).isNone).find? (·.name == f)).map uszD).or (uszFns.find? (·.name == f)) := by
  show ((ds.filter _).map uszD ++ uszFns).find? _ = _
  rw [List.find?_append, List.find?_map]
  rfl

theorem find_filter (f : Name) (hf : srcPrims f = none) :
    (ds.filter fun d => (srcPrims d.name).isNone).find? (·.name == f) = ds.find? (·.name == f) := by
  rw [List.find?_filter]
  congr 1
  funext d
  cases h : d.name == f with
  | false => simp
  | true => rw [beq_iff_eq.1 h, hf]; rfl

theorem find_none (f : Name) (hf : (srcPrims f).isSome) :
    (ds.filter fun d => (srcPrims d.name).isNone).find? (·.name == f) = none := by
  rw [List.find?_eq_none]
  intro d hd h
  have := (List.mem_filter.1 hd).2
  rw [beq_iff_eq.1 h] at this
  cases h' : srcPrims f <;> rw [h'] at this hf <;> cases this <;> cases hf

variable (hok : uszOK ds = true)
include hok

theorem ok_fn {d : Decl .impure} (hd : d ∈ uszFns) : srcPrims d.name = none ∧ ∀ d' ∈ ds, d'.name ≠ d.name := by
  have := List.all_eq_true.1 hok d hd
  simp only [Bool.and_eq_true, List.all_eq_true, bne_iff_ne, Option.isNone_iff_eq_none] at this
  exact this

/-- A name with a builtin has no declaration in the new program. -/
theorem prim_decl {f : Name} (hf : (srcPrims f).isSome) : (progFull (uszDs ds)).decl? f = none := by
  rw [decl_usz, find_none f hf, Option.map_none, Option.none_or, List.find?_eq_none]
  intro d hd h
  rw [← beq_iff_eq.1 h, (ok_fn hok hd).1] at hf; cases hf

/-- The functions in a program with the declarations of the new program and any table with the builtins on numbers. -/
theorem fns_uszG {Q : IProg} (he : Q.decl? = (progFull (uszDs ds)).decl?)
    (hn : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod], Q.prim? f = impurePrims false f) :
    Fns Q where
  nat f hf := by
    refine ⟨?_, hn f hf⟩
    rw [he]
    refine prim_decl hok ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rw [srcPrims, ite_eq_right (by simp)] <;> rfl
  fns d hd := by
    obtain ⟨h1, h2⟩ := ok_fn hok hd
    rw [he, decl_usz, find_filter _ h1, (List.find?_eq_none (p := fun g : Decl .impure => g.name == d.name)).2 fun d' hd' h => h2 d' hd' (beq_iff_eq.1 h),
      Option.map_none, Option.none_or]
    cases h : uszFns.find? (·.name == d.name) with
    | none => exact absurd (beq_self_eq_true d.name) (List.find?_eq_none.1 h d hd)
    | some g => rw [fns_name hd g (List.mem_of_find?_eq_some h) (List.find?_some (p := fun g : Decl .impure => g.name == d.name) h)]

/-- The operations of `USize` that the pass replaces. -/
def uszNs : List Name :=
  [``USize.decLt, ``USize.decLe, ``USize.decEq, ``USize.ofNat, ``USize.toNat, ``USize.add, ``USize.mul, ``USize.sub]

/-- **The premises of the simulation for any table of builtins** `S` of the source: on the operations of `USize` it is `srcPrims`,
    and each other builtin is one of the new program `Q`. -/
theorem sim_uszG {Q : IProg} {S : Name → Option (Nat × (List IVal → Option IVal))}
    (he : Q.decl? = (progFull (uszDs ds)).decl?)
    (hn : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod], Q.prim? f = impurePrims false f)
    (h8 : ∀ f ∈ uszNs, S f = srcPrims f)
    (hr : ∀ f, f ∉ uszNs → ∀ ar g, S f = some (ar, g) → Q.arity? (uszRen f) = some ar ∧
      ∀ vs w, vs.length = ar → g vs = some w → callDecl Q cU (uszRen f) (vs.map uV) = .ok (uV w)) :
    Sim { decl? := (progSrc ds).decl?, prim? := S } Q := by
  have hF := fns_uszG hok he hn
  have key : ∀ f ar g, S f = some (ar, g) → Q.arity? (uszRen f) = some ar ∧
      ∀ vs w, vs.length = ar → g vs = some w → callDecl Q cU (uszRen f) (vs.map uV) = .ok (uV w) := by
    intro f ar g hp
    by_cases hf : f ∈ uszNs
    case neg => exact hr f hf ar g hp
    rw [h8 f hf] at hp
    have arF : ∀ d ∈ uszFns, Q.arity? d.name = some d.params.size := fun d hd => by
      unfold IProg.arity?; rw [hF.fns d hd]
    have arN : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq], Q.arity? f = some 2 := by
      intro f hf
      have hf' : f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod] :=
        List.mem_append_left [``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod] hf
      obtain ⟨h1, h2⟩ := hF.nat f hf'
      unfold IProg.arity?; rw [h1, h2]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl <;> rfl
    simp only [uszNs, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [uszRen]
    · rw [s_decLt] at hp; cases hp
      refine ⟨arN ``Nat.decLt (by simp), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := ub_inv hw
      simp only [List.map_cons, List.map_nil, uV_num, boolI]; exact call_decLt (n := 29) hF
    · rw [s_decLe] at hp; cases hp
      refine ⟨arN ``Nat.decLe (by simp), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := ub_inv hw
      simp only [List.map_cons, List.map_nil, uV_num, boolI]; exact call_decLe (n := 29) hF
    · rw [s_decEq] at hp; cases hp
      refine ⟨arN ``Nat.decEq (by simp), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := ub_inv hw
      simp only [List.map_cons, List.map_nil, uV_num, boolI]; exact call_decEq (n := 29) hF
    · rw [s_ofNat] at hp; cases hp
      refine ⟨arF uszOfNat (by simp [uszFns]), fun vs w _ hw => ?_⟩
      obtain ⟨a, rfl, rfl⟩ := u1_inv hw
      simp only [List.map_cons, List.map_nil, uV_num]; exact call_ofNat hF
    · rw [s_toNat] at hp; cases hp
      refine ⟨arF uszOfNat (by simp [uszFns]), fun vs w _ hw => ?_⟩
      obtain ⟨a, rfl, rfl⟩ := u1_inv hw
      simp only [List.map_cons, List.map_nil, uV_num]; exact call_ofNat hF
    · rw [s_add] at hp; cases hp
      refine ⟨arF uszAdd (by simp [uszFns]), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := u2_inv hw
      simp only [List.map_cons, List.map_nil, uV_num]; exact call_add hF
    · rw [s_mul] at hp; cases hp
      refine ⟨arF uszMul (by simp [uszFns]), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := u2_inv hw
      simp only [List.map_cons, List.map_nil, uV_num]; exact call_mul hF
    · rw [s_sub] at hp; cases hp
      refine ⟨arF uszSub (by simp [uszFns]), fun vs w _ hw => ?_⟩
      obtain ⟨a, b, rfl, rfl⟩ := u2_inv hw
      simp only [List.map_cons, List.map_nil, uV_num]; exact call_sub hF
  refine ⟨fun f d hd => ?_, fun f ar g _ hp => (key f ar g hp).1, fun f ar g _ hp => (key f ar g hp).2⟩
  simp only [progSrc] at hd
  split at hd
  · cases hd
  · rename_i hs
    have hf : srcPrims f = none := by
      cases h : srcPrims f with
      | none => rfl
      | some p => rw [h] at hs; exact absurd rfl hs
    refine ⟨ren_self hf, ?_⟩
    rw [he, decl_usz, find_filter f hf, hd]; rfl

/-- A builtin of the new program that has no declaration there. -/
theorem prim_uszG {Q : IProg} (he : Q.decl? = (progFull (uszDs ds)).decl?) {f : Name} (hf : (srcPrims f).isSome) {ar : Nat}
    {g : List IVal → Option IVal} (hp : Q.prim? f = some (ar, g)) : Q.arity? f = some ar ∧
      ∀ (vs : List IVal) (w : IVal), vs.length = ar → g (vs.map uV) = some (uV w) → callDecl Q cU f (vs.map uV) = .ok (uV w) := by
  have hd : Q.decl? f = none := by rw [he]; exact prim_decl hok hf
  refine ⟨by unfold IProg.arity?; rw [hd, hp]; rfl, fun vs w hl hw => ?_⟩
  show callDecl _ (29 + 1) _ _ = _
  rw [callDecl_succ, hd]
  simp only [hp, List.length_map, hl, BEq.rfl, ite_true, hw]; rfl

/-- `Array.usize` in the new program: the added function `uszSize`. -/
theorem size_uszG {Q : IProg} (he : Q.decl? = (progFull (uszDs ds)).decl?) (hF : Fns Q) {g : List IVal → Option IVal}
    (hp : Q.prim? ``Array.size = some (2, g)) : Q.arity? (uszN 4) = some 2 ∧
      ∀ u v k, g [u, v] = some (.num k) → callDecl Q cU (uszN 4) [u, v] = .ok (.num (k % 2 ^ System.Platform.numBits)) := by
  refine ⟨?_, fun u v k h => call_size hF ?_ hp h⟩
  · unfold IProg.arity?; rw [show uszN 4 = uszSize.name from rfl, hF.fns uszSize (by simp [uszFns])]; rfl
  · rw [he]; exact prim_decl hok (by rw [srcPrims, ite_eq_right (by simp)]; rfl)

omit hok in
/-- The new name of a builtin that is none of the operations of `USize`. -/
theorem ren_cases {f : Name} (hf : f ∉ uszNs) :
    f = ``Array.usize ∨ f = ``Array.uget ∨ f = ``Array.uset ∨ (f ≠ ``Array.usize ∧ uszRen f = f) := by
  unfold uszRen
  split <;> first
    | exact .inl rfl
    | exact .inr (.inl rfl)
    | exact .inr (.inr (.inl rfl))
    | exact .inr (.inr (.inr ⟨by assumption, rfl⟩))
    | (exfalso; exact hf (by simp [uszNs]))

theorem sim_usz : Sim (progSrc ds) (progFull (uszDs ds)) := by
  refine sim_uszG hok rfl (fun _ _ => rfl) (fun _ _ => rfl) fun f hf ar g hp => ?_
  rcases ren_cases hf with rfl | rfl | rfl | ⟨hu, hf⟩
  · rw [srcPrims, ite_eq_left rfl] at hp; cases hp
    obtain ⟨h1, h2⟩ := size_uszG hok (Q := progFull (uszDs ds)) rfl (fns_uszG hok rfl fun _ _ => rfl) rfl
    refine ⟨h1, fun vs w _ hw => ?_⟩
    simp only at hw
    split at hw
    · rename_i u v _
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      rw [uV_num, ← List.length_map (as := xs) uV]
      exact h2 (uV u) (uV v) _ (by simp only [arrOfI?_uV, hx, Option.map_some])
    · cases hw
  · rw [s_uget] at hp
    have := prim_uszG hok (Q := progFull (uszDs ds)) rfl (f := ``Array.getInternal)
      (by rw [srcPrims, ite_eq_right (by simp)]; rfl) hp
    exact ⟨this.1, fun vs w hl hw => this.2 vs w hl (prim_uV hp hw)⟩
  · rw [s_uset] at hp
    have := prim_uszG hok (Q := progFull (uszDs ds)) rfl (f := ``Array.set)
      (by rw [srcPrims, ite_eq_right (by simp)]; rfl) hp
    exact ⟨this.1, fun vs w hl hw => this.2 vs w hl (prim_uV hp hw)⟩
  · have h1 : (srcPrims f).isSome := by rw [hp]; rfl
    rw [srcPrims, ite_eq_right hu] at hp
    have := prim_uszG hok (Q := progFull (uszDs ds)) rfl h1 hp
    rw [hf]
    exact ⟨this.1, fun vs w hl hw => this.2 vs w hl (prim_uV hp hw)⟩

/-- **A run of the source with `USize` indices** is a run of the program without them, with the same number as result. -/
theorem callDecl_usz {n k : Nat} {root : Name} (hroot : srcPrims root = none)
    (h : callDecl (progSrc ds) n root [] = .ok (.num k)) :
    callDecl (progFull (uszDs ds)) (cU + n) root [] = .ok (.num k) := by
  have := (sim_aux (sim_usz hok) n).2.2.1 root [] _ h
  rwa [ren_self hroot, uV_num] at this
end

/-! ## The program theorem from the source with `USize` indices -/

open Veir Veir.Data
open PureVeir.Proof.Arena PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.ArrF PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.RcLink PureVeir.Proof.RcFront
open PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)
open PureVeir.Proof.RcRlink (srcD Kd)
open PureVeir.Proof.Used
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart

/-- **The theorem for programs with Lean's own loops over arrays**: `used_rcFrontA_src_start` for the declarations `ds` with `USize`
    indices. The premise `hrun` is on the source `progSrc ds`; the emitted program is that of `uszDs ds`. -/
theorem lib_rcFrontA_src_start {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {kb : Nat} {T : MTy → TypeAttr} {on lp : Bool} {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool}
    {Yv : Name → List FVarId} {Cs Bs : List Name} {root : Name} {e : FVarId} {A : Fl.Tab} {fa fc : Nat}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hok : uszOK ds = true) (hr : srcPrims root = none)
    (hS : srcGateA A fa fc e root (uszDs ds) dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progSrc ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op :=
  used_rcFrontA_src_start hT hM hN hR hK h hO hP hU hroot har hS (callDecl_usz hok hr hrun) l hb

end PureVeir.Proof.ArrFront.USz
