module

public import PureVeir.Proof.StrFront.Lang
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.RC
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# Strings as byte arrays: the simulation

`sV π`: the value of the new program. A string is the byte array of its UTF-8 bytes; a closure and a join point have the
names and the code of the pass. `sim_aux`: a run of the source is a run of the new program, if the two programs meet `SimS`.

The new program has a function for each literal of the source, and only for those. So the pass is considered with two maps of
literals: `litCall`, and `litIn L`, which has no value outside the list `L`. A code with literals in `L` only has the same
image under both, and so has each value that a run makes; a literal that the run reaches is then in `L`.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

/-! ## The values of the new program -/

variable [BRep]

mutual
  /-- The value in the new program. -/
  def sV (π : LitMap) : IVal → IVal
    | .erased => .erased
    | .num n => .num n
    | .str s => strB s
    | .ctor i os sc => .ctor i (sVs π os) sc
    | .pap g us => .pap (strRen true g) (sVs π us)
    | .jp env ps b => .jp (sVE π env) ps (strK π b)
  def sVs (π : LitMap) : List IVal → List IVal
    | [] => []
    | v :: vs => sV π v :: sVs π vs
  def sVE (π : LitMap) : List (FVarId × IVal) → List (FVarId × IVal)
    | [] => []
    | p :: ρ => sVQ π p :: sVE π ρ
  def sVQ (π : LitMap) : FVarId × IVal → FVarId × IVal
    | (x, v) => (x, sV π v)
end

variable {π : LitMap}

theorem sVs_eq (vs : List IVal) : sVs π vs = vs.map (sV π) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [sVs, ih]

abbrev sE (π : LitMap) (ρ : IEnv) : IEnv := ρ.map fun p => (p.1, sV π p.2)

theorem sVE_eq (ρ : IEnv) : sVE π ρ = sE π ρ := by
  induction ρ with
  | nil => rfl
  | cons p ρ ih => obtain ⟨x, v⟩ := p; simp [sVE, sVQ, ih]

@[simp] theorem sV_num (n : Nat) : sV π (.num n) = .num n := by simp [sV]
@[simp] theorem sV_str (s : String) : sV π (.str s) = strB s := by simp [sV]
@[simp] theorem sV_erased : sV π .erased = .erased := by simp [sV]
@[simp] theorem sV_ctor (i : CtorInfo) (os : List IVal) (sc : List (Nat × Nat)) :
    sV π (.ctor i os sc) = .ctor i (os.map (sV π)) sc := by simp [sV, sVs_eq]
@[simp] theorem sV_pap (g : Name) (us : List IVal) : sV π (.pap g us) = .pap (strRen true g) (us.map (sV π)) := by
  simp [sV, sVs_eq]
@[simp] theorem sV_jp (ρ : IEnv) (ps : List FVarId) (b : Code .impure) :
    sV π (.jp ρ ps b) = .jp (sE π ρ) ps (strK π b) := by simp [sV, sVE_eq]

theorem find_sE (ρ : IEnv) (x : FVarId) : IEnv.find? (sE π ρ) x = (IEnv.find? ρ x).map (sV π) := by
  unfold IEnv.find?
  rw [List.find?_map, Option.map_map, Option.map_map]
  rfl

theorem bind_sE (ρ : IEnv) (ps : List FVarId) (vs : List IVal) :
    sE π (bindParams ρ ps vs) = bindParams (sE π ρ) ps (vs.map (sV π)) := by
  simp only [sE, bindParams, List.map_append, List.map_reverse]
  congr 2
  induction ps generalizing vs with
  | nil => rfl
  | cons p ps ih => cases vs with
    | nil => rfl
    | cons v vs => simp [ih]

theorem argVals_sE {ρ : IEnv} {args : Array (Arg .impure)} {vs : List IVal} (h : argVals ρ args = .ok vs) :
    argVals (sE π ρ) args = .ok (vs.map (sV π)) := by
  unfold argVals at h ⊢
  generalize args.toList = l at h
  induction l generalizing vs with
  | nil => rw [List.mapM_nil] at h ⊢; cases h; rfl
  | cons a l ih =>
    rw [List.mapM_cons] at h ⊢
    obtain ⟨v, h1, h⟩ := RCPass.Res.bind_eq_ok' h
    obtain ⟨ws, h2, h⟩ := RCPass.Res.bind_eq_ok' h
    cases h
    have key : argVal (sE π ρ) a = .ok (sV π v) := by
      cases a with
      | fvar x => simp only [argVal, find_sE]; rw [ofOption_ok h1]; rfl
      | erased => cases h1; simp [argVal]
      | type t => cases h1; simp [argVal]
    rw [key, Res.bind_ok, ih h2, Res.bind_ok]; rfl

theorem tagOf_sV {v : IVal} {t : Nat} (h : tagOf v = some t) : tagOf (sV π v) = some t := by
  cases v <;> simp only [tagOf, sV_ctor, sV_num] at h ⊢ <;> first | exact h | cases h

theorem scalarAt_sV {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) :
    scalarAt (v.map (sV π)) k = .ok (sV π w) := by
  unfold scalarAt at h
  split at h
  · have := ofOption_ok h
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 this
    simp only [Option.map_some, sV_ctor, scalarAt, hp, sV_num]; rfl
  · cases h

theorem scalarAt_num {v : Option IVal} {k : Nat} {w : IVal} (h : scalarAt v k = .ok w) : ∃ n, w = .num n := by
  unfold scalarAt at h
  split at h
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 (ofOption_ok h)
    exact ⟨_, rfl⟩
  · cases h

theorem setScalar_sV {ρ ρ' : IEnv} {x y : FVarId} {k : Nat} (h : setScalar ρ x y k = .ok ρ') :
    setScalar (sE π ρ) x y k = .ok (sE π ρ') := by
  unfold setScalar at h
  split at h
  · rename_i i objs sc m hx hy
    cases h
    simp [setScalar, find_sE, hx, hy]
  · cases h

theorem altForTag_str (alts : List (Alt .impure)) (t : Nat) :
    altForTag (alts.map fun a => RC.altWith a (strK π a.getCode)) t = (altForTag alts t).map (strK π) := by
  unfold altForTag
  refine RCPass.orElse_findSome_map _ _ _ _ _ ?_ ?_
  · intro a; cases a with
    | ctorAlt i c h => simp only [RC.altWith, Alt.getCode]; split <;> rfl
    | _ => rfl
  · intro a; cases a <;> rfl

theorem strF_value (d : FunDecl .impure) (c : Code .impure) : (strF d c).value = c := by cases d; rfl
theorem strF_id (d : FunDecl .impure) (c : Code .impure) : (strF d c).fvarId = d.fvarId := by cases d; rfl
theorem strF_params (d : FunDecl .impure) (c : Code .impure) : jpParams (strF d c) = jpParams d := by
  cases d; simp [jpParams, strF, FunDecl.params, strP]
theorem strD_params (d : Decl .impure) : declParams (strD π d) = declParams d := by simp [declParams, strD, strP]
theorem strD_size (d : Decl .impure) : (strD π d).params.size = d.params.size := by simp [strD]

/-- The alternatives of the pass on a `cases`. -/
theorem strK_alts (cs : Cases .impure) : (cs.alts.attach.map fun (x : {a // a ∈ cs.alts}) => RC.altWith x.1 (strK π x.1.getCode)).toList =
    cs.alts.toList.map fun a => RC.altWith a (strK π a.getCode) := by simp

/-! ## The simulation -/

/-- The literals in `L`. -/
def litIn (L : List String) : LitMap := fun s => if s ∈ L then litCall s else .erased

theorem litIn_mem {L : List String} {s : String} (h : litCall s = litIn L s) : s ∈ L := by
  unfold litIn at h
  split at h
  · assumption
  · cases h

/-- **The premises on the two programs.** -/
structure SimS (Q Q' : IProg) (L : List String) : Prop where
  decl : ∀ f d, Q.decl? f = some d → (∀ b, strRen b f = f) ∧ Q'.decl? f = some (strD litCall d) ∧
    ∀ b, d.value = .code b → strK litCall b = strK (litIn L) b
  arity : ∀ f ar g, Q.decl? f = none → Q.prim? f = some (ar, g) → ∀ b, Q'.arity? (strRen b f) = some ar
  prim : ∀ f ar g, Q.decl? f = none → Q.prim? f = some (ar, g) → ∀ b π vs w, vs.length = ar → g vs = some w →
    Call Q' (strRen b f) (vs.map (sV π)) (sV π w)
  lit : ∀ s ∈ L, Call Q' (litN s) [] (strB s)

variable {Q Q' : IProg} {L : List String}

theorem SimS.ar (h : SimS Q Q' L) {f : Name} {ar : Nat} (hf : Q.arity? f = some ar) (b : Bool) : Q'.arity? (strRen b f) = some ar := by
  unfold IProg.arity? at hf
  cases hd : Q.decl? f with
  | some d =>
    rw [hd] at hf; cases hf
    obtain ⟨h1, h2, -⟩ := h.decl f d hd
    rw [h1]; unfold IProg.arity?; rw [h2]; simp only [strD_size]
  | none =>
    rw [hd] at hf
    obtain ⟨⟨ar', g⟩, hp, rfl⟩ := Option.map_eq_some_iff.1 hf
    exact h.arity f _ g hd hp b

/-- The value is the same with the literals of `L` only. -/
abbrev Gv (L : List String) (v : IVal) : Prop := sV litCall v = sV (litIn L) v
abbrev Ge (L : List String) (ρ : IEnv) : Prop := sE litCall ρ = sE (litIn L) ρ
abbrev Gk (L : List String) (c : Code .impure) : Prop := strK litCall c = strK (litIn L) c

theorem Ge.find {ρ : IEnv} (h : Ge L ρ) {x : FVarId} {v : IVal} (hx : IEnv.find? ρ x = some v) : Gv L v := by
  have := congrArg (fun r => IEnv.find? r x) h
  simp only [find_sE, hx, Option.map_some, Option.some.injEq] at this
  exact this

theorem Ge.args {ρ : IEnv} (h : Ge L ρ) {args : Array (Arg .impure)} {vs : List IVal} (hv : argVals ρ args = .ok vs) :
    vs.map (sV litCall) = vs.map (sV (litIn L)) := by
  have h1 := argVals_sE (π := litCall) hv
  have h2 := argVals_sE (π := litIn L) hv
  rw [show sE litCall ρ = sE (litIn L) ρ from h, h2] at h1
  exact (Res.ok.inj h1).symm

theorem Ge.cons {ρ : IEnv} (h : Ge L ρ) {v : IVal} (hv : Gv L v) (x : FVarId) : Ge L ((x, v) :: ρ) := by
  simp only [Ge, sE, List.map_cons]
  rw [show sV litCall v = sV (litIn L) v from hv]
  exact congrArg _ h

theorem gv_mem {vs : List IVal} (h : vs.map (sV litCall) = vs.map (sV (litIn L))) : ∀ v ∈ vs, Gv L v := by
  induction vs with
  | nil => intro v hv; cases hv
  | cons u us ih =>
    simp only [List.map_cons, List.cons.injEq] at h
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · exact h.1
    · exact ih h.2 v hv
theorem gv_map {vs : List IVal} (h : ∀ v ∈ vs, Gv L v) : vs.map (sV litCall) = vs.map (sV (litIn L)) :=
  List.map_congr_left h

theorem RunC.step {ρ : IEnv} {c c' : Code .impure} {ρ' : IEnv} {w : IVal} (h : ∀ n, evalCode Q n ρ' c' = .ok w →
    evalCode Q (n + 1) ρ c = .ok w) (hr : RunC Q ρ' c' w) : RunC Q ρ c w := by
  obtain ⟨n, hn⟩ := hr
  exact ⟨n + 1, h n hn⟩

theorem call_up {f : Name} {vs : List IVal} {w : IVal} (h : Call Q f vs w) (m : Nat) : ∃ n, m ≤ n ∧ callDecl Q n f vs = .ok w := by
  obtain ⟨n, h⟩ := h
  exact ⟨m + n, Nat.le_add_right _ _, callDecl_mono _ h (by simp) (Nat.le_add_left _ _)⟩

theorem sim_aux (hS : SimS Q Q' L) : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v → Ge L ρ → Gk L c → RunC Q' (sE litCall ρ) (strK litCall c) (sV litCall v) ∧ Gv L v) ∧
    (∀ ρ l v, evalLet Q n ρ l = .ok v → Ge L ρ → ∀ b, strLV litCall b l = strLV (litIn L) b l →
      (∃ m, evalLet Q' m (sE litCall ρ) (strLV litCall b l) = .ok (sV litCall v)) ∧ Gv L v) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v → vs.map (sV litCall) = vs.map (sV (litIn L)) →
      (∀ b, Call Q' (strRen b f) (vs.map (sV litCall)) (sV litCall v)) ∧ Gv L v) ∧
    (∀ u vs v, applyVal Q n u vs = .ok v → Gv L u → vs.map (sV litCall) = vs.map (sV (litIn L)) →
      (∃ m, applyVal Q' m (sV litCall u) (vs.map (sV litCall)) = .ok (sV litCall v)) ∧ Gv L v) := by
  intro n
  induction n with
  | zero => refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h hρ hc
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := RCPass.Res.bind_eq_ok' h
        simp only [Gk, strK, Code.let.injEq] at hc
        have hv := congrArg LetDecl.value hc.1
        obtain ⟨⟨m, hm⟩, h1⟩ := ihL _ _ _ ha hρ _ hv
        obtain ⟨⟨m', hm'⟩, h2⟩ := ihC _ _ _ hk (hρ.cons h1 _) hc.2
        refine ⟨⟨m + m' + 1, ?_⟩, h2⟩
        have e : evalLet Q' (m + m') (sE litCall ρ) (strL litCall d k).value = .ok (sV litCall a) :=
          evalLet_mono _ hm (by simp) (Nat.le_add_right _ _)
        rw [strK, evalCode_let, e, Res.bind_ok]
        exact evalCode_mono _ hm' (by simp) (Nat.le_add_left _ _)
      | jp d k =>
        rw [evalCode_jp] at h
        simp only [Gk, strK, Code.jp.injEq] at hc
        have hv := congrArg FunDecl.value hc.1
        rw [strF_value, strF_value] at hv
        have h1 : Gv L (.jp ρ (jpParams d) d.value) := by
          show sV _ _ = sV _ _
          rw [sV_jp, sV_jp, hv, show sE litCall ρ = _ from hρ]
        obtain ⟨hr, h2⟩ := ihC _ _ _ h (hρ.cons h1 _) hc.2
        refine ⟨.step (fun n hn => ?_) hr, h2⟩
        rw [strK, evalCode_jp, strF_value, strF_id, strF_params, ← sV_jp]
        exact hn
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        revert hb
        cases hj : IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only at hb
            split at hb
            · rename_i hl
              have h1 : sV litCall (.jp ρ' ps body) = sV (litIn L) (.jp ρ' ps body) := hρ.find hj
              simp only [sV_jp, IVal.jp.injEq, true_and] at h1
              have h2 : Ge L (bindParams ρ' ps vs) := by
                show sE _ _ = sE _ _
                rw [bind_sE, bind_sE, h1.1, hρ.args hvs]
              obtain ⟨hr, h3⟩ := ihC _ _ _ hb h2 h1.2
              refine ⟨.step (fun n hn => ?_) hr, h3⟩
              rw [show strK litCall (.jmp j args) = .jmp j args by rw [strK] <;> simp, evalCode_jmp, argVals_sE hvs, Res.bind_ok, find_sE, hj]
              simp only [Option.map_some, sV_jp, List.length_map]
              rw [ite_eq_left hl, ← bind_sE]; exact hn
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h
        cases ht : (IEnv.find? ρ cs.discr).bind tagOf with
        | none => rw [ht] at h; cases h
        | some t =>
          rw [ht] at h
          simp only at h
          cases ha : altForTag cs.alts.toList t with
          | none => rw [ha] at h; cases h
          | some code =>
            rw [ha] at h
            simp only [Gk, strK] at hc
            have hc := congrArg (fun c : Code .impure => match c with | .cases cs => altForTag cs.alts.toList t | _ => none) hc
            simp only [RCPass.updateAlts_alts, strK_alts, altForTag_str, ha, Option.map_some, Option.some.injEq] at hc
            obtain ⟨hr, h2⟩ := ihC _ _ _ h hρ hc
            refine ⟨.step (fun n hn => ?_) hr, h2⟩
            obtain ⟨w, hw, hwt⟩ := Option.bind_eq_some_iff.1 ht
            rw [strK, evalCode_cases, RCPass.updateAlts_discr, RCPass.updateAlts_alts, strK_alts, find_sE, hw]
            simp only [Option.map_some, Option.bind_some, tagOf_sV hwt, altForTag_str, ha]
            exact hn
      | «return» x =>
        rw [evalCode_return] at h
        have hx := ofOption_ok h
        refine ⟨⟨1, ?_⟩, hρ.find hx⟩
        rw [show strK litCall (.return x) = .return x by rw [strK] <;> simp, evalCode_return, find_sE, hx]; rfl
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        simp only [Gk, strK, Code.uset.injEq, true_and] at hc
        have hρ' : Ge L ρ' := by
          have h3 := setScalar_sV (π := litCall) h1
          rw [show sE litCall ρ = _ from hρ, setScalar_sV h1] at h3
          exact (Res.ok.inj h3).symm
        obtain ⟨hr, h3⟩ := ihC _ _ _ h2 hρ' hc
        refine ⟨.step (fun n hn => ?_) hr, h3⟩
        rw [strK, evalCode_uset, setScalar_sV h1, Res.bind_ok]; exact hn
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := RCPass.Res.bind_eq_ok' h
        simp only [Gk, strK, Code.sset.injEq, true_and] at hc
        have hρ' : Ge L ρ' := by
          have h3 := setScalar_sV (π := litCall) h1
          rw [show sE litCall ρ = _ from hρ, setScalar_sV h1] at h3
          exact (Res.ok.inj h3).symm
        obtain ⟨hr, h3⟩ := ihC _ _ _ h2 hρ' hc
        refine ⟨.step (fun n hn => ?_) hr, h3⟩
        rw [strK, evalCode_sset, setScalar_sV h1, Res.bind_ok]; exact hn
      | inc x m c p k =>
        rw [evalCode_inc] at h
        simp only [Gk, strK, Code.inc.injEq, true_and] at hc
        obtain ⟨hr, h3⟩ := ihC _ _ _ h hρ hc
        exact ⟨.step (fun n hn => by rw [strK, evalCode_inc]; exact hn) hr, h3⟩
      | dec x m c p o k =>
        rw [evalCode_dec] at h
        simp only [Gk, strK, Code.dec.injEq, true_and] at hc
        obtain ⟨hr, h3⟩ := ihC _ _ _ h hρ hc
        exact ⟨.step (fun n hn => by rw [strK, evalCode_dec]; exact hn) hr, h3⟩
      | _ => simp [evalCode] at h
    · intro ρ l v h hρ b hl
      cases l with
      | lit l =>
        rw [Impure.evalLet_lit] at h; cases h
        cases l with
        | str s =>
          have hs := litIn_mem (show litCall s = litIn L s from hl)
          obtain ⟨m, hm⟩ := hS.lit s hs
          refine ⟨⟨m + 1, ?_⟩, by simp [Gv, litVal]⟩
          show evalLet Q' (m + 1) _ (.fap (litN s) #[]) = _
          rw [Impure.evalLet_fap]
          show (Res.ok [] >>= _) = _
          rw [Res.bind_ok, hm]; simp [litVal]
        | _ => exact ⟨⟨1, by simp [strLV, Impure.evalLet_lit, litVal]⟩, by simp [Gv, litVal]⟩
      | erased =>
        rw [Impure.evalLet_erased] at h; cases h
        exact ⟨⟨1, by rw [strLV, Impure.evalLet_erased] <;> simp⟩, by simp [Gv]⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        split at hb
        · rename_i hs
          cases hb
          refine ⟨⟨1, ?_⟩, by simp only [Gv, sV_ctor, hρ.args hvs]⟩
          rw [show strLV litCall b (.ctor i args) = .ctor i args from rfl, Impure.evalLet_ctor, argVals_sE hvs, Res.bind_ok,
            List.length_map, ite_eq_left hs, sV_ctor]
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj] at h
        revert h
        cases hx : IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            have ho := ofOption_ok h
            have h1 : sV litCall (.ctor ci os sc) = sV (litIn L) (.ctor ci os sc) := hρ.find hx
            simp only [sV_ctor, IVal.ctor.injEq, true_and, and_true] at h1
            refine ⟨⟨1, ?_⟩, gv_mem h1 _ (List.mem_of_getElem? ho)⟩
            rw [show strLV litCall b (.oproj i x) = .oproj i x from rfl, Impure.evalLet_oproj, find_sE, hx]
            simp only [Option.map_some, sV_ctor, List.getElem?_map, ho]; rfl
          | _ => intro h; cases h
      | uproj i x =>
        rw [Impure.evalLet_uproj] at h
        obtain ⟨m, rfl⟩ := scalarAt_num h
        exact ⟨⟨1, by rw [show strLV litCall b (.uproj i x) = .uproj i x from rfl, Impure.evalLet_uproj, find_sE]; exact scalarAt_sV h⟩,
          by simp [Gv]⟩
      | sproj m off x =>
        rw [Impure.evalLet_sproj] at h
        obtain ⟨k, rfl⟩ := scalarAt_num h
        exact ⟨⟨1, by rw [show strLV litCall b (.sproj m off x) = .sproj m off x from rfl, Impure.evalLet_sproj, find_sE]; exact scalarAt_sV h⟩,
          by simp [Gv]⟩
      | fap f args =>
        rw [Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        obtain ⟨h1, h2⟩ := ihD _ _ _ hb (hρ.args hvs)
        obtain ⟨m, hm⟩ := h1 b
        refine ⟨⟨m + 1, ?_⟩, h2⟩
        rw [show strLV litCall b (.fap f args) = .fap (strRen b f) args from rfl, Impure.evalLet_fap, argVals_sE hvs, Res.bind_ok, hm]
      | pap f args =>
        rw [Impure.evalLet_pap] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        revert hb
        cases ha : Q.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only at hb
          split at hb
          · rename_i hs
            cases hb
            refine ⟨⟨1, ?_⟩, by simp only [Gv, sV_pap, hρ.args hvs]⟩
            rw [show strLV litCall b (.pap f args) = .pap (strRen true f) args from rfl, Impure.evalLet_pap, argVals_sE hvs, Res.bind_ok]
            simp only [hS.ar ha, List.length_map]
            rw [ite_eq_left hs, sV_pap]
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := RCPass.Res.bind_eq_ok' h
        revert hb
        cases hf : IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u =>
          intro hb
          obtain ⟨⟨m, hm⟩, h2⟩ := ihA _ _ _ hb (hρ.find hf) (hρ.args hvs)
          refine ⟨⟨m + 1, ?_⟩, h2⟩
          rw [show strLV litCall b (.fvar f args) = .fvar f args from rfl, Impure.evalLet_fvar, argVals_sE hvs, Res.bind_ok, find_sE, hf]
          exact hm
      | _ => simp [evalLet] at h
    · intro f vs v h hvs
      cases hd : Q.decl? f with
      | some d =>
        obtain ⟨h1, h2, h3⟩ := hS.decl f d hd
        rw [callDecl_succ, hd] at h
        cases hv : d.value with
        | code body =>
          have hv' : (strD litCall d).value = .code (strK litCall body) := by simp [strD, hv]
          simp only [hv] at h
          split at h
          · rename_i hl
            have hg : Ge L (bindParams [] (declParams d) vs) := by
              show sE _ _ = sE _ _
              rw [bind_sE, bind_sE, hvs]; rfl
            obtain ⟨⟨m, hm⟩, h4⟩ := ihC _ _ _ h hg (h3 _ hv)
            refine ⟨fun b => ⟨m + 1, ?_⟩, h4⟩
            rw [h1, callDecl_succ, h2]
            simp only [hv', strD_size, strD_params, List.length_map]
            rw [ite_eq_left hl]
            rwa [bind_sE] at hm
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
            have key := fun b π => hS.prim f ar g hd hp b π vs v (beq_iff_eq.1 hl).symm (ofOption_ok h)
            refine ⟨fun b => key b _, ?_⟩
            have h1 := key true litCall
            rw [hvs] at h1
            exact h1.det (key true (litIn L))
          · cases h
    · intro u vs v h hu hvs
      cases vs with
      | nil => rw [applyVal_nil] at h; cases h; exact ⟨⟨1, applyVal_nil _ _ _⟩, hu⟩
      | cons w ws =>
        cases u with
        | pap f us =>
          rw [applyVal_cons] at h
          have hu' : sV litCall (.pap f us) = sV (litIn L) (.pap f us) := hu
          simp only [sV_pap, IVal.pap.injEq, true_and] at hu'
          have happ : (us ++ w :: ws).map (sV litCall) = (us ++ w :: ws).map (sV (litIn L)) := by
            rw [List.map_append, List.map_append, hu', hvs]
          have hm := gv_mem happ
          revert h
          cases ha : Q.arity? f with
          | none => intro h; cases h
          | some ar =>
            intro h
            simp only at h
            split at h
            · rename_i hs
              cases h
              refine ⟨⟨1, ?_⟩, by simp only [Gv, sV_pap, happ]⟩
              rw [sV_pap, List.map_cons, applyVal_cons, ← List.map_cons, ← List.map_append]
              simp only [hS.ar ha, List.length_map]
              rw [ite_eq_left hs, sV_pap]
            · rename_i hs
              obtain ⟨r, hr, hk⟩ := RCPass.Res.bind_eq_ok' h
              obtain ⟨h1, h2⟩ := ihD _ _ _ hr (gv_map fun v hv => hm v (List.mem_of_mem_take hv))
              obtain ⟨m, h1⟩ := h1 true
              obtain ⟨⟨m', h3⟩, h4⟩ := ihA _ _ _ hk h2 (gv_map fun v hv => hm v (List.mem_of_mem_drop hv))
              refine ⟨⟨m + m' + 1, ?_⟩, h4⟩
              rw [sV_pap, List.map_cons, applyVal_cons, ← List.map_cons, ← List.map_append]
              simp only [hS.ar ha, List.length_map]
              rw [ite_eq_right hs, ← List.map_take, callDecl_mono _ h1 (by simp) (Nat.le_add_right _ _), Res.bind_ok, ← List.map_drop]
              exact applyVal_mono _ h3 (by simp) (Nat.le_add_left _ _)
        | _ => simp [applyVal] at h

end PureVeir.Proof.StrFront
