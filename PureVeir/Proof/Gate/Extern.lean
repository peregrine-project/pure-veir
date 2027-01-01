module

public import PureVeir.Proof.Gate.Decl
public import PureVeir.Proof.Gate.Syms
public import PureVeir.Compiler.ArrMain
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# Functions that the emitter supplies, for the passes

A function `e : MemCall` of the list `Es` (the array functions, or none) is for the passes a declaration without code, with
the flags `e.fl`:

* `pX Es Ds`: the program that the passes get;
* `stP P`: the program `P` with a body for each declaration without code. The typing rules ask for a body, and the passes
  never look at one, so they do the same on `P` and on `stP P` (`rcB_st`, `flS_st`);
* `inferX Es`: borrow inference that starts with the flags of `Es`; `infer_keepX`, `infer_retsX`: the facts of
  `Infer.lean`; `inferX_ext`: the flags of `Es` stay.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Compiler.RCB (Sig)

/-! ## The program -/

/-- A function that the emitter supplies: a declaration without code. -/
def exDecl (e : MemCall) : Decl .impure :=
  { name := e.name, levelParams := [], type := RCB.objTy,
    params := ((List.range e.ps.length).map fun i =>
      ({ fvarId := ⟨.num (e.name ++ `p) i⟩, binderName := `p, type := RCB.objTy, borrow := false } : Param .impure)).toArray,
    safe := true, inlineAttr? := none, value := .extern { entries := [] } }

/-- The program that the passes get. -/
def pX (Es : List MemCall) (Ds : List (Decl .impure)) : IProg :=
  { progC Ds with decl? := fun f => match (progC Ds).decl? f with
      | some d => some d
      | none => (Es.find? (·.name == f)).map exDecl }

theorem pX_nil (Ds : List (Decl .impure)) : pX [] Ds = progC Ds := by
  unfold pX
  have : (fun f => match (progC Ds).decl? f with
      | some d => some d
      | none => (([] : List MemCall).find? (·.name == f)).map exDecl) = (progC Ds).decl? := by
    funext f; cases (progC Ds).decl? f <;> rfl
  rw [this]

/-- A declaration with a body in any case. -/
def stD (d : Decl .impure) : Decl .impure :=
  match d.value with
  | .code _ => d
  | .extern _ => { d with value := .code (.return ⟨.anonymous⟩) }

/-- The program with a body for each declaration. -/
def stP (P : IProg) : IProg := { P with decl? := fun f => (P.decl? f).map stD }

/-- The program for the typing rules. -/
abbrev pS (Es : List MemCall) (Ds : List (Decl .impure)) : IProg := stP (pX Es Ds)

theorem stD_code {d : Decl .impure} {b : Code .impure} (h : d.value = .code b) : stD d = d := by unfold stD; rw [h]
theorem stD_params (d : Decl .impure) : (stD d).params = d.params := by unfold stD; split <;> rfl
theorem stD_name (d : Decl .impure) : (stD d).name = d.name := by unfold stD; split <;> rfl
theorem stD_type (d : Decl .impure) : (stD d).type = d.type := by unfold stD; split <;> rfl
theorem stD_val (d : Decl .impure) : ∃ b, (stD d).value = .code b := by
  unfold stD; split
  · exact ⟨_, by assumption⟩
  · exact ⟨_, rfl⟩

variable {P : IProg} {f : Name}

theorem stP_some {d : Decl .impure} (h : P.decl? f = some d) : (stP P).decl? f = some (stD d) := by
  show (P.decl? f).map stD = _; rw [h]; rfl
theorem stP_code {d : Decl .impure} {b : Code .impure} (h : P.decl? f = some d) (hv : d.value = .code b) :
    (stP P).decl? f = some d := by rw [stP_some h, stD_code hv]
theorem stP_none : (stP P).decl? f = none ↔ P.decl? f = none := by
  show (P.decl? f).map stD = none ↔ _; exact Option.map_eq_none_iff
theorem stP_inv {d : Decl .impure} (h : (stP P).decl? f = some d) : ∃ d0, P.decl? f = some d0 ∧ stD d0 = d :=
  Option.map_eq_some_iff.1 h

theorem flags_st (S : Sig) : RCB.paramFlagsB (stP P) S = RCB.paramFlagsB P S := by
  funext f
  unfold RCB.paramFlagsB
  cases h : P.decl? f with
  | none => rw [stP_none.2 h]
  | some d => rw [stP_some h]; dsimp only; rw [stD_params]

theorem flS_st (S : Sig) (f : Name) : flS (stP P) S f = flS P S f := by unfold flS; rw [flags_st]

theorem rcB_st (S : Sig) (d : Decl .impure) (b : Code .impure) : rcB (stP P) S d b = rcB P S d b := by
  have : RCB.declCtxB (stP P) S d true true = RCB.declCtxB P S d true true := by
    unfold RCB.declCtxB; dsimp only; rw [flags_st]; rfl
  unfold rcB; rw [this]

theorem retOwned_st {S : Sig} (h : RetOwned P S f) {d : Decl .impure} {b : Code .impure} (hd : P.decl? f = some d)
    (hv : d.value = .code b) : RetOwned (stP P) S f := by
  have e : RCB.bodyOf (stP P) f = RCB.bodyOf P f := by unfold RCB.bodyOf; rw [stP_code hd hv, hd]
  intro d' b' hb; rw [e] at hb; exact h d' b' hb

/-! ## Borrow inference -/

theorem flags_set_ne (S : Sig) {g : Name} (fl : List Bool) (h : f ≠ g) : (S.set g fl).flags f = S.flags f := by
  unfold RCB.Sig.flags RCB.Sig.set
  rw [List.find?_cons, show (g == f) = false by simpa using Ne.symm h]
  dsimp only
  rw [List.find?_filter]
  congr 2
  funext x
  by_cases h2 : x.1 = f
  · have : (x.1 != g) = true := by rw [h2]; simpa using h
    simp [h2, h]
  · have : (x.1 == f) = false := by simpa using h2
    simp [this]

theorem foldl_flags {α : Type} {g : Sig → α → Sig} (h : ∀ S a, (g S a).flags f = S.flags f) : ∀ (l : List α) (S : Sig),
    (l.foldl g S).flags f = S.flags f
  | [], _ => rfl
  | a :: l, S => by rw [List.foldl_cons, foldl_flags h l, h]

/-- The inference changes only the flags of declarations with code. -/
theorem tailRound_flags {projB : Bool} (hf : RCB.bodyOf P f = none) (S : Sig) (g : Name) (d : Decl .impure)
    (b : Code .impure) : (RCB.tailRound projB P S g d b).flags f = S.flags f := by
  unfold RCB.tailRound
  refine foldl_flags (fun S a => ?_) _ S
  obtain ⟨g, ys⟩ := a
  dsimp only
  split
  · rename_i hb
    exact flags_set_ne _ _ fun e => by rw [← e, hf] at hb; cases hb
  · rfl

theorem round_flags {projB : Bool} {R : Sig} {fs keep : List Name} (hf : RCB.bodyOf P f = none) (S : Sig) :
    (RCB.round projB P R fs keep S).flags f = S.flags f := by
  unfold RCB.round
  refine foldl_flags (fun S g => ?_) _ S
  split
  · rfl
  · split
    · rename_i hb
      rw [tailRound_flags hf, flags_set_ne _ _ fun e => by rw [← e, hf] at hb; cases hb]
    · rfl

theorem go_flags {projB : Bool} {R : Sig} {fs keep : List Name} (hf : RCB.bodyOf P f = none) : ∀ (n : Nat) (S : Sig),
    (RCB.inferBorrow.go P projB R fs keep n S).flags f = S.flags f
  | 0, _ => by rw [RCB.inferBorrow.go]
  | n + 1, S => by
    rw [RCB.inferBorrow.go]
    dsimp only
    split
    · exact round_flags hf S
    · rw [go_flags hf n, round_flags hf S]

/-- The flags of the functions of `Es`. -/
def exSig (Es : List MemCall) : Sig := Es.map fun e => (e.name, e.fl)

/-- **Borrow inference** that starts with the flags of `Es`. -/
def inferX (Es : List MemCall) (P : IProg) (roots : List Name) (projB : Bool) : Sig :=
  let fs := RCB.reach P roots
  let n := (fs.map fun f => match RCB.bodyOf P f with | some (d, _) => d.params.size | none => 0).sum
  RCB.inferBorrow.go P projB (RCB.parts P fs (n + 2) []) fs (keepN P roots) (n + 2) (sig0 P roots ++ exSig Es)

theorem inferX_nil (P : IProg) (roots : List Name) (projB : Bool) :
    inferX [] P roots projB = RCB.inferBorrow P roots projB := by
  unfold inferX exSig
  rw [List.map_nil, List.append_nil]; rfl

variable {Es : List MemCall} {roots : List Name} {projB : Bool}

theorem flags_append (S S' : Sig) (h : S.flags f = none) : Sig.flags (S ++ S') f = S'.flags f := by
  unfold RCB.Sig.flags at h ⊢
  rw [Option.map_eq_none_iff] at h
  rw [List.find?_append, h]; rfl

theorem exSig_none (h : ∀ e ∈ Es, f ≠ e.name) : (exSig Es).flags f = none := by
  unfold RCB.Sig.flags exSig
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  simpa using (h e he).symm

theorem flags_append_none (S S' : Sig) (h : S'.flags f = none) : Sig.flags (S ++ S') f = S.flags f := by
  unfold RCB.Sig.flags at h ⊢
  rw [Option.map_eq_none_iff] at h
  rw [List.find?_append, h, Option.or_none]

theorem sig0X_owned (hE : ∀ e ∈ Es, f ≠ e.name) (h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots) (i : Nat) :
    Sig.owned (sig0 P roots ++ exSig Es) f i = true := by
  have := sig0_owned h i
  unfold RCB.Sig.owned at this ⊢
  rwa [flags_append_none _ _ (exSig_none hE)]

/-- `infer_keep` for `inferX`. -/
theorem infer_keepX (hE : ∀ e ∈ Es, f ≠ e.name) (h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots) (i : Nat) :
    (inferX Es P roots projB).owned f i = true :=
  (go_spec projB P _ _ _ _ _).1 f i (sig0X_owned hE h i)

/-- `infer_rets` for `inferX`. -/
theorem infer_retsX (hE : ∀ e ∈ Es, f ≠ e.name) : RetOwned P (inferX Es P roots projB) f := by
  by_cases h : f ∈ keepN P roots ∨ f ∉ RCB.reach P roots
  · exact fun _ _ _ i _ _ _ => infer_keepX hE h i
  · obtain ⟨h1, h2⟩ := not_or.1 h
    exact (go_spec projB P _ _ _ _ _).2 f (Classical.not_not.1 h2) (by simpa using h1)

theorem find_exSig {e : MemCall} : ∀ {Es : List MemCall}, (Es.map (·.name)).Nodup → e ∈ Es →
    (exSig Es).flags e.name = some e.fl
  | a :: Es, hn, he => by
    rw [List.map_cons, List.nodup_cons] at hn
    unfold RCB.Sig.flags exSig
    rw [List.map_cons, List.find?_cons]
    rcases List.mem_cons.1 he with rfl | he
    · simp
    · have : (a.name == e.name) = false :=
        beq_false_of_ne fun h => hn.1 (h ▸ List.mem_map.2 ⟨e, he, rfl⟩)
      dsimp only
      rw [this]
      exact find_exSig hn.2 he

/-- **The flags of the functions of `Es` stay.** -/
theorem inferX_ext (hn : (Es.map (·.name)).Nodup) {e : MemCall} (he : e ∈ Es) (hb : RCB.bodyOf P e.name = none) :
    (inferX Es P roots projB).flags e.name = some e.fl := by
  unfold inferX
  dsimp only
  rw [go_flags hb, flags_append _ _ ?_, find_exSig hn he]
  unfold RCB.Sig.flags
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  intro x hx h
  obtain ⟨g, -, h3⟩ := List.mem_filterMap.1 hx
  split at h3
  · rename_i h4
    cases h3
    rw [show g = e.name from beq_iff_eq.1 h, hb] at h4; cases h4
  · cases h3

theorem map_getD_range : ∀ {fl : List Bool} {α : Type} (l : List α) (n : Nat), fl.length = l.length →
    ((l.zipIdx n).map fun q => fl.getD (q.2 - n) true) = fl
  | [], _, [], _, _ => rfl
  | b :: fl, _, a :: l, n, h => by
    rw [List.zipIdx_cons, List.map_cons]
    congr 1
    · simp
    · rw [← map_getD_range (fl := fl) l (n + 1) (by simpa using h)]
      refine List.map_congr_left fun q hq => ?_
      have := (List.mem_zipIdx hq).1
      rw [map_getD_range (fl := fl) l (n + 1) (by simpa using h)]
      rw [show q.2 - n = (q.2 - (n + 1)) + 1 by omega]
      simp
  | [], _, _ :: _, _, h => by cases h
  | _ :: _, _, [], _, h => by cases h

/-! ## The conditions on `Es` -/

/-- What the passes demand of the functions `Es`. -/
structure ExOK (Es : List MemCall) : Prop where
  rt : ∀ e ∈ Es, rtSym (sy e.name) = false
  nd : (Es.map (·.name)).Nodup
  len : ∀ e ∈ Es, e.fl.length = e.ps.length

theorem ExOK.nil : ExOK [] := ⟨fun _ h => (by cases h), List.nodup_nil, fun _ h => by cases h⟩

theorem exDecl_size (e : MemCall) : (exDecl e).params.size = e.ps.length := by simp [exDecl]

theorem exDecl_par (e : MemCall) : ∀ p ∈ (exDecl e).params.toList, rtyOf p.type = .ok .obj := fun p hp => by
  simp only [exDecl, List.toList_toArray, List.mem_map] at hp
  obtain ⟨_, -, rfl⟩ := hp; rfl

/-- The flags of a function of `Es` in the program. -/
theorem flS_ext (hE : ExOK Es) {e : MemCall} (he : e ∈ Es) (hd : P.decl? e.name = some (exDecl e)) :
    flS P (inferX Es P roots projB) e.name = e.fl := by
  have hb : RCB.bodyOf P e.name = none := by unfold RCB.bodyOf; rw [hd]; rfl
  unfold flS RCB.paramFlagsB
  rw [hd]
  dsimp only [Option.getD_some]
  have h1 : ∀ q ∈ (exDecl e).params.toList.zipIdx, (RCB.isObjParam q.1 && (inferX Es P roots projB).owned e.name q.2) =
      e.fl.getD (q.2 - 0) true := by
    rintro ⟨p, i⟩ hq
    have : RCB.isObjParam p = true := by unfold RCB.isObjParam; rw [exDecl_par e p (mem_of_zipIdx hq)]
    dsimp only
    rw [this, Bool.true_and]
    unfold RCB.Sig.owned
    rw [inferX_ext hE.nd he hb]; rfl
  refine (List.map_congr_left h1).trans (map_getD_range _ _ ?_)
  rw [hE.len e he, Array.length_toList, exDecl_size]

end PureVeir.Proof.RcMain.Gate
