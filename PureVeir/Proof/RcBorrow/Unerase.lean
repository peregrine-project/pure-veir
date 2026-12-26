module

public import PureVeir.Proof.RcBorrow.ProgB
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The counted program returns when the source does, with the same cost

`RCPass.erase_aux` goes from the counted program to its erasure. This file proves the converse
(`unerase_aux`: a value of the erasure is the erasure of a value of the counted program) and that
the two evaluations have the same budget `costCode` (`cost_erase_aux`). So the premises of the
program theorem can be about the source: `callDecl_rcProgB_of_src`, `costF_rcProgB`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC
open PureVeir.Proof.RCPass

/-- The converse of `PrimErase`: a builtin that returns on erased arguments returns on the
    arguments, and its result is the erasure. -/
structure PrimUnerase (P : IProg) : Prop where
  prims : ∀ f ar g, P.prim? f = some (ar, g) → ∀ vs v, ar = vs.length → g (eraseVals vs) = some v →
    ∃ w, g vs = some w ∧ eraseVal w = v

theorem rmap_ok_inv {α β : Type} {f : α → β} {x : Res α} {b : β} (h : rmap f x = .ok b) :
    ∃ a, x = .ok a ∧ f a = b := by
  cases x with
  | ok a => simp only [rmap, Res.ok.injEq] at h; exact ⟨a, rfl, h⟩
  | stuck => cases h
  | timeout => cases h

theorem unerase_aux (Q : IProg) (hQ : PrimUnerase Q) : ∀ n,
    (∀ c ρ v, evalCode (eraseProg Q) n (eraseEnv ρ) (eraseRC c) = .ok v →
      ∃ m w, evalCode Q m ρ c = .ok w ∧ eraseVal w = v) ∧
    (∀ ρ e v, evalLet (eraseProg Q) n (eraseEnv ρ) e = .ok v →
      ∃ m w, evalLet Q m ρ e = .ok w ∧ eraseVal w = v) ∧
    (∀ f vs v, callDecl (eraseProg Q) n f (eraseVals vs) = .ok v →
      ∃ m w, callDecl Q m f vs = .ok w ∧ eraseVal w = v) ∧
    (∀ u vs v, applyVal (eraseProg Q) n (eraseVal u) (eraseVals vs) = .ok v →
      ∃ m w, applyVal Q m u vs = .ok w ∧ eraseVal w = v) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro c
      induction hs : sizeOf c using Nat.strongRecOn generalizing c with
      | ind s ihs =>
      intro ρ v h
      cases c with
      | inc x m c p k =>
        rw [eraseRC_inc] at h
        obtain ⟨m', w, h1, h2⟩ := ihs (sizeOf k) (by subst hs; simp only [Code.inc.sizeOf_spec]; omega) k rfl ρ v h
        exact ⟨m' + 1, w, by rw [evalCode_inc]; exact h1, h2⟩
      | dec x m c p o k =>
        rw [eraseRC_dec] at h
        obtain ⟨m', w, h1, h2⟩ := ihs (sizeOf k) (by subst hs; simp only [Code.dec.sizeOf_spec]; omega) k rfl ρ v h
        exact ⟨m' + 1, w, by rw [evalCode_dec]; exact h1, h2⟩
      | «let» d k =>
        rw [eraseRC_let, evalCode_let] at h
        obtain ⟨a', ha, hk⟩ := Res.bind_eq_ok' h
        obtain ⟨m₁, a, h1, rfl⟩ := ihL _ _ _ ha
        obtain ⟨m₂, w, h2, rfl⟩ := ihC k ((d.fvarId, a) :: ρ) v hk
        refine ⟨max m₁ m₂ + 1, w, ?_, rfl⟩
        rw [evalCode_let, Impure.evalLet_mono _ h1 (by simp) (Nat.le_max_left _ _), Res.bind_ok]
        exact evalCode_mono _ h2 (by simp) (Nat.le_max_right _ _)
      | jp d k =>
        rw [eraseRC_jp, evalCode_jp] at h
        obtain ⟨m, w, h1, h2⟩ := ihC k ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) v h
        exact ⟨m + 1, w, by rw [evalCode_jp]; exact h1, h2⟩
      | jmp j args =>
        rw [eraseRC_jmp, evalCode_jmp, argVals_eraseEnv] at h
        obtain ⟨vs', hvs', hb⟩ := Res.bind_eq_ok' h
        obtain ⟨vs, hvs, rfl⟩ := rmap_ok_inv hvs'
        rw [find?_eraseEnv] at hb
        revert hb
        cases hj : IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only [Option.map_some, eraseVal, eraseVals_length] at hb
            split at hb
            · rename_i hl
              rw [bindParams_erase] at hb
              obtain ⟨m, w, h1, h2⟩ := ihC body _ v hb
              refine ⟨m + 1, w, ?_, h2⟩
              rw [evalCode_jmp, hvs, Res.bind_ok, hj]
              simp only [hl, ite_true]
              exact h1
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [eraseRC_cases_eq, evalCode_cases, updateAlts_discr, updateAlts_alts, attach_map_toList,
          find?_eraseEnv] at h
        revert h
        cases hd : IEnv.find? ρ cs.discr with
        | none => intro h; cases h
        | some w =>
          intro h
          simp only [Option.map_some, Option.bind_some, tagOf_eraseVal] at h
          revert h
          cases ht : tagOf w with
          | none => intro h; cases h
          | some t =>
            intro h
            simp only [altForTag_erase] at h
            revert h
            cases ha : altForTag cs.alts.toList t with
            | none => intro h; cases h
            | some code =>
              intro h
              obtain ⟨m, w, h1, h2⟩ := ihC code ρ v h
              refine ⟨m + 1, w, ?_, h2⟩
              rw [evalCode_cases, hd]
              simp only [Option.bind_some, ht, ha]
              exact h1
      | «return» x =>
        rw [eraseRC_return, evalCode_return, find?_eraseEnv] at h
        revert h
        cases hx : IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          intro h; cases h
          exact ⟨1, w, by rw [evalCode_return, hx]; rfl, rfl⟩
      | unreach ty => simp [eraseRC, evalCode] at h
      | uset x i y k =>
        rw [eraseRC_uset, evalCode_uset, setScalar_erase] at h
        obtain ⟨ρ', h1', h2⟩ := Res.bind_eq_ok' h
        obtain ⟨ρ₁, h1, rfl⟩ := rmap_ok_inv h1'
        obtain ⟨m, w, h3, h4⟩ := ihC k ρ₁ v h2
        exact ⟨m + 1, w, by rw [evalCode_uset, h1]; exact h3, h4⟩
      | sset x i off y ty k =>
        rw [eraseRC_sset, evalCode_sset, setScalar_erase] at h
        obtain ⟨ρ', h1', h2⟩ := Res.bind_eq_ok' h
        obtain ⟨ρ₁, h1, rfl⟩ := rmap_ok_inv h1'
        obtain ⟨m, w, h3, h4⟩ := ihC k ρ₁ v h2
        exact ⟨m + 1, w, by rw [evalCode_sset, h1]; exact h3, h4⟩
      | oset x i y k => simp [eraseRC, evalCode] at h
      | setTag x i k => simp [eraseRC, evalCode] at h
      | del x k => simp [eraseRC, evalCode] at h
      | «fun» d k hh => cases hh
    · intro ρ e v h
      cases e with
      | lit l => rw [Impure.evalLet_lit] at h; cases h; exact ⟨1, _, Impure.evalLet_lit _ _ _ _, litVal_erase l⟩
      | erased => rw [Impure.evalLet_erased] at h; cases h; exact ⟨1, _, Impure.evalLet_erased _ _ _, rfl⟩
      | ctor i args =>
        rw [Impure.evalLet_ctor, argVals_eraseEnv] at h
        obtain ⟨vs', hvs', hb⟩ := Res.bind_eq_ok' h
        obtain ⟨vs, hvs, rfl⟩ := rmap_ok_inv hvs'
        simp only [eraseVals_length] at hb
        split at hb
        · rename_i hl
          cases hb
          exact ⟨1, .ctor i vs [], by rw [Impure.evalLet_ctor, hvs, Res.bind_ok, if_pos hl], rfl⟩
        · cases hb
      | oproj i x =>
        rw [Impure.evalLet_oproj, find?_eraseEnv] at h
        revert h
        cases hx : IEnv.find? ρ x with
        | none => intro h; cases h
        | some w =>
          cases w with
          | ctor ci os sc =>
            intro h
            simp only [Option.map_some, eraseVal, eraseVals_getElem?] at h
            cases ho : os[i]? with
            | none => simp [ho, Res.ofOption] at h
            | some u =>
              simp only [ho, Res.ofOption, Option.map_some, Res.ok.injEq] at h
              exact ⟨1, u, by rw [Impure.evalLet_oproj, hx]; simp only [ho, Res.ofOption], h⟩
          | _ => intro h; cases h
      | uproj i x =>
        rw [Impure.evalLet_uproj, find?_eraseEnv, scalarAt_erase] at h
        obtain ⟨u, h1, h2⟩ := rmap_ok_inv h
        exact ⟨1, u, by rw [Impure.evalLet_uproj]; exact h1, h2⟩
      | sproj m off x =>
        rw [Impure.evalLet_sproj, find?_eraseEnv, scalarAt_erase] at h
        obtain ⟨u, h1, h2⟩ := rmap_ok_inv h
        exact ⟨1, u, by rw [Impure.evalLet_sproj]; exact h1, h2⟩
      | fap f args =>
        rw [Impure.evalLet_fap, argVals_eraseEnv] at h
        obtain ⟨vs', hvs', hb⟩ := Res.bind_eq_ok' h
        obtain ⟨vs, hvs, rfl⟩ := rmap_ok_inv hvs'
        obtain ⟨m, w, h1, h2⟩ := ihD f vs v hb
        exact ⟨m + 1, w, by rw [Impure.evalLet_fap, hvs, Res.bind_ok]; exact h1, h2⟩
      | pap f args =>
        rw [Impure.evalLet_pap, argVals_eraseEnv, arity_erase] at h
        obtain ⟨vs', hvs', hb⟩ := Res.bind_eq_ok' h
        obtain ⟨vs, hvs, rfl⟩ := rmap_ok_inv hvs'
        simp only [eraseVals_length] at hb
        revert hb
        cases ha : Q.arity? f with
        | none => intro hb; cases hb
        | some ar =>
          intro hb
          simp only at hb
          split at hb
          · rename_i hl
            cases hb
            exact ⟨1, .pap f vs, by rw [Impure.evalLet_pap, hvs, Res.bind_ok, ha]; simp only [hl, ite_true], rfl⟩
          · cases hb
      | fvar f args =>
        rw [Impure.evalLet_fvar, argVals_eraseEnv] at h
        obtain ⟨vs', hvs', hb⟩ := Res.bind_eq_ok' h
        obtain ⟨vs, hvs, rfl⟩ := rmap_ok_inv hvs'
        rw [find?_eraseEnv] at hb
        revert hb
        cases hf : IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u =>
          intro hb
          obtain ⟨m, w, h1, h2⟩ := ihA u vs v hb
          exact ⟨m + 1, w, by rw [Impure.evalLet_fvar, hvs, Res.bind_ok, hf]; exact h1, h2⟩
      | _ => simp [evalLet] at h
    · intro f vs v h
      rw [callDecl_succ] at h
      have hdecl : (eraseProg Q).decl? f = (Q.decl? f).map RCPass.eraseDecl := rfl
      have hprim : (eraseProg Q).prim? f = Q.prim? f := rfl
      rw [hdecl, hprim] at h
      revert h
      cases hd : Q.decl? f with
      | some d =>
        simp only [Option.map_some]
        unfold RCPass.eraseDecl
        cases hv : d.value with
        | code body =>
          intro h
          simp only [eraseVals_length] at h
          split at h
          next hc =>
            have h' : evalCode (eraseProg Q) n (eraseEnv (bindParams [] (declParams d) vs)) (eraseRC body)
                = .ok v := by rw [← bindParams_erase]; exact h
            obtain ⟨m, w, h1, h2⟩ := ihC body _ v h'
            refine ⟨m + 1, w, ?_, h2⟩
            rw [callDecl_succ, hd]
            simp only [hv, hc, ite_true]
            exact h1
          next => cases h
        | extern e => intro h; simp only [hv] at h; cases h
      | none =>
        simp only [Option.map_none]
        cases hp : Q.prim? f with
        | none => intro h; cases h
        | some p =>
          obtain ⟨ar, g⟩ := p
          intro h
          simp only [eraseVals_length] at h
          split at h
          · rename_i hl
            cases hg : g (eraseVals vs) with
            | none => rw [hg] at h; cases h
            | some u =>
              rw [hg] at h
              simp only [Res.ofOption, Res.ok.injEq] at h
              subst h
              obtain ⟨w, h1, h2⟩ := hQ.prims f ar g hp vs u (by simpa using hl) hg
              refine ⟨1, w, ?_, h2⟩
              rw [callDecl_succ, hd, hp]
              simp only [hl, ite_true, h1, Res.ofOption]
          · cases h
    · intro u vs v h
      match u, vs with
      | u, [] =>
        have h' : applyVal (eraseProg Q) (n + 1) (eraseVal u) [] = .ok v := h
        rw [applyVal_nil] at h'; cases h'
        exact ⟨1, u, applyVal_nil _ _ _, rfl⟩
      | .pap f us, w :: ws =>
        have h' : applyVal (eraseProg Q) (n + 1) (.pap f (eraseVals us)) (eraseVal w :: eraseVals ws) = .ok v := h
        rw [applyVal_cons, arity_erase] at h'
        revert h'
        cases ha : Q.arity? f with
        | none => intro h; cases h
        | some ar =>
          intro h
          have e1 : eraseVals us ++ eraseVal w :: eraseVals ws = eraseVals (us ++ w :: ws) := by
            simp [eraseVals_eq]
          simp only [e1, eraseVals_length] at h
          split at h
          · rename_i hl
            cases h
            exact ⟨1, .pap f (us ++ w :: ws), by rw [applyVal_cons, ha]; simp only [hl, ite_true], rfl⟩
          · rename_i hl
            obtain ⟨r', hr, hk⟩ := Res.bind_eq_ok' h
            rw [← eraseVals_take] at hr
            obtain ⟨m₁, r, h1, rfl⟩ := ihD _ _ _ hr
            rw [← eraseVals_drop] at hk
            obtain ⟨m₂, x, h2, h3⟩ := ihA _ _ _ hk
            refine ⟨max m₁ m₂ + 1, x, ?_, h3⟩
            rw [applyVal_cons, ha]
            simp only [hl, ite_false]
            rw [callDecl_mono _ h1 (by simp) (Nat.le_max_left _ _), Res.bind_ok]
            exact applyVal_mono _ h2 (by simp) (Nat.le_max_right _ _)
      | .erased, _ :: _ | .num _, _ :: _ | .str _, _ :: _ | .ctor .., _ :: _ | .jp .., _ :: _ =>
        simp [applyVal, eraseVal, eraseVals] at h

/-- **The erasure has the budget of the counted program**, at every fuel where the latter
    returns. -/
theorem cost_erase_aux (Q : IProg) (hQ : PrimErase Q) : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v →
      costCode (eraseProg Q) n (eraseEnv ρ) (eraseRC c) = costCode Q n ρ c) ∧
    (∀ ρ (d : LetDecl .impure) v, evalLet Q n ρ d.value = .ok v →
      costLet (eraseProg Q) n (eraseEnv ρ) d = costLet Q n ρ d) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v →
      costCall (eraseProg Q) n f (eraseVals vs) = costCall Q n f vs) ∧
    (∀ u x v, applyVal Q n u [x] = .ok v →
      costApply1 (eraseProg Q) n (eraseVal u) (eraseVal x) = costApply1 Q n u x) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl, applyVal] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD, ihA⟩ := ih
    obtain ⟨eC, eL, -, -⟩ := erase_aux Q hQ n
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := Res.bind_eq_ok' h
        rw [eraseRC_let]
        simp only [costCode, ihL _ _ _ ha, eL _ _ _ ha, ha]
        congr 1
        exact ihC _ _ _ hk
      | jp d k =>
        rw [evalCode_jp] at h
        rw [eraseRC_jp]
        simp only [costCode]
        exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [eraseRC_jmp]
        simp only [costCode, argVals_eraseEnv, hvs, rmap, find?_eraseEnv]
        revert hb
        cases IEnv.find? ρ j with
        | none => intro hb; cases hb
        | some w =>
          cases w with
          | jp ρ' ps body =>
            intro hb
            simp only [Option.map_some, eraseVal, eraseVals_length] at hb ⊢
            split at hb
            · rw [if_pos ‹_›, if_pos ‹_›, bindParams_erase, ihC _ _ _ hb]
            · cases hb
          | _ => intro hb; cases hb
      | cases cs =>
        rw [evalCode_cases] at h
        rw [eraseRC_cases_eq]
        simp only [costCode, updateAlts_discr, updateAlts_alts, attach_map_toList, find?_eraseEnv]
        revert h
        cases hd : IEnv.find? ρ cs.discr with
        | none => intro h; cases h
        | some w =>
          intro h
          simp only [Option.map_some, Option.bind_some, tagOf_eraseVal] at h ⊢
          revert h
          cases tagOf w with
          | none => intro h; cases h
          | some t =>
            intro h
            simp only [altForTag_erase] at h ⊢
            revert h
            cases altForTag cs.alts.toList t with
            | none => intro h; cases h
            | some code => intro h; exact ihC _ _ _ h
      | «return» x => rw [eraseRC_return]; simp only [costCode]
      | unreach ty => rw [evalCode_unreach] at h; cases h
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_uset]
        simp only [costCode, setScalar_erase, h1, rmap]
        exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_sset]
        simp only [costCode, setScalar_erase, h1, rmap]
        exact ihC _ _ _ h2
      | inc x m c p k =>
        rw [evalCode_inc] at h
        rw [eraseRC_inc, costCode_mono _ (by rw [eC _ _ _ h]; simp) (Nat.le_succ n), ihC _ _ _ h]
        simp only [costCode]
      | dec x m c p o k =>
        rw [evalCode_dec] at h
        rw [eraseRC_dec, costCode_mono _ (by rw [eC _ _ _ h]; simp) (Nat.le_succ n), ihC _ _ _ h]
        simp only [costCode]
      | _ => simp [evalCode] at h
    · intro ρ d v h
      simp only [costLet]
      cases hv : d.value with
      | fap f args =>
        rw [hv, Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        simp only [argVals_eraseEnv, hvs, rmap, ihD _ _ _ hb]
      | fvar f args =>
        rw [hv, Impure.evalLet_fvar] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        simp only [argVals_eraseEnv, hvs, rmap, find?_eraseEnv]
        revert hb
        cases IEnv.find? ρ f with
        | none => intro hb; cases hb
        | some u =>
          intro hb
          match vs, hb with
          | [], _ => rfl
          | [x], hb => simp only [Option.map_some, eraseVals, ihA _ _ _ hb]
          | _ :: _ :: _, _ => rfl
      | _ => rfl
    · intro f vs v h
      rw [callDecl_succ] at h
      simp only [costCall]
      have hdecl : (eraseProg Q).decl? f = (Q.decl? f).map RCPass.eraseDecl := rfl
      rw [hdecl]
      revert h
      cases hd : Q.decl? f with
      | some d =>
        simp only [Option.map_some]
        unfold RCPass.eraseDecl
        cases hv : d.value with
        | code body =>
          intro h
          simp only [eraseVals_length] at h ⊢
          split at h
          next hc =>
            rw [if_pos hc, if_pos hc]
            have := ihC _ _ _ h
            rw [← bindParams_erase] at this
            exact this
          next => cases h
        | extern e => intro h; simp only at h; cases h
      | none => intro _; rfl
    · intro u x v h
      cases u with
      | pap f us =>
        rw [applyVal_cons] at h
        simp only [eraseVal, costApply1, arity_erase, eraseVals_length]
        revert h
        cases Q.arity? f with
        | none => intro h; cases h
        | some ar =>
          intro h
          simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add] at h ⊢
          split at h
          · rw [if_pos ‹_›, if_pos ‹_›]
          · rw [if_neg ‹_›, if_neg ‹_›]
            obtain ⟨r, hr, -⟩ := Res.bind_eq_ok' h
            have e1 : eraseVals us ++ [eraseVal x] = eraseVals (us ++ [x]) := by simp [eraseVals_eq]
            rw [e1, ← eraseVals_take, ihD _ _ _ hr]
      | _ => simp [applyVal] at h

/-! ## For the pass with borrowed parameters -/

theorem primRes_args {f : Name} (hf : f ∈ natPrimsC) {vs : List IVal} {w : IVal}
    (h : primRes f vs = some w) : ∃ ns : List Nat, vs = ns.map IVal.num := by
  rcases primRes_shape hf h with ⟨a, b, rfl⟩ | ⟨a, rfl⟩
  · exact ⟨[a, b], rfl⟩
  · exact ⟨[a], rfl⟩

theorem eraseVal_num {v : IVal} {n : Nat} (h : eraseVal v = .num n) : v = .num n := by
  cases v <;> simp [eraseVal] at h ⊢; exact h

theorem eraseVals_num : ∀ {vs : List IVal} {ns : List Nat}, eraseVals vs = ns.map IVal.num → vs = ns.map IVal.num
  | [], ns, h => by
    cases ns with
    | nil => rfl
    | cons n ns => simp [eraseVals] at h
  | v :: vs, ns, h => by
    cases ns with
    | nil => simp [eraseVals] at h
    | cons n ns =>
      simp only [eraseVals, List.map_cons, List.cons.injEq] at h
      rw [eraseVal_num h.1, eraseVals_num h.2]; rfl

theorem primUnerase_progC (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) :
    PrimUnerase (RCB.rcProgB (progC ds) S true projB) := by
  refine ⟨fun f ar g h vs v hl hg => ?_⟩
  have h' : (progC ds).prim? f = some (ar, g) := h
  simp only [progC] at h'
  split at h'
  · rename_i hf
    have hr : primRes f (eraseVals vs) = some v := by
      simp only [primRes, h', eraseVals_length, hl, ite_true]; exact hg
    obtain ⟨m, rfl⟩ := primRes_num hf hr
    obtain ⟨ns, hvs⟩ := primRes_args hf hr
    rw [hvs] at hg
    exact ⟨.num m, by rw [eraseVals_num hvs]; exact hg, rfl⟩
  · cases h'

/-- **The counted program returns the number that the source returns**, at some fuel. -/
theorem callDecl_rcProgB_of_src {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool}
    (hno : NoRC (progC ds)) {root : Name} {n k : Nat}
    (h : callDecl (progC ds) n root [] = .ok (.num k)) :
    ∃ m, callDecl (RCB.rcProgB (progC ds) S true projB) m root [] = .ok (.num k) := by
  obtain ⟨m, w, h1, h2⟩ := (unerase_aux _ (primUnerase_progC ds S projB) n).2.2.1 root [] (.num k) (by
    rw [RCBorrowPass.eraseProg_rcProgB, eraseProg_of_noRC hno]; exact h)
  exact ⟨m, by rw [h1, eraseVal_num h2]⟩

/-- **The budget of a run of the counted program is that of the source.** -/
theorem costF_rcProgB {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool}
    (hno : NoRC (progC ds)) {root : Name} {n k : Nat}
    (h : callDecl (progC ds) n root [] = .ok (.num k)) :
    costF (RCB.rcProgB (progC ds) S true projB) root [] = costF (progC ds) root [] := by
  obtain ⟨m, h1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno h
  have hPE := RCBorrowPass.primErase_rcProgB (primErase_progC ds) S true projB
  have h2 := (erase_aux _ hPE m).2.2.1 root [] _ h1
  have h3 := (cost_erase_aux _ hPE m).2.2.1 root [] _ h1
  rw [RCBorrowPass.eraseProg_rcProgB, eraseProg_of_noRC hno] at h2 h3
  rw [← costCall_eq_costF _ (n := m) (by rw [h1]; simp), ← h3]
  exact costCall_eq_costF _ (by rw [h2]; simp)

end PureVeir.Proof.RcMain.Live.Bor
