module

public import PureVeir.Proof.RcFrontT.Need
public import PureVeir.Proof.RcBorrow.Unerase
public import PureVeir.Proof.RcFront.Prog
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The bytes of the counted program are those of the source

`need_erase_aux`: the erasure of the reference counting operations does not change the bytes of an evaluation (the text of
`cost_erase_aux`, `RcBorrow/Unerase.lean`). So the premise on the bytes can be about the λpure program
(`needN_rcProgB`). `runNeed` is the bound for the root of a program, `runNeed_of` computes it at one fuel.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.RC
open PureVeir.Proof.RCPass PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Live.Bor (eraseVal_num callDecl_rcProgB_of_src)

/-- The bytes of a builtin do not depend on the join points in its arguments. -/
theorem primB_erase (f : Name) (vs : List IVal) : primB f (eraseVals vs) = primB f vs := by
  cases hf : natCall? f with
  | some e =>
    -- a linked primitive: the numbers among the arguments are the same
    have hv : ∀ v : IVal, ivNum? (eraseVal v) = ivNum? v := fun v => by cases v <;> rfl
    have hm : (eraseVals vs).filterMap ivNum? = vs.filterMap ivNum? := by
      rw [eraseVals_eq, List.filterMap_map]
      exact congrArg (List.filterMap · vs) (funext hv)
    simp only [primB, hf, hm]
  | none =>
  by_cases h : ∃ a b, vs = [.num a, .num b]
  · obtain ⟨a, b, rfl⟩ := h; rfl
  · have h' : ¬ ∃ a b, eraseVals vs = [.num a, .num b] := by
      rintro ⟨a, b, e⟩
      match vs, e with
      | [x, y], e =>
        simp only [eraseVals, List.cons.injEq, and_true] at e
        exact h ⟨a, b, by rw [eraseVal_num e.1, eraseVal_num e.2]⟩
      | [], e => simp [eraseVals] at e
      | [_], e => simp [eraseVals] at e
      | _ :: _ :: _ :: _, e => simp [eraseVals] at e
    have z : ∀ us : List IVal, (¬ ∃ a b, us = [.num a, .num b]) → primB f us = 0 := by
      intro us hu
      simp only [primB, hf]
      split
      · rename_i a b; exact absurd ⟨a, b, rfl⟩ hu
      · rfl
    rw [z _ h, z _ h']

/-- **The erasure has the bytes of the counted program**, at every fuel where the latter returns. -/
theorem need_erase_aux (Q : IProg) (hQ : PrimErase Q) : ∀ n,
    (∀ ρ c v, evalCode Q n ρ c = .ok v →
      needCode (eraseProg Q) n (eraseEnv ρ) (eraseRC c) = needCode Q n ρ c) ∧
    (∀ ρ (d : LetDecl .impure) v, evalLet Q n ρ d.value = .ok v →
      needLet (eraseProg Q) n (eraseEnv ρ) d = needLet Q n ρ d) ∧
    (∀ f vs v, callDecl Q n f vs = .ok v →
      needCall (eraseProg Q) n f (eraseVals vs) = needCall Q n f vs) := by
  intro n
  induction n with
  | zero =>
    refine ⟨?_, ?_, ?_⟩ <;> intro _ _ _ h <;> simp [evalCode, evalLet, callDecl] at h
  | succ n ih =>
    obtain ⟨ihC, ihL, ihD⟩ := ih
    obtain ⟨eC, eL, -, -⟩ := erase_aux Q hQ n
    refine ⟨?_, ?_, ?_⟩
    · intro ρ c v h
      cases c with
      | «let» d k =>
        rw [evalCode_let] at h
        obtain ⟨a, ha, hk⟩ := Res.bind_eq_ok' h
        rw [eraseRC_let]
        simp only [needCode, ihL _ _ _ ha, eL _ _ _ ha, ha]
        congr 1
        exact ihC _ _ _ hk
      | jp d k =>
        rw [evalCode_jp] at h
        rw [eraseRC_jp]
        simp only [needCode]
        exact ihC _ _ _ h
      | jmp j args =>
        rw [evalCode_jmp] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        rw [eraseRC_jmp]
        simp only [needCode, argVals_eraseEnv, hvs, rmap, find?_eraseEnv]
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
        simp only [needCode, updateAlts_discr, updateAlts_alts, attach_map_toList, find?_eraseEnv]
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
      | «return» x => rw [eraseRC_return]; simp only [needCode]
      | unreach ty => rw [evalCode_unreach] at h; cases h
      | uset x i y k =>
        rw [evalCode_uset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_uset]
        simp only [needCode, setScalar_erase, h1, rmap]
        exact ihC _ _ _ h2
      | sset x i off y ty k =>
        rw [evalCode_sset] at h
        obtain ⟨ρ', h1, h2⟩ := Res.bind_eq_ok' h
        rw [eraseRC_sset]
        simp only [needCode, setScalar_erase, h1, rmap]
        exact ihC _ _ _ h2
      | inc x m c p k =>
        rw [evalCode_inc] at h
        rw [eraseRC_inc, (need_mono_aux _ _ _ (Nat.le_succ n)).1 _ _ (by rw [eC _ _ _ h]; simp), ihC _ _ _ h]
        simp only [needCode]
      | dec x m c p o k =>
        rw [evalCode_dec] at h
        rw [eraseRC_dec, (need_mono_aux _ _ _ (Nat.le_succ n)).1 _ _ (by rw [eC _ _ _ h]; simp), ihC _ _ _ h]
        simp only [needCode]
      | _ => simp [evalCode] at h
    · intro ρ d v h
      simp only [needLet]
      cases hv : d.value with
      | fap f args =>
        rw [hv, Impure.evalLet_fap] at h
        obtain ⟨vs, hvs, hb⟩ := Res.bind_eq_ok' h
        simp only [argVals_eraseEnv, hvs, rmap, ihD _ _ _ hb]
      | _ => rfl
    · intro f vs v h
      rw [callDecl_succ] at h
      simp only [needCall]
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
      | none => intro _; exact primB_erase f vs

/-- **The bytes of a run of the counted program are those of the source.** -/
theorem needN_rcProgB {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool}
    (hno : NoRC (progC ds)) {root : Name} {n k : Nat}
    (h : callDecl (progC ds) n root [] = .ok (.num k)) :
    needN (RCB.rcProgB (progC ds) S true projB) root [] = needN (progC ds) root [] := by
  obtain ⟨m, h1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno h
  have hPE := RCBorrowPass.primErase_rcProgB (primErase_progC ds) S true projB
  have h2 := (erase_aux _ hPE m).2.2.1 root [] _ h1
  have h3 := (need_erase_aux _ hPE m).2.2 root [] _ h1
  rw [RCBorrowPass.eraseProg_rcProgB, eraseProg_of_noRC hno] at h2 h3
  rw [← needCall_eq_needN _ (n := m) (by rw [h1]; simp), ← h3]
  exact needCall_eq_needN _ (by rw [h2]; simp)

/-! ## The bound for a program -/

/-- **An upper bound of the bytes that the run of `root` allocates** in the model, which uses no address again; `none`
    for `2 ^ 64` or more, and for a run that builds or applies a closure. The program is the one of the gate, as in
    `runCost`. -/
noncomputable def runNeed (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Option Nat :=
  needM (progC (dsOf e (reachD root ds) ds)) root []

/-- The check that the run ends within the fuel `n` and needs `A` bytes, below `2 ^ 64`. -/
def runNeedB (n A : Nat) (e : FVarId) (root : Name) (ds : List (Decl .impure)) : Bool :=
  let P := progC (dsOf e (reachD root ds) ds)
  (match callDecl P n root [] with | .timeout => false | _ => true) &&
    decide (needCall P n root [] = A) && decide (A < 2 ^ 64)

theorem runNeedB_sound {n A : Nat} {e : FVarId} {root : Name} {ds : List (Decl .impure)}
    (h : runNeedB n A e root ds = true) : runNeed e root ds = some A := by
  simp only [runNeedB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  unfold runNeed needM
  rw [← needCall_eq_needN _ (n := n) (fun ht => by rw [ht] at h1; exact absurd h1 (by simp)), h2, ite_eq_left h3]

end PureVeir.Proof.RcRet.Bor
