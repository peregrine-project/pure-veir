module

public import PureVeir.Proof.RcNumRt.Runtime
import all Veir.Interpreter.Memory

/-!
# The counted knot with a handler for `pg_free_big`

`knotF T fi B E fns` is the knot `knotRC` (`RcFree/KnotDef.lean`) with the handler `B` for `pg_free_big` and the
runtime `E`, without the proof that `NumRt` carries: `knotF_rc`. So a statement about it names only programs.

`knotF_eqNLA`: two runtimes that agree on the memories with `NLA` give knots that agree there. So the guard on
the runtime is not seen from a memory with `NLA`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.CntLink

open PureVeir.Proof.Mpn (Ext EqNLA runFuncCFG_eqNLA)
open PureVeir.Proof.Mpn.Cnt
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntStart cntMode

variable {T : MTy → TypeAttr}

/-- `pg_free_big` by `B`, the other symbols by `E`. -/
def restF (B : Ext) (E : CallOracle) : CallOracle := fun s a m =>
  if s = sym "pg_free_big" then B a m else E s a m

/-- **The levels of the knot** with the handler `B` of `pg_free_big` and the runtime `E`. -/
noncomputable def knotF (T : MTy → TypeAttr) (fi : Nat) (B : Ext) (E : CallOracle)
    (fns : List (ByteArray × Nat × MFunc)) : Nat → CallOracle
  | 0 => rcLim T fi [] (restF B fun _ _ _ => .fail none)
  | n + 1 => rcLim T fi [] (fun s a m => match fns.find? (fun q => q.1 == s) with
      | some q => runFuncCFG T (knotF T fi B E fns n) q.2.1 q.2.2 a m
      | none => restF B E s a m)

theorem restF_rt (R : NumRt) (E : CallOracle) : restF R.free E = @restRt cntMode R E := by
  funext s a m
  have h : NumM.old = false := rfl
  simp [restF, restRt, h]

/-- **It is `knotRC`**, for a runtime whose `pg_free_big` meets its specification. -/
theorem knotF_rc (R : NumRt) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, knotF T fi R.free R.rt fns n = @knotRC cntMode R T fi fns n
  | 0 => by unfold knotF knotRC; rw [restF_rt]
  | n + 1 => by unfold knotF knotRC; rw [restF_rt, knotF_rc R fi fns n]; rfl

/-! ## The memories with `NLA` -/

/-- `B` keeps `NLA`. -/
def ExtNLA (B : Ext) : Prop := ∀ a m r, B a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth

theorem rcF_nlaF (fi : Nat) {E c : CallOracle} (hE : OracleNLA E) (hc : OracleNLA c) :
    OracleNLA (rcF T fi [] E c) := by
  intro s a m r h hm
  simp only [rcF] at h
  split at h
  · exact runFuncCFG_nla hc h hm
  · split at h
    · exact runFuncCFG_nla hc h hm
    · split at h
      · exact pgFreeModel_nla h hm
      · split at h
        · exact pgAlloc_nla h hm
        · simp only [List.find?_nil] at h
          exact hE _ _ _ _ h hm

theorem rcChain_nlaF (fi : Nat) {E : CallOracle} (hE : OracleNLA E) : ∀ k, OracleNLA (rcChain T fi [] E k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => rcF_nlaF fi hE (rcChain_nlaF fi hE k)

theorem rcLim_nlaF (fi : Nat) {E : CallOracle} (hE : OracleNLA E) : OracleNLA (rcLim T fi [] E) := by
  intro s a m r h hm
  unfold rcLim at h
  split at h
  · exact rcChain_nlaF fi hE _ s a m r h hm
  · cases h

theorem rcChain_eqNLAF (fi : Nat) {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    ∀ k, EqNLA (rcChain T fi [] E k) (rcChain T fi [] E' k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => by
    intro s a m hm
    have ih := rcChain_eqNLAF fi h hE k
    have hn := rcChain_nlaF (T := T) fi hE k
    change rcF T fi [] E (rcChain T fi [] E k) s a m = rcF T fi [] E' (rcChain T fi [] E' k) s a m
    simp only [rcF, runFuncCFG_eqNLA ih hn _ _ _ hm, List.find?_nil, h s a m hm]

theorem rcLim_eqNLAF (fi : Nat) {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    EqNLA (rcLim T fi [] E) (rcLim T fi [] E') := by
  intro s a m hm
  have hc := fun k => rcChain_eqNLAF (T := T) fi h hE k s a m hm
  by_cases hex : ∃ n, rcChain T fi [] E n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [rcLim_eq hn, rcLim_eq (by rw [← hc n]; exact hn), hc n]
  · have hex' : ¬ ∃ n, rcChain T fi [] E' n s a m ≠ .fail none := fun ⟨n, hn⟩ =>
      hex ⟨n, by rw [hc n]; exact hn⟩
    unfold rcLim
    rw [dite_eq_right hex, dite_eq_right hex']

section
variable {B : Ext} {E E' : CallOracle}

theorem restF_nla (hB : ExtNLA B) (hE : OracleNLA E) : OracleNLA (restF B E) := by
  intro s a m r h hm
  unfold restF at h
  split at h
  · exact hB a m r h hm
  · exact hE s a m r h hm

theorem restF_eqNLA (h : EqNLA E E') : EqNLA (restF B E) (restF B E') := by
  intro s a m hm
  unfold restF
  split
  · rfl
  · exact h s a m hm

theorem knotF_nla (hB : ExtNLA B) (hE : OracleNLA E) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OracleNLA (knotF T fi B E fns n)
  | 0 => rcLim_nlaF fi (restF_nla hB fun _ _ _ _ h => by cases h)
  | n + 1 => rcLim_nlaF fi fun s a m r h hm => by
    split at h
    · exact runFuncCFG_nla (knotF_nla hB hE fi fns n) h hm
    · exact restF_nla hB hE s a m r h hm

/-- **Two runtimes that agree on the memories with `NLA` give knots that agree there.** -/
theorem knotF_eqNLA (hB : ExtNLA B) (hE : OracleNLA E) (h : EqNLA E E') (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : ∀ n, EqNLA (knotF T fi B E fns n) (knotF T fi B E' fns n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => by
    refine rcLim_eqNLAF fi (fun s a m hm => ?_) fun s a m r h hm => ?_
    · split
      · exact runFuncCFG_eqNLA (knotF_eqNLA hB hE h fi fns n) (knotF_nla hB hE fi fns n) _ _ _ hm
      · exact restF_eqNLA h s a m hm
    · split at h
      · exact runFuncCFG_nla (knotF_nla hB hE fi fns n) h hm
      · exact restF_nla hB hE s a m r h hm

end

end PureVeir.Proof.RcMain.Free.CntLink
