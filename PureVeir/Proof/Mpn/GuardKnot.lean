module

public import PureVeir.Proof.Mpn.GuardApply
import all Veir.Interpreter.Memory

/-!
# The knot over a guarded runtime

For the three models of the main theorems (`knotCallSE`, `knotCall2SE`, `knotCallNSE`) and a runtime
`E` whose entry points keep `NLA`:

* `…_nla`: every level keeps `NLA` and the depth;
* `…_guard`: every level over `guardOracle E` equals the level over `E` on memories with `NLA`;
* `…_mono`: a result over `E` is a result over every `E'` with the results of `E`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr}

/-! ## The check of the result -/

open Classical in
theorem check_nla {t : MTy} {x : Interp (MemoryState × Array RuntimeValue)}
    {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (hr : (match x with
      | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
      | x => x) = Interp.ok r)
    (h : ∀ r, x = .ok r → NLA r.1 ∧ r.1.depth = m.depth) : NLA r.1 ∧ r.1.depth = m.depth := by
  cases x with
  | ok v =>
    simp only at hr
    split at hr
    · cases hr; exact h _ rfl
    · cases hr
  | ub _ => cases hr
  | fail _ => cases hr

open Classical in
theorem check_mono {t : MTy} {x y : Interp (MemoryState × Array RuntimeValue)}
    {r : MemoryState × Array RuntimeValue}
    (hr : (match x with
      | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
      | x => x) = Interp.ok r) :
    (∀ r, x = .ok r → y = .ok r) → (match y with
      | .ok (m', rs) => if RsConform T t rs then .ok (m', rs) else .fail none
      | x => x) = Interp.ok r := by
  intro h
  cases x with
  | ok v => rw [h _ rfl]; exact hr
  | ub _ => cases hr
  | fail _ => cases hr

/-! ## The knot without closures -/

theorem knotCallSE_nla {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) :
    ∀ k, OracleNLA (knotCallSE T E fns k)
  | 0 => fun s a m r h hm => by
    simp only [knotCallSE] at h
    split at h
    · exact pgAlloc_nla h hm
    · cases h
  | k + 1 => fun s a m r h hm => by
    have ih := knotCallSE_nla hE fns k
    simp only [knotCallSE] at h
    split at h
    · exact pgAlloc_nla h hm
    · split at h
      · split at h
        · refine check_nla h fun r h => ?_
          exact runFuncCFG_nla ih h hm
        · cases h
      · exact rtCall_nla hE h hm

/-- **Every level of the knot over the guarded runtime is the level over the runtime**, on
    memories with `NLA`. -/
theorem knotCallSE_guard {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) :
    ∀ k, EqNLA (knotCallSE T E fns k) (knotCallSE T (guardOracle E) fns k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => fun s a m hm => by
    have ih := knotCallSE_guard hE fns k
    have hn := knotCallSE_nla (T := T) hE fns k
    simp only [knotCallSE, rtCall_guard hm, runFuncCFG_eqNLA ih hn _ _ _ hm]

theorem knotCallSE_mono {E E' : CallOracle} (hE : RtLe E E') (fns : List MFunc) :
    ∀ k, OracleLe (knotCallSE T E fns k) (knotCallSE T E' fns k)
  | 0 => fun _ _ _ _ h => h
  | k + 1 => fun s a m r h => by
    have ih := knotCallSE_mono hE fns k
    simp only [knotCallSE] at h ⊢
    split at h
    · rename_i hs; rw [ite_eq_left hs]; exact h
    · rename_i hs; rw [ite_eq_right hs]
      split at h
      · split at h
        · rename_i hg
          rw [ite_eq_left hg]
          exact check_mono h fun r h => runFuncCFG_le ih _ _ _ _ r h
        · cases h
      · exact rtCall_le hE h

/-! ## The knot with closures (`pg_apply_1`) -/

theorem knotCall2SE_nla {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) :
    ∀ k, OracleNLA (knotCall2SE T E fns k)
  | 0 => fun s a m r h hm => by
    simp only [knotCall2SE] at h
    split at h
    · exact pgAlloc_nla h hm
    · cases h
  | k + 1 => fun s a m r h hm => by
    have ih := knotCall2SE_nla hE fns k
    simp only [knotCall2SE] at h
    split at h
    · exact pgAlloc_nla h hm
    · split at h
      · refine check_nla h fun r h => ?_
        exact applyOneFnP_nla ih hm h
      · split at h
        · split at h
          · refine check_nla h fun r h => ?_
            exact runFuncCFG_nla ih h hm
          · cases h
        · exact rtCall_nla hE h hm

theorem knotCall2SE_guard {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) :
    ∀ k, EqNLA (knotCall2SE T E fns k) (knotCall2SE T (guardOracle E) fns k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => fun s a m hm => by
    have ih := knotCall2SE_guard hE fns k
    have hn := knotCall2SE_nla (T := T) hE fns k
    simp only [knotCall2SE, rtCall_guard hm, runFuncCFG_eqNLA ih hn _ _ _ hm,
      applyOneFnP_eqNLA ih _ _ _ hm]

theorem knotCall2SE_mono {E E' : CallOracle} (hE : RtLe E E') (fns : List MFunc) :
    ∀ k, OracleLe (knotCall2SE T E fns k) (knotCall2SE T E' fns k)
  | 0 => fun _ _ _ _ h => h
  | k + 1 => fun s a m r h => by
    have ih := knotCall2SE_mono hE fns k
    simp only [knotCall2SE] at h ⊢
    split at h
    · rename_i hs; rw [ite_eq_left hs]; exact h
    · rename_i hs; rw [ite_eq_right hs]
      split at h
      · rename_i hs1; rw [ite_eq_left hs1]
        exact check_mono h fun r h => RtHandlers.applyOneFnP_le ih _ _ _ _ r h
      · rename_i hs1; rw [ite_eq_right hs1]
        split at h
        · split at h
          · rename_i hg
            rw [ite_eq_left hg]
            exact check_mono h fun r h => runFuncCFG_le ih _ _ _ _ r h
          · cases h
        · exact rtCall_le hE h

/-! ## The knot with `pg_apply_n` -/

theorem knotCallNSE_nla {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) (ws : List Nat) :
    ∀ k, OracleNLA (knotCallNSE T E fns ws k)
  | 0 => fun s a m r h hm => by
    simp only [knotCallNSE] at h
    split at h
    · exact pgAlloc_nla h hm
    · cases h
  | k + 1 => fun s a m r h hm => by
    have ih := knotCallNSE_nla hE fns ws k
    simp only [knotCallNSE] at h
    split at h
    · exact pgAlloc_nla h hm
    · split at h
      · refine check_nla h fun r h => ?_
        exact applyNFnM_nla ih hm h
      · split at h
        · refine check_nla h fun r h => ?_
          exact applyWrapM_nla ih hm h
        · split at h
          · split at h
            · refine check_nla h fun r h => ?_
              exact runFuncCFG_nla ih h hm
            · cases h
          · exact rtCall_nla hE h hm

theorem knotCallNSE_guard {E : CallOracle} (hE : RtNLA E) (fns : List MFunc) (ws : List Nat) :
    ∀ k, EqNLA (knotCallNSE T E fns ws k) (knotCallNSE T (guardOracle E) fns ws k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => fun s a m hm => by
    have ih := knotCallNSE_guard hE fns ws k
    have hn := knotCallNSE_nla (T := T) hE fns ws k
    simp only [knotCallNSE, rtCall_guard hm, runFuncCFG_eqNLA ih hn _ _ _ hm,
      applyNFnM_eqNLA ih hn _ _ _ hm, applyWrapM_eqNLA ih _ _ hm]

theorem knotCallNSE_mono {E E' : CallOracle} (hE : RtLe E E') (fns : List MFunc) (ws : List Nat) :
    ∀ k, OracleLe (knotCallNSE T E fns ws k) (knotCallNSE T E' fns ws k)
  | 0 => fun _ _ _ _ h => h
  | k + 1 => fun s a m r h => by
    have ih := knotCallNSE_mono hE fns ws k
    simp only [knotCallNSE] at h ⊢
    split at h
    · rename_i hs; rw [ite_eq_left hs]; exact h
    · rename_i hs; rw [ite_eq_right hs]
      split at h
      · rename_i hs1; rw [ite_eq_left hs1]
        exact check_mono h fun r h => applyNFnM_le ih _ _ s _ _ r h
      · rename_i hs1; rw [ite_eq_right hs1]
        split at h
        · rename_i hw; rw [dite_eq_left hw]
          exact check_mono h fun r h => applyWrapM_le ih _ s _ _ r h
        · rename_i hw; rw [dite_eq_right hw]
          split at h
          · split at h
            · rename_i hg
              rw [ite_eq_left hg]
              exact check_mono h fun r h => runFuncCFG_le ih _ _ _ _ r h
            · cases h
          · exact rtCall_le hE h

end PureVeir.Proof.Mpn
