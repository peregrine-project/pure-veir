module

public import PureVeir.Proof.InlineDec.Knot
public import PureVeir.Proof.RcBig.ModRt
import all Veir.Interpreter.Memory

/-!
# The counted knot without the guard on its runtime

The contracts of the runtime of VeIR functions hold on memories with `NLA` (no live object of a deeper
frame); `guardOracle E` fails on the others. The counted knot keeps `NLA`, so on a memory with `NLA` the
guard is never seen:

* `knotRC_noGuard`: every level of the knot over `guardOracle E` is the level over `E`.
* `runNumN_congr`: the result predicate depends on the representation of the numbers only, not on the
  runtime of the mode.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.RcLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr}

theorem binRt_nla {E : CallOracle} (hE : OracleNLA E) : OracleNLA (binRt E) :=
  fun s a m r h hm => hE s a m r (binRt_le E _ _ _ _ h) hm

theorem binRt_guard (E : CallOracle) : EqNLA (binRt E) (binRt (guardOracle E)) := by
  intro s a m hm
  unfold binRt
  split
  · rw [guardOracle, guardExt_eq hm]
  · rfl

theorem rcChain_eqNLA (fi : Nat) {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    ∀ k, EqNLA (rcChain T fi [] E k) (rcChain T fi [] E' k)
  | 0 => fun _ _ _ _ => rfl
  | k + 1 => by
    intro s a m hm
    have ih := rcChain_eqNLA fi h hE k
    have hn := rcChain_nla (T := T) fi hE k
    change rcF T fi [] E (rcChain T fi [] E k) s a m = rcF T fi [] E' (rcChain T fi [] E' k) s a m
    simp only [rcF, runFuncCFG_eqNLA ih hn _ _ _ hm, List.find?_nil, h s a m hm]

theorem rcLim_eqNLA (fi : Nat) {E E' : CallOracle} (h : EqNLA E E') (hE : OracleNLA E) :
    EqNLA (rcLim T fi [] E) (rcLim T fi [] E') := by
  intro s a m hm
  have hc := fun k => rcChain_eqNLA (T := T) fi h hE k s a m hm
  by_cases hex : ∃ n, rcChain T fi [] E n s a m ≠ .fail none
  · obtain ⟨n, hn⟩ := hex
    rw [rcLim_eq hn, rcLim_eq (by rw [← hc n]; exact hn), hc n]
  · have hex' : ¬ ∃ n, rcChain T fi [] E' n s a m ≠ .fail none := fun ⟨n, hn⟩ =>
      hex ⟨n, by rw [hc n]; exact hn⟩
    unfold rcLim
    rw [dif_neg hex, dif_neg hex']

/-- Every level of the counted knot over a runtime with `NLA` keeps `NLA`. -/
theorem knotRC_nlaN {A : NumMode} (hA : OracleNLA A.rt) (fi : Nat) (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, OracleNLA (@knotRC A T fi fns n)
  | 0 => rcLim_nla fi fun _ _ _ _ h => by cases h
  | n + 1 => rcLim_nla fi fun s a m r h hm => by
    split at h
    · exact runFuncCFG_nla (knotRC_nlaN hA fi fns n) h hm
    · exact hA s a m r h hm

/-- **The knot without the guard**: on memories with `NLA` the knots over two runtimes that agree there
    are equal. -/
theorem knotRC_eqNLA {A B : NumMode} (hA : OracleNLA A.rt) (h : EqNLA A.rt B.rt) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) : ∀ n, EqNLA (@knotRC A T fi fns n) (@knotRC B T fi fns n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => by
    refine rcLim_eqNLA fi (fun s a m hm => ?_) fun s a m r h hm => ?_
    · split
      · exact runFuncCFG_eqNLA (knotRC_eqNLA hA h fi fns n) (knotRC_nlaN hA fi fns n) _ _ _ hm
      · exact h s a m hm
    · split at h
      · exact runFuncCFG_nla (knotRC_nlaN hA fi fns n) h hm
      · exact hA s a m r h hm

theorem knotRC_noGuard {E : CallOracle} (hE : OracleNLA E) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    EqNLA (@knotRC (limbMode E) T fi fns n) (@knotRC (limbMode (guardOracle E)) T fi fns n) :=
  knotRC_eqNLA (A := limbMode E) (B := limbMode (guardOracle E)) (binRt_nla hE) (binRt_guard E) fi fns n

/-! ## The result predicate -/

section
variable {A B : NumMode} (h1 : A.nat = B.nat) (h2 : A.z ↔ B.z)
include h1 h2

theorem numOut_congr {U G : List CEnt} {m : MemoryState} {p : Nat} (h : @NumOut A U G m p) :
    @NumOut B U G m p := by
  obtain ⟨hN, e, he, ha, hw, hp, ⟨n1, n2, n3, n4, ⟨c, hc, hz⟩, n6, n7, n8, n9⟩⟩ := h
  exact ⟨h1.symm.trans hN, e, he, ha, hw, hp, @NumObj.mk B U m e n1 n2 n3 n4
    ⟨c, hc, fun h => hz (h2.mpr h)⟩ (fun h => n6 (h2.mpr h)) n7 n8 n9⟩

theorem cHeap_congr {U G : List CEnt} {m : MemoryState} {Tk : List Nat} (h : @CHeap A U m G Tk) :
    @CHeap B U m G Tk := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := h
  exact @CHeap.mk B U m G Tk c1 c2 c3 c4
    (fun p hp => (c5 p hp).imp id (.imp id (numOut_congr h1 h2))) c6 c7

theorem runNumN_congr {N : NatRep} {k : Nat} {r : MemoryState × Array RuntimeValue}
    (h : @RcMain.RunNumN A N k r) : @RcMain.RunNumN B N k r := by
  obtain ⟨p, hp, hr, hn, hi, U, G, hch, -⟩ := h
  have hc := cHeap_congr h1 h2 hch
  exact ⟨p, hp, hr, hn, hi, U, G, hc, hc.closed⟩

end

end PureVeir.Proof.RcBig.RcLink
