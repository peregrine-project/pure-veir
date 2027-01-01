module

public import PureVeir.Proof.ArrMain.Skeleton
import all Veir.Interpreter.Memory

/-!
# The number runtime in the mode with arrays

The modes `cntMode` and `cntModeA` differ in the flag for arrays only, which the contracts of the number functions do not
read. So `RtCnt` and `FreeBigOK` are the same in the two modes (`rtCnt_A`, `freeBig_A`), and the number functions of
`RcNumRt` serve programs with arrays without a new proof.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Free

variable [StartM]

theorem cNum_A : @CNum cntModeA = @CNum cntMode := by
  funext m e n
  refine propext ⟨Arr.cNum_cntMode, fun h => ?_⟩
  cases h
  apply @CNum.mk cntModeA <;> assumption

theorem quiet_A : @Quiet cntModeA = @Quiet cntMode := by
  funext m m'
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · cases h; apply @Quiet.mk cntMode <;> assumption
  · cases h; apply @Quiet.mk cntModeA <;> assumption

theorem newNum_A : @NewNum cntModeA = @NewNum cntMode := by
  funext m m' e
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · cases h
    rename_i h1 h2 h3 h4
    rw [cNum_A] at h2
    exact @NewNum.mk cntMode _ _ _ h1 h2 h3 h4
  · cases h
    rename_i h1 h2 h3 h4
    rw [← cNum_A] at h2
    exact @NewNum.mk cntModeA _ _ _ h1 h2 h3 h4

theorem cntMem_A : @CntMem cntModeA = @CntMem cntMode := by
  funext A m r
  unfold CntMem
  rw [quiet_A, newNum_A]; rfl

theorem numArg_A : @NumArg cntModeA = @NumArg cntMode := by
  funext i m p
  unfold NumArg
  rw [cNum_A]; rfl

theorem numSep_A : @NumSep cntModeA = @NumSep cntMode := by
  funext m p q
  unfold NumSep
  rw [cNum_A]

theorem cfn2_A : @CFn2 cntModeA = @CFn2 cntMode := by
  funext N f P op
  unfold CFn2
  rw [numArg_A, numSep_A, cntMem_A]

theorem cfnN_A : @CFnN cntModeA = @CFnN cntMode := by
  funext N f ar op
  unfold CFnN
  rw [numArg_A, numSep_A, cntMem_A]

theorem ccmp2_A : @CCmp2 cntModeA = @CCmp2 cntMode := by
  funext N f rel
  unfold CCmp2
  rw [numArg_A, numSep_A, cntMem_A]

/-- **The contract of the number functions is the same in the mode with arrays.** -/
theorem rtCnt_A {N : NatRep} {E : CallOracle} (h : @RtCnt cntMode N E) : @RtCnt cntModeA N E := by
  cases h
  apply @RtCnt.mk cntModeA <;> simp only [cfn2_A, cfnN_A, ccmp2_A, cntMem_A] <;> assumption

/-- **So is that of `pg_free_big`.** -/
theorem freeBig_A {f : Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)}
    (h : @FreeBigOK cntMode f) : @FreeBigOK cntModeA f :=
  fun m e n hc => h m e n (Arr.cNum_cntMode hc)

end PureVeir.Proof.ArrFront
