module

public import PureVeir.Proof.RcFree.DecLitA
public import PureVeir.Proof.Arena.LinkR
public import PureVeir.Proof.RcFront.KnotW
import all Init.Data.Repr
import all Init.Data.ToString.Basic

/-!
# The knot and its module for programs with arrays

`decFnNALit` is the `pg_dec` that frees the elements of an array. Here are the instances for it: the knot runs it (`decCArr`),
the module has it with the inline path (`decIArr`), and it is the `pg_dec` of the counting mode with arrays (`decModeA`).
They are no global instances: a theorem on programs with arrays names them.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Arena PureVeir.Proof.RcBlink
open PureVeir.Proof.RcMain.Free.CntLink (sgDec)
open PureVeir.Proof.Mpn.Cnt (callsInB callsIn_of_check)
open PureVeir.Proof.RcMain.Free.NA (decFnNALit)

/-- The `pg_dec` of a module with arrays: the inline path stands at its calls of itself. -/
def decFnAI : MFunc := inlineDec decFnNALit

/-- `decFnNALit` under a name that `inlOK` accepts. -/
def decAX : MFunc := { decFnNALit with name := "pg_dec_x" }

theorem decAX_ok : inlOK decAX = true := by decide +kernel

theorem decHead_A : DecHead decFnNALit := by constructor <;> decide +kernel

theorem decHead_AI : DecHead decFnAI := by constructor <;> decide +kernel

theorem decA_typed (b : Nat → Bool) : fnTyB ⟨sgDec, true, b⟩ decFnNALit = true := by
  have h : fnTyB ⟨sgDec, true, fun _ => false⟩ decFnNALit = true := by decide +kernel
  exact h

theorem decAI_typed (b : Nat → Bool) : fnTyB ⟨sgDec, true, b⟩ decFnAI = true := by
  have h : fnTyB ⟨sgDec, true, fun _ => false⟩ decFnAI = true := by decide +kernel
  exact h

/-- The knot of a program with arrays runs `decFnNALit`. -/
@[reducible] def decCArr : DecC := ⟨decFnNALit⟩

/-- Its module has `decFnAI`. -/
@[reducible] def decIArr : @DecI decCArr :=
  @DecI.mk decCArr decFnAI decAX
    ⟨rfl, rfl, rfl, decA_typed, rfl, decAI_typed, decHead_A, decHead_AI, decAX_ok, rfl, rfl⟩

/-- It is the `pg_dec` of every mode with arrays. -/
theorem decModeA [RcMain.Free.NumM] (h : RcMain.Free.NumM.arr = true) : @RcMain.Free.Bor.DecMode decCArr _ := by
  show decFnNALit = RcMain.Free.decM
  unfold RcMain.Free.decM; rw [h]; rfl

theorem callsIn_decA : CallsIn (fun s => ∃ n ∈ rtBig, s = sym n) decFnNALit.blocks :=
  callsIn_of_check (by decide +kernel)

theorem decCFArr : @DecCF decCArr := @DecCF.mk decCArr decHead_A callsIn_decA

end PureVeir.Proof.ArrFront
