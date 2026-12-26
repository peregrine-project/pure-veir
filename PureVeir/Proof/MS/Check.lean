module

public import PureVeir.Compiler.EmitS
public import PureVeir.Proof.MS.Lay

/-!
# The per-program check `flattenOK` is sound

`flattenOK (emitS p) (emit p) = true` (`PureVeir.Compiler.EmitS`): the structured functions and the
emitted functions are as many, and each emitted function lays out its structured function
(`LayF`, `PureVeir.Compiler.MSLay`): distinct flat labels, the entry first, and `Lay` from the
entry block.
-/

public section

namespace PureVeir.Compiler

/-- **Soundness of `flattenOK`.** -/
theorem flattenOK_sound {sfs : List SFunc} {m : MModule} (h : flattenOK sfs m = true) :
    sfs.length = m.funcs.length ∧ ∀ p ∈ m.funcs.zip sfs, LayF p.1 p.2 := by
  unfold flattenOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  exact ⟨h.1, fun p hp => layFB_sound _ _ (h.2 p hp)⟩

/-- Witness: the check holds of `msWitness` against its inline layout `msWitnessFlat`. -/
theorem flattenOK_msWitness : flattenOK [msWitness] { funcs := [msWitnessFlat] } = true := by
  simp [flattenOK, msWitness_layInline]

end PureVeir.Compiler
