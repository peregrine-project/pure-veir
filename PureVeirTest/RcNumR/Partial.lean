import PureVeir.Proof.RcNumR.Front

/-!
# The contract of the kernels does not ask that they return

Kernels that always fail meet `KernelRuns`. So `rcFrontP_big` alone does not state that a run with a number of `2^63` or
more returns; the runs in `Checks.lean` to `ChecksD.lean` do return.
-/

open PureVeir.Proof PureVeir.Proof.Mpn

namespace PureVeirTest.RcNumR

/-- Kernels that always fail meet the contract. -/
theorem kernelRuns_fail : KernelRuns (fun _ _ _ => .fail none) :=
  ⟨fun _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩, fun _ _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩,
    fun _ _ _ _ _ _ _ => .inl ⟨_, rfl⟩⟩

end PureVeirTest.RcNumR
