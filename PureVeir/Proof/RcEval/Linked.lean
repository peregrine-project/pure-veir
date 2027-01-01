module

public import PureVeir.Proof.RcEval.Kern
public import PureVeir.Proof.Mpn.LinkOracle
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The linked machine code meets the kernel hypothesis of the evaluator

`evalKernels_link`: if the kernels of `M` are calls of the machine code (`linkOracle`) with the stack pointer `E`, then
`EvalKernels M N` holds for every `N` with `N + 152 ≤ E`: the heap ends below the largest stack frame.
-/

@[expose] public section

namespace PureVeir.Proof.RcEval

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.X86

variable {σ : Type} {X : Machine σ}

/-- A heap that ends below the frame leaves room for it. -/
theorem room_of_nextBase {E : BitVec 64} {N : Nat} (hE : N + 152 ≤ E.toNat) {m : MemoryState} (hm : m.nextBase ≤ N) :
    Room E m := by
  refine ⟨by omega, fun o ho _ => .inl ?_⟩
  have := nextBase_gt ho
  omega

/-- The runs of the machine code return a word. -/
theorem linkOracle_word (Bd : Builds X) (E : BitVec 64) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : linkOracle X Bd E s a m = .ok r) :
    ∃ m' x, r = (m', #[.int 64 x]) := by
  obtain ⟨n, -, -, ws, s', -, -, -, h1⟩ := linkOracle_step Bd E h
  unfold storeRet at h1
  obtain ⟨m', -, h2⟩ := Interp.bind_eq_ok h1
  cases h2
  exact ⟨m', _, rfl⟩

theorem evalKernels_link {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} (Bd : Builds X) (E : BitVec 64)
    (hB : KernelBytes X) (hM : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle X Bd E (sym n)) {N : Nat}
    (hE : N + 152 ≤ E.toNat) : EvalKernels M N := by
  have h := (linkOracle_link (X := X) Bd E).runs hB
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun o m rp ap bp as bs n hm hp => ?_⟩
  · rw [hM _ (by simp [kernelNames])]; exact h.add
  · rw [hM _ (by simp [kernelNames])]; exact h.sub
  · rw [hM _ (by simp [kernelNames])]; exact h.mul
  · rw [hM _ (by simp [kernelNames])]; exact h.and
  · rw [hM _ (by simp [kernelNames])]; exact h.ior
  · rw [hM _ (by simp [kernelNames])]; exact h.xor
  · rw [hM _ (by simp [kernelNames])]; exact h.shift
  · rw [hM _ (by simp [kernelNames])]
    exact fun m rp ap bp as bs n hm hp => linkOracle_add_returns Bd E hB (room_of_nextBase hE hm) hp
  · rw [hM _ (by simp [kernelNames])]
    exact fun m rp ap bp as bs n hm hp => linkOracle_sub_returns Bd E hB (room_of_nextBase hE hm) hp
  · rw [hM _ (by simp [kernelNames])]
    intro m rp up vp us vs hm hp
    obtain ⟨r, hr⟩ := linkOracle_mul_returns Bd E hB (room_of_nextBase hE hm) hp
    obtain ⟨m', x, rfl⟩ := linkOracle_word Bd E hr
    exact ⟨m', x, hr⟩
  · rw [hM _ (by simp [kernelNames])]
    intro m rp up us sh lo hm hp
    obtain ⟨r, hr⟩ := linkOracle_shift_returns Bd E hB (room_of_nextBase hE hm) hp
    obtain ⟨m', x, rfl⟩ := linkOracle_word Bd E hr
    exact ⟨m', x, hr⟩
  · rw [hM _ (by cases o <;> simp [kernelNames, BitOp.kern])]
    have hr : ∃ r, linkOracle X Bd E (sym o.kern) (args3 rp ap bp n) m = .ok r := by
      cases o
      · exact linkOracle_and_returns Bd E hB (room_of_nextBase hE hm) hp
      · exact linkOracle_ior_returns Bd E hB (room_of_nextBase hE hm) hp
      · exact linkOracle_xor_returns Bd E hB (room_of_nextBase hE hm) hp
    obtain ⟨r, hr⟩ := hr
    obtain ⟨m', x, rfl⟩ := linkOracle_word Bd E hr
    exact ⟨m', x, hr⟩

end PureVeir.Proof.RcEval
