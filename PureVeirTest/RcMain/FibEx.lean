import PureVeirTest.RcMain.FibProg

/-!
# `fib` through the counted knot

The programs are in `FibProg.lean`.

* `fib_frag`, `fibClo_frag`: the fragment check, by the kernel.
* `#guard compB`, `#guard rcLinkB`: the emitter succeeds; the knot's table is the module of
  `compileProgRC` (evaluated; the kernel cannot run the emitter).
* `fib_spec`, `fibClo_spec`: `CallSpecC` for every declaration at every level of the knot, from
  the check and the success of the emitter.
* `fib_pre`, `fibClo_pre`: the precondition of `main` holds (the evaluation returns `55`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain

theorem fib_frag : rcFragB fibDs [] fibBs = true := by decide +kernel
theorem fibClo_frag : rcFragB fibCloDs [fibN] fibBs = true := by decide +kernel

/-- A program outside the fragment fails the check (`Bs` without `Nat.add`). -/
theorem fib_frag_neg : rcFragB fibDs [] [``Nat.beq, ``Nat.sub] = false := by decide +kernel

#guard compB fibDs
#guard compB fibCloDs
#guard rcLinkB fibDs mainN [] fibBs
#guard rcLinkB fibCloDs mainCN [fibN] fibBs

/-- `main` returns `55` in λpure. -/
theorem fib_runs : isNum 55 (callDecl (progC fibDs) 400 mainN []) = true := by decide +kernel
theorem fibClo_runs : isNum 55 (callDecl (progC fibCloDs) 400 mainCN []) = true := by decide +kernel

theorem fib_pre : PreE (progC fibDs) [] (arC fibDs) mainN [] :=
  ⟨⟨_, _, isNum_sound fib_runs⟩, by simp⟩
theorem fibClo_pre : PreE (progC fibCloDs) [fibN] (arC fibCloDs) mainCN [] :=
  ⟨⟨_, _, isNum_sound fibClo_runs⟩, by simp⟩

section
open Veir
variable [OvfRt] {T : MTy → TypeAttr} {sg8 sg sg16 sg64 : IntegerType.Signedness} {pa : LLVM.PointerType}
  (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
  (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
  (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
include hT8 hT hT16 hT64 hTp

/-- **`fib` and `main` meet the counted specification at every level of the knot.** -/
theorem fib_spec (hc : compB fibDs = true) : ∀ n, ∀ g ∈ fibDs.map (·.name),
    CallSpecC (rtC fibDs) (RC.rcProg (progC fibDs) true)
      (knotRC T fi (fueled fuel (tableC fibDs [] fibBs)) n) g (arC fibDs g) (costF (progC fibDs) g)
      (PreE (progC fibDs) [] (arC fibDs) g) :=
  callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel fib_frag hc

/-- **The same with `fib` called through a closure.** -/
theorem fibClo_spec (hc : compB fibCloDs = true) : ∀ n, ∀ g ∈ fibCloDs.map (·.name),
    CallSpecC (rtC fibCloDs) (RC.rcProg (progC fibCloDs) true)
      (knotRC T fi (fueled fuel (tableC fibCloDs [fibN] fibBs)) n) g (arC fibCloDs g)
      (costF (progC fibCloDs) g) (PreE (progC fibCloDs) [fibN] (arC fibCloDs) g) :=
  callSpecC_of_rcCheck hT8 hT hT16 hT64 hTp fi fuel fibClo_frag hc
end

#print axioms fib_spec
#print axioms fibClo_spec
#print axioms fib_pre

end PureVeirTest.RcMain
