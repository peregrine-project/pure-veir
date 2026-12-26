import PureVeirTest.RcMain.TreeEx
import PureVeirTest.RcMain.FibEx
import PureVeir.Proof.RcMain.ErasedP

/-!
# Closed runs under the counted emitter

`fib_main`, `fibClo_main`: every successful run of the emitted `main` in the counted knot, from
every well-formed memory, returns the box of `55`. `treeE_main`: the same for the tree program
**with the erased arguments in the calls**, as in the dump, through the pass `subD` (result `14`).
The only hypotheses are the types of the target, the start memory, and the success of the emitter
(`compB`, `#guard`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain

namespace PureVeirTest.RcMain

/-- The budget of a run, computed. -/
theorem costF_lt {P : IProg} {n k : Nat} {f : Name} (h : isNum k (callDecl P n f []) = true)
    (hc : decide (costCall P n f [] < 2 ^ 32) = true) : costF P f [] < 2 ^ 32 := by
  rw [← costCall_eq_costF P (n := n) (by rw [isNum_sound h]; simp)]
  exact of_decide_eq_true hc

theorem fib_cost : costF (progC fibDs) mainN [] < 2 ^ 32 := costF_lt fib_runs (by decide +kernel)
theorem fibClo_cost : costF (progC fibCloDs) mainCN [] < 2 ^ 32 :=
  costF_lt fibClo_runs (by decide +kernel)

/-- `check` with the erased arguments in the calls of `addS`, as in the dump. -/
def checkED : Decl .impure := decl checkN [54] <|
  jpt 56 57 (.return (v 57)) <|
  .cases (.mk `BTree tobj (v 54) #[
    .ctorAlt cLeaf (.let (lt 58 (nat 0)) <| go 56 58) rfl,
    .ctorAlt cNode (.let (lt 60 (.oproj 1 (v 54))) <| .let (lt 61 (.oproj 2 (v 54))) <|
      .let (lt 63 (nat 1)) <| .let (lt 66 (.fap checkN #[.fvar (v 60)])) <|
      .let (lt 68 (.fap checkN #[.fvar (v 61)])) <|
      .let (lt 69 (.fap addSN #[.fvar (v 66), .erased, .fvar (v 68)])) <|
      .let (lt 70 (.fap addSN #[.fvar (v 63), .erased, .fvar (v 69)])) <| go 56 70) rfl])

def treeEDs : List (Decl .impure) := [makeD, checkED, addSD, addLD, addFD, mainTD]
def eV : FVarId := ⟨`rcErased⟩

/-- As it is, the program is outside the fragment; after the pass it is inside. -/
theorem treeE_out : rcFragB treeEDs treeCs fibBs = false := by decide +kernel
theorem treeE_ok : treeEDs.all (okD eV) = true := by decide +kernel
theorem treeE_frag : rcFragB (treeEDs.map (subD eV)) treeCs fibBs = true := by decide +kernel
#guard compB (treeEDs.map (subD eV))
#guard rcLinkB (treeEDs.map (subD eV)) mainTN treeCs fibBs

theorem treeE_runs : isNum 14 (callDecl (progC treeEDs) 400 mainTN []) = true := by decide +kernel
theorem treeE_cost : costF (progC (treeEDs.map (subD eV))) mainTN [] < 2 ^ 32 :=
  costF_lt (n := 800) (k := 14) (by decide +kernel) (by decide +kernel)

section
open Veir
variable [OvfRt] {T : MTy → TypeAttr} {sg8 sg sg16 sg64 : IntegerType.Signedness} {pa : LLVM.PointerType}
  (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
  (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
  (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat) {m : MemoryState}
  (hinv : HeapInv m) (hgl : GlobalsOK m) (n : Nat)
include hT8 hT hT16 hT64 hTp hinv hgl

theorem fib_main (hc : compB fibDs = true) :
    OkOrFail (knotRC T fi (fueled fuel (tableC fibDs [] fibBs)) n (sym (mangle (nameStr mainN))) #[] m)
      (RunNum 55) :=
  rcMain_num hT8 hT hT16 hT64 hTp fi fuel fib_frag hc (by simp [fibDs, mainD, decl]) (by decide +kernel)
    (isNum_sound fib_runs) fib_cost hinv hgl n

theorem fibClo_main (hc : compB fibCloDs = true) :
    OkOrFail (knotRC T fi (fueled fuel (tableC fibCloDs [fibN] fibBs)) n
      (sym (mangle (nameStr mainCN))) #[] m) (RunNum 55) :=
  rcMain_num hT8 hT hT16 hT64 hTp fi fuel fibClo_frag hc (by simp [fibCloDs, mainCD, decl])
    (by decide +kernel) (isNum_sound fibClo_runs) fibClo_cost hinv hgl n

theorem treeE_main (hc : compB (treeEDs.map (subD eV)) = true) :
    OkOrFail (knotRC T fi (fueled fuel (tableC (treeEDs.map (subD eV)) treeCs fibBs)) n
      (sym (mangle (nameStr mainTN))) #[] m) (RunNum 14) :=
  rcMainE_num hT8 hT hT16 hT64 hTp fi fuel treeE_ok treeE_frag hc (by decide +kernel) (by decide +kernel)
    (isNum_sound treeE_runs) treeE_cost hinv hgl n
end

#print axioms fib_main
#print axioms fibClo_main
#print axioms treeE_main

end PureVeirTest.RcMain
