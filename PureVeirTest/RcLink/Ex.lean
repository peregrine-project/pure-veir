import PureVeirTest.RcLink.Checks
import PureVeirTest.RcMain.MainEx

/-!
# Three programs through the link

`fib_veir`, `fibClo_veir`, `treeE_veir`: for the module that `compileProgRC` emits, printed and
parsed by VeIR, VeIR's run of `main` returns the box of `55`, `55`, `14`, or the model fails at
every fuel and level. The remaining hypotheses are computations on the emitter's output and on the
parsed module. The kernel cannot run the emitter or the parser, so they are evaluated by `#guard`.
The handler hypotheses are discharged: `moduleEnvRC` binds the two models (`rcHandlers_env`).
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcLink Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain

namespace PureVeirTest.RcLink

theorem tok : TOK Tm := ⟨⟨default, rfl⟩, fun _ => ⟨.signless, rfl⟩⟩

/-- The handler hypotheses hold in the harness's environment of a module without bodies for the
    two symbols. -/
theorem rcHandlers_env {ctx : WfIRContext OpCode} {mop : OperationPtr}
    (h1 : (moduleEnvRC ctx mop).functions[sym "pg_alloc"]? = none)
    (h2 : (moduleEnvRC ctx mop).functions[sym "pg_free"]? = none) :
    RcHandlers (moduleEnvRC ctx mop) := by
  have hne : sym "pg_alloc" ≠ sym "pg_free" := sym_ne (by decide)
  have hne2 : sym "pg_alloc" ≠ sym "lean_nat_overflow_mul" := sym_ne (by decide)
  refine rcHandlers_of_externals h1 ?_ h2 ?_
  · show externalsRC (sym "pg_alloc") = _
    simp [externalsRC, externals, hne, hne2]
  · show externalsRC (sym "pg_free") = _
    simp [externalsRC]

#guard linkOk fibDs mainN [] fibBs
#guard linkOk fibCloDs mainCN [fibN] fibBs
#guard linkOk (treeEDs.map (subD eV)) mainTN treeCs fibBs

-- VeIR's runs return the numbers, so the first alternative of the theorems is the one that holds
#guard veirNum fibDs mainN = some 55
#guard veirNum fibCloDs mainCN = some 55
#guard veirNum (treeEDs.map (subD eV)) mainTN = some 14

/-! ## The typing check rejects ill-typed functions -/

/-- `Nat.add`'s function with the declared result `i8`. -/
def badRet : MFunc := { (primLit ``Nat.add).getD default with ret := .i 8 }
/-- A function that passes a pointer to `pg_alloc`, which takes an `i64`. -/
def badArg : MFunc :=
  { name := "bad", params := [MTy.ptr], ret := MTy.ptr,
    blocks := [{ label := "entry", args := [("x0", MTy.ptr)],
                 ops := #[MOp.call "y1" MTy.ptr "pg_alloc" [("x0", MTy.ptr)]],
                 term := MTerm.ret ("y1", MTy.ptr) }] }
#guard fnTyB ⟨sgRC [], false, fun _ => false⟩ ((primLit ``Nat.add).getD default)
#guard !fnTyB ⟨sgRC [], false, fun _ => false⟩ badRet
#guard !fnTyB ⟨sgRC [], false, fun _ => false⟩ badArg

/-! ## The theorems -/

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
  (h1 : (moduleEnvRC ctx mop).functions[sym "pg_alloc"]? = none)
  (h2 : (moduleEnvRC ctx mop).functions[sym "pg_free"]? = none)
  (hb : (MemoryState.ofModule (moduleEnvRC ctx mop) l).nextBase < 2 ^ 64)
include h1 h2 hb

theorem fib_veir (hC : compileProgRC (progC fibDs) [mainN] = .ok C)
    (hc : compB fibDs = true) (ht : rcTypB fibDs [] fibBs = true)
    (hm : rcModB fibDs [] fibBs C = true)
    (hs : modShapesB (moduleEnvRC ctx mop) Tm fibDs [] fibBs C = true) :
    (∃ r, interpretSym (moduleEnvRC ctx mop) (sym (mangle (nameStr mainN))) #[]
      (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .ok r ∧ RunNum 55 r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf (moduleEnvRC ctx mop)) Tm fi (fueled fuel (tableC fibDs [] fibBs)) n
      (sym (mangle (nameStr mainN))) #[] (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .fail op :=
  rcMain_module tok (rcHandlers_env h1 h2) fib_frag hc ht hC hm hs (by decide +kernel)
    (by decide +kernel) (isNum_sound fib_runs) fib_cost (ofModule_ok _ l hb).1 (ofModule_ok _ l hb).2

theorem fibClo_veir (hC : compileProgRC (progC fibCloDs) [mainCN] = .ok C)
    (hc : compB fibCloDs = true) (ht : rcTypB fibCloDs [fibN] fibBs = true)
    (hm : rcModB fibCloDs [fibN] fibBs C = true)
    (hs : modShapesB (moduleEnvRC ctx mop) Tm fibCloDs [fibN] fibBs C = true) :
    (∃ r, interpretSym (moduleEnvRC ctx mop) (sym (mangle (nameStr mainCN))) #[]
      (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .ok r ∧ RunNum 55 r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf (moduleEnvRC ctx mop)) Tm fi (fueled fuel (tableC fibCloDs [fibN] fibBs)) n
      (sym (mangle (nameStr mainCN))) #[] (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .fail op :=
  rcMain_module tok (rcHandlers_env h1 h2) fibClo_frag hc ht hC hm hs (by decide +kernel)
    (by decide +kernel) (isNum_sound fibClo_runs) fibClo_cost (ofModule_ok _ l hb).1
    (ofModule_ok _ l hb).2

theorem treeE_veir (hC : compileProgRC (progC (treeEDs.map (subD eV))) [mainTN] = .ok C)
    (hc : compB (treeEDs.map (subD eV)) = true)
    (ht : rcTypB (treeEDs.map (subD eV)) treeCs fibBs = true)
    (hm : rcModB (treeEDs.map (subD eV)) treeCs fibBs C = true)
    (hs : modShapesB (moduleEnvRC ctx mop) Tm (treeEDs.map (subD eV)) treeCs fibBs C = true) :
    (∃ r, interpretSym (moduleEnvRC ctx mop) (sym (mangle (nameStr mainTN))) #[]
      (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .ok r ∧ RunNum 14 r) ∨
    ∀ fi fuel n, ∃ op, @knotRC (ovfOf (moduleEnvRC ctx mop)) Tm fi (fueled fuel (tableC (treeEDs.map (subD eV)) treeCs fibBs)) n
      (sym (mangle (nameStr mainTN))) #[] (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .fail op :=
  rcMain_module tok (rcHandlers_env h1 h2) treeE_frag hc ht hC hm hs (by decide +kernel)
    (by decide +kernel) (callDecl_subD treeE_ok (isNum_sound treeE_runs)) treeE_cost
    (ofModule_ok _ l hb).1 (ofModule_ok _ l hb).2
end

end PureVeirTest.RcLink
