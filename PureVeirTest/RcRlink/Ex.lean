import PureVeirTest.RcRlink.CntTerm
import PureVeirTest.RcRlink.Checks
import PureVeirTest.RcLink.Ex

/-!
# The dump `demo1` through `rcFrontS_interp`

The gate `rcCheckR`, the λpure run and its budget are evaluated in the kernel, for the three kinds. The
passes and the emitter are `partial`: `#guard` evaluates that the counted program of the passes is the
term `X`, that the hypotheses on the output hold, and VeIR's runs.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeir.Proof.RcBlink PureVeir.Proof.RcFront PureVeir.Proof.RcLink
open PureVeir.Proof.Ren Veir Veir.Data PureVeirTest.VeirCheck PureVeirTest.SimNonVacuity
open PureVeirTest.RcMain PureVeirTest.RcMain.Dump PureVeirTest.RcLink PureVeirTest.RcRlink.Term

namespace PureVeirTest.RcRlink.Ex

def d0 : List (Decl .impure) := (dump_num% "demo1").map (capD 3)
/-- The dump with the number literals capped at 3, so that the kernel can run it. -/
def ds : List (Decl .impure) := src_term% d0

def x1 : Cnt := cntOf eR mainR ds .br
def x2 : Cnt := cntOf eR mainR ds .brn
def x3 : Cnt := cntOf eR mainR ds .brd
/-- The counted program of each kind. -/
def X1 : Cnt := cnt_term% x1
def X2 : Cnt := cnt_term% x2
def X3 : Cnt := cnt_term% x3

#guard sameCnt (cntOf eR mainR ds .br) X1
#guard sameCnt (cntOf eR mainR ds .brn) X2
#guard sameCnt (cntOf eR mainR ds .brd) X3
#guard kinds.all fun q => okR eR ds mainR q.2
#guard kinds.all fun q => (cntOf eR mainR ds q.2).ss.length > 0
/-- VeIR's run returns `k`, allocates `a` objects, and leaves nothing alive. -/
def runOk (K : Kd) (k a : Nat) : Bool :=
  match runR eR ds mainR K with
  | .ok r => r == (k, a, 0)
  | .error _ => false
-- 9 objects without reuse
#guard runOk .br 6 6 && runOk .brn 6 6 && runOk .brd 6 8

theorem run : isNum 6 (callDecl (progFull ds) 400 mainR []) = true := by decide +kernel
theorem budget : budgetB 400 eR mainR ds = true := by decide +kernel

theorem gate1 : rcCheckR 100 eR mainR ds X1 = true := by decide +kernel
theorem gate2 : rcCheckR 100 eR mainR ds X2 = true := by decide +kernel
theorem gate3 : rcCheckR 100 eR mainR ds X3 = true := by decide +kernel

section
variable {ctx : WfIRContext OpCode} {mop : OperationPtr} {C : Compiled} (l : Nat)
  (h1 : (moduleEnvRC ctx mop).functions[sym "pg_alloc"]? = none)
  (h2 : (moduleEnvRC ctx mop).functions[sym "pg_free"]? = none)
  (hb : (MemoryState.ofModule (moduleEnvRC ctx mop) l).nextBase < 2 ^ 64)
include h1 h2 hb

/-- The theorem for `demo1` with the kind `br`. -/
theorem demo1_veirR (hX : cntOf eR mainR ds .br = X1) (hC : emitR eR mainR ds .br = .ok C)
    (hO : rcOutR mainR X1 = true) (hP : rcParsedR (moduleEnvRC ctx mop) Tm mainR X1 C = true) :
    (∃ r, interpretSym (moduleEnvRC ctx mop) (sym (mangle (nameStr mainR))) #[]
      (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .ok r ∧
      RunFreed 6 (MemoryState.ofModule (moduleEnvRC ctx mop) l) r) ∨
    ∀ fi fuel n, ∃ op, @knotRCN (ovfOf (moduleEnvRC ctx mop)) Tm fi (fueled (fuel + 4) (tableIR mainR X1)) n
      (sym (mangle (nameStr mainR))) #[] (MemoryState.ofModule (moduleEnvRC ctx mop) l) = .fail op :=
  rcFrontS_interp tok (rcHandlers_env h1 h2) hX gate1 hC hO hP (isNum_sound run)
    (ofModule_ok _ l hb).1 (ofModule_ok _ l hb).2 (nla_ofModule _ l)
end

#print axioms demo1_veirR
#print axioms gate3

end PureVeirTest.RcRlink.Ex
