import PureVeirTest.RcRlink.CntTerm

/-!
# The gate of the dump `binarytrees` in the kernel

The kind `br`. The parts of the gate are separate theorems, so that each is a short computation.
-/

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain
open PureVeir.Proof.RcRlink PureVeirTest.RcMain.Dump PureVeirTest.RcRlink.Term

namespace PureVeirTest.RcRlink.ExBin

def x0 : Cnt := cntOf eR mainR btN .br
/-- The counted program. -/
def X : Cnt := cnt_term% x0

#guard sameCnt (cntOf eR mainR btN .br) X
#guard X.ss.length > 0

theorem src : srcB eR mainR btN = true := by decide +kernel
theorem cnt : cntGate mainR X = true := by decide +kernel
theorem fwd : fwdB 200 (srcD eR mainR btN) X.dr X.ss = true := by decide +kernel

theorem gate : rcCheckR 200 eR mainR btN X = true := by
  simp only [rcCheckR, src, cnt, fwd, Bool.and_self]

#print axioms gate

end PureVeirTest.RcRlink.ExBin
