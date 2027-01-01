import PureVeir.Proof.ArrFront.ProgA
import PureVeir.Proof.ArrFront.DecArr
import PureVeir.Proof.Loop.Front

/-! The computed checks of the emitter on the table of the functions that every array program has. -/

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcLink PureVeir.Proof.Loop PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Free.Reu.ArrS

def t0 : List (ByteArray × MFunc) := tableA [] [] [] []

#eval t0.map fun q => (q.2.name, fnTyB (sgOf (fueled 0 t0) q.2) q.2, inlOK q.2, loopOK q.2,
  decide (loopFn (inlineDec q.2) = inlineDec (loopFn q.2)), decide (sym q.2.name = q.1))
#eval (typedRC (fueled 0 t0), loopChk true t0, rcOutL false false true t0, rcOutL false true true t0)
