import PureVeir.Proof.ArrMain.Skeleton

/-!
# The axioms of the theorems on the array functions
-/

open PureVeir.Proof.RcMain.Free.Arr

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.exclOK_emitted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exclOK_emitted

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.decOK_decFnNA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decOK_decFnNA

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.entryOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entryOK

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.memRt_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memRt_calls

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.memRet_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms memRet_end

/-- info: 'PureVeir.Proof.RcMain.Free.Arr.primRes_sval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms primRes_sval
