import PureVeir.Proof.ArrFront.USz

/-!
# The axioms of the program theorems with arrays
-/

open PureVeir.Proof.ArrFront PureVeir.Proof.RcMain.Free.Reu.ArrS

/-- info: 'PureVeir.Proof.RcMain.Free.Reu.ArrS.callSpecCB_of_tabA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callSpecCB_of_tabA

/-- info: 'PureVeir.Proof.ArrFront.rcFrontA_big' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontA_big

/-- info: 'PureVeir.Proof.ArrFront.rcFrontA_big_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontA_big_start

/-- info: 'PureVeir.Proof.ArrFront.callDecl_srcA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callDecl_srcA

/-- info: 'PureVeir.Proof.ArrFront.Fl.opq_of_flow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Fl.opq_of_flow

/-- info: 'PureVeir.Proof.ArrFront.ret_of_sourceA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ret_of_sourceA

/-- info: 'PureVeir.Proof.ArrFront.rcFrontA_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontA_src

/-- info: 'PureVeir.Proof.ArrFront.rcFrontA_src_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontA_src_start

/-- info: 'PureVeir.Proof.ArrFront.used_rcFrontA_src' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used_rcFrontA_src

/-- info: 'PureVeir.Proof.ArrFront.used_rcFrontA_src_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms used_rcFrontA_src_start

/-- info: 'PureVeir.Proof.ArrFront.USz.callDecl_usz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms USz.callDecl_usz

/-- info: 'PureVeir.Proof.ArrFront.USz.lib_rcFrontA_src_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms USz.lib_rcFrontA_src_start
