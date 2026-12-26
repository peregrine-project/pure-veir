import PureVeir.Proof.Loop.Cnt
import PureVeir.Proof.Loop.Front

/-! # The axioms of the theorems of the worklist development -/

open PureVeir.Proof.Loop

/-- info: 'PureVeir.Proof.Loop.rcCnt_module_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcCnt_module_loop
/-- info: 'PureVeir.Proof.Loop.rcFrontB_num_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontB_num_loop
/-- info: 'PureVeir.Proof.Loop.rcFrontB_num_loop_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontB_num_loop_start
/-- info: 'PureVeir.Proof.Loop.rcFrontS_num_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontS_num_loop
/-- info: 'PureVeir.Proof.Loop.rcFrontS_num_loop_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rcFrontS_num_loop_start
/-- info: 'PureVeir.Proof.Loop.knotF_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms knotF_loop
/-- info: 'PureVeir.Proof.Loop.knotW_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms knotW_loop
