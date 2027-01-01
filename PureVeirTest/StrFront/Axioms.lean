import PureVeir.Proof.StrFront.Main
import PureVeir.Proof.StrFront.Bytes

/-!
# The axioms of the theorems on strings
-/

open PureVeir.Proof.StrFront

/-- info: 'PureVeir.Proof.StrFront.lib_rcFrontS_src_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lib_rcFrontS_src_start

/-- info: 'PureVeir.Proof.StrFront.callDecl_str' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms callDecl_str

/-- info: 'PureVeir.Proof.StrFront.opTab_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms opTab_ok

/-- info: 'PureVeir.Proof.StrFront.cmpTab_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms cmpTab_ok

/-- info: 'PureVeir.Proof.StrFront.copyN_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms copyN_eq

/-- info: 'PureVeir.Proof.StrFront.ba_decEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ba_decEq
