import PureVeirTest.Loop.Falsify2

/-! The searches of `Falsify2.lean` at the exact bounds of S1, and with weaker checks. -/

namespace PureVeirTest.Loop.Falsify2

open PureVeir.Compiler PureVeir.Proof PureVeir.Proof.Loop

/-- The check before it asked that no block jumps to `start`. -/
def oldOK (f : MFunc) : Bool := f.blocks.all (·.label != loopStart) && availB (availF f.blocks) f.blocks
-- `loopOK`: none; the old check: violations (`Falsify1.s1_start`)
#guard (tight loopOK true 40000).2 == 0
#guard (tight oldOK true 40000).2 != 0
-- without the check of the names (the search sees the fault), without the check of `start`
#guard (s1 (fun f => f.blocks.all fun b => b.label != loopStart) 3 12 20000).2.2.length != 0
#eval sh3 (s1 (fun f => availB (availF f.blocks) f.blocks) 3 12 20000)
-- the search with the present check is not empty
#guard 1000 < (tight loopOK true 40000).1

end PureVeirTest.Loop.Falsify2
