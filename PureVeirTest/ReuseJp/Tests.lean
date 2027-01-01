import PureVeirTest.ReuseJp.Count
import PureVeirTest.ReuseJp.Progs

/-!
# The counts of the reset/reuse pass with tokens across join points: tests

`rr_ok n a₀ a u₀ u v₀ v`: allocations old and new, updates old and new with masked resets, the same without masks. The runs
are those of the real pass. These are evaluations, not proofs.
-/

set_option compiler.extract_closed false

namespace PureVeirTest.ReuseJp

rr_ok clampT 24 12 156 120 156 168
rr_ok dropT 16 9 82 59 82 91
rr_ok twoT 11 9 46 32 62 60
rr_ok insT 39 22 215 164 215 232

/-! The rule loses here: `tagL` owns the list that its caller keeps, and `rareL` keeps the cell for a rare branch. -/
rr_ok sharedT 11 11 113 145 113 145
rr_ok rareT 18 27 186 159 186 195
rr_sig sharedT tagL [true, true, false] [true, true, true]

end PureVeirTest.ReuseJp
