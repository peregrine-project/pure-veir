import PureVeirTest.ReuseJp.Count
import PureVeirTest.ReuseJp.Progs

/-! # The counts of `lifeT` under both rules; apart from `Tests`, since the run takes minutes -/

set_option compiler.extract_closed false

namespace PureVeirTest.ReuseJp

rr_ok lifeT 404 404 4853 2953 6557 6561

end PureVeirTest.ReuseJp
