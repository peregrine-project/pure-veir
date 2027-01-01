import PureVeirTest.ReuseJp.Proto
import PureVeirTest.ReuseJp.Progs
import PureVeirTest.BorrowRet.Progs

/-! # The counts of the rules on the programs with join points -/

set_option compiler.extract_closed false

namespace PureVeirTest.ReuseJp

jp_counts_of lifeT tallyT clampT dropT twoT insT

jp_counts 0/1 [PureVeirTest.BorrowRet.Progs, PureVeirTest.RcNumR.Progs]

end PureVeirTest.ReuseJp
