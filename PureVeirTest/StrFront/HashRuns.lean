import PureVeirTest.StrFront.HashProgs

/-! # `HashProgs.lean`: the runs before the counted program -/

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

str_src hashNat
str_src hashErase
str_src hashStr

end PureVeirTest.StrFront
