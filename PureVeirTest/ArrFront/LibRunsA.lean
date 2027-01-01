import PureVeirTest.ArrFront.LibLoops

/-! # `LibLoops.lean`: `for`, `foldl`, `foldr`, `break` -/

namespace PureVeirTest.ArrFront

set_option compiler.extract_closed false

arr_lib forT
arr_lib foldLT
arr_lib foldRT
arr_lib breakT
arr_lib wrapT

end PureVeirTest.ArrFront
