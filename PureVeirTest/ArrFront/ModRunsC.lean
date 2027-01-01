import PureVeirTest.ArrFront.ModRuns

/-! # `ModRuns.lean`: `pop`, indices out of bounds, loops

`popT` and `boundsT` read out of bounds, so Lean's own run writes messages of the panic; the module writes none. -/

namespace PureVeirTest.ArrFront

set_option compiler.extract_closed false

arr_ok popT
arr_ok boundsT
arr_ok rangeT
arr_ok foldT
arr_ok mapT

end PureVeirTest.ArrFront
