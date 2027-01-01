import PureVeirTest.ArrFront.LibLoops

/-! # `LibLoops.lean`: the allocations

A map in place and a sum allocate nothing beyond the pushes that build the array, so the indices allocate nothing; a map of an
array that is used again copies it once. -/

namespace PureVeirTest.ArrFront

set_option compiler.extract_closed false

lib_allocs plain9 4
lib_allocs map9 4
lib_allocs for9 4
lib_allocs mapSh9 5

end PureVeirTest.ArrFront
