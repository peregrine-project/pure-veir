import PureVeirTest.StrFront.Texts

/-!
# `Texts.lean`: literals and joins through the whole route, with the number of allocations

1000 joins allocate 11 objects: the piece, the empty string, and 9 larger copies when the capacity is used up. If the old
string is used after each join, each of the 10 joins allocates one.
-/

namespace PureVeirTest.StrFront

set_option compiler.extract_closed false

str_ok litsT
str_ok joinSh10
str_allocs join10 5
str_allocs join1000 11
str_allocs joinSh10 12

end PureVeirTest.StrFront
