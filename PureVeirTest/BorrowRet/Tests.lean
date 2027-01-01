import PureVeirTest.BorrowRet.Count
import PureVeirTest.BorrowRet.Progs

/-!
# A field that is only returned does not make its object owned: tests

`counts_ok n u a l`: at most `u` updates, `a` allocations, `l` live objects at the end. The earlier rule gave
`lookT` 663 updates, `pickT` 124, `unionT` 7920, `step2T` 233 and `stepT` 113 without masks (with masks fewer, and the
bounds are those of the runs without). Without the results of calls that are a part of an argument (`RCB.parts`),
`stepT` allocates 19 objects and `step2T` 45: the field is copied. These are evaluations, not proofs.
-/

set_option compiler.extract_closed false

namespace PureVeirTest.BorrowRet

/-! A lookup borrows its list. It owns the default, which it returns itself. -/
sig_ok lookT look [true, false, false]
sig_ok lookT lookAll [false, false]
counts_ok lookT 195 36 0
counts_ok pickT 72 19 0
counts_ok unionT 4908 72 0

/-! `fstL` borrows the pair, and `step`, which changes the returned field, owns it: each cell is written again. -/
sig_ok stepT fstL [false]
sig_ok stepT step [true]
counts_ok stepT 113 10 0
counts_ok step2T 211 38 0

/-! The size of a list is no part of it. -/
sig_ok sizesT sizes [false, false]

end PureVeirTest.BorrowRet
