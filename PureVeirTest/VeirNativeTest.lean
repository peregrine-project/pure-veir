import PureVeirTest.VeirNative
import PureVeirTest.VeirFeatures
import PureVeirTest.VeirExtra
import PureVeirTest.Corpus.Diff

/-!
# Native comparison of a few programs (the first emitter development): clang-compiled LLVM IR against VeIR

Needs `/usr/bin/clang`.
-/

namespace PureVeirTest.VeirFeat
/--
info: f_exact: native agrees: #321
f_partial: native agrees: #654
f_values: native agrees: c1(clo(3,2;#1,#2),c1(clo(3,2;#3,#4),c1(clo(2,1;#7),#0;););)
f_over: native agrees: #442
f_loop: native agrees: #20100
f_loop8: native agrees: 94132
f_jp: native agrees: c1(#11,c1(#15,c1(#23,#0;););)
f_tree: native agrees: c1(c1(c1(#0,#1,#2;),#2,c1(#0,#3,#2;);),#5,c1(#0,#8,c1(#0,#9,#2;););)
f_scalars: native agrees: c0(#200;c9000000000000006838b8bf05000000400d03007805c8)
f_scalarsum: native agrees: #9506250524
f_boxed64: native agrees: c1(c0(;0100000000000000),c1(c0(;0000000000010000),c1(c0(;0500000000000 …
-/
#guard_msgs in
#veir_native f_exact f_partial f_values f_over f_loop f_loop8 f_jp f_tree f_scalars f_scalarsum f_boxed64
end PureVeirTest.VeirFeat

namespace PureVeirTest.Extra
/--
info: x01: native agrees: #5028
x02: native agrees: c0(#18;282300000000000010000a)
x03: native agrees: #57
x04: native agrees: c1(#1,c1(#2,c1(#0,c1(#0,#0;);););)
x05: native agrees: c1(#1,c1(#0,#0;);)
x06: native agrees: c1(#12,c1(#12,c1(#0,c1(#0,#0;);););)
x07: native agrees: #19
x08: native agrees: c1(#11,c1(#30,c1(#8,c1(#11,#0;);););)
x09: native agrees: #41
-/
#guard_msgs in
#veir_native x01 x02 x03 x04 x05 x06 x07 x08 x09
end PureVeirTest.Extra

namespace PureVeirTest.Test
-- `t02`: `Nat.pow` is emitted since the pipeline development as a call of `lean_nat_pow`, which neither side links
/--
info: t01: native agrees: #13
t02: native stops: lean_nat_pow is not linked; VeIR: fail
t04: native agrees: #610
t05: native agrees: #20100
t06: native agrees: c1(#5,c1(#4,c1(#3,c1(#2,c1(#1,#0;););););)
t14: native agrees: #24
-/
#guard_msgs in
#veir_native t01 t02 t04 t05 t06 t14
end PureVeirTest.Test
