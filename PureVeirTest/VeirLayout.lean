import PureVeir.Compiler.Emit

/-!
# Layout check (the first emitter development)

The layout constants of the emitter (`PureVeir.Compiler.headerWord`, `ctorObjOff`, …) printed in
the format of `layout/layout.c`, which reads the same facts from `lean.h` of Lean v4.36.0 compiled
by clang 18.1.3 (`clang -DNDEBUG -I <toolchain>/include layout/layout.c`; its output is
`layout/layout_clang.txt`). The expected message below is that output verbatim: the build checks
that the emitter and clang agree.
-/

open PureVeir.Compiler

def layoutLines : List (String × Nat) :=
  [("sizeof_lean_object", 8),
   ("header_tag_byte", (List.range 8).find? (fun i => (headerWord 0xAB 0 / 256 ^ i) % 256 == 0xAB) |>.getD 99),
   ("header_other_byte", (List.range 8).find? (fun i => (headerWord 0 0xCD / 256 ^ i) % 256 == 0xCD) |>.getD 99),
   ("header_word_7_3", headerWord 7 3),
   ("header_word_243_2", headerWord 243 2),
   ("header_word_closure", headerWord cloTag 0),
   ("ctor_obj_off_0", ctorObjOff 0),
   ("ctor_obj_off_3", ctorObjOff 3),
   ("usize_off_2", ctorScalarOff 2 0),
   ("scalar_off_3_5", ctorScalarOff 3 5),
   ("scalar_off_1_4", ctorScalarOff 1 4),
   ("closure_fun_off", cloFunOff),
   ("closure_arity_off", cloArityOff),
   ("closure_num_fixed_off", cloNumFixedOff),
   ("closure_objs_off_0", cloObjOff 0),
   ("closure_objs_off_2", cloObjOff 2),
   ("closure_tag", cloTag),
   ("box_5", boxWord 5),
   ("max_ctor_tag", 243),
   ("ctor_bytes_2_1_3", ctorBytes 2 1 3),
   ("box_uint64_bytes", ctorBytes 0 0 8)]

/--
info: sizeof_lean_object 8
header_tag_byte 7
header_other_byte 6
header_word_7_3 505247583195627520
header_word_243_2 17510558301169909760
header_word_closure 17654110539292344320
ctor_obj_off_0 8
ctor_obj_off_3 32
usize_off_2 24
scalar_off_3_5 37
scalar_off_1_4 20
closure_fun_off 8
closure_arity_off 16
closure_num_fixed_off 18
closure_objs_off_0 24
closure_objs_off_2 40
closure_tag 245
box_5 11
max_ctor_tag 243
ctor_bytes_2_1_3 35
box_uint64_bytes 16
-/
#guard_msgs in
#eval IO.println (String.intercalate "\n" (layoutLines.map fun (k, v) => s!"{k} {v}"))
