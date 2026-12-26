module

public import PureVeir.Compiler.EmitRC

/-!
# The emitter with reference counting over Lean's runtime numbers

`compileProgRCNExt P roots` is the owned-only `compileProgRC` with one change in the emitted `pg_dec`
(`decFnN`): an object of tag `250` (a runtime number object, `LeanMPZ`, allocated by Lean's
runtime in `lean_nat_big_*`, `lean_nat_overflow_mul`, `lean_big_usize_to_nat`) whose count is `1`
is given to the external `pg_free_big(ptr) -> ptr`, which the measurement runtime implements as
Lean's `lean_dec_ref` (the count reaches zero and Lean's runtime frees the number). The owned-only
`pg_dec` leaves such objects alone (they are never freed). `pg_inc` is the owned-only: it increments the
count of every non-persistent object, numbers included.

The calling convention of the builtins is Lean's (`lean.h`): the arguments of `lean_nat_big_*`
are borrowed (`b_lean_obj_arg`), the result is owned. The owned-only pass already treats the arguments of a
builtin call as borrowed positions and the bound result as owned.

The numbers are externals of this module. `compileProgRCN` (`EmitRCNum.lean`) links the number runtime of VeIR
functions to it; the run theorem is `rcCnt_module` (`Proof/RcNumRt/MainCnt.lean`).
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure Veir

/-- `pg_dec` of the owned-only development (`decFn`), with runtime number objects freed by `pg_free_big`. -/
def decFnN (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let x ← fresh "x"
    terminate (.br "top" [(x, .ptr)])
    let o ← fresh "o"
    startBlock "top" [(o, .ptr)]
    let isS ← isBoxCond o
    terminate (.condBr isS "done" [] "obj" [])
    startBlock "obj" []
    let rc ← loadAt (.i 32) o 0
    let z32 ← constI 32 0
    let z ← fresh; emit (.icmp z 0 (.i 32) rc z32)
    terminate (.condBr z "done" [] "chk" [])
    startBlock "chk" []
    let one32 ← constI 32 1
    let u ← fresh; emit (.icmp u 0 (.i 32) rc one32)
    terminate (.condBr u "free" [] "decr" [])
    startBlock "decr" []
    let rc1 ← fresh; emit (.binop rc1 "sub" (.i 32) rc one32)
    emit (.store rc1 (.i 32) o)
    terminate (.br "done" [])
    startBlock "free" []
    let t8 ← loadAt (.i 8) o 7
    let t ← fresh; emit (.cast t "zext" (.i 8) (.i 64) t8)
    let c245 ← constI 64 cloTag
    let isC ← fresh; emit (.icmp isC 6 (.i 64) t c245)
    terminate (.condBr isC "ctor" [] "nctor" [])
    -- a constructor: fields `0 … n − 2` by recursive calls, the last by the loop
    startBlock "ctor" []
    let n8 ← loadAt (.i 8) o 6
    let n ← fresh; emit (.cast n "zext" (.i 8) (.i 64) n8)
    let z64 ← constI 64 0
    let nz ← fresh; emit (.icmp nz 0 (.i 64) n z64)
    terminate (.condBr nz "free0" [] "fields" [])
    startBlock "free0" []
    let r0 ← fresh; emit (.call r0 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "done" [])
    startBlock "fields" []
    let one64 ← constI 64 1
    let last ← fresh; emit (.binop last "sub" (.i 64) n one64)
    let base ← at_ o (ctorObjOff 0)
    wordLoop "cl" base last "pg_dec" "clast"
    startBlock "clast" []
    let eight ← constI 64 8
    let off ← fresh; emit (.binop off "mul" (.i 64) last eight)
    let a ← fresh "a"; emit (.gepDyn a base off)
    let w ← fresh; emit (.load w .ptr a)
    let r1 ← fresh; emit (.call r1 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "top" [(w, .ptr)])
    -- a closure: its captured arguments
    startBlock "nctor" []
    let isClo ← fresh; emit (.icmp isClo 0 (.i 64) t c245)
    terminate (.condBr isClo "clo" [] "big" [])
    -- a runtime number object (tag 250, allocated by Lean's runtime): given back to Lean's
    -- runtime by `pg_free_big` (the compiler development)
    startBlock "big" []
    let c250 ← constI 64 250
    let isB ← fresh; emit (.icmp isB 0 (.i 64) t c250)
    terminate (.condBr isB "bigf" [] "done" [])
    startBlock "bigf" []
    let r3 ← fresh; emit (.call r3 .ptr "pg_free_big" [(o, .ptr)])
    terminate (.br "done" [])
    startBlock "clo" []
    let nf16 ← loadAt (.i 16) o cloNumFixedOff
    let nf ← fresh; emit (.cast nf "zext" (.i 16) (.i 64) nf16)
    let cbase ← at_ o (cloObjOff 0)
    wordLoop "kl" cbase nf "pg_dec" "kdone"
    startBlock "kdone" []
    let r2 ← fresh; emit (.call r2 .ptr "pg_free" [(o, .ptr)])
    terminate (.br "done" [])
    startBlock "done" []
    terminate (.ret (x, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_dec) {} [("x0", .ptr)] g
  return { name := "pg_dec", params := [.ptr], ret := .ptr, blocks }

/-- The external `pg_free_big(ptr) -> ptr`: Lean's runtime frees a number object. -/
def freeBigExtern : MFunc := { name := "pg_free_big", params := [.ptr], ret := .ptr, blocks := [] }

/-- `compileProgRC` with `decFnN`; `pg_free_big` and the entry points on numbers are externals. -/
def compileProgRCNExt (P : IProg) (roots : List Name) : Except CompileError Compiled := do
  let C ← compileProg (RC.rcProg P true) roots false
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  return { C with module := { funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern] } }

end PureVeir.Compiler
