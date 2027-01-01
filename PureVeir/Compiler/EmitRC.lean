module

public import PureVeir.Compiler.RC
public import PureVeir.VeirCompat

/-!
# The emitter with reference counting

`compileProgRC P roots` compiles `rcProg P` (the `inc`/`dec` insertion pass of
`PureVeir.Compiler.RC`) with the emitter of `PureVeir.Compiler.Emit` and then

* gives every object that the emitted code allocates the header `m_rc = 1`, `m_cs_sz = size`
  (`rcHeaders`: the header constant that `allocObj` stores right after `pg_alloc(size)`
  becomes `headerWordRC`); a header with `m_rc = 0` is persistent (never counted, never freed);
* replaces `pg_apply_1` by `applyFnRC`, which consumes the closure and the argument;
* adds `pg_inc` and `pg_dec` (`incFn`, `decFn`), which `genCode` calls for `inc` and `dec`, and the
  external `pg_free(ptr) -> ptr`, which gives an object back to the allocator.

`pg_dec(o)`: nothing for a box or a persistent object; `m_rc − 1` when `m_rc > 1`; otherwise the
object is freed: the object fields of a constructor (tag `< 245`, `m_other` fields) or the captured
arguments of a closure (tag `245`, `m_num_fixed`) are decremented, the object goes to `pg_free`.
The last field of a constructor is decremented by a jump back to the top (a loop: a list does not
take a stack frame per cell). Objects of other tags (the runtime's big numbers) are not freed.

`pgFreeModel` is the model of `pg_free` of the differential tests: the object starting at the
address becomes dead (VeIR's `live := false`), so that a later access is undefined behaviour and
a second free fails.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure Veir

/-- The header word with a count: `m_rc = rc`, `m_cs_sz = size` (when below `2^16`, else `0`),
    `m_other`, `m_tag`. -/
def headerWordRC (tag other size rc : Nat) : Nat :=
  headerWord tag other + (if size < 2 ^ 16 then size else 0) * 2 ^ 32 + rc

theorem initWord_eq (tag other size : Nat) : RC.initWord tag other size = headerWordRC tag other size 1 :=
  rfl

/-- Rewrite the header stores of `allocObj` (`c = const bytes; o = pg_alloc(c);
    h = const header; store h, o`) to headers with `m_rc = 1` and `m_cs_sz = bytes`. -/
def rcHeadersOps (ops : List MOp) : List MOp :=
  match ops with
  | (.const c (.i 64) bytes) :: (.call o .ptr "pg_alloc" [(c', .i 64)]) ::
      (.const h (.i 64) hw) :: (.store h' (.i 64) o') :: rest =>
    if c == c' && h == h' && o == o' && 0 ≤ bytes && 0 ≤ hw then
      .const c (.i 64) bytes :: .call o .ptr "pg_alloc" [(c', .i 64)] ::
        .const h (.i 64) (headerWordRC 0 0 bytes.toNat 1 + hw) :: .store h' (.i 64) o' ::
        rcHeadersOps rest
    else .const c (.i 64) bytes :: rcHeadersOps ((.call o .ptr "pg_alloc" [(c', .i 64)]) ::
      (.const h (.i 64) hw) :: (.store h' (.i 64) o') :: rest)
  | o :: rest => o :: rcHeadersOps rest
  | [] => []

def rcHeaders (m : MModule) : MModule :=
  { funcs := m.funcs.map fun f => { f with blocks := f.blocks.map fun b =>
      { b with ops := (rcHeadersOps b.ops.toList).toArray } } }

/-- `ptrtoint`, low bit: the condition "is a box" of `p`. -/
def isBoxCond (p : String) : GenM String := do
  let i ← fresh; emit (.cast i "ptrtoint" .ptr (.i 64) p)
  let one ← constI 64 1
  let lo ← fresh; emit (.binop lo "and" (.i 64) i one)
  let isS ← fresh; emit (.icmp isS 0 (.i 64) lo one)
  return isS

/-- `pg_inc(o)`: `m_rc + 1` unless `o` is a box or persistent (`m_rc = 0`). If the new count wraps to `0`, the object would
    get its `2^32`-th reference: the run stops, by a request of `2^64 - 1` bytes, which `pg_alloc` refuses. One test
    finds both rare cases: `m_rc + 1 <u 2` holds for `m_rc = 0` and `m_rc = 2^32 - 1` only. The block `rare` separates
    them. -/
def incFn (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let o ← fresh "x"
    let isS ← isBoxCond o
    terminate (.condBr isS "done" [] "obj" [])
    startBlock "obj" []
    let rc ← loadAt (.i 32) o 0
    let one ← constI 32 1
    let rc1 ← fresh; emit (.binop rc1 "add" (.i 32) rc one)
    let two ← constI 32 2
    let lt ← fresh; emit (.icmp lt 6 (.i 32) rc1 two)
    terminate (.condBr lt "rare" [] "incr" [])
    startBlock "incr" []
    emit (.store rc1 (.i 32) o)
    terminate (.br "done" [])
    startBlock "rare" []
    let z32 ← constI 32 0
    let z ← fresh; emit (.icmp z 0 (.i 32) rc z32)
    terminate (.condBr z "done" [] "ovf" [])
    startBlock "ovf" []
    let big ← constI 64 (2 ^ 64 - 1)
    let r ← fresh; emit (.call r .ptr "pg_alloc" [(big, .i 64)])
    terminate (.br "done" [])
    startBlock "done" []
    terminate (.ret (o, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_inc) {} [("x0", .ptr)] g
  return { name := "pg_inc", params := [.ptr], ret := .ptr, blocks }

/-- A loop over the pointer words `base + 8 k` for `k < n` (`n : i64`), calling `f` on each;
    continues in the block `next`. -/
def wordLoop (lbl : String) (base n : String) (f : String) (next : String) : GenM Unit := do
  let z ← constI 64 0
  terminate (.br lbl [(z, .i 64)])
  let k ← fresh "k"
  startBlock lbl [(k, .i 64)]
  let lt ← fresh; emit (.icmp lt 6 (.i 64) k n)
  let body := lbl ++ "b"
  terminate (.condBr lt body [] next [])
  startBlock body []
  let eight ← constI 64 8
  let off ← fresh; emit (.binop off "mul" (.i 64) k eight)
  let a ← fresh "a"; emit (.gepDyn a base off)
  let w ← fresh; emit (.load w .ptr a)
  let r ← fresh; emit (.call r .ptr f [(w, .ptr)])
  let one ← constI 64 1
  let k1 ← fresh; emit (.binop k1 "add" (.i 64) k one)
  terminate (.br lbl [(k1, .i 64)])

/-- `pg_dec(o)`: see the module docstring. -/
def decFn (P : IProg) : Except CompileError MFunc := do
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
    terminate (.condBr isClo "clo" [] "done" [])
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

/-- `pg_apply_1(c, x)` with reference counting: consumes `c` and `x`. If `c` is unique
    (`m_rc = 1`) its captured arguments move to the new closure or to the call and `c` goes to
    `pg_free`; otherwise they are incremented and `c` is decremented. -/
def applyFnRC (P : IProg) : Except CompileError MFunc := do
  let g : GenM Unit := do
    let c ← fresh "x"; let x ← fresh "x"
    let ar ← loadAt (.i 16) c cloArityOff
    let nf ← loadAt (.i 16) c cloNumFixedOff
    let ar64 ← fresh; emit (.cast ar64 "zext" (.i 16) (.i 64) ar)
    let nf64 ← fresh; emit (.cast nf64 "zext" (.i 16) (.i 64) nf)
    let one ← constI 64 1
    let eight ← constI 64 8
    let nf1 ← fresh; emit (.binop nf1 "add" (.i 64) nf64 one)
    let lt ← fresh; emit (.icmp lt 6 (.i 64) nf1 ar64)
    let fixedBytes ← fresh; emit (.binop fixedBytes "mul" (.i 64) nf64 eight)
    let rc ← loadAt (.i 32) c 0
    let one32 ← constI 32 1
    let uniq ← fresh; emit (.icmp uniq 0 (.i 32) rc one32)
    let src ← at_ c (cloObjOff 0)
    terminate (.condBr lt "partial" [] "full" [])
    -- a larger closure with the header `m_rc = 1`, `m_cs_sz = size`
    startBlock "partial" []
    let c24 ← constI 64 (cloObjOff 0)
    let oldSz ← fresh; emit (.binop oldSz "add" (.i 64) fixedBytes c24)
    let newSz ← fresh; emit (.binop newSz "add" (.i 64) oldSz eight)
    let d ← fresh "o"; emit (.call d .ptr "pg_alloc" [(newSz, .i 64)])
    emit (.memcpy d c oldSz)
    let hc ← constI 64 (headerWordRC cloTag 0 0 1)
    let c32 ← constI 64 32
    let sh ← fresh; emit (.binop sh "shl" (.i 64) newSz c32)
    let hw ← fresh; emit (.binop hw "or" (.i 64) hc sh)
    emit (.store hw (.i 64) d)
    let nf1' ← fresh; emit (.cast nf1' "trunc" (.i 64) (.i 16) nf1)
    storeAt nf1' (.i 16) d cloNumFixedOff
    let slot ← fresh "a"; emit (.gepDyn slot d oldSz)
    emit (.store x .ptr slot)
    terminate (.condBr uniq "pu" [] "ps" [])
    startBlock "pu" []
    let r1 ← fresh; emit (.call r1 .ptr "pg_free" [(c, .ptr)])
    terminate (.ret (d, .ptr))
    startBlock "ps" []
    wordLoop "pl" src nf64 "pg_inc" "pdone"
    startBlock "pdone" []
    let r2 ← fresh; emit (.call r2 .ptr "pg_dec" [(c, .ptr)])
    terminate (.ret (d, .ptr))
    -- saturated: the arguments in a stack array, then `m_fun(args)`
    startBlock "full" []
    let bytes ← fresh; emit (.binop bytes "mul" (.i 64) ar64 eight)
    let arr ← fresh "a"; emit (.alloca arr bytes)
    emit (.memcpy arr src fixedBytes)
    let slot2 ← fresh "a"; emit (.gepDyn slot2 arr fixedBytes)
    emit (.store x .ptr slot2)
    let fp ← loadAt .ptr c cloFunOff
    terminate (.condBr uniq "fu" [] "fs" [])
    startBlock "fu" []
    let r3 ← fresh; emit (.call r3 .ptr "pg_free" [(c, .ptr)])
    terminate (.br "call" [])
    startBlock "fs" []
    wordLoop "fl" src nf64 "pg_inc" "fdone"
    startBlock "fdone" []
    let r4 ← fresh; emit (.call r4 .ptr "pg_dec" [(c, .ptr)])
    terminate (.br "call" [])
    startBlock "call" []
    let r ← fresh; emit (.callInd r .ptr fp [(arr, .ptr)])
    terminate (.ret (r, .ptr))
  let (blocks, _) ← runFn (dummyCtx P `pg_apply_1) {} [("x0", .ptr), ("x1", .ptr)] g
  return { name := "pg_apply_1", params := [.ptr, .ptr], ret := .ptr, blocks }

/-- The external `pg_free(ptr) -> ptr`. -/
def freeExtern : MFunc := { name := "pg_free", params := [.ptr], ret := .ptr, blocks := [] }

/-- Compile `rcProg P` with reference counting (protocol `pg_apply_1`). `bitTag`:
    a `cases` that passes `bitPlan` tests the low bit of the pointer. -/
def compileProgRC (P : IProg) (roots : List Name) (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let C ← compileProg (RC.rcProg P true) roots false (bitTag := bitTag)
  -- the counted headers come from the pass (`RC.mkInit` after each allocation, stored by the
  -- emitter's arm of a marked `inc`); `rcHeaders` (the earlier post-pass) is no longer applied
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  return { C with module := { funcs := funcs ++ [← incFn P, ← decFn P, freeExtern] } }

/-- The model of `pg_free` in the differential tests: the heap object that starts at the address
    becomes dead; freeing a dead object or an address that starts no heap object fails. -/
def pgFreeModel (args : Array RuntimeValue) (mem : MemoryState) :
    Interp (MemoryState × Array RuntimeValue) :=
  match args.toList with
  | [.addr (.val p)] =>
    match mem.objects.findIdx? fun o => o.base == p.address && o.frame.isNone && o.live && 0 < o.size with
    | some i =>
      .ok ({ mem with objects := mem.objects.modify i fun o => { o with live := false } }, #[.addr (.val p)])
    | none => .fail none
  | _ => .fail none

end PureVeir.Compiler
