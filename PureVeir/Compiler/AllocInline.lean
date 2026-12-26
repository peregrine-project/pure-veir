module

public import PureVeir.Compiler.RCBorrowEmit

/-!
# The inline allocation fast path

`inlineAlloc` replaces each call `o = pg_alloc(c)` whose size `c` is a constant of the same block
(`c = const n`, as `allocObj` emits it) by the fast path of the runtime's allocator, after Lean's
small-object allocator (a free list per size class, then a bump pointer):

```
  cls = (n + 7) / 8                       -- the size class, known when the code is emitted
  h = state.free[cls]
  if h ≠ null:  state.free[cls] = *h;  o = h          -- the free list's head
  else:
    p = state.ptr
    if p + 8·cls ≤ state.end:  state.ptr = p + 8·cls;  o = p   -- bump
    else:  o = pg_alloc(c)                             -- the only call (heap exhausted)
```

The allocator state of the runtime (`struct pg_astate`) is
mapped at the fixed address `allocState` (`state.ptr` at offset 0, `state.end` at 8,
`state.free[c]` at `16 + 8c`), so that the emitted code reaches it with `inttoptr` of a constant
(the emitter has no data globals). Only size classes below `allocClasses` (the runtime's `NCLS`)
are inlined. The runtime's `pg_alloc` and `pg_free` use the same state, so objects freed by
`pg_free` are reused by the inline path and conversely.

The fast path does not update the runtime's allocation counters: with it, the runtime's
`pg_alloc` count is the number of slow-path calls.

`inlineAllocOK` is the check that the splitting needs (fresh names `rca<k>_…`, distinct labels).
Nothing here is proved; `PureVeir.Proof.InlineAlloc` states what holds of the fast path.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-- The fixed address of the runtime's allocator state. -/
def allocState : Nat := 0x200000000000

/-- The size classes of the runtime's free lists (`NCLS` of `pg_rt_ra.c`). -/
def allocClasses : Nat := 8192

/-- The constant of `c` among the operations before the call (the last definition of `c`). -/
def constOf (c : String) : List MOp → Option Int
  | [] => none
  | .const r (.i 64) v :: rest => if r == c then some v else constOf c rest
  | _ :: rest => constOf c rest

/-- The blocks after the free-list test of one allocation `pg_alloc(c)` of `n` bytes; `pre` is the
    prefix of the names. Each path ends with a jump to `pre ++ "done"` with the object. -/
def allocBlocks (pre : String) (c : String) (n : Nat) : List MBlock :=
  let sz := (n + 7) / 8 * 8
  let bpop := mkBlock (pre ++ "pop") []
    [.load (pre ++ "nx") .ptr (pre ++ "h"), .store (pre ++ "nx") .ptr (pre ++ "fl")]
    (.br (pre ++ "done") [(pre ++ "h", .ptr)])
  let bbump := mkBlock (pre ++ "bump") []
    [.const (pre ++ "ap") (.i 64) allocState,
     .cast (pre ++ "pp") "inttoptr" (.i 64) .ptr (pre ++ "ap"),
     .load (pre ++ "p") .ptr (pre ++ "pp"),
     .const (pre ++ "ae") (.i 64) (allocState + 8),
     .cast (pre ++ "pe") "inttoptr" (.i 64) .ptr (pre ++ "ae"),
     .load (pre ++ "e") .ptr (pre ++ "pe"),
     .cast (pre ++ "pi") "ptrtoint" .ptr (.i 64) (pre ++ "p"),
     .cast (pre ++ "ei") "ptrtoint" .ptr (.i 64) (pre ++ "e"),
     .const (pre ++ "sz") (.i 64) sz,
     .binop (pre ++ "pn") "add" (.i 64) (pre ++ "pi") (pre ++ "sz"),
     .icmp (pre ++ "fits") 7 (.i 64) (pre ++ "pn") (pre ++ "ei")]
    (.condBr (pre ++ "fits") (pre ++ "bok") [] (pre ++ "slow") [])
  let bbok := mkBlock (pre ++ "bok") []
    [.cast (pre ++ "pnp") "inttoptr" (.i 64) .ptr (pre ++ "pn"),
     .store (pre ++ "pnp") .ptr (pre ++ "pp")]
    (.br (pre ++ "done") [(pre ++ "p", .ptr)])
  let bslow := mkBlock (pre ++ "slow") [] [.call (pre ++ "r") .ptr "pg_alloc" [(c, .i 64)]]
    (.br (pre ++ "done") [(pre ++ "r", .ptr)])
  [bpop, bbump, bbok, bslow]

/-- The blocks of one block, split at each call of `pg_alloc` with a constant size into the inline
    fast path; `k` numbers the names (`rca<k>_…`). -/
def splitAlloc (term : MTerm) : Nat → String → List MArg → List MOp → List MOp → Nat × List MBlock
  | k, lbl, args, acc, [] => (k, [mkBlock lbl args acc.reverse term])
  | k, lbl, args, acc, op :: rest =>
    match op with
    | .call o .ptr "pg_alloc" [(c, .i 64)] =>
      match constOf c acc with
      | some v =>
        let n := v.toNat
        if 0 < n ∧ (n + 7) / 8 < allocClasses then
          let pre := s!"rca{k}_"
          let (k', bs) := splitAlloc term (k + 1) (pre ++ "done") [(o, .ptr)] [] rest
          let cls := (n + 7) / 8
          let b0 := mkBlock lbl args (acc.reverse ++
            [.const (pre ++ "af") (.i 64) (allocState + 16 + 8 * cls),
             .cast (pre ++ "fl") "inttoptr" (.i 64) .ptr (pre ++ "af"),
             .load (pre ++ "h") .ptr (pre ++ "fl"),
             .cast (pre ++ "hi") "ptrtoint" .ptr (.i 64) (pre ++ "h"),
             .const (pre ++ "z") (.i 64) 0,
             .icmp (pre ++ "nil") 0 (.i 64) (pre ++ "hi") (pre ++ "z")])
            (.condBr (pre ++ "nil") (pre ++ "bump") [] (pre ++ "pop") [])
          (k', b0 :: allocBlocks pre c n ++ bs)
        else splitAlloc term k lbl args (op :: acc) rest
      | none => splitAlloc term k lbl args (op :: acc) rest
    | _ => splitAlloc term k lbl args (op :: acc) rest

/-- Inline the allocation fast path at the calls of `pg_alloc` with constant sizes in a function. -/
def inlineAlloc (f : MFunc) : MFunc :=
  let (_, bs) := f.blocks.foldl (fun (k, acc) b =>
    let (k', bs) := splitAlloc b.term k b.label b.args [] b.ops.toList
    (k', acc ++ bs)) (0, ([] : List MBlock))
  { f with blocks := bs }

/-- The route with borrowed parameters (`compileProgRCB`) and the inline allocation fast path. -/
def compileProgRCBA (P : IProg) (roots : List Name) (projB : Bool := true) :
    Except CompileError Compiled := do
  let C ← compileProgRCB P roots projB
  return { C with module := { funcs := C.module.funcs.map inlineAlloc } }

/-! ## The functions before the inline path of `pg_dec` -/

/-- `compileProgRCB` without its last step: the functions to which it applies `inlineDec`. -/
def compileProgRCBPre (P : IProg) (roots : List Name) (projB : Bool := true) :
    Except CompileError Compiled := do
  let S := RCB.inferBorrow P roots projB
  let C ← compileProg (RCB.rcProgB P S true projB) roots false
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  let funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern]
  return { C with module := { funcs := funcs } }

/-- **The measured emitter is `inlineDec` of these functions.** -/
theorem compileProgRCB_eq (P : IProg) (roots : List Name) (projB : Bool) :
    compileProgRCB P roots projB = (compileProgRCBPre P roots projB).map fun C =>
      { C with module := { funcs := C.module.funcs.map inlineDec } } := by
  unfold compileProgRCB compileProgRCBPre
  dsimp only
  cases compileProg (RCB.rcProgB P (RCB.inferBorrow P roots projB) true projB) roots false with
  | error e => rfl
  | ok C =>
    cases applyFnRC P with
    | error e => rfl
    | ok a =>
      cases incFn P with
      | error e => rfl
      | ok i =>
        cases decFnN P with
        | error e => rfl
        | ok d => rfl

end PureVeir.Compiler
