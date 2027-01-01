module

public import PureVeir.Compiler.EmitRCN
public import PureVeir.Compiler.RCBorrow

/-!
# The emitter route with borrowed parameters

`compileProgRCB P roots` compiles `rcProgB P (inferBorrow P roots) true` (the pass with borrowed
parameters and counted headers) with the emitter of `PureVeir.Compiler.Emit`, the reference
counting functions of the owned-only development (`pg_inc`, `applyFnRC`) and the compiler `decFnN` (`pg_dec`, whose number
branch gives runtime number objects to `pg_free_big`), as `compileProgRCNExt` does, and then inlines
the fast path of `pg_dec` at every call, also at the calls in the loops of `pg_dec` (`inlineDec`):

```
  if o is a box: nothing
  else if 1 < m_rc: m_rc − 1
  else if m_rc = 1: pg_dec(o)      -- the only call: the object is freed
  else: nothing                    -- persistent
```

`compileProgRCBCount`, `compileProgRCNCount`: the counting builds of the measurement (the calls of
`pg_inc`/`pg_dec` renamed to the counting runtime's `pg_inc_c`/`pg_dec_c`, no inline fast path).

Nothing here is proved.
-/

@[expose] public section

namespace PureVeir.Compiler

open Lean Lean.Compiler.LCNF PureVeir.Impure

/-! ## The inline fast path of `pg_dec` -/

/-- A block. -/
def mkBlock (label : String) (args : List MArg) (ops : List MOp) (term : MTerm) : MBlock :=
  { label := label, args := args, ops := ops.toArray, term := term }

/-- The blocks of one block, split at each call of `pg_dec` into the inline fast path; `k` numbers
    the names (`rcd<k>_…`). -/
def splitDec (term : MTerm) : Nat → String → List MArg → List MOp → List MOp → Nat × List MBlock
  | k, lbl, args, acc, [] => (k, [mkBlock lbl args acc.reverse term])
  | k, lbl, args, acc, o :: rest =>
    match o with
    | .call r .ptr "pg_dec" [(p, .ptr)] =>
      let n := s!"rcd{k}_"
      let (k', bs) := splitDec term (k + 1) (n ++ "done") [] [] rest
      let b0 := mkBlock lbl args (acc.reverse ++
        [.cast (n ++ "i") "ptrtoint" .ptr (.i 64) p, .const (n ++ "c1") (.i 64) 1,
         .binop (n ++ "lo") "and" (.i 64) (n ++ "i") (n ++ "c1"),
         .icmp (n ++ "s") 0 (.i 64) (n ++ "lo") (n ++ "c1")])
        (.condBr (n ++ "s") (n ++ "done") [] (n ++ "obj") [])
      let bobj := mkBlock (n ++ "obj") []
        [.load (n ++ "rc") (.i 32) p, .const (n ++ "o32") (.i 32) 1,
         .icmp (n ++ "gt") 6 (.i 32) (n ++ "o32") (n ++ "rc")]
        (.condBr (n ++ "gt") (n ++ "decr") [] (n ++ "low") [])
      let bdecr := mkBlock (n ++ "decr") []
        [.binop (n ++ "rc1") "sub" (.i 32) (n ++ "rc") (n ++ "o32"), .store (n ++ "rc1") (.i 32) p]
        (.br (n ++ "done") [])
      let blow := mkBlock (n ++ "low") [] [.icmp (n ++ "one") 0 (.i 32) (n ++ "rc") (n ++ "o32")]
        (.condBr (n ++ "one") (n ++ "slow") [] (n ++ "done") [])
      let bslow := mkBlock (n ++ "slow") [] [.call r .ptr "pg_dec" [(p, .ptr)]] (.br (n ++ "done") [])
      (k', b0 :: bobj :: bdecr :: blow :: bslow :: bs)
    | _ => splitDec term k lbl args (o :: acc) rest

/-- Inline the fast path of `pg_dec` at its calls in a function. In `pg_dec` itself these are the calls in the loops over
    the fields: a child is tested and its count is lowered in the loop, and `pg_dec` runs only for an object with the
    count 1. -/
def inlineDec (f : MFunc) : MFunc :=
  let (_, bs) := f.blocks.foldl (fun (k, acc) b =>
    let (k', bs) := splitDec b.term k b.label b.args [] b.ops.toList
    (k', acc ++ bs)) (0, ([] : List MBlock))
  { f with blocks := bs }

/-! ## The route -/

/-- The route with borrowed parameters: `rcProgB` under `inferBorrow`, `decFnN`, the inline fast
    path of `pg_dec`. `projB`: projections of borrowed variables are borrowed (Lean's choice).
    `bitTag`: a `cases` that passes `bitPlan` tests the low bit of the pointer. -/
def compileProgRCB (P : IProg) (roots : List Name) (projB : Bool := true) (bitTag : Bool := false) :
    Except CompileError Compiled := do
  let S := RCB.inferBorrow P roots projB
  let C ← compileProg (RCB.rcProgB P S true projB) roots false (bitTag := bitTag)
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  let funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern]
  return { C with module := { funcs := funcs.map inlineDec } }

/-! ## The counting builds -/

/-- Rename the calls of `pg_inc`/`pg_dec` outside these functions to `pg_inc_c`/`pg_dec_c`
    (externals of the counting runtime, which count and call the module's functions). -/
def countCalls (f : MFunc) : MFunc :=
  if f.name == "pg_dec" || f.name == "pg_inc" then f else
  { f with blocks := f.blocks.map fun b => { b with ops := b.ops.map fun
      | .call r ty "pg_inc" a => .call r ty "pg_inc_c" a
      | .call r ty "pg_dec" a => .call r ty "pg_dec_c" a
      | o => o } }

/-- The externals `pg_inc_c`, `pg_dec_c` of the counting runtime. -/
def cntExterns : List MFunc :=
  [{ name := "pg_inc_c", params := [.ptr], ret := .ptr, blocks := [] },
   { name := "pg_dec_c", params := [.ptr], ret := .ptr, blocks := [] }]

/-- The counting build of `compileProgRCB`: the calls of `pg_inc`/`pg_dec` counted by the runtime,
    no inline fast path. -/
def compileProgRCBCount (P : IProg) (roots : List Name) (projB : Bool := true) :
    Except CompileError Compiled := do
  let S := RCB.inferBorrow P roots projB
  let C ← compileProg (RCB.rcProgB P S true projB) roots false
  let m := C.module
  let apply ← applyFnRC P
  let funcs := m.funcs.map fun f => if f.name == "pg_apply_1" then apply else f
  let funcs := funcs ++ [← incFn P, ← decFnN P, freeExtern, freeBigExtern]
  return { C with module := { funcs := funcs.map countCalls ++ cntExterns } }

/-- The counting build of the compiler route (`compileProgRCNExt`: the numbers are Lean's runtime). -/
def compileProgRCNCount (P : IProg) (roots : List Name) : Except CompileError Compiled := do
  let C ← compileProgRCNExt P roots
  return { C with module := { funcs := C.module.funcs.map countCalls ++ cntExterns } }

end PureVeir.Compiler
