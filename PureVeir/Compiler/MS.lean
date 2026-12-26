module

public import PureVeir.Compiler.Mlir

/-!
# MS: `MModule` with WasmSSA's level structure

The structured level shared by the LLVM and Wasm back ends (route B′, WASM-0 T5 §2). Its
straight-line operations are `MModule`'s `MOp` constructors unchanged (`PureVeir.Compiler.Mlir`);
its control is WasmSSA's level structure (upstream MLIR's `wasmssa` dialect as WASM-0 T2 reads it):

* a **level op** is a terminator with a body region (two for `ifte`) and, except `loop`, a
  successor, a block of the same region: `block` (WasmSSA `wasmssa.block … > ^succ`), `loop`
  (`wasmssa.loop`), `ifte` (`wasmssa.if`); the label of `block`/`ifte` is its successor, the label
  of `loop` is its body's entry block;
* `branch k args` leaves `k` levels (0: the innermost) to that level's label with the block
  arguments `args` (T2's extension `branch`); `branchIf c k args els elsArgs` does so when `c ≠ 0`
  and otherwise continues at the block `els` of the same region (WasmSSA `branch_if … else ^els`);
  `branchTable v ty cases dflt` dispatches on `v` (T2's extension `branch_table`); `ret`,
  `unreachable`.

Every block carries its label, and every level op its successor's label (`SBlock.label`,
`STerm.block … succ`, `STerm.ifte … succ`): the layout check of `PureVeir.Compiler.MSLay` relates
the structured code to an existing CFG by labels.

Deviations from WasmSSA and from T5 §2, with their reasons:

* `loop` has no successor. MS has no `block_return` (every block ends with a terminator, and a
  branch to a loop's level re-enters the loop), so nothing reaches a loop's successor; with a
  successor, the layout would need a flat block that the emitter does not produce.
* `block r inputs succ`: `inputs` are the arguments of the region's entry block (WasmSSA's
  `$inputs`); T5 §2 names this field `succArgs`. The successor receives its arguments from the
  branches to the level.
* `branchTable` carries the case values with their levels (`cases : List (Nat × Nat)`), as
  LLVM's `switch` does, instead of a dense list of levels indexed by the value; the dense table
  is the Wasm lowering's (the values are constructor indices).
* `ifte` takes no inputs.

**Semantics.** MS has no interpreter of its own: its semantics is that of the flattening
(`flatten`, then `runFuncCFG` of `PureVeir.Proof.MSem`). `flatten` ends the block of a level op
with a branch to the region's entry (`br`, or `condBr` for `ifte`), then lays out the region's
blocks, each block followed by the blocks of its nested regions; `branch k` becomes `br` to the
label of the `k`-th enclosing level, `branchIf` becomes `condBr`, `branchTable` becomes `switch`.
Labels are kept.
-/

@[expose] public section

namespace PureVeir.Compiler

/-! ## Syntax -/

mutual

/-- The terminator of a structured block. -/
inductive STerm where
  /-- `llvm.return` / `wasmssa.return`. -/
  | ret (v : MArg)
  | unreachable
  /-- Leave `level` levels (`0`: the innermost) with the block arguments `args`. -/
  | branch (level : Nat) (args : List MArg)
  /-- When `c ≠ 0`, leave `level` levels with `args`; otherwise continue at the block `els` of the
      same region with `elsArgs`. -/
  | branchIf (c : String) (level : Nat) (args : List MArg) (els : String) (elsArgs : List MArg)
  /-- Dispatch on `v : ty`: the value `k` of a pair `(k, l)` of `cases` leaves `l` levels (the
      first pair with `k` counts), every other value leaves `dflt` levels. -/
  | branchTable (v : String) (ty : MTy) (cases : List (Nat × Nat)) (dflt : Nat)
  /-- A level whose label is `succ`, a block of the same region; the body `r` is entered at its
      entry block with the arguments `inputs`. -/
  | block (r : SRegion) (inputs : List MArg) (succ : String)
  /-- A level whose label is the entry block of `r`, entered with `inputs`. -/
  | loop (r : SRegion) (inputs : List MArg)
  /-- A level whose label is `succ`: `t` when `c ≠ 0`, else `e`. -/
  | ifte (c : String) (t e : SRegion) (succ : String)

/-- A structured block: label, block arguments, operations, terminator. -/
inductive SBlock where
  | mk (label : String) (args : List MArg) (ops : Array MOp) (term : STerm)

/-- A region: its blocks, the first is the entry. -/
inductive SRegion where
  | mk (blocks : List SBlock)

end

def SBlock.label : SBlock → String | .mk l _ _ _ => l
def SBlock.args : SBlock → List MArg | .mk _ a _ _ => a
def SBlock.ops : SBlock → Array MOp | .mk _ _ o _ => o
def SBlock.term : SBlock → STerm | .mk _ _ _ t => t
def SRegion.blocks : SRegion → List SBlock | .mk bs => bs

/-- A structured function; with an empty body, a declaration of an external. -/
structure SFunc where
  name : String
  params : List MTy
  ret : MTy
  body : SRegion

structure SModule where
  funcs : List SFunc

/-- The block of a region with the label `l` (the first one). -/
def SRegion.find? (bs : List SBlock) (l : String) : Option SBlock :=
  bs.find? (·.label == l)

/-! ## Flattening -/

/-- The label of the entry block of a region (`""` for an empty region). -/
def entryLabel (bs : List SBlock) : String :=
  match bs with
  | b :: _ => b.label
  | [] => ""

/-- The flat terminator of a structured terminator under the levels `env` (their labels, the
    innermost first). -/
def flatTerm (env : List String) : STerm → MTerm
  | .ret v => .ret v
  | .unreachable => .unreachable
  | .branch k args => .br (env.getD k "") args
  | .branchIf c k args els elsArgs => .condBr c (env.getD k "") args els elsArgs
  | .branchTable v ty cases dflt =>
    .switch v ty (env.getD dflt "") (cases.map fun p => (p.1, env.getD p.2 ""))
  | .block (.mk bs) inputs _ => .br (entryLabel bs) inputs
  | .loop (.mk bs) inputs => .br (entryLabel bs) inputs
  | .ifte c (.mk ts) (.mk es) _ => .condBr c (entryLabel ts) [] (entryLabel es) []

mutual

/-- The flat blocks of the regions of a terminator under the levels `env`. -/
def flattenT (env : List String) : STerm → List MBlock
  | .block (.mk bs) _ succ => flattenBs (succ :: env) bs
  | .loop (.mk bs) _ => flattenBs (entryLabel bs :: env) bs
  | .ifte _ (.mk ts) (.mk es) succ => flattenBs (succ :: env) ts ++ flattenBs (succ :: env) es
  | _ => []

/-- The flat blocks of a list of blocks: each block, then the blocks of its regions. -/
def flattenBs (env : List String) : List SBlock → List MBlock
  | [] => []
  | .mk l a os t :: bs =>
    { label := l, args := a, ops := os, term := flatTerm env t } :: flattenT env t ++ flattenBs env bs

end

/-- **The LLVM lowering**: the flat function of a structured function. -/
def flatten (f : SFunc) : MFunc :=
  { name := f.name, params := f.params, ret := f.ret, blocks := flattenBs [] f.body.blocks }

def SModule.flatten (m : SModule) : MModule := { funcs := m.funcs.map PureVeir.Compiler.flatten }

/-! ## Witness: a function with a nested `block`/`loop` -/

/-- `f(x0)`: `block { loop(h: n) { c = n == 0; branch_if c to level 1 (the block) else ^dec;
    dec: n1 = n - 1; branch 0 (n1) } } > ^done; done: return x0`. -/
def msWitness : SFunc :=
  { name := "w", params := [.i 64], ret := .i 64,
    body := .mk [
      .mk "entry" [("x0", .i 64)] #[]
        (.block (.mk [
          .mk "b" [] #[]
            (.loop (.mk [
              .mk "h" [("n", .i 64)] #[.const "z" (.i 64) 0, .icmp "c" 0 (.i 64) "n" "z"]
                (.branchIf "c" 1 [] "dec" []),
              .mk "dec" [] #[.const "one" (.i 64) 1, .binop "n1" "sub" (.i 64) "n" "one"]
                (.branch 0 [("n1", .i 64)])]) [("x0", .i 64)])]) [] "done"),
      .mk "done" [] #[] (.ret ("x0", .i 64))] }

/-- Its flattening, computed by `decide`. -/
theorem msWitness_flatten : flatten msWitness =
    { name := "w", params := [.i 64], ret := .i 64, blocks := [
      { label := "entry", args := [("x0", .i 64)], ops := #[], term := .br "b" [] },
      { label := "b", args := [], ops := #[], term := .br "h" [("x0", .i 64)] },
      { label := "h", args := [("n", .i 64)], ops := #[.const "z" (.i 64) 0, .icmp "c" 0 (.i 64) "n" "z"],
        term := .condBr "c" "done" [] "dec" [] },
      { label := "dec", args := [], ops := #[.const "one" (.i 64) 1, .binop "n1" "sub" (.i 64) "n" "one"],
        term := .br "h" [("n1", .i 64)] },
      { label := "done", args := [], ops := #[], term := .ret ("x0", .i 64) }] } := by
  decide

end PureVeir.Compiler
