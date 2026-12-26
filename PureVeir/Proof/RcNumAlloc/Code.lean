module

public import PureVeir.Compiler.EmitRCNum

/-!
# The counted number runtime with its own allocator

The functions of `cntFns` (`RcNumRt/Code.lean`) with calls of `pg_num_alloc` and `pg_num_free` in place of
`pg_alloc` and `pg_free`. Nothing else changes: a module can then contain compiled code over the arena's
allocator (`pg_rt_ra.c`), which reads the size of a block in its header, and the number runtime, whose work
arrays have no header.

* `ownSym`, `ownOp`, `ownFn`: the new names of the callees. `ownFns`: the runtime.
* `ownDecls`, `linkOwn`: the module of a compiled program linked with this runtime.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof.Mpn.Cnt

/-- The name of the callee: the allocator of the numbers in place of the allocator of the program. -/
def ownName (s : String) : String :=
  if s = "pg_alloc" then "pg_num_alloc" else if s = "pg_free" then "pg_num_free" else s

/-- The same on the symbols of a module. -/
def ownSym (s : ByteArray) : ByteArray :=
  if s = sym "pg_alloc" then sym "pg_num_alloc" else if s = sym "pg_free" then sym "pg_num_free" else s

def ownOp : MOp → MOp
  | .call r t f args => .call r t (ownName f) args
  | .const r t v => .const r t v
  | .binop r op t a b => .binop r op t a b
  | .icmp r p t a b => .icmp r p t a b
  | .cast r op s d a => .cast r op s d a
  | .gep r b o => .gep r b o
  | .gepDyn r b i => .gepDyn r b i
  | .load r t p => .load r t p
  | .store v t p => .store v t p
  | .callInd r t fp args => .callInd r t fp args
  | .addressof r s => .addressof r s
  | .alloca r n => .alloca r n
  | .memcpy d s n => .memcpy d s n

def ownBlock (b : MBlock) : MBlock := { b with ops := b.ops.map ownOp }

/-- The function `f` with the allocator of the numbers. -/
def ownFn (f : MFunc) : MFunc := { f with blocks := f.blocks.map ownBlock }

/-- **The counted number runtime with its own allocator.** -/
def ownFns : List MFunc := cntFns.map ownFn

/-- The declarations of what this runtime calls: its allocator and the arithmetic kernels. -/
def ownDecls : List MFunc :=
  { name := "pg_num_alloc", params := [.i 64], ret := .ptr, blocks := [] } ::
  { name := "pg_num_free", params := [.ptr], ret := .ptr, blocks := [] } ::
  numDecls.filter fun f => f.name != "pg_alloc" && f.name != "pg_free"

/-- The module `P` with this runtime: a function of the runtime takes the place of its declaration. The
    declarations of `pg_alloc` and `pg_free` in `P` stay. -/
def linkOwn (P : MModule) : MModule :=
  let rt := ownDecls ++ ownFns
  { P with funcs := (P.funcs.filter fun f => !(f.blocks.isEmpty && rt.any fun g => g.name == f.name)) ++ rt }

/-- No function of this runtime calls the allocator of the program. -/
theorem ownFns_calls : ownFns.all (fun f => f.blocks.all fun b => b.ops.toList.all fun o => match o with
    | .call _ _ g _ => g != "pg_alloc" && g != "pg_free"
    | .callInd .. => false
    | _ => true) = true := by decide +kernel

end PureVeir.Proof.NumAlloc
