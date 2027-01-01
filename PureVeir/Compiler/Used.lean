module

public import PureVeir.Compiler.Emit

/-!
# The part of a module that a run can reach

`pruneMod roots P` keeps the functions and declarations of `P` whose names a run from `roots` can reach, by a direct call
(`llvm.call`) or through a function whose address is taken (`llvm.mlir.addressof`). An indirect call has no name in the
text; it runs a function whose address was taken by a function that is kept, so it needs no case of its own. No list of
names is used, and every function with a kept name is kept, also when a name is defined twice.

The proof is in `Proof/Used`: `usedB` checks on the two parsed modules that the names are closed and the functions are the
same. So nothing is assumed of this file.
-/

@[expose] public section

namespace PureVeir.Compiler

/-- The names in an operation: the callee of a direct call, or the function whose address is taken. -/
def MOp.refs : MOp → List String
  | .call _ _ f _ => [f]
  | .addressof _ s => [s]
  | .const .. => []
  | .binop .. => []
  | .icmp .. => []
  | .cast .. => []
  | .gep .. => []
  | .gepDyn .. => []
  | .load .. => []
  | .store .. => []
  | .callInd .. => []
  | .alloca .. => []
  | .memcpy .. => []

def MFunc.refs (f : MFunc) : List String := f.blocks.flatMap fun b => b.ops.toList.flatMap MOp.refs

/-- The names in all functions of the name `n`. -/
def MModule.refsOf (P : MModule) (n : String) : List String := (P.funcs.filter (·.name == n)).flatMap MFunc.refs

/-- The names that `todo` reaches, after `acc`. -/
def reachN (P : MModule) : Nat → List String → List String → List String
  | 0, _, acc => acc
  | _ + 1, [], acc => acc
  | n + 1, s :: todo, acc =>
    if acc.contains s then reachN P n todo acc else reachN P n (P.refsOf s ++ todo) (s :: acc)

/-- **The names that a run from `roots` can reach.** A name is expanded once, so the fuel is enough. -/
def usedNames (roots : List String) (P : MModule) : List String :=
  reachN P (roots.length + (P.funcs.flatMap MFunc.refs).length + 1) roots []

/-- **The part of the module that a run from `roots` can reach.** -/
def pruneMod (roots : List String) (P : MModule) : MModule :=
  let K := usedNames roots P
  { P with funcs := P.funcs.filter fun f => K.contains f.name }

/-- The functions of the part, in the order of the module. -/
theorem pruneMod_funcs (roots : List String) (P : MModule) :
    (pruneMod roots P).funcs = P.funcs.filter fun f => (usedNames roots P).contains f.name := rfl

end PureVeir.Compiler
