module

public import PureVeir.Compiler.Emit

/-!
# Self tail calls as jumps, on the finished functions

`compileDecl` emits a self tail call as a jump when `hasSelfTail` finds it. `hasSelfTail` stops at an `inc`
or a `dec`, and it does not see a call whose result goes to a join point that returns it. On the counted
routes these calls are emitted as calls, and a loop of the source uses one stack frame per step.

`loopFn` works on the emitted function: a block that ends in `r = call @self(args)` and then returns `r`,
directly or through join points that have no operations and pass their only argument on (`retsB`), becomes a
block that ends in `br ^entry(args)`. LLVM allows no jump to the entry block, so a new entry block without
operations (`start`) passes the parameters on to the old one. Everything before the call stays, so every
`inc` and `dec` that preceded the call precedes the jump. A `dec` after the call makes it no tail call: that
block is left alone.

`loopMod` applies `loopFn` to a module, by a flag that is off by default: a change of the finished module, as
`natTag` is, and no change of the emitters. The functions `pg_dec`, `pg_inc` and `pg_apply_1` are not
changed: the program theorems name their text. `PureVeir.Proof.Loop` has the check `loopOK`, under which the
program theorems speak of the changed function.
-/

@[expose] public section

namespace PureVeir.Compiler

/-- The label of the new entry block. -/
def loopStart : String := "start"

/-- After the terminator the function returns the value of `r` and does nothing else, within `n` blocks. -/
def retsB (bs : List MBlock) : Nat → MTerm → String → Bool
  | _, .ret (v, _), r => v == r
  | n + 1, .br l [(a, _)], r =>
    a == r && match bs.find? (·.label == l) with
      | some b => match b.args with
        | [(p, _)] => b.ops.isEmpty && retsB bs n b.term p
        | _ => false
      | none => false
  | _, _, _ => false

/-- The arguments of a self tail call that ends the block `b` of the function `self` with the blocks `bs`. -/
def tailArgs (self : String) (bs : List MBlock) (b : MBlock) : Option (List MArg) :=
  match b.ops.toList.getLast? with
  | some (.call r _ f args) => if f = self ∧ retsB bs bs.length b.term r = true then some args else none
  | _ => none

/-- The block with a jump to `hd` for a self tail call at its end. -/
def loopBlock (self hd : String) (bs : List MBlock) (b : MBlock) : MBlock :=
  match tailArgs self bs b with
  | some args => { b with ops := b.ops.pop, term := .br hd args }
  | none => b

/-- The arguments of the new entry block: fresh names with the types of the old ones. -/
def loopArgs (as : List MArg) : List MArg := as.zipIdx.map fun (a, i) => (s!"ls{i}", a.2)

/-- The functions that keep their text. -/
def loopSkip : List String := ["pg_dec", "pg_inc", "pg_apply_1"]

/-- **The function with jumps for its self tail calls**; a function without one is unchanged. -/
def loopFn (f : MFunc) : MFunc :=
  match f.blocks with
  | [] => f
  | b :: bs =>
    if f.name ∈ loopSkip then f
    else if (b :: bs).any fun c => (tailArgs f.name (b :: bs) c).isSome then
      let as := loopArgs b.args
      { f with blocks := { label := loopStart, args := as, ops := #[], term := .br b.label as } ::
          (b :: bs).map (loopBlock f.name b.label (b :: bs)) }
    else f

/-- `loopFn` by the flag. -/
def loopFnIf (lp : Bool) (f : MFunc) : MFunc := if lp then loopFn f else f

/-- **The module with loops**, by the flag; off: today's text. -/
def loopMod (lp : Bool) (C : Compiled) : Compiled :=
  if lp then { C with module := { funcs := C.module.funcs.map loopFn } } else C

@[simp] theorem loopMod_false (C : Compiled) : loopMod false C = C := rfl

theorem loopMod_funcs (lp : Bool) (C : Compiled) :
    (loopMod lp C).module.funcs = C.module.funcs.map (loopFnIf lp) := by
  cases lp
  · exact (List.map_id' C.module.funcs).symm
  · rfl

end PureVeir.Compiler
