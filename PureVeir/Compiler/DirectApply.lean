module

public import PureVeir.Compiler.RCBorrowEmit

/-!
# Closures of small arity called on registers, on the finished functions

`pg_apply_1` puts the arguments of a saturated call into a stack array for the companion `f._clo`. The array
lives until the call returns, so the call is no tail call for the translation to machine code: a chain of
continuations keeps a stack frame for each.

`dirMod` changes the finished module, by a flag that is off by default, as `loopMod` and `natTag` do:

* a companion `f._clo` of arity `k ≤ dirMax` takes its `k` arguments as parameters (`dirClo?`);
* `pg_apply_1` (`applyDir`) branches on the arity where it had the block `full`: up to `dirMax` it loads the
  captured arguments into registers, gives up the closure as before, and calls the code pointer on the
  registers, the last operation before the return; above `dirMax` it goes on with the array as before.

**The number of registers.** The check of the functions (`typedRC`) does not know which function a code pointer
leads to. So a companion of arity `k` takes `p k ≥ max 3 k` pointers, the last argument repeated, and `p k` is
the least such number that no other function with a scalar among its parameters or as its result has
(`dirPad`). Three, because the runtime has functions of two parameters whose result is no pointer
(`lean_nat_big_eq`), and none of three. A companion with an array has one parameter, so a call by the wrong
convention, which no closure of the emitters leads to, has no meaning in the semantics instead of a wrong one.

The two sides change together: `dirMod` leaves the module as it is unless every companion
has the text that `dirClo?` reads and `pg_apply_1` is the only function that calls through a pointer (`dirOK`).
The inline allocation splits the block of a companion that boxes its result, so it comes after `dirMod`.
-/

@[expose] public section

namespace PureVeir.Compiler

/-- The largest arity that is called on registers. -/
def dirMax : Nat := 8

/-! ## The companions -/

/-- The words of the argument array `x0` that the operations load, as the registers they are loaded into, and
    the other operations. Word `0` is loaded from `x0`, word `k` through `gep x0 (8k)`, in order. -/
def cloSplit : Nat → List MOp → Option (List MArg × List MOp)
  | 0, .load v .ptr "x0" :: os => (cloSplit 1 os).map fun r => ((v, .ptr) :: r.1, r.2)
  | k + 1, .gep a "x0" off :: .load v .ptr a' :: os =>
    if a = a' ∧ off = ((8 * (k + 1) : Nat) : Int) then
      (cloSplit (k + 2) os).map fun r => ((v, .ptr) :: r.1, r.2)
    else none
  | k, o :: os => (cloSplit k os).map fun r => (r.1, o :: r.2)
  | _, [] => some ([], [])

/-- `c` parameters: `ps`, and further ones that the companion does not use. -/
def dirPs (c : Nat) (ps : List MArg) : List MArg :=
  ps ++ (List.range (c - ps.length)).map fun i => ("dx" ++ toString i, .ptr)

/-- The names an operation reads. -/
def opReads : MOp → List String
  | .const .. | .addressof .. => []
  | .binop _ _ _ a b | .icmp _ _ _ a b | .gepDyn _ a b | .store a _ b => [a, b]
  | .cast _ _ _ _ a | .gep _ a _ | .load _ _ a | .alloca _ a => [a]
  | .call _ _ _ as => as.map (·.1)
  | .callInd _ _ p as => p :: as.map (·.1)
  | .memcpy a b c => [a, b, c]

/-- The companion `f` on registers, if its text is read: one block, which uses the array `x0` only to load its words.
    A companion loads every argument, so its arity `n` is the number of the loads. Up to `dirMax` it takes `p n`
    parameters, above it stays as it is. -/
def dirClo? (p : Nat → Nat) (f : MFunc) : Option MFunc :=
  match f.blocks with
  | [b] =>
    match b.args, cloSplit 0 b.ops.toList with
    | [("x0", .ptr)], some (ps, ops) =>
      if ps = [] ∨ ops.any (fun o => (opReads o).contains "x0") then none
      else if ps.length ≤ dirMax then
        some { f with params := (dirPs (p ps.length) ps).map (·.2),
                      blocks := [{ b with args := dirPs (p ps.length) ps, ops := ops.toArray }] }
      else some f
    | _, _ => none
  | _ => none

/-! ## The application -/

/-- The name of a register or label of the case of arity `k`. -/
def dn (k : Nat) (s : String) : String := s!"d{k}{s}"

/-- The load of the captured argument `i` in the case of arity `k`. -/
def dirLoad (k i : Nat) : List MOp :=
  [.gep (dn k s!"a{i}") "x0" ((24 + 8 * i : Nat) : Int), .load (dn k s!"f{i}") .ptr (dn k s!"a{i}")]

/-- The arguments of the call in the case of arity `k`: the captured ones and `x1`, which is repeated up to `c`
    arguments. -/
def dirArgs (c k : Nat) : List MArg :=
  (List.range (k - 1)).map (fun i => (dn k s!"f{i}", MTy.ptr)) ++ List.replicate (c - (k - 1)) ("x1", .ptr)

/-- The case of arity `k`: the captured arguments and the code pointer in registers; the closure freed, or its
    captured arguments counted and the closure released; the call. -/
def dirBlocks (p : Nat → Nat) (k : Nat) : List MBlock :=
  let is := List.range (k - 1)
  [mkBlock (dn k "") [] (is.flatMap (dirLoad k) ++ [.gep (dn k "fa") "x0" 8, .load (dn k "fp") .ptr (dn k "fa")])
      (.condBr "v15" (dn k "u") [] (dn k "s") []),
    mkBlock (dn k "u") [] [.call (dn k "r1") .ptr "pg_free" [("x0", .ptr)]] (.br (dn k "c") []),
    mkBlock (dn k "s") []
      (is.map (fun i => .call (dn k s!"i{i}") .ptr "pg_inc" [(dn k s!"f{i}", .ptr)]) ++
        [.call (dn k "r2") .ptr "pg_dec" [("x0", .ptr)]]) (.br (dn k "c") []),
    mkBlock (dn k "c") [] [.callInd (dn k "r") .ptr (dn k "fp") (dirArgs (p k) k)] (.ret (dn k "r", .ptr))]

/-- The arities `1, …, dirMax`. -/
def dirAr : List Nat := (List.range dirMax).map (· + 1)

/-- The branch on the arity (`v6` of the entry block of `pg_apply_1`), in place of its block `full`. -/
def dirSwitch : MBlock :=
  mkBlock "full" [] [] (.switch "v6" (.i 64) "arr" (dirAr.map fun k => (k, dn k "")))

/-- **`pg_apply_1` with calls on registers**, from the text of the `pg_apply_1` with counts before `inlineDec`: its
    blocks, with the block `full` under the name `arr`, the branch on the arity and the cases. A companion of
    arity `k` takes `p k` arguments. -/
def applyDir (p : Nat → Nat) (ap : MFunc) : MFunc :=
  { ap with blocks := ap.blocks.map (fun b => if b.label == "full" then { b with label := "arr" } else b) ++
      dirSwitch :: dirAr.flatMap (dirBlocks p) }

/-! ## The module -/

/-- `s` is the name of a companion of `C`. -/
def isClo (C : Compiled) (s : String) : Bool := C.clos.any (·.1 == s)

/-- The numbers of parameters of the functions that are no companions and have a scalar among their parameters or
    as their result. -/
def dirBad (C : Compiled) : List Nat :=
  C.module.funcs.filterMap fun f =>
    if isClo C f.name || (f.params.all (· == .ptr) && f.ret == .ptr) then none else some f.params.length

/-- The least number from `max 3 k` on that is not in `bad`. -/
def dirPad (bad : List Nat) (k : Nat) : Nat :=
  (((List.range (bad.length + 1)).map (max 3 k + ·)).find? (!bad.contains ·)).getD (max 3 k)

/-- A function of the module `C`: a companion of arity `≤ dirMax` on registers, every other one as it is. -/
def dirFn (p : Nat → Nat) (C : Compiled) (f : MFunc) : Option MFunc :=
  if isClo C f.name then dirClo? p f else some f

/-- The function calls through a pointer. -/
def hasInd (f : MFunc) : Bool :=
  f.blocks.any fun b => b.ops.any fun | .callInd .. => true | _ => false

/-- The pass applies: every companion is read, and only `pg_apply_1` calls through a pointer. -/
def dirOK (C : Compiled) : Bool :=
  C.module.funcs.all fun f => (dirFn (dirPad (dirBad C)) C f).isSome && (f.name == "pg_apply_1" || !hasInd f)

/-- **The module with calls on registers**, by the flag; off, or when `dirOK` does not hold: the module as it is.
    `ap` is the text of `pg_apply_1` before `inlineDec` (`applyFnRC`), `g` the inline path that the emitter
    applied to its functions (`inlineDec` or nothing). -/
def dirMod (d : Bool) (ap : MFunc) (g : MFunc → MFunc) (C : Compiled) : Compiled :=
  if d && dirOK C then
    let p := dirPad (dirBad C)
    { C with module := { funcs := C.module.funcs.map fun f =>
        if f.name == "pg_apply_1" then g (applyDir p ap) else (dirFn p C f).getD f } }
  else C

@[simp] theorem dirMod_false (ap : MFunc) (g : MFunc → MFunc) (C : Compiled) : dirMod false ap g C = C := rfl

theorem dirPad_le (bad : List Nat) (k : Nat) : max 3 k ≤ dirPad bad k := by
  unfold dirPad
  cases h : ((List.range (bad.length + 1)).map (max 3 k + ·)).find? (!bad.contains ·) with
  | none => exact Nat.le_refl _
  | some n =>
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
    exact Nat.le_add_right _ _

end PureVeir.Compiler
