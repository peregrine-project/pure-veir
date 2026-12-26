module

public import PureVeir.Proof.NoUB
public import PureVeir.Compiler.Emit

/-!
# A semantics of the emitter's operations on VeIR's runtime values

The emitter produces an `MModule` (`PureVeir.Compiler.Mlir`), which is printed and read by VeIR's
parser. The simulation is stated against the semantics below: each operation of the straight-line
fragment is given by the VeIR function that `Llvm.interpretOp'` applies to it (`LLVM.Int.add`,
`MemoryState.ptrFromInt`, `MemoryState.llvmLoad`, `MemoryState.llvmStore`,
`MemoryState.pointerToGlobal`, the call oracle), on a register file `Regs` from value names to
runtime values. Symbols are spelled as the printed module references them, `@"name"`
(`Compiler.sym`), which is how VeIR's parser keeps a `FlatSymbolRefAttr` and how the harness's
module environment keys functions and externals. That VeIR's interpretation of the parsed function computes the same is the open
hypothesis `FuncLink` (`PureVeir.Proof.SimDecl`).

`udiv`/`urem` (`Nat.div`, `Nat.mod`) are run as VeIR runs them; a
divisor that is zero or poison is undefined behaviour, as in VeIR (`binopFail`, the handler development). An indirect call through a poison pointer, or through a pointer that is not the start
of a global or function object, is undefined behaviour, as in VeIR. The operations of
`pg_apply_1` (`gepDyn`, `alloca`, `memcpy`, `callInd`) are run as VeIR runs them since the whole-program development
(`OpLink.lean`, `step_gepDyn` …), on poison operands and integer operands of every width as well
: `gepDyn` sign-extends its index and gives the poison pointer for a poison base
or index, `memcpy` of length 0 does not read its pointers, a poison length or a poison pointer of a
longer copy is undefined behaviour, and `alloca` of `2^64` bytes or more is undefined behaviour. The functions that use them keep their own
specifications (`RuntimeLink`, the run-time model development).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

/-- The register file of a frame: the value of each SSA name. -/
abbrev Regs := String → Option RuntimeValue

def Regs.set (r : Regs) (s : String) (v : RuntimeValue) : Regs :=
  fun t => if t = s then some v else r t

@[simp] theorem Regs.set_same (r : Regs) (s : String) (v : RuntimeValue) : r.set s v s = some v := by
  simp [Regs.set]

theorem Regs.set_other (r : Regs) {s t : String} (v : RuntimeValue) (h : t ≠ s) :
    r.set s v t = r t := by
  simp [Regs.set, h]

/-- The integer of width `w` in register `a`. -/
def Regs.int (r : Regs) (a : String) (w : Nat) : Option (LLVM.Int w) :=
  match r a with
  | some (.int w' x) => if h : w' = w then some (h ▸ x) else none
  | _ => none

theorem Regs.int_of {r : Regs} {a : String} {w : Nat} {x : LLVM.Int w}
    (h : r a = some (.int w x)) : r.int a w = some x := by
  simp [Regs.int, h]

/-- A binary operation of the fragment, as `Llvm.interpretOp'` without flags. -/
def binopSem (op : String) {w : Nat} (x y : LLVM.Int w) : Option (LLVM.Int w) :=
  match op with
  | "add" => some (LLVM.Int.add x y)
  | "sub" => some (LLVM.Int.sub x y)
  | "mul" => some (LLVM.Int.mul x y)
  | "and" => some (LLVM.Int.and x y)
  | "or" => some (LLVM.Int.or x y)
  | "xor" => some (LLVM.Int.xor x y)
  | "shl" => some (LLVM.Int.shl x y)
  | "lshr" => some (LLVM.Int.lshr x y)
  | "udiv" => if y.isUnsignedDivisionUB then none else some (LLVM.Int.udiv x y)
  | "urem" => if y.isUnsignedDivisionUB then none else some (LLVM.Int.urem x y)
  | _ => none

/-- The outcome of a `binop` whose `binopSem` is `none`: undefined behaviour for `udiv`/`urem` by a
    divisor that is zero or poison, as VeIR's `llvm.udiv`/`llvm.urem` (`Interp.ub none`); a failure
    for every other operation name. -/
def binopFail {α : Type} (op : String) {w : Nat} (y : LLVM.Int w) : Interp α :=
  if (op = "udiv" ∨ op = "urem") ∧ y.isUnsignedDivisionUB = true then .ub none else .fail none

theorem binopFail_ne_ok {α : Type} {op : String} {w : Nat} {y : LLVM.Int w} {a : α} :
    binopFail op y ≠ .ok a := by
  unfold binopFail; split <;> intro h <;> cases h

/-- A cast of the fragment. -/
def castSem (m : MemoryState) (op : String) (src dst : MTy) (v : RuntimeValue) :
    Option RuntimeValue :=
  match op, src, dst, v with
  | "zext", .i a, .i b, .int a' x =>
    if h : a' = a ∧ a < b then some (.int b (LLVM.Int.zext x b false (by omega))) else none
  | "trunc", .i a, .i b, .int a' x =>
    if h : a' = a ∧ b < a then some (.int b (LLVM.Int.trunc x b false false (by omega))) else none
  | "inttoptr", .i 64, .ptr, .int a' x =>
    if h : a' = 64 then some (.addr (m.ptrFromInt (h ▸ x))) else none
  | "ptrtoint", .ptr, .i 64, .addr p => some (.int 64 p.toInt)
  | _, _, _, _ => none

/-- The address `p + off` (`getelementptr i8`). -/
def gepSem (p : LLVM.Ptr) (off : Int) : LLVM.Ptr :=
  match p with
  | .val q => .val ⟨UInt64.ofInt ((q.address.toNat : Int) + off)⟩
  | .poison => .poison

/-- One operation. `T` gives the `TypeAttr` of a load. -/
def execOp (T : MTy → TypeAttr) (call : CallOracle) : MOp → Regs × MemoryState →
    Interp (Regs × MemoryState)
  | .const r (.i w) v, (regs, m) => .ok (regs.set r (.int w (.val (BitVec.ofInt w v))), m)
  | .binop r op (.i w) a b, (regs, m) =>
    match regs.int a w, regs.int b w with
    | some x, some y =>
      match binopSem op x y with
      | some z => .ok (regs.set r (.int w z), m)
      | none => binopFail op y
    | _, _ => .fail none
  | .cast r op src dst a, (regs, m) =>
    match regs a with
    | some v =>
      match castSem m op src dst v with
      | some z => .ok (regs.set r z, m)
      | none => .fail none
    | none => .fail none
  | .gep r b off, (regs, m) =>
    match regs b with
    | some (.addr p) => .ok (regs.set r (.addr (gepSem p off)), m)
    | _ => .fail none
  | .load r ty p, (regs, m) =>
    match regs p with
    | some (.addr (.val q)) => do
      let v ← m.llvmLoad q (T ty)
      return (regs.set r v, m)
    | some (.addr .poison) => .ub none
    | _ => .fail none
  | .store v _ p, (regs, m) =>
    match regs v, regs p with
    | some val, some (.addr (.val q)) => do
      let m ← m.llvmStore q val
      return (regs, m)
    | some _, some (.addr .poison) => .ub none
    | _, _ => .fail none
  | .call r _ f args, (regs, m) =>
    match args.mapM (fun a => regs a.1) with
    | some vs => do
      let (m, rs) ← call (sym f) vs.toArray m
      match rs.toList with
      | [rv] => return (regs.set r rv, m)
      | _ => .fail none
    | none => .fail none
  | .addressof r s, (regs, m) =>
    match m.pointerToGlobal (sym s) with
    | some p => .ok (regs.set r (.addr (.val p)), m)
    | none => .fail none
  | .icmp r pred (.i w) a b, (regs, m) =>
    match regs.int a w, regs.int b w, LLVM.IntPred.fromNat pred with
    | some x, some y, some pr => .ok (regs.set r (.int 1 (LLVM.Int.icmp x y pr)), m)
    | _, _, _ => .fail none
  -- the operations of `pg_apply_1`, as VeIR runs them (`ApplySteps.lean`)
  | .gepDyn r b i, (regs, m) =>
    match regs b, regs i with
    | some (.addr (.val p)), some (.int 64 (.val v)) =>
      .ok (regs.set r (.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩)), m)
    -- as in VeIR: an index of any width, sign-extended; a poison base or
    -- index gives the poison pointer
    | some (.addr (.val p)), some (.int _ (.val v)) =>
      .ok (regs.set r (.addr (.val ⟨UInt64.ofInt ((p.address.toNat : Int) + v.toInt)⟩)), m)
    | some (.addr _), some (.int _ _) => .ok (regs.set r (.addr .poison), m)
    | _, _ => .fail none
  | .alloca r n, (regs, m) =>
    match regs n with
    | some (.int 64 (.val v)) => do
      let (m', a) ← m.alloc ⟨v⟩ (some m.depth)
      return (regs.set r (.addr (.val a)), m')
    -- as in VeIR: a count of any width; a size of `2^64` or more is
    -- undefined behaviour
    | some (.int _ (.val v)) =>
      if v.toNat < 2 ^ 64 then do
        let (m', a) ← m.alloc (UInt64.ofNat v.toNat) (some m.depth)
        return (regs.set r (.addr (.val a)), m')
      else .ub none
    | _ => .fail none
  | .memcpy d s n, (regs, m) =>
    match regs d, regs s, regs n with
    | some (.addr (.val dp)), some (.addr (.val sp)), some (.int 64 (.val len)) =>
      if len.toNat = 0 then .ok (regs, m) else do
        let m' ← m.memcpy dp sp len.toNat
        return (regs, m')
    -- as in VeIR: a copy of length 0 does not read its pointers; a poison
    -- pointer of a longer copy, or a poison length, is undefined behaviour
    | some (.addr dp), some (.addr sp), some (.int _ (.val len)) =>
      if len.toNat = 0 then .ok (regs, m) else
        match dp, sp with
        | .val dp, .val sp => do
          let m' ← m.memcpy dp sp len.toNat
          return (regs, m')
        | _, _ => .ub none
    | some (.addr _), some (.addr _), some (.int _ .poison) => .ub none
    | _, _, _ => .fail none
  | .callInd r _ fp args, (regs, m) =>
    match regs fp, args.mapM (fun a => regs a.1) with
    | some (.addr (.val q)), some vs =>
      match m.globalAt? q with
      | some s => do
        let (m, rs) ← call s vs.toArray m
        match rs.toList with
        | [rv] => return (regs.set r rv, m)
        | _ => .fail none
      -- as in VeIR: a pointer that is not the start of a global or function
      -- object is undefined behaviour
      | none => .ub none
    -- as in VeIR: a poison function pointer is undefined behaviour
    | some (.addr .poison), some _ => .ub none
    | _, _ => .fail none
  | _, _ => .fail none

/-- A list of operations. -/
def execOps (T : MTy → TypeAttr) (call : CallOracle) : List MOp → Regs × MemoryState →
    Interp (Regs × MemoryState)
  | [], s => .ok s
  | o :: os, s => do
    let s ← execOp T call o s
    execOps T call os s

theorem execOps_nil (T : MTy → TypeAttr) (call : CallOracle) (s : Regs × MemoryState) :
    execOps T call [] s = .ok s := rfl

theorem execOps_cons (T : MTy → TypeAttr) (call : CallOracle) (o : MOp) (os : List MOp)
    (s : Regs × MemoryState) :
    execOps T call (o :: os) s = (execOp T call o s >>= execOps T call os) := rfl

theorem Interp.bind_assoc' {α β γ : Type} (x : Interp α) (f : α → Interp β) (g : β → Interp γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) := by
  cases x <;> rfl

theorem execOps_append (T : MTy → TypeAttr) (call : CallOracle) :
    ∀ (os₁ os₂ : List MOp) (s : Regs × MemoryState),
      execOps T call (os₁ ++ os₂) s = (execOps T call os₁ s >>= execOps T call os₂)
  | [], os₂, s => by rw [List.nil_append, execOps_nil]; rfl
  | o :: os₁, os₂, s => by
    rw [List.cons_append, execOps_cons, execOps_cons, Interp.bind_assoc']
    congr 1; funext s'; exact execOps_append T call os₁ os₂ s'

/-- The register file of the parameters of a block. -/
def bindArgs : List MArg → List RuntimeValue → Option Regs
  | [], [] => some fun _ => none
  | (s, _) :: ps, v :: vs => (bindArgs ps vs).map fun r => r.set s v
  | _, _ => none

/-- A function of one block that ends in `return`, as `interpretFunction` runs it: one frame
    deeper, the parameters bound, the operations, the returned value, the frame popped. Other
    functions are not covered. -/
def runFunc (T : MTy → TypeAttr) (call : CallOracle) (fn : MFunc) (args : Array RuntimeValue)
    (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match fn.blocks with
  | [b] =>
    match bindArgs b.args args.toList, b.term with
    | some regs, .ret (v, _) => do
      let (regs, m') ← execOps T call b.ops.toList (regs, { m with depth := m.depth + 1 })
      match regs v with
      | some rv => return (m'.popFrame m.depth, #[rv])
      | none => .fail none
    | _, _ => .fail none
  | _ => .fail none


/-! ## Functions of several blocks -/

/-- The block with label `l`. -/
def blockOf (bs : List MBlock) (l : String) : Option MBlock := bs.find? (·.label == l)

/-- Bind the arguments of a block into the registers (VeIR's `setArgumentValues?`: the values of
    the other names are kept). -/
def bindInto (regs : Regs) : List MArg → List RuntimeValue → Option Regs
  | [], [] => some regs
  | (s, _) :: ps, v :: vs => (bindInto regs ps vs).map fun r => r.set s v
  | _, _ => none

/-- Run the operations `ops` and the terminator `term` of a block of `bs`, and the blocks that
    follow, with at most `fuel` blocks; the returned value and the memory. -/
def runFrom (T : MTy → TypeAttr) (call : CallOracle) (bs : List MBlock) :
    Nat → List MOp → MTerm → Regs → MemoryState → Interp (RuntimeValue × MemoryState)
  | 0, _, _, _, _ => .fail none
  | fuel + 1, ops, term, regs, m => do
    let (regs, m) ← execOps T call ops (regs, m)
    let jump (l : String) (args : List MArg) : Interp (RuntimeValue × MemoryState) :=
      match blockOf bs l, args.mapM (fun a => regs a.1) with
      | some b, some vs =>
        match bindInto regs b.args vs with
        | some regs' => runFrom T call bs fuel b.ops.toList b.term regs' m
        | none => .fail none
      | _, _ => .fail none
    match term with
    | .ret (v, _) =>
      match regs v with
      | some rv => .ok (rv, m)
      | none => .fail none
    | .br l args => jump l args
    | .condBr c t ta e ea =>
      match regs c with
      | some (.int 1 (.val b)) => if b = 1 then jump t ta else jump e ea
      | some (.int 1 .poison) => .ub none
      | _ => .fail none
    | .switch v (.i w) d cases =>
      match regs.int v w with
      | some (.val x) =>
        jump (((cases.find? fun c => BitVec.ofNat w c.1 == x).map (·.2)).getD d) []
      | some .poison => .ub none
      | none => .fail none
    | .switch _ .ptr _ _ => .fail none
    | .unreachable => .ub none

/-- A function of several blocks, entered at its first block, with at most `fuel` blocks. -/
def runFuncCFG (T : MTy → TypeAttr) (call : CallOracle) (fuel : Nat) (fn : MFunc)
    (args : Array RuntimeValue) (m : MemoryState) : Interp (MemoryState × Array RuntimeValue) :=
  match fn.blocks with
  | b :: _ =>
    match bindArgs b.args args.toList with
    | some regs => do
      let (rv, m') ← runFrom T call fn.blocks fuel b.ops.toList b.term regs
        { m with depth := m.depth + 1 }
      return (m'.popFrame m.depth, #[rv])
    | none => .fail none
  | [] => .fail none

end PureVeir.Proof
