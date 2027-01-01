module

public import PureVeir.Proof.Prim.Layout

/-!
# The stub between compiled Lean code and a kernel on flat buffers

A signature `S : StubSig` has any number of arguments, each an unboxed word or an array of `n_i` words
(`WTy`), a result that is a word or an array, and a mode. `S.fn name k` is the function that Lean code
calls; `k` is the symbol of the kernel. It

1. allocates the object of the result, if the result is an array, and writes its header;
2. calls `k` with the address of the words of the result (if it is an array) and the arguments: a word as
   it is, an array by the address of its words, `object + 8`;
3. returns the object, or the word that the kernel returned.

**Copies.** The layout of an array object is the layout of a flat buffer behind a header, so no copy is
needed for a kernel that takes one pointer for each array and writes its result to a separate buffer
(`Mode.direct`). Four kinds of kernels need copies, and only their stubs have them:

* `Mode.join`: the kernel reads all its words from one buffer. The stub copies the arrays, in order, into
  a new buffer, and passes the address of this buffer and then the unboxed words. The buffer is a heap
  object. It is freed after the call on the route with counts (`rc`), and overwritten with zeros first
  if `wipe` is set.
* `Mode.sep`: the kernel takes one pointer for each array and requires that no two of its inputs overlap
  (`AbiLayout.Regions` of VeriHax requires this of all regions, read-only ones included). A Lean caller can
  pass one object for two arguments, so the stub copies the arrays as in `join`, and passes the address of
  each copy. A signature with at most one array does not need this mode (`StubSig.apart`).
* `Mode.inPlace j`: the kernel updates its buffer in place. Lean values are not to be changed, so the stub
  copies the argument `j` into the new object of the result, and the kernel updates the copy. The kernel
  gets the address of the result and the other arguments, none of which overlaps the result. There is no
  copy back: the result is where the kernel wrote it.
* `Mode.inPlaceSep j`: as `inPlace j`, for a kernel that also requires that the other arrays do not overlap
  each other. The stub copies these to a buffer as in `sep`. With at most one other array use `inPlace j`.

**The premise on overlap**. The inputs never overlap the result buffer. Whether they can
overlap each other is `StubSig.apart`: if it is true (`sep`, `inPlaceSep`, and every signature that gives the
kernel at most one buffer to read), the kernel may assume that they do not; if it is false, the kernel has
to be correct for inputs that overlap in any way, equal addresses included.

**Counts with a bound**. An argument of the type `WTy.count b` is a word of which the kernel
gets the minimum with `b`; the stub computes it without a branch. So a kernel that is correct only up to `b`
is always called in its domain, and the stub computes `f` at the clamped arguments (`clampArgs`): this
is the Lean function that the entry stands for, inside and outside of the domain.

The copies are unrolled loads and stores of 8 bytes, so the function is one block without a branch, and
its sequence of operations and addresses depends on the lengths only.

**Headers.** With `rc` the object of the result has the counted header (count 1); without, the persistent
header (count 0).

**The arguments are borrowed** on both routes: the stub reads them and changes no count. The Lean
declaration has to mark them `@&`, or the caller has to release them after the call.
-/

@[expose] public section

namespace PureVeir.Proof.Prim

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.Mpn (Writes argPtr argWord Apart)

/-! ## Signatures -/

/-- The type of an argument or a result: a word, a word of which the kernel gets the minimum with `b` (as a
    result: a word), or `n` words in one object, a structure `nm`. -/
inductive WTy where
  | word
  | count (b : UInt64)
  | arr (nm : Name) (n : Nat)
  deriving DecidableEq

namespace WTy

/-- The representation. -/
def repr : WTy → Repr
  | .word => u64R
  | .count _ => u64R
  | .arr nm n => wordsR nm n

def mty : WTy → MTy
  | .word => .i 64
  | .count _ => .i 64
  | .arr _ _ => .ptr

def isArr : WTy → Bool
  | .word => false
  | .count _ => false
  | .arr _ _ => true

/-- The number of words of an array. -/
def len : WTy → Nat
  | .word => 0
  | .count _ => 0
  | .arr _ n => n

/-- The words of a value of an array type. -/
def words : (t : WTy) → t.repr.α → List UInt64
  | .word, _ => []
  | .count _, _ => []
  | .arr _ _, ws => Vector.toList ws

theorem words_length : ∀ (t : WTy) (v : t.repr.α), (t.words v).length = t.len
  | .word, _ => rfl
  | .count _, _ => rfl
  | .arr _ _, ws => Vector.length_toList (xs := ws)

/-- The value that the kernel gets: a count is at most its bound. -/
def clamp : (t : WTy) → t.repr.α → t.repr.α
  | .word, w => w
  | .count b, w => if UInt64.toNat w ≤ b.toNat then w else b
  | .arr _ _, ws => ws

theorem clamp_words : ∀ (t : WTy) (v : t.repr.α), t.words (t.clamp v) = t.words v
  | .word, _ => rfl
  | .count _, _ => rfl
  | .arr _ _, _ => rfl

end WTy

inductive Mode where
  | direct
  | join
  | sep
  | inPlace (j : Nat)
  | inPlaceSep (j : Nat)
  deriving DecidableEq

/-- The stub copies arrays into a buffer. -/
def Mode.buffered : Mode → Bool
  | .direct => false
  | .join => true
  | .sep => true
  | .inPlace _ => false
  | .inPlaceSep _ => true

/-- The kernel gets the addresses of the copies in the buffer. -/
def Mode.split : Mode → Bool
  | .direct => false
  | .join => false
  | .sep => true
  | .inPlace _ => false
  | .inPlaceSep _ => true

structure StubSig where
  args : List WTy
  res : WTy
  mode : Mode := .direct
  /-- Counted headers, and `pg_free` of the buffer. -/
  rc : Bool := false
  /-- Zeros over the buffer after the call. -/
  wipe : Bool := false

abbrev StubSig.buffered (S : StubSig) : Bool := S.mode.buffered

/-- The number of words of the arrays with a number in `bs`; `i` is the number of the first argument. -/
def selLen (bs : Nat → Bool) : (ts : List WTy) → (i : Nat) → Nat
  | [], _ => 0
  | t :: ts, i => (if bs i then t.len else 0) + selLen bs ts (i + 1)

/-- The numbers of the arrays that go to the buffer: all, but for the one that is updated in place. -/
def StubSig.bufSel (S : StubSig) : Nat → Bool :=
  match S.mode with
  | .direct => fun _ => true
  | .join => fun _ => true
  | .sep => fun _ => true
  | .inPlace _ => fun _ => true
  | .inPlaceSep j => fun i => i != j

/-- The number of words of the buffer. -/
def StubSig.bufLen (S : StubSig) : Nat := selLen S.bufSel S.args 0

/-- The arguments of a stub, as a tuple of Lean values. -/
abbrev StubArgs (ts : List WTy) : Type := Args (ts.map WTy.repr)

/-- **The arguments that the kernel gets**: each count is at most its bound, the others are unchanged. -/
def clampArgs : (ts : List WTy) → StubArgs ts → StubArgs ts
  | [], x => x
  | t :: ts, x => (t.clamp x.1, clampArgs ts x.2)

/-- The argument `j` is an array of the length of the result, which is an array. -/
def StubSig.inPlaceB (S : StubSig) (j : Nat) : Bool :=
  S.res.isArr && ((S.args[j]?.map fun t => t.isArr && t.len == S.res.len).getD false)

/-- **The conditions on a signature.** An array has at least one word (a structure without fields is a
    box, not an object), and the offsets fit the 32 bits that `getelementptr` has for them. -/
def StubSig.okB (S : StubSig) : Bool :=
  (S.args.all fun t => !t.isArr || (decide (0 < t.len) && decide (arrBytes t.len < 2 ^ 31))) &&
  (!S.res.isArr || (decide (0 < S.res.len) && decide (arrBytes S.res.len < 2 ^ 31))) &&
  (!S.buffered || (decide (0 < S.bufLen) && decide (8 * S.bufLen < 2 ^ 31))) &&
  match S.mode with
  | .direct => true
  | .join => true
  | .sep => true
  | .inPlace j => S.inPlaceB j
  | .inPlaceSep j => S.inPlaceB j

/-! ## The code -/

/-- The kinds of registers of a stub. -/
inductive Pf where
  | x | p | s | o | h | d | t | a | v | b | z | w | u | f | c | e | g | k | m | n
  deriving DecidableEq

def Pf.str : Pf → String
  | .x => "x" | .p => "p" | .s => "s" | .o => "o" | .h => "h" | .d => "d" | .t => "t"
  | .a => "a" | .v => "v" | .b => "b" | .z => "z" | .w => "w" | .u => "u" | .f => "f"
  | .c => "c" | .e => "e" | .g => "g" | .k => "k" | .m => "m" | .n => "n"

/-- The register `i` of a kind. -/
def rg (q : Pf) (i : Nat) : String := q.str ++ toString i

/-- Copies `n` words of the object `src`, from its word `i`, to the buffer `dst` from the word `k`. The
    registers are numbered from `c + k`: two copies in one stub need different `c`, as a register of VeIR is
    defined once. -/
def copyOps (src dst : String) (c : Nat) : (n i k : Nat) → List MOp
  | 0, _, _ => []
  | n + 1, i, k =>
    .gep (rg .a (c + k)) src (wordOff i : Nat) :: .load (rg .v (c + k)) (.i 64) (rg .a (c + k)) ::
    .gep (rg .b (c + k)) dst ((8 * k : Nat) : Int) :: .store (rg .v (c + k)) (.i 64) (rg .b (c + k)) ::
    copyOps src dst c n (i + 1) (k + 1)

/-- Copies the arrays with a number in `bs`, among the arguments from the number `i`, to `dst`, from the
    word `k`. -/
def copyAll (dst : String) (bs : Nat → Bool) : (ts : List WTy) → (i k : Nat) → List MOp
  | [], _, _ => []
  | t :: ts, i, k => copyOps (rg .x i) dst 0 (if bs i then t.len else 0) 0 k ++
    copyAll dst bs ts (i + 1) (k + if bs i then t.len else 0)

/-- Writes the word in `z0` to `n` words of `dst` from the word `k`. -/
def zeroOps (dst : String) : (n k : Nat) → List MOp
  | 0, _ => []
  | n + 1, k => .gep (rg .w k) dst ((8 * k : Nat) : Int) :: .store (rg .z 0) (.i 64) (rg .w k) ::
    zeroOps dst n (k + 1)

/-- The parameters. -/
def params : (ts : List WTy) → (i : Nat) → List MArg
  | [], _ => []
  | t :: ts, i => (rg .x i, t.mty) :: params ts (i + 1)

/-- **The minimum of the argument `i` and `b`**, in the register `n_i`: with `g` the truth value of `b < x` as
    a word, it is `x + g * (b - x)`. No branch, no memory. -/
def clampOps (b : UInt64) (i : Nat) : List MOp :=
  [.const (rg .c i) (.i 64) ((b.toNat : Nat) : Int), .icmp (rg .e i) 6 (.i 64) (rg .c i) (rg .x i),
   .cast (rg .g i) "zext" (.i 1) (.i 64) (rg .e i), .binop (rg .k i) "sub" (.i 64) (rg .c i) (rg .x i),
   .binop (rg .m i) "mul" (.i 64) (rg .g i) (rg .k i), .binop (rg .n i) "add" (.i 64) (rg .x i) (rg .m i)]

/-- The operations that prepare the operand for the argument `i`: nothing, the minimum, or the address of
    the words, at the offset `off` from the register `base`. -/
def argOps (base : String) (off i : Nat) : WTy → List MOp
  | .word => []
  | .count b => clampOps b i
  | .arr _ _ => [.gep (rg .p i) base (off : Int)]

/-- The kind of the register with the operand for an argument. -/
def WTy.kind : WTy → Pf
  | .word => .x
  | .count _ => .n
  | .arr _ _ => .p

/-- The operands for the arguments that `sel` selects; an array by the address in its object. -/
def dataOps (sel : Nat → WTy → Bool) : (ts : List WTy) → (i : Nat) → List MOp
  | [], _ => []
  | t :: ts, i => (if sel i t then argOps (rg .x i) 8 i t else []) ++ dataOps sel ts (i + 1)

/-- The operands for the arguments with a number in `bs`; an array by the address of its copy in the buffer
    `t0`. The words of the arguments from `i` start at the word `k`. -/
def splitOps (bs : Nat → Bool) : (ts : List WTy) → (i k : Nat) → List MOp
  | [], _, _ => []
  | t :: ts, i, k => (if bs i then argOps (rg .t 0) (8 * k) i t else []) ++
    splitOps bs ts (i + 1) (k + if bs i then t.len else 0)

/-- The operands of the kernel for the arguments that `sel` selects. -/
def kernelArgs (sel : Nat → WTy → Bool) : (ts : List WTy) → (i : Nat) → List MArg
  | [], _ => []
  | t :: ts, i => (if sel i t then [(rg t.kind i, t.mty)] else []) ++ kernelArgs sel ts (i + 1)

namespace StubSig

/-- The arguments that the kernel gets as such: all; the words only; all but the argument `j`. -/
def sel (S : StubSig) : Nat → WTy → Bool :=
  match S.mode with
  | .direct => fun _ _ => true
  | .join => fun _ t => !t.isArr
  | .sep => fun _ _ => true
  | .inPlace j => fun i _ => i != j
  | .inPlaceSep j => fun i _ => i != j

/-- The header word of the result. -/
def hdr (S : StubSig) : Nat :=
  if S.rc then RC.initWord 0 0 (arrBytes S.res.len) else headerWord 0 0

/-- Step 1: the object of the result. -/
def allocOps (S : StubSig) : List MOp :=
  if S.res.isArr then
    [.const (rg .s 0) (.i 64) ((arrBytes S.res.len : Nat) : Int),
     .call (rg .o 0) .ptr "pg_alloc" [(rg .s 0, .i 64)],
     .const (rg .h 0) (.i 64) ((S.hdr : Nat) : Int),
     .store (rg .h 0) (.i 64) (rg .o 0),
     .gep (rg .d 0) (rg .o 0) ((8 : Nat) : Int)]
  else []

/-- The buffer with the arrays of `bufSel`. -/
def bufCopies (S : StubSig) : List MOp :=
  if S.buffered = true then
    [.const (rg .s 1) (.i 64) ((8 * S.bufLen : Nat) : Int),
     .call (rg .t 0) .ptr "pg_alloc" [(rg .s 1, .i 64)]] ++ copyAll (rg .t 0) S.bufSel S.args 0 0
  else []

/-- The copy of the argument that is updated in place, to the object of the result. -/
def placeCopies (S : StubSig) : List MOp :=
  match S.mode with
  | .direct => []
  | .join => []
  | .sep => []
  | .inPlace j => copyOps (rg .x j) (rg .d 0) 0 S.res.len 0 0
  | .inPlaceSep j => copyOps (rg .x j) (rg .d 0) S.bufLen S.res.len 0 0

/-- The copies, for the modes that need them. -/
def copies (S : StubSig) : List MOp := S.bufCopies ++ S.placeCopies

/-- The operands for the kernel: the arrays in the copies if `Mode.split`, else in the objects. -/
def addrOps (S : StubSig) : List MOp :=
  if S.mode.split then splitOps S.bufSel S.args 0 0 else dataOps S.sel S.args 0

/-- The operands of the kernel. -/
def operands (S : StubSig) : List MArg :=
  (if S.res.isArr then [(rg .d 0, MTy.ptr)] else []) ++
  (if S.mode = .join then [(rg .t 0, MTy.ptr)] else []) ++ kernelArgs S.sel S.args 0

/-- The end of the buffer. -/
def dropOps (S : StubSig) : List MOp :=
  if S.buffered = true then
    (if S.wipe then .const (rg .z 0) (.i 64) ((0 : Nat) : Int) :: zeroOps (rg .t 0) S.bufLen 0
      else []) ++
    (if S.rc then [.call (rg .f 0) .ptr "pg_free" [(rg .t 0, .ptr)]] else [])
  else []

/-- The value that the stub returns. -/
def retArg (S : StubSig) : MArg := if S.res.isArr then (rg .o 0, .ptr) else (rg .u 0, .i 64)

/-- The operations of the stub of the kernel `k`. -/
def ops (S : StubSig) (k : String) : List MOp :=
  S.allocOps ++ (S.copies ++ (S.addrOps ++
    (.call (rg .u 0) (.i 64) k S.operands :: S.dropOps)))

/-- **The stub of the kernel `k`**, a function of one block. -/
def fn (S : StubSig) (name k : String) : MFunc :=
  { name := name, params := S.args.map WTy.mty, ret := S.res.mty,
    blocks := [{ label := "entry", args := params S.args 0, ops := (S.ops k).toArray, term := .ret S.retArg }] }

/-- The declaration of the kernel. A kernel without a result is declared with a word as its result, which
    the stub does not use: `MOp.call` has no form without a result (`Proof/Mpn/Kernels.lean`). -/
def kernelDecl (S : StubSig) (k : String) : MFunc :=
  { name := k, params := S.operands.map (·.2), ret := .i 64, blocks := [] }

/-- The declarations of the runtime functions that the stub calls. -/
def rtDecls (S : StubSig) : List MFunc :=
  (if S.res.isArr || S.buffered = true then [⟨"pg_alloc", [.i 64], .ptr, []⟩] else []) ++
  (if S.buffered = true && S.rc then [⟨"pg_free", [.ptr], .ptr, []⟩] else [])

end StubSig

/-! ## What the kernel has to do -/

/-- An input of a kernel. -/
inductive KIn where
  | word (w : UInt64)
  | buf (ws : List UInt64)

/-- The operand `v` is the input: the word, or the address of a buffer that holds the words, in one live
    object, apart from the `len` bytes at `dst`. -/
def KInAt (m : MemoryState) (dst len : Nat) : KIn → RuntimeValue → Prop
  | .word w, v => v = argWord w.toNat
  | .buf ws, v => ∃ a, v = argPtr a ∧ HeapHolds m a (8 * ws.length) ∧ FlatAt m a ws ∧
      Apart a (8 * ws.length) dst len

def KInsAt (m : MemoryState) (dst len : Nat) : List KIn → List RuntimeValue → Prop
  | [], [] => True
  | i :: is, v :: vs => KInAt m dst len i v ∧ KInsAt m dst len is vs
  | [], _ :: _ => False
  | _ :: _, [] => False

/-- Two inputs do not overlap (a word overlaps nothing). -/
def KApart : KIn × RuntimeValue → KIn × RuntimeValue → Prop
  | (.buf ws, v), (.buf ws', v') => ∃ a b, v = argPtr a ∧ v' = argPtr b ∧
      a + 8 * ws.length < 2 ^ 64 ∧ b + 8 * ws'.length < 2 ^ 64 ∧ Apart a (8 * ws.length) b (8 * ws'.length)
  | (.word _, _), _ => True
  | (.buf _, _), (.word _, _) => True

/-- No two inputs overlap. -/
def KSep (is : List KIn) (vs : List RuntimeValue) : Prop := (is.zip vs).Pairwise KApart

/-- A Lean value as an input. -/
def WTy.kin : (t : WTy) → t.repr.α → KIn
  | .word, w => .word w
  | .count _, w => .word w
  | .arr _ _, ws => .buf (Vector.toList ws)

/-- The inputs for the arguments that `sel` selects. -/
def selIns (sel : Nat → WTy → Bool) : (ts : List WTy) → (i : Nat) → StubArgs ts → List KIn
  | [], _, _ => []
  | t :: ts, i, x => (if sel i t then [t.kin x.1] else []) ++ selIns sel ts (i + 1) x.2

/-- The words of the arrays with a number in `bs`, in order. -/
def selWords (bs : Nat → Bool) : (ts : List WTy) → (i : Nat) → StubArgs ts → List UInt64
  | [], _, _ => []
  | t :: ts, i, x => (if bs i then t.words x.1 else []) ++ selWords bs ts (i + 1) x.2

/-- The number of arrays among the arguments that `sel` selects. -/
def selArrs (sel : Nat → WTy → Bool) : (ts : List WTy) → (i : Nat) → Nat
  | [], _ => 0
  | t :: ts, i => (if sel i t && t.isArr then 1 else 0) + selArrs sel ts (i + 1)

/-- The words of the argument `j`. -/
def argWords : (ts : List WTy) → StubArgs ts → Nat → List UInt64
  | [], _, _ => []
  | t :: _, x, 0 => t.words x.1
  | _ :: ts, x, j + 1 => argWords ts x.2 j

/-- The result `y` of a kernel: the word that it returns, or the words at `dst`; then the value `u` that it
    returns is open. -/
def WTy.Out : (t : WTy) → MemoryState → Nat → t.repr.α → RuntimeValue → Prop
  | .word, _, _, y, u => u = argWord (UInt64.toNat y)
  | .count _, _, _, y, u => u = argWord (UInt64.toNat y)
  | .arr _ _, m, dst, y, _ => FlatAt m dst (Vector.toList y)

namespace StubSig

/-- The inputs of the kernel after its result buffer. -/
def inputs (S : StubSig) (x : StubArgs S.args) : List KIn :=
  (if S.mode = .join then [.buf (selWords S.bufSel S.args 0 x)] else []) ++ selIns S.sel S.args 0 x

/-- The words in the result buffer when the kernel is called: in place, those of the argument `j`. -/
def preload (S : StubSig) (x : StubArgs S.args) : List UInt64 :=
  match S.mode with
  | .direct => []
  | .join => []
  | .sep => []
  | .inPlace j => argWords S.args x j
  | .inPlaceSep j => argWords S.args x j

/-- **The kernel may assume that its inputs do not overlap each other**: the stub gives it copies, or it has
    at most one input that is a buffer. A kernel with one read-only region for each call is in this case in
    every mode, and its stub makes no copy for it. -/
def apart (S : StubSig) : Bool :=
  S.mode.split || decide ((if S.mode = .join then 1 else 0) + selArrs S.sel S.args 0 ≤ 1)

/-- The address of the result buffer as an operand. -/
def dstArg (S : StubSig) (dst : Nat) : List RuntimeValue := if S.res.isArr then [argPtr dst] else []

/-- The operands `dst` and `vs` in the memory `m` are those of the kernel for the argument `x`: `dst` is the
    address of a buffer for the result, in a live object, with the words of `preload`; the inputs are in
    buffers apart from it. If `S.apart`, no two inputs overlap; if not, they can overlap in any way (a Lean
    caller can pass one object twice). Nothing is stated on the alignment of a buffer: the model knows of an
    argument only that its address is even, so a kernel has to use loads that need no alignment. -/
def KernelPre (S : StubSig) (m : MemoryState) (dst : Nat) (x : StubArgs S.args) (vs : List RuntimeValue) :
    Prop :=
  (S.res.isArr = true → HeapHolds m dst (8 * S.res.len)) ∧
  KInsAt m dst (8 * S.res.len) (S.inputs x) vs ∧ FlatAt m dst (S.preload x) ∧
  (S.apart = true → KSep (S.inputs x) vs)

/-- The kernel `k`, called in the memory `m` with arguments in `dom`, fails or returns one value, the result
    is as `WTy.Out` states, and it changes only the bytes of the result buffer (none if the result is a
    word). -/
def KernelAt (S : StubSig) (k : String) (dom : StubArgs S.args → Prop) (f : StubArgs S.args → S.res.repr.α)
    (E : CallOracle) (m : MemoryState) : Prop :=
  ∀ dst x vs, dom x → S.KernelPre m dst x vs → OkOrFail (E (sym k) (S.dstArg dst ++ vs).toArray m) fun r =>
    Writes m r.1 dst (8 * S.res.len) ∧ ∃ u, r.2 = #[u] ∧ S.res.Out r.1 dst (f x) u

/-- **The kernel `k` computes `f` on `dom`.** Outside `dom` nothing is stated. `x` are the arguments that the
    kernel gets (`clampArgs`). A kernel that is a function of the module meets this only at
    `guardOracle E`, that is on the memories of a run (`kernelSpec_guard`): in a memory that has a live
    stack object of a deeper frame, its return ends that object. A kernel fails, in this model, when the
    memory leaves no room for its frame on the machine stack; `KernelTotal` states when it returns.

    `E` is the call as a function on the memory of the model. `Writes` fixes every byte outside of the result
    buffer, those in no object included, so an oracle that shows the bytes that machine code leaves in its
    stack frame does not meet this. The bridge from machine code has to store the words of the result only,
    as `Mpn.X86.linkOracle` does: the memory of the model does not represent the machine's stack. -/
def KernelSpec (S : StubSig) (k : String) (dom : StubArgs S.args → Prop) (f : StubArgs S.args → S.res.repr.α)
    (E : CallOracle) : Prop :=
  ∀ m, HeapInv m → S.KernelAt k dom f E m

/-- `KernelSpec` at the guarded oracle is `KernelSpec` on the memories with `NLA`. -/
theorem kernelSpec_guard {S : StubSig} {k : String} {dom : StubArgs S.args → Prop}
    {f : StubArgs S.args → S.res.repr.α} {E : CallOracle} :
    S.KernelSpec k dom f (Mpn.guardOracle E) ↔ ∀ m, HeapInv m → NLA m → S.KernelAt k dom f E m :=
  ⟨fun h m hi hn dst x vs hd hp => Mpn.okOrFail_guard.mp (h m hi dst x vs hd hp) hn,
    fun h m hi dst x vs hd hp => Mpn.okOrFail_guard.mpr fun hn => h m hi hn dst x vs hd hp⟩

end StubSig

/-! ## Room on the machine stack -/

/-- The memory that a kernel uses besides its operands. In bytes: its frame, below the return word, and its
    operands on the stack (those after the sixth, in the System V convention: a kernel with more than six
    needs them here, or its `KernelTotal` cannot be proved). `fixed`: the regions of its code and of its
    constants, as address and length. -/
structure KFrame where
  frame : Nat
  opnds : Nat := 0
  fixed : List (Nat × Nat) := []

/-- The bytes below the stack pointer of the caller that a call uses: the frame and the return word. -/
def KFrame.low (fr : KFrame) : Nat := fr.frame + 8

/-- The regions of a call with the stack pointer `sp` before the call instruction: the bytes of the stack,
    `[sp - low, sp + opnds)`, and the fixed regions. -/
def KFrame.regions (fr : KFrame) (sp : Nat) : List (Nat × Nat) := (sp - fr.low, fr.low + fr.opnds) :: fr.fixed

/-- **Room for a call** with the stack pointer `sp`: the bytes of the stack that it uses are addresses, those of
    the fixed regions too, the stack does not meet a fixed region, and no live object of the model meets a
    region of the call. (A region of length 0 counts as met by an object around it: leave it out.) -/
def StackRoom (sp : Nat) (fr : KFrame) (m : MemoryState) : Prop :=
  fr.low ≤ sp ∧ sp + fr.opnds ≤ 2 ^ 64 ∧
  (∀ r ∈ fr.fixed, r.1 + r.2 ≤ 2 ^ 64 ∧ (r.1 + r.2 ≤ sp - fr.low ∨ sp + fr.opnds ≤ r.1)) ∧ ∀ r ∈ fr.regions sp, ∀ o ∈ m.objects, o.live = true →
    o.base.toNat + o.size ≤ r.1 ∨ r.1 + r.2 ≤ o.base.toNat

namespace StubSig

/-- **The kernel returns** on the memories of a run that leave room for its regions `fr`, at arguments in `dom`.
    `sp d` is the stack pointer at a call from a function at the depth `d` (one value for each depth: for a
    program whose frames differ in size, take one run, with the stack pointers of that run). At a depth where
    `sp d` leaves no room, `sp d = 0` for example, nothing is asked. Without the
    premise on the stack this is false for a kernel that uses the stack (`total_without_room_false`,
    `PureVeirTest/Prim/StubKernels.lean`). -/
def KernelTotal (S : StubSig) (k : String) (dom : StubArgs S.args → Prop) (sp : Nat → Nat) (fr : KFrame)
    (E : CallOracle) : Prop :=
  ∀ m, HeapInv m → NLA m → StackRoom (sp m.depth) fr m → ∀ dst x vs, dom x → S.KernelPre m dst x vs →
    ∃ r, E (sym k) (S.dstArg dst ++ vs).toArray m = .ok r

/-- The bytes that the stub allocates at most: each object, a guard byte and the alignment to 16. -/
def need (S : StubSig) : Nat :=
  (if S.res.isArr then arrBytes S.res.len + 16 else 0) +
  (if S.buffered = true then 8 * S.bufLen + 16 else 0)

/-- The emitter gives the scalar fields of the structures of the signature the width of a word. -/
def Widths (S : StubSig) (R : RtCtx) : Prop :=
  ∀ nm n, (WTy.arr nm n ∈ S.args ∨ S.res = .arr nm n) → ∀ k, k < n → R.width nm (8 * k) = 8

end StubSig

/-- The heap has room for `k` more bytes. -/
def Room (m : MemoryState) (k : Nat) : Prop :=
  m.nextBase + k ≤ 2 ^ 64 ∧ m.nextBase + k ≤ m.heapLimit

/-- **Room for a stub**: `k` more bytes on the heap, room for the call of the kernel, and the next `k` bytes of
    the heap do not meet the regions of the call. -/
structure Space (sp : Nat) (fr : KFrame) (m : MemoryState) (k : Nat) : Prop where
  heap : Room m k
  stack : StackRoom sp fr m
  apart : ∀ r ∈ fr.regions sp, m.nextBase + k ≤ r.1 ∨ r.1 + r.2 ≤ m.nextBase

/-! ## What the stub does -/

/-- The argument `v` of the stub: the word, or an object that holds the array, whatever its count is. -/
def WTy.At (m : MemoryState) : (t : WTy) → t.repr.α → RuntimeValue → Prop
  | .word, w, v => v = argWord (UInt64.toNat w)
  | .count _, w, v => v = argWord (UInt64.toNat w)
  | .arr _ _, ws, v => ∃ a, v = argPtr a ∧ ArrAt m a (Vector.toList ws)

def ArgsAt (m : MemoryState) : (ts : List WTy) → StubArgs ts → List RuntimeValue → Prop
  | [], _, [] => True
  | t :: ts, x, v :: vs => t.At m x.1 v ∧ ArgsAt m ts x.2 vs
  | [], _, _ :: _ => False
  | _ :: _, _, [] => False

namespace StubSig

/-- The index of the buffer: it is allocated after the result. -/
def bufIdx (S : StubSig) (m : MemoryState) : Nat := m.objects.size + if S.res.isArr then 1 else 0

/-- The result `rv` of the stub in the memory `m'` after a call in `m`: the word, or a new object with the
    header and the words. -/
def ResAt (S : StubSig) (m m' : MemoryState) (ws : List UInt64) (y : S.res.repr.α) (rv : RuntimeValue) : Prop :=
  if S.res.isArr then ∃ a, rv = argPtr a ∧ a % 16 = 0 ∧ 65536 ≤ a ∧
      ObjAt m' m.objects.size a (arrBytes S.res.len) ∧ WordAt m' a S.hdr ∧ ArrAt m' a ws
  else S.res.Out m' 0 y rv

/-- **The postcondition of the stub**: the result; every object of `m` and its bytes, counts included, are
    unchanged (`Own`); the only new live objects are the result and, on the route without counts, the
    buffer; with `wipe` this buffer holds zeros. -/
def Post (S : StubSig) (m : MemoryState) (y : S.res.repr.α) (r : MemoryState × Array RuntimeValue) : Prop :=
  Mpn.Cnt.Own m r.1 ((if S.res.isArr then [m.objects.size] else []) ++
    (if S.buffered = true ∧ S.rc = false then [S.bufIdx m] else [])) ∧
  (∃ rv, r.2 = #[rv] ∧ S.ResAt m r.1 (S.res.words y) y rv) ∧
  (S.buffered = true → S.wipe = true → ∃ o : MemoryObject, r.1.objects[S.bufIdx m]? = some o ∧
    o.size = 8 * S.bufLen ∧
    Mpn.WordBytes r.1 o.base.toNat (List.replicate S.bufLen 0))

end StubSig

/-! ## `FlatKernel` and the call without a result -/

/-- A call of a function without a result, as the call of a function whose result is an unspecified word:
    the register of the result holds some value after the call. The depth and the limit of the heap are
    those before the call (`FlatKernel` does not mention them). -/
def regRet (E : CallOracle) : CallOracle := fun s a m =>
  match E s a m with
  | .ok (m', rs) =>
    if rs.size = 0 then .ok ({ m' with depth := m.depth, heapLimit := m.heapLimit }, #[.int 64 .poison])
    else .ok (m', rs)
  | .fail e => .fail e
  | .ub e => .ub e

end PureVeir.Proof.Prim
