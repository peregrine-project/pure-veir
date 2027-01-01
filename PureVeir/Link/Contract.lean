module

/-!
# The contract of an external kernel

One form for every kernel and every instruction set. This file imports nothing but Lean core, so that the
CatCrypt compiler and PureVeir use the same file. It has no memory model: `Contract.Before` and
`Contract.After` take the relation "the words `ws` are at the address `a`" as a parameter, and the machine
side (`Machine.lean`) and the VeIR side (`Oracle.lean`) fill it in. So both sides state one contract.

* A word has 64 bits; a region is a sequence of words. `x i` is the argument `i` as a word, for a pointer its
  address (`Args`). Lengths, domain and postcondition are functions of `x`, so they can depend on a length
  that is known at run time only.
* A region is named by the pointer argument that has its address. Two regions can have the same argument: a
  buffer that is written as a whole and of which the kernel reads a first part is two regions.
* `before i` and `after i` are the words of the region `i` before and after the call. A region that the kernel
  does not read has no words before (`[]`): the caller may pass memory without initial values, and no contract
  can depend on them. A region that it does not write has no words after.
* What a call leaves unchanged is not a field: every byte outside of the regions that are written.
-/

@[expose] public section

namespace PureVeir.Link

/-- A machine word. -/
abbrev Word := BitVec 64

/-- The arguments as words, by their position; a pointer by its address. -/
abbrev Args := Nat → Word

/-- The arguments of a list; 0 after its end. -/
def Args.ofList (l : List Word) : Args := fun i => l.getD i 0

/-- The words of each region, by the number of the region. -/
abbrev Contents := Nat → List Word

/-- A pointer to a region, a length (or a count), or a word of data. `len` and `word` differ for constant time
    only: a length is public. -/
inductive ArgKind where
  | ptr
  | len
  | word
  deriving DecidableEq, Repr

inductive Access where
  | read
  | write
  | readWrite
  deriving DecidableEq, Repr

def Access.reads : Access → Bool
  | .read => true
  | .write => false
  | .readWrite => true

def Access.writes : Access → Bool
  | .read => false
  | .write => true
  | .readWrite => true

/-- A region: the position of the argument with its address, its number of words, and its use. A region that
    is `write` can hold anything before the call, and the kernel may assume nothing on it. -/
structure Region where
  arg : Nat
  len : Args → Nat
  access : Access

/-- The byte ranges `[a, a + la)` and `[b, b + lb)` have no common byte. An empty range strictly inside of the
    other one counts as an overlap. -/
def Apart (a la b lb : Nat) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- What a kernel requires of the places of two regions: a relation of the address and the number of bytes of
    the first and of the second. The names below are the usual ones; any other relation can be used. -/
abbrev Overlap := (a la b lb : Nat) → Prop

/-- No common byte. -/
def Overlap.apart : Overlap := Apart

/-- No requirement. -/
def Overlap.any : Overlap := fun _ _ _ _ => True

/-- The same address, or no common byte. -/
def Overlap.same : Overlap := fun a la b lb => a = b ∨ Apart a la b lb

/-- The first region starts at least `k` bytes below the second, or at or after its end: for a kernel that
    writes the first region from low to high while it reads the second. -/
def Overlap.below (k : Nat) : Overlap := fun a _ b lb => a + k ≤ b ∨ b + lb ≤ a

/-- The first region ends at least `k` bytes above the end of the second, or it is below it: for a kernel that
    writes from high to low. -/
def Overlap.above (k : Nat) : Overlap := fun a la b lb => b + lb + k ≤ a + la ∨ a + la ≤ b

/-- What a kernel returns. `none`: the result register holds an unspecified word. -/
inductive Res where
  | none
  | word
  deriving DecidableEq, Repr

/-- The type of the result: a postcondition cannot mention a result that is not specified. -/
def Res.Val : Res → Type
  | .none => Unit
  | .word => Word

/-- The result, from the word in the result register. -/
def Res.of : (t : Res) → Word → t.Val
  | .none, _ => ()
  | .word, w => w

/-- **The contract of a kernel.** -/
structure Contract where
  args : List ArgKind
  regions : List Region
  /-- For `i < j`, the relation of the region `i` to the region `j`. A pair of regions may overlap as far as
      this relation allows; two regions that are only read are no exception. -/
  overlap : Nat → Nat → Overlap
  /-- The bytes of the stack that the callee may use, below its stack pointer at the entry. The return address is
      **not** included: the machine side adds it (`Isa.link`), so one number serves x86-64 and AArch64. The number
      depends on the machine code: for two instruction sets use `{ c with stack := _ }`, or the larger number
      (`Meets.stack_le`). -/
  stack : Nat
  /-- The domain: outside of it nothing is stated on a call. -/
  dom : Args → Contents → Prop
  res : Res
  /-- The arguments, the words before, the words after, the result. -/
  post : Args → Contents → Contents → res.Val → Prop

namespace Contract

/-- Every region has a pointer argument for its address. -/
def Wf (c : Contract) : Prop := ∀ r ∈ c.regions, c.args[r.arg]? = some .ptr

instance (c : Contract) : Decidable c.Wf := inferInstanceAs (Decidable (∀ r ∈ c.regions, _))

/-- The place of a region: its address and its number of bytes. -/
def place (x : Args) (r : Region) : Nat × Nat := ((x r.arg).toNat, 8 * r.len x)

/-- The places of the regions that a call writes. -/
def out (c : Contract) (x : Args) : List (Nat × Nat) := (c.regions.filter (·.access.writes)).map (place x)

/-- The regions end below `2 ^ 64`, and each pair is as `overlap` requires. -/
structure Layout (c : Contract) (x : Args) : Prop where
  fits : ∀ r ∈ c.regions, (place x r).1 + (place x r).2 < 2 ^ 64
  pairs : ∀ i j r q, i < j → c.regions[i]? = some r → c.regions[j]? = some q →
    c.overlap i j (place x r).1 (place x r).2 (place x q).1 (place x q).2

/-- The words `b` of the regions that `sel` selects, if `holds a ws` states that the words `ws` are at the
    address `a`; no words for the others. -/
def View (c : Contract) (sel : Access → Bool) (holds : Nat → List Word → Prop) (x : Args) (b : Contents) : Prop :=
  ∀ i, match c.regions[i]? with
    | some r => if sel r.access then (b i).length = r.len x ∧ holds (x r.arg).toNat (b i) else b i = []
    | none => b i = []

/-- `b` are the words of the regions before the call. -/
abbrev Before (c : Contract) (holds : Nat → List Word → Prop) (x : Args) (b : Contents) : Prop :=
  c.View Access.reads holds x b

/-- `b` are the words of the regions after the call. -/
abbrev After (c : Contract) (holds : Nat → List Word → Prop) (x : Args) (b : Contents) : Prop :=
  c.View Access.writes holds x b

end Contract

/-! ## Constant time: separate and optional -/

/-- **What is public**, besides the addresses, the stack pointer and the arguments of the kind `len`: the
    arguments of the kind `word` with a number in `args`, and the words before the call of the regions with a
    number in `regions`. `ConstantTime` (`Machine.lean`) states that calls with equal public data, stack pointer
    and public state both return or both do not, and have equal traces. -/
structure Public where
  args : Nat → Bool := fun _ => false
  regions : Nat → Bool := fun _ => false

/-- Two calls with equal public data. -/
def Public.Same (p : Public) (c : Contract) (x y : Args) (b d : Contents) : Prop :=
  (∀ i k, c.args[i]? = some k → (k ≠ .word ∨ p.args i = true) → x i = y i) ∧
  ∀ i, p.regions i = true → b i = d i

end PureVeir.Link
