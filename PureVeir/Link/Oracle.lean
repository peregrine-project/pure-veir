module

public import PureVeir.Link.Machine
public import PureVeir.Proof.Mpn.Bridge

/-!
# The contract of an external call in VeIR, and the link theorem

* `OracleMeets f c`: the external call `f` meets the contract `c` on VeIR's memories. It may fail.
* `OracleReturns I k c sp f`: `f` returns when the memory leaves room for the call.
* `Linked I k c sp f`: **what is assumed between the machine and VeIR**: the calls of `f` are runs of the linked
  code `k`. It has no assumption on what `k` computes or leaves unchanged.
* `LinkStatement`: the link theorem, as a proposition: `Meets I k c` and `Linked I k c sp f` give `OracleMeets f c`
  and `OracleReturns I k c sp f`, and the memories of the machine and of VeIR agree after a call. The proof is
  `link_holds` in `Link.lean`.

The assumptions, and where they are visible:

| assumption | where |
|---|---|
| byte order | `read64` and `WordsIn`: both little-endian, definitions |
| an address of VeIR is the same address on the machine | `Represents` |
| memory outside of the regions | `Isa.Post.frame` (proved for the code); `storeBack` stores the regions only |
| room on the stack, for the code and the constants | `CallRoom`; without it the call fails (`Linked.call`) |
| the alignment of the stack pointer | `Isa.spOk`, in `CallRoom` |
| the state at the entry | `Starts.start_ok` |
-/

@[expose] public section

namespace PureVeir.Link

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof
open PureVeir.Proof.Mpn (Ext WordsAt storeLimbs argPtr argWord)
open PureVeir.Proof.Mpn.X86 (Represents)

/-! ## The contract on VeIR's memory -/

/-- The argument `w` of the kind `k` as a value of VeIR. -/
def ArgKind.val : ArgKind → Word → RuntimeValue
  | .ptr, w => argPtr w.toNat
  | .len, w => argWord w.toNat
  | .word, w => argWord w.toNat

/-- The arguments of a call. -/
def Contract.vals (c : Contract) (l : List Word) : Array RuntimeValue := (List.zipWith ArgKind.val c.args l).toArray

/-- A live object (heap or stack) holds the words `ws` from the address `a`: little-endian, and every byte is
    initialised. -/
def WordsIn (m : MemoryState) (a : Nat) (ws : List Word) : Prop := WordsAt m a (ws.map BitVec.toNat)

/-- `m'` is `m` but for the bytes in the ranges `out`. -/
structure WritesIn (m m' : MemoryState) (out : List (Nat × Nat)) : Prop where
  objects : m'.objects = m.objects
  globals : m'.globals = m.globals
  heapLimit : m'.heapLimit = m.heapLimit
  depth : m'.depth = m.depth
  bytes : ∀ a, a < 2 ^ 64 → (∀ q ∈ out, ¬ InPlace a q) → m'.byte (UInt64.ofNat a) = m.byte (UInt64.ofNat a)

/-- The value that a call returns. A call has one value also if the kernel has no result (`MOp.call` has no form
    without one); then it is unspecified. -/
def Res.Is : (t : Res) → t.Val → RuntimeValue → Prop
  | .none, _, _ => True
  | .word, w, v => v = argWord w.toNat

/-- **The precondition of a call in VeIR**: each region lies in a live object, the places are as the contract
    requires, and the regions that the kernel reads hold the words `b`. -/
structure OraclePre (c : Contract) (m : MemoryState) (l : List Word) (b : Contents) : Prop where
  inv : HeapInv m
  len : l.length = c.args.length
  live : ∀ r ∈ c.regions, LiveHolds m (Contract.place (.ofList l) r).1 (Contract.place (.ofList l) r).2
  pairs : c.Layout (.ofList l)
  before : c.Before (WordsIn m) (.ofList l) b
  dom : c.dom (.ofList l) b

/-- **The external call `f` meets the contract `c`**: it fails, or it returns one value, changes only the bytes
    of the regions that are written, and has the postcondition. It has no undefined behaviour. -/
def OracleMeets (f : Ext) (c : Contract) : Prop :=
  ∀ m l b, OraclePre c m l b → OkOrFail (f (c.vals l) m) fun r =>
    WritesIn m r.1 (c.out (.ofList l)) ∧ ∃ u d w, r.2 = #[u] ∧ c.res.Is w u ∧
      c.After (WordsIn r.1) (.ofList l) d ∧ c.post (.ofList l) b d w

/-- **Room for a call** of `k` with the stack pointer `sp`: no live object meets the stack of the call, and no
    live object that is not empty meets the code or the constants. (A function symbol is a live object of size 0;
    it can have the address of code.) -/
structure CallRoom (I : Isa) (k : I.Code) (c : Contract) (sp : Nat) (m : MemoryState) : Prop where
  fits : I.Fits k c sp
  clear : ∀ o ∈ m.objects, o.live = true → Apart o.base.toNat o.size (I.stack c sp).1 (I.stack c sp).2
  code : ∀ o ∈ m.objects, o.live = true → o.size ≠ 0 → ∀ q ∈ I.fixed k, Apart o.base.toNat o.size q.1 q.2

/-- **The call returns** when there is room for it. `sp m` is the stack pointer at a call with the memory `m`. It
    is a function of the memory, not of the depth only, so that two call sites at one depth whose frames differ
    in size can have different stack pointers where their memories differ. `StubSig.KernelTotal` has one value
    for each depth: that is the case `sp m = sp' m.depth`. -/
def OracleReturns (I : Isa) (k : I.Code) (c : Contract) (sp : MemoryState → Nat) (f : Ext) : Prop :=
  ∀ m l b, OraclePre c m l b → CallRoom I k c (sp m) m → ∃ r, f (c.vals l) m = .ok r

/-! ## The assumptions between the machine and VeIR -/

/-- The `n` words of the machine memory from the address `a`, as numbers. -/
def readBack (am : Mem) (a n : Nat) : List Nat :=
  (List.range n).map fun i => (read64 am (BitVec.ofNat 64 (a + 8 * i))).toNat

/-- Stores in `m` the words that the machine memory `am` has in the regions `rs`, one region after the other.
    Regions that overlap get the same bytes in each order. -/
def storeBack (am : Mem) (x : Args) : List Region → MemoryState → Interp MemoryState
  | [], m => .ok m
  | r :: rs, m => do
    let m ← storeLimbs m (x r.arg).toNat (readBack am (x r.arg).toNat (r.len x))
    storeBack am x rs m

/-- The states of the machine at the calls.

    * `start m l`: the state when `k` is called in the memory `m` with the arguments `l`.
    * `start_ok`: if there is room for the call, this state is at the entry of `k` with the arguments and the
      stack pointer in their places, and the memory of the machine has the initialised bytes of the live objects
      at their addresses. -/
structure Starts (I : Isa) (k : I.Code) (c : Contract) (sp : MemoryState → Nat) where
  start : MemoryState → List Word → I.State
  start_ok : ∀ m l, l.length = c.args.length → CallRoom I k c (sp m) m →
    I.entry k (start m l) ∧ (∀ i (h : i < l.length), I.arg (start m l) i = l[i]) ∧
      (I.spIn (start m l)).toNat = sp m ∧ Represents m (I.mem (start m l))

/-- **What is assumed between the machine `I` and VeIR**: the calls of `f` are runs of the linked code `k`, from
    the states of `Starts`.

    * `args`: a call that returns had arguments of the kinds of the contract, without poison.
    * `call`: a call that returns had room, is a complete run of `k`, returns the result register, and stores in
      VeIR's memory the words that the run left in the regions that are written.
    * `returns`: a call returns if there is room, a complete run, and a live object for each region that is
      written.
    * `noUB`: a call has no undefined behaviour.

    `Starts.link` (`Exists.lean`) is a call that satisfies all of this, if the machine has the states `start`.

    That the run leaves the other objects unchanged is not assumed: it is `Isa.Post.frame`, and the last part of
    `LinkStatement` states that the two memories agree after the call. -/
structure Linked (I : Isa) (k : I.Code) (c : Contract) (sp : MemoryState → Nat) (f : Ext)
    extends Starts I k c sp where
  args : ∀ a m r, f a m = .ok r → ∃ l, l.length = c.args.length ∧ a = c.vals l
  call : ∀ m l r, l.length = c.args.length → f (c.vals l) m = .ok r →
    CallRoom I k c (sp m) m ∧ ∃ s', I.run k (start m l) s' ∧
      storeBack (I.mem s') (.ofList l) (c.regions.filter (·.access.writes)) m = .ok r.1 ∧
      r.2 = #[argWord (I.res s').toNat]
  returns : ∀ m l, l.length = c.args.length → HeapInv m → CallRoom I k c (sp m) m →
    (∀ q ∈ c.out (.ofList l), LiveHolds m q.1 q.2) → (∃ s', I.run k (start m l) s') → ∃ r, f (c.vals l) m = .ok r
  noUB : ∀ a m e, f a m ≠ .ub e

theorem storeBack_keeps {am : Mem} {x : Args} : ∀ {rs : List Region} {m m' : MemoryState},
    storeBack am x rs m = .ok m' → m'.objects = m.objects ∧ m'.depth = m.depth
  | [], _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | r :: rs, m, m', h => by
    obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨o1, d1⟩ := Mpn.storeLimbs_keeps h1
    obtain ⟨o2, d2⟩ := storeBack_keeps h2
    exact ⟨o2.trans o1, d2.trans d1⟩

/-- **A linked call keeps `NLA` and the depth**, on every argument: the part of `KernelNLA` and of `ExtNLA` for
    one symbol. -/
theorem Linked.nla {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat} {f : Ext}
    (L : Linked I k c sp f)
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue} (h : f a m = .ok r)
    (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  obtain ⟨l, hl, rfl⟩ := L.args a m r h
  obtain ⟨-, s', -, h1, -⟩ := L.call m l r hl h
  obtain ⟨o, d⟩ := storeBack_keeps h1
  exact ⟨hm.of_objects o d, d⟩

/-! ## The link theorem -/

/-- After a call that returns, the memory of the machine has the initialised bytes of the live objects of VeIR's
    memory. So the next call of linked code can start from the memory that this one left. -/
def Agrees {I : Isa} {k : I.Code} {c : Contract} {sp : MemoryState → Nat} {f : Ext}
    (L : Linked I k c sp f) : Prop :=
  ∀ m l b r, OraclePre c m l b → f (c.vals l) m = .ok r →
    ∃ s', I.run k (L.start m l) s' ∧ Represents r.1 (I.mem s')

/-- **The link theorem**, for every instruction set, every contract and every linked code. -/
def LinkStatement : Prop :=
  ∀ (I : Isa) (k : I.Code) (c : Contract) (sp : MemoryState → Nat) (f : Ext) (L : Linked I k c sp f),
    Meets I k c → OracleMeets f c ∧ OracleReturns I k c sp f ∧ Agrees L

end PureVeir.Link
