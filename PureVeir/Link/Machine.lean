module

public import PureVeir.Link.Contract

/-!
# Linked code that meets a contract

`Isa`: an instruction set with its calling convention, as far as a contract needs it. `Meets I k c`: the linked
code `k` meets the contract `c` on the machine `I`. The file imports `Contract.lean` only and names no register
and no instruction set; the instances belong to the machine models.

**Byte order.** A contract speaks of words, a machine of bytes. `read64` is the only link between them, and it
is little-endian. This is a definition, not an assumption on `I`: an instance for a machine with another byte
order would have to prove `Meets` for little-endian words. The words of VeIR are little-endian too
(`WordsIn` of `Oracle.lean`).
-/

@[expose] public section

namespace PureVeir.Link

/-- A byte memory. -/
abbrev Mem := Word → BitVec 8

/-- The little-endian word at `a` (`Ascent.AddrMem.read64` of catcrypt-compiler). -/
def read64 (m : Mem) (a : Word) : Word :=
  BitVec.ofNat 64 ((m a).toNat + 2 ^ 8 * (m (a + BitVec.ofNat 64 1)).toNat
    + 2 ^ 16 * (m (a + BitVec.ofNat 64 2)).toNat + 2 ^ 24 * (m (a + BitVec.ofNat 64 3)).toNat
    + 2 ^ 32 * (m (a + BitVec.ofNat 64 4)).toNat + 2 ^ 40 * (m (a + BitVec.ofNat 64 5)).toNat
    + 2 ^ 48 * (m (a + BitVec.ofNat 64 6)).toNat + 2 ^ 56 * (m (a + BitVec.ofNat 64 7)).toNat)

/-- The words `ws` are at the address `a`. -/
def Mem.Holds (m : Mem) (a : Nat) (ws : List Word) : Prop :=
  ∀ k (h : k < ws.length), read64 m (BitVec.ofNat 64 (a + 8 * k)) = ws[k]

/-- **An instruction set with its calling convention.** "The caller's stack pointer" is the stack pointer before
    the call instruction and after the return: if the call instruction pushes the return address, the register
    has another value in the first state of the callee, and `spIn` accounts for it. -/
structure Isa where
  State : Type
  /-- The linked code of a symbol: its bytes, their address, and its entry point. -/
  Code : Type
  /-- The state is one in which the caller has just transferred control to `k`: the program counter is at the
      entry point, the return address is in its place, the code and its constants are in the memory, and what
      the convention requires of flags and modes holds. -/
  entry : Code → State → Prop
  /-- A complete run of `k`: from a state with `entry k` to the state after the return to the caller.

      * A run may contain calls and returns inside of the kernel; the code of the inner functions belongs to `k`.
        The instance recognises the outer return by the return address **and** the stack pointer.
      * The machine should be deterministic, or keep its unspecified values (undefined flags, for example) in the
        state: a branch that faults or hangs has no complete run, so `Meets` does not see it if another run from
        the same state returns. For a deterministic machine see `Meets.of_det`.
      * The decoder of the instructions is a parameter of the instance. -/
  run : Code → State → State → Prop
  mem : State → Mem
  /-- The argument `i` in a state with `entry`: in a register, or on the stack. -/
  arg : State → Nat → Word
  /-- The bytes from the caller's stack pointer upwards that hold the arguments of a function with `n`
      arguments; 0 if all are in registers. The callee may change them. -/
  opnds : Nat → Nat
  /-- The result register after the return. -/
  res : State → Word
  /-- The caller's stack pointer, from a state with `entry`. -/
  spIn : State → Word
  /-- The stack pointer after the return. -/
  spOut : State → Word
  /-- What the convention requires of a stack pointer at a call: its alignment. -/
  spOk : Nat → Prop
  /-- The number of bytes that the call instruction writes below the caller's stack pointer, for the return
      address: 8 on x86-64, 0 on AArch64 (the address is in a register). -/
  link : Nat
  /-- The registers and modes that a callee preserves, but for the stack pointer. **The instance has to name all
      of them**: nothing here can check that the list is complete, and an instance that omits one accepts a
      kernel that breaks the caller.

      * x86-64 System V: `rbx`, `rbp`, `r12` to `r15`; the direction flag DF (clear at return); the control bits
        of MXCSR and the x87 control word.
      * AArch64 AAPCS64: `x19` to `x28` (and the frame pointer `x29`); the low halves (64 bits) of `v8` to `v15`;
        FPCR; `x18` where the platform reserves it. -/
  saved : State → List Word
  /-- The places of the code and of its constants, as address and number of bytes. No data region and no stack
      may meet them. -/
  fixed : Code → List (Nat × Nat)

variable (I : Isa)

/-- The bytes of the stack that a call may change, with the caller's stack pointer `sp`: the bytes of the
    callee, the return address if the call instruction writes it, and the arguments on the stack. -/
def Isa.stack (c : Contract) (sp : Nat) : Nat × Nat :=
  (sp - (c.stack + I.link), c.stack + I.link + I.opnds c.args.length)

/-- The stack pointer leaves room for a call: it is as the convention requires, the stack of the call lies in
    the address space, and it does not meet the code and the constants. -/
structure Isa.Fits (k : I.Code) (c : Contract) (sp : Nat) : Prop where
  ok : I.spOk sp
  lt : sp < 2 ^ 64
  low : c.stack + I.link ≤ sp
  high : sp + I.opnds c.args.length ≤ 2 ^ 64
  fixed : ∀ q ∈ I.fixed k, q.1 + q.2 ≤ 2 ^ 64 ∧ Apart q.1 q.2 (I.stack c sp).1 (I.stack c sp).2

/-- **The precondition of a call** in the state `s` with the arguments `l` and the words `b` in the regions. -/
structure Isa.Pre (k : I.Code) (c : Contract) (s : I.State) (l : List Word) (b : Contents) : Prop where
  entry : I.entry k s
  len : l.length = c.args.length
  args : ∀ i (h : i < l.length), I.arg s i = l[i]
  fits : I.Fits k c (I.spIn s).toNat
  layout : c.Layout (.ofList l)
  /-- No region meets the stack of the call, an empty one included. -/
  clear : ∀ r ∈ c.regions, Apart (Contract.place (.ofList l) r).1 (Contract.place (.ofList l) r).2
    (I.stack c (I.spIn s).toNat).1 (I.stack c (I.spIn s).toNat).2
  /-- A region that is not empty does not meet the code and the constants. -/
  code : ∀ r ∈ c.regions, (Contract.place (.ofList l) r).2 ≠ 0 → ∀ q ∈ I.fixed k,
    Apart (Contract.place (.ofList l) r).1 (Contract.place (.ofList l) r).2 q.1 q.2
  before : c.Before (I.mem s).Holds (.ofList l) b
  dom : c.dom (.ofList l) b

/-- `n` is an address in the range `q`. -/
def InPlace (n : Nat) (q : Nat × Nat) : Prop := q.1 ≤ n ∧ n < q.1 + q.2

/-- **The postcondition** of a run from `s` to `s'`: the stack pointer and the registers of the caller are as
    before; no byte has changed but in the regions that are written and in the stack of the call; the contract's
    postcondition holds for the words after and for the result. -/
structure Isa.Post (c : Contract) (s : I.State) (l : List Word) (b : Contents) (s' : I.State) : Prop where
  sp : I.spOut s' = I.spIn s
  saved : I.saved s' = I.saved s
  frame : ∀ a : Word, (∀ q ∈ c.out (.ofList l), ¬ InPlace a.toNat q) → ¬ InPlace a.toNat (I.stack c (I.spIn s).toNat) →
    I.mem s' a = I.mem s a
  words : ∃ d, c.After (I.mem s').Holds (.ofList l) d ∧ c.post (.ofList l) b d (c.res.of (I.res s'))

/-- **The linked code `k` meets the contract `c`**: from every state with the precondition there is a complete
    run, and every complete run ends with the postcondition. For a machine with one run from each state the
    second part for the run that exists is enough (`Meets.of_det`). -/
def Meets (k : I.Code) (c : Contract) : Prop :=
  ∀ s l b, I.Pre k c s l b → (∃ s', I.run k s s') ∧ ∀ s', I.run k s s' → I.Post c s l b s'

variable {I}

theorem Meets.of_det {k : I.Code} {c : Contract} (det : ∀ s s₁ s₂, I.run k s s₁ → I.run k s s₂ → s₁ = s₂)
    (h : ∀ s l b, I.Pre k c s l b → ∃ s', I.run k s s' ∧ I.Post c s l b s') : Meets I k c := fun s l b hp =>
  have ⟨s', h1, h2⟩ := h s l b hp
  ⟨⟨s', h1⟩, fun s₂ h3 => det s s' s₂ h1 h3 ▸ h2⟩

/-- More stack than the code needs is no error: one contract with the largest stack serves several machines. -/
theorem Meets.stack_le {k : I.Code} {c : Contract} {n : Nat} (hn : c.stack ≤ n) (h : Meets I k c) :
    Meets I k { c with stack := n } := by
  have sub : ∀ {sp : Nat}, n + I.link ≤ sp → ∀ {a la : Nat},
      Apart a la (sp - (n + I.link)) (n + I.link + I.opnds c.args.length) →
      Apart a la (sp - (c.stack + I.link)) (c.stack + I.link + I.opnds c.args.length) := by
    intro sp h1 a la h2; unfold Apart at *; omega
  intro s l b hp
  have hlow : n + I.link ≤ (I.spIn s).toNat := hp.fits.low
  obtain ⟨h1, h2⟩ := h s l b
    { entry := hp.entry, len := hp.len, args := hp.args, layout := ⟨hp.layout.fits, hp.layout.pairs⟩
      before := hp.before, dom := hp.dom
      fits := ⟨hp.fits.ok, hp.fits.lt, Nat.le_trans (Nat.add_le_add_right hn _) hlow, hp.fits.high, fun q hq =>
        ⟨(hp.fits.fixed q hq).1, sub hlow (hp.fits.fixed q hq).2⟩⟩
      clear := fun r hr => sub hlow (hp.clear r hr)
      code := hp.code }
  refine ⟨h1, fun s' hs => ?_⟩
  have h3 := h2 s' hs
  refine ⟨h3.sp, h3.saved, fun a ha hs => h3.frame a ha fun hi => hs ?_, h3.words⟩
  simp only [InPlace, Isa.stack] at hi ⊢
  omega

/-! ## Constant time: separate and optional -/

/-- What an observer sees of a run: `trace k s s' t` if the run of `k` from `s` to `s'` has the observations
    `t`. The instance decides what is observed (program counters, addresses). -/
structure Leakage (I : Isa) where
  Obs : Type
  trace : I.Code → I.State → I.State → List Obs → Prop
  /-- Every complete run has a trace, and only complete runs have one. -/
  total : ∀ k s s', I.run k s s' ↔ ∃ t, trace k s s' t
  /-- **The public part of two states at the entry** that a trace may show and that no argument and no region
      describes: the return address, the modes of the processor. The instance names it. A relation that compares
      secrets makes `ConstantTime` say less, and a relation that never holds makes it say nothing.

      For the modes that decide the timing, equal values are not enough. The instance names the timing regime and
      asks that it is **on** in **both** states: DOITM on x86-64, PSTATE.DIT on AArch64. -/
  pub : I.State → I.State → Prop

/-- **Constant time**: two calls in the domain with the same stack pointer, the same public state and equal
    public data both return or both do not, and have the same traces. The addresses of the regions are
    arguments of the kind `ptr`, so they are public.

    The first part is needed because only complete runs have traces: without it a kernel that returns for one
    value of a secret only is constant time. For a kernel that meets its contract it holds always
    (`ConstantTime.of_meets`).

    **It says something on a kernel only together with `Meets`**: code that never returns satisfies it, whatever
    it shows before, because it has no trace. State a result as `Meets I k c ∧ ConstantTime L k c p`. -/
def ConstantTime (L : Leakage I) (k : I.Code) (c : Contract) (p : Public) : Prop :=
  ∀ s₁ s₂ l₁ l₂ b₁ b₂, I.Pre k c s₁ l₁ b₁ → I.Pre k c s₂ l₂ b₂ → I.spIn s₁ = I.spIn s₂ → L.pub s₁ s₂ →
    p.Same c (.ofList l₁) (.ofList l₂) b₁ b₂ →
    ((∃ s₁', I.run k s₁ s₁') ↔ ∃ s₂', I.run k s₂ s₂') ∧
    ∀ s₁' s₂' t₁ t₂, L.trace k s₁ s₁' t₁ → L.trace k s₂ s₂' t₂ → t₁ = t₂

/-- For a kernel that meets its contract, equal traces are all that constant time asks. -/
theorem ConstantTime.of_meets {L : Leakage I} {k : I.Code} {c : Contract} {p : Public} (h : Meets I k c)
    (ht : ∀ s₁ s₂ l₁ l₂ b₁ b₂, I.Pre k c s₁ l₁ b₁ → I.Pre k c s₂ l₂ b₂ → I.spIn s₁ = I.spIn s₂ → L.pub s₁ s₂ →
      p.Same c (.ofList l₁) (.ofList l₂) b₁ b₂ →
      ∀ s₁' s₂' t₁ t₂, L.trace k s₁ s₁' t₁ → L.trace k s₂ s₂' t₂ → t₁ = t₂) : ConstantTime L k c p :=
  fun s₁ s₂ l₁ l₂ b₁ b₂ h1 h2 hs hp hd =>
    ⟨⟨fun _ => (h s₂ l₂ b₂ h2).1, fun _ => (h s₁ l₁ b₁ h1).1⟩, ht s₁ s₂ l₁ l₂ b₁ b₂ h1 h2 hs hp hd⟩

end PureVeir.Link
