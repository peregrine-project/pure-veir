module

public import PureVeir.Proof.Mpn.Runtime
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# From the byte theorems of the mpn kernels to effects on VeIR's memory

The byte theorems speak of a machine with registers and a byte memory; `Kernels.lean` speaks of
VeIR's memory. This file connects them.

* **Section 1** repeats definitions of catcrypt-compiler, word for word up to names (`read64`, `ix`,
  `at'`, `wordsOf`, `bignumVal`, `ArgLayout`, `MulLayout`, `CmpSep`, `ShSep`, …). This checkout does
  not import that repository.
* `Machine σ`: registers, memory, and the runs of each linked symbol. `KernelBytes X`: the eight byte
  theorems for the machine `X`, as catcrypt-compiler states them, and that a run is determined by its
  first state. **It is a hypothesis here**; its fields are the statements of the named theorems.
* `KernelLink X K`: **what is assumed between the machine and VeIR**, in one structure: the state at a
  call, the address map (the identity), and the effect of a returning call.
* `KernelLink.runs`, `KernelLink.nla`: the kernels of `K` meet `KernelRuns` and `KernelNLA`, the
  premises of the runtime.
* `KernelLink.add_sound`, … (all eight kernels, `mpn_cmp_ct` too): the content of the byte theorem on
  VeIR's memory; after a call the machine's memory represents VeIR's memory again.
* `KernelLink.not_models`: `KernelModels K` is false for every linked `K`. It asks for a result on
  every memory, and a memory may leave no room for the stack frame.
* `LinkOracle.lean`: an oracle with `KernelLink`, that returns whenever the memory leaves room.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.X86

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-! ## 1. Definitions of catcrypt-compiler -/

/-- `Ascent.AddrMem.AMem`. -/
abbrev AMem := BitVec 64 → BitVec 8

/-- `Ascent.AddrMem.read64`. -/
def read64 (m : AMem) (a : BitVec 64) : BitVec 64 :=
  BitVec.ofNat 64 ((m a).toNat + 2 ^ 8 * (m (a + BitVec.ofNat 64 1)).toNat
    + 2 ^ 16 * (m (a + BitVec.ofNat 64 2)).toNat + 2 ^ 24 * (m (a + BitVec.ofNat 64 3)).toNat
    + 2 ^ 32 * (m (a + BitVec.ofNat 64 4)).toNat + 2 ^ 40 * (m (a + BitVec.ofNat 64 5)).toNat
    + 2 ^ 48 * (m (a + BitVec.ofNat 64 6)).toNat + 2 ^ 56 * (m (a + BitVec.ofNat 64 7)).toNat)

/-- `Ascent.AddrMem.InRange8`. -/
def InRange8 (a x : BitVec 64) : Prop := (x - a).toNat < 8

/-- `Ascent.AddrMem.Disjoint8`. -/
def Disjoint8 (a b : BitVec 64) : Prop := 8 ≤ (b - a).toNat ∧ 8 ≤ (a - b).toNat

/-- `X86Backend.MpnMulTrip.ix`. -/
def ix (b x : BitVec 64) : BitVec 64 := b + BitVec.ofInt 64 ((8 * x.toNat : Nat) : Int)

/-- `X86Backend.MpnMulTrip.at'`. -/
def at' (b : BitVec 64) (o : Int) : BitVec 64 := b + BitVec.ofInt 64 o

/-- `X86Backend.MpnMulBytesValue.wordsOf`. -/
def wordsOf (m : AMem) (p : BitVec 64) : Nat → BitVec 64 :=
  fun j => read64 m (ix p (BitVec.ofNat 64 j))

/-- `MultiLimbKernel.bignumVal`. -/
def bignumVal : List (BitVec 64) → Nat
  | [] => 0
  | l :: ls => l.toNat + 2 ^ 64 * bignumVal ls

/-- `X86Backend.MpnCmpFrontEmit.cmpSign`. -/
def cmpSign (m n : Nat) : BitVec 64 :=
  if m < n then -1 else if n < m then 1 else 0

/-- `X86Backend.MpnMulBytesValue.calleeSavedL`. -/
abbrev calleeSavedL : List String := ["%rbx", "%rbp", "%r12", "%r13", "%r14", "%r15"]

/-- The `F` bytes of a frame from `SP + lo`. `InFrB` of `MpnAddBytesValue` is `(-16, 80)`, of
    `MpnSubBytesValue` `(-16, 96)`, of `MpnMulBytesValue` `(-24, 152)`. -/
def InFrB (lo : Int) (F : Nat) (SP x : BitVec 64) : Prop := (x - at' SP lo).toNat < F

/-- `InOutB` of the three modules: the bytes of the first `n` words of `rp`. -/
def InOutB (RP : BitVec 64) (n : Nat) (x : BitVec 64) : Prop :=
  ∃ j, j < n ∧ InRange8 (ix RP (BitVec.ofNat 64 j)) x

/-- `Keeps` of the three modules: no byte outside the frame and the result is written. -/
def Keeps (lo : Int) (F : Nat) (SP RP : BitVec 64) (n : Nat) (m m' : AMem) : Prop :=
  ∀ x, ¬ InFrB lo F SP x → ¬ InOutB RP n x → m' x = m x

/-- `X86Backend.MpnAddSubBytesCorrect.ArgLayout`. -/
structure ArgLayout (F : Nat) (E RP AP BP : BitVec 64) (n : Nat) : Prop where
  rpFit : RP.toNat + 8 * n < 2 ^ 64
  apFit : AP.toNat + 8 * n < 2 ^ 64
  bpFit : BP.toNat + 8 * n < 2 ^ 64
  frFit : F ≤ E.toNat
  rpAp : RP.toNat ≤ AP.toNat ∨ AP.toNat + 8 * n ≤ RP.toNat
  rpBp : RP.toNat ≤ BP.toNat ∨ BP.toNat + 8 * n ≤ RP.toNat
  rpFr : RP.toNat + 8 * n ≤ E.toNat - F ∨ E.toNat ≤ RP.toNat
  apFr : AP.toNat + 8 * n ≤ E.toNat - F ∨ E.toNat ≤ AP.toNat
  bpFr : BP.toNat + 8 * n ≤ E.toNat - F ∨ E.toNat ≤ BP.toNat

/-- `X86Backend.MpnMulBytesCorrect.MulLayout`. -/
structure MulLayout (E RP UP VP : BitVec 64) (un vn : Nat) : Prop where
  rpFit : RP.toNat + 8 * (un + vn + 1) < 2 ^ 64
  upFit : UP.toNat + 8 * un < 2 ^ 64
  vpFit : VP.toNat + 8 * vn < 2 ^ 64
  frFit : 152 ≤ E.toNat
  rpUp : RP.toNat + 8 * (un + vn + 1) ≤ UP.toNat ∨ UP.toNat + 8 * un ≤ RP.toNat
  rpVp : RP.toNat + 8 * (un + vn + 1) ≤ VP.toNat ∨ VP.toNat + 8 * vn ≤ RP.toNat
  rpFr : RP.toNat + 8 * (un + vn + 1) ≤ E.toNat - 152 ∨ E.toNat ≤ RP.toNat
  upFr : UP.toNat + 8 * un ≤ E.toNat - 152 ∨ E.toNat ≤ UP.toNat
  vpFr : VP.toNat + 8 * vn ≤ E.toNat - 152 ∨ E.toNat ≤ VP.toNat

/-- `X86Backend.MpnAddBytesValue.addOffs`. -/
def addOffs : List Int := [-16, -8, 0, 8, 16, 24, 32, 40, 48, 56]

/-- `X86Backend.MpnCmpBytesDirect.cmpOffs`. -/
def cmpOffs : List Int := [-16, -8, 0, 8, 16, 24, 32, 40, 48, 56, 64, 72]

/-- `X86Backend.MpnCmpBytesDirect.CmpSep`. -/
structure CmpSep (SP RP AP BP : BitVec 64) (n : Nat) : Prop where
  rs : ∀ o ∈ cmpOffs, Disjoint8 (ix RP (BitVec.ofNat 64 0)) (at' SP o)
  ra : ∀ j, j < n → Disjoint8 (ix RP (BitVec.ofNat 64 0)) (ix AP (BitVec.ofNat 64 j))
  rb : ∀ j, j < n → Disjoint8 (ix RP (BitVec.ofNat 64 0)) (ix BP (BitVec.ofNat 64 j))
  as : ∀ j, j < n → ∀ o ∈ cmpOffs, Disjoint8 (ix AP (BitVec.ofNat 64 j)) (at' SP o)
  bs : ∀ j, j < n → ∀ o ∈ cmpOffs, Disjoint8 (ix BP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n < 2 ^ 64
  fr : ∀ o ∈ cmpOffs, ∀ x, InRange8 (at' SP o) x → InFrB (-16) 96 SP x

/-- `X86Backend.MpnShiftBytesDirect.ShSep`. -/
structure ShSep (SP RP UP : BitVec 64) (n : Nat) : Prop where
  rr : ∀ i j, i ≤ n → j ≤ n → i ≠ j →
    Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix RP (BitVec.ofNat 64 j))
  rs : ∀ i, i ≤ n → ∀ o ∈ addOffs, Disjoint8 (ix RP (BitVec.ofNat 64 i)) (at' SP o)
  ru : ∀ i j, i ≤ j → j < n → Disjoint8 (ix RP (BitVec.ofNat 64 i)) (ix UP (BitVec.ofNat 64 j))
  us : ∀ j, j < n → ∀ o ∈ addOffs, Disjoint8 (ix UP (BitVec.ofNat 64 j)) (at' SP o)
  bound : n + 1 < 2 ^ 64
  fr : ∀ o ∈ addOffs, ∀ x, InRange8 (at' SP o) x → InFrB (-16) 80 SP x

/-! ## 2. The byte theorems, as a hypothesis on a machine -/

/-- A machine: the registers and the memory of a state, and the complete runs of the code at a
    symbol. For catcrypt-compiler: `σ = AState` and `run n = Halts aMachine prog 0` for the program
    `prog` that the bytes of the kernel `n` decode to. -/
structure Machine (σ : Type) where
  regs : σ → String → BitVec 64
  mem : σ → AMem
  run : String → σ → σ → Prop

variable {σ : Type}

/-- The last three conjuncts of every byte theorem: `%rsp` and the callee-saved registers restored,
    and no byte written outside the frame (base `%rsp + D`) and the `n` words of `rp`. -/
def Restores (X : Machine σ) (D lo : Int) (F n : Nat) (s s' : σ) : Prop :=
  X.regs s' "%rsp" = X.regs s "%rsp" ∧ (∀ R ∈ calleeSavedL, X.regs s' R = X.regs s R) ∧
    Keeps lo F (at' (X.regs s "%rsp") D) (X.regs s "%rdi") n (X.mem s) (X.mem s')

/-- The byte theorem of a bitwise kernel: `mpn_and_n_direct_correct`, `mpn_ior_n_direct_correct`,
    `mpn_xor_n_direct_correct` (`MpnBinBytesDirect`) with `addSep_of_layout`. -/
def BitBytes (X : Machine σ) (name : String) (f : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
    ArgLayout 80 (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
    ∃ s', X.run name s s' ∧
      (∀ j, j < n → wordsOf (X.mem s') (X.regs s "%rdi") j =
        f (wordsOf (X.mem s) (X.regs s "%rsi") j) (wordsOf (X.mem s) (X.regs s "%rdx") j)) ∧
      Restores X (-64) (-16) 80 n s s'

/-- **The byte theorems of the eight kernels**, for the machine `X`. Each field is the last conjunct
    of the theorem named in its comment. `det` holds for catcrypt-compiler's `Halts` because its
    `step` is a function; that repository does not state it. -/
structure KernelBytes (X : Machine σ) : Prop where
  det : ∀ n s s₁ s₂, X.run n s s₁ → X.run n s s₂ → s₁ = s₂
  /-- `MpnAddSubBytesCorrect.mpn_add_n_correct` -/
  add : ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
    ArgLayout 80 (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
    ∃ s', X.run addName s s' ∧
      bignumVal ((List.range n).map (wordsOf (X.mem s') (X.regs s "%rdi")))
          + (X.regs s' "%rax").toNat * (2 ^ 64) ^ n
        = bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi")))
          + bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rdx"))) ∧
      (X.regs s' "%rax").toNat ≤ 1 ∧ Restores X (-64) (-16) 80 n s s'
  /-- `MpnAddSubBytesCorrect.mpn_sub_n_correct` -/
  sub : ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
    ArgLayout 96 (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
    ∃ s', X.run subName s s' ∧
      bignumVal ((List.range n).map (wordsOf (X.mem s') (X.regs s "%rdi")))
          + bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rdx")))
        = bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi")))
          + (X.regs s' "%rax").toNat * (2 ^ 64) ^ n ∧
      (X.regs s' "%rax").toNat ≤ 1 ∧ Restores X (-80) (-16) 96 n s s'
  /-- `MpnMulBytesCorrect.mpn_mul_basecase_rt_correct` -/
  mul : ∀ (s : σ) (un vn : Nat), X.regs s "%rcx" = BitVec.ofNat 64 un →
    X.regs s "%r8" = BitVec.ofNat 64 vn →
    MulLayout (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") un vn →
    (∀ i, i ≤ un + vn → wordsOf (X.mem s) (X.regs s "%rdi") i = 0) →
    ∃ s', X.run mulName s s' ∧
      bignumVal ((List.range (un + vn)).map (wordsOf (X.mem s') (X.regs s "%rdi")))
        = bignumVal ((List.range un).map (wordsOf (X.mem s) (X.regs s "%rsi")))
          * bignumVal ((List.range vn).map (wordsOf (X.mem s) (X.regs s "%rdx"))) ∧
      wordsOf (X.mem s') (X.regs s "%rdi") (un + vn) = 0 ∧
      Restores X (-128) (-24) 152 (un + vn + 1) s s'
  /-- `MpnCmpBytesDirect.mpn_cmp_ct_direct_correct` -/
  cmp : ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
    wordsOf (X.mem s) (X.regs s "%rdi") 0 = 0 →
    CmpSep (at' (X.regs s "%rsp") (-80)) (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
    ∃ s', X.run cmpName s s' ∧
      wordsOf (X.mem s') (X.regs s "%rdi") 0
        = cmpSign (bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi"))))
            (bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rdx")))) ∧
      Restores X (-80) (-16) 96 1 s s'
  and : BitBytes X andName (· &&& ·)
  ior : BitBytes X iorName (· ||| ·)
  xor : BitBytes X xorName (· ^^^ ·)
  /-- `MpnShiftBytesDirect.mpn_shift_rt_direct_correct` -/
  shift : ∀ (s : σ) (n : Nat), X.regs s "%rdx" = BitVec.ofNat 64 n →
    0 < (X.regs s "%rcx").toNat ∧ (X.regs s "%rcx").toNat < 64 →
    (wordsOf (X.mem s) (X.regs s "%rdi") 0).toNat < 2 ^ (X.regs s "%rcx").toNat →
    ShSep (at' (X.regs s "%rsp") (-64)) (X.regs s "%rdi") (X.regs s "%rsi") n →
    ∃ s', X.run shiftName s s' ∧
      bignumVal ((List.range (n + 1)).map (wordsOf (X.mem s') (X.regs s "%rdi")))
        = bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi")))
            * 2 ^ (X.regs s "%rcx").toNat + (wordsOf (X.mem s) (X.regs s "%rdi") 0).toNat ∧
      Restores X (-64) (-16) 80 (n + 1) s s'

/-! ## 3. The assumptions between the machine and VeIR -/

/-- The integer argument registers of the System V convention that the kernels use. -/
def argRegs : List String := ["%rdi", "%rsi", "%rdx", "%rcx", "%r8"]

/-- An argument as a register word: an address by its number (the address map is the identity). -/
def argVal : RuntimeValue → Option (BitVec 64)
  | .addr (.val p) => some (BitVec.ofNat 64 p.address.toNat)
  | .int 64 (.val b) => some b
  | _ => none

def argVals (a : Array RuntimeValue) : Option (List (BitVec 64)) := a.toList.mapM argVal

/-- The number of words a kernel writes at its first argument, from its arguments. -/
def outWords (n : String) (ws : List (BitVec 64)) : Nat :=
  if n = mulName then (ws.getD 3 0).toNat + (ws.getD 4 0).toNat + 1
  else if n = shiftName then (ws.getD 2 0).toNat + 1
  else if n = cmpName then 1
  else (ws.getD 3 0).toNat

/-- The `152` bytes below the stack pointer `E` (the largest frame of a kernel) are outside every
    live object. -/
def Room (E : BitVec 64) (m : MemoryState) : Prop :=
  152 ≤ E.toNat ∧ ∀ o ∈ m.objects, o.live = true →
    o.base.toNat + o.size ≤ E.toNat - 152 ∨ E.toNat ≤ o.base.toNat

/-- The machine memory `am` holds the initialised bytes of the live objects of `m`, each at its own
    address. -/
def Represents (m : MemoryState) (am : AMem) : Prop :=
  ∀ a, LiveHolds m a 1 → (m.byte (UInt64.ofNat a)).poison = 0 →
    am (BitVec.ofNat 64 a) = (m.byte (UInt64.ofNat a)).value.toBitVec

/-- The result words, read from the machine memory `am`. -/
def outList (am : AMem) (p : BitVec 64) (k : Nat) : List Nat :=
  (List.range k).map fun i => (wordsOf am p i).toNat

/-- **What is assumed between the x86 machine and VeIR**: the calls of the kernels in `K` are runs of
    the linked code.

    * `entry m ws`: the machine state in which a kernel starts when it is called in the VeIR memory
      `m` with the argument words `ws`.
    * `args` (calling convention): the arguments are in the registers `argRegs`, in order.
    * `mem` (address map): the machine memory holds the live objects of `m` at their VeIR addresses,
      if they leave room for the frame.
    * `call` (linking): a call that returns had word arguments and room for the frame, is a run of
      the code at the symbol, returns `%rax`, and stores in VeIR's memory the words that the run left
      in the result array.
    * `noUB`: a call has no undefined behaviour.

    A call may fail. That the machine leaves the other objects unchanged is not assumed: it follows
    from the byte theorems (`add_sound`, …). -/
structure KernelLink (X : Machine σ) (K : CallOracle) where
  entry : MemoryState → List (BitVec 64) → σ
  args : ∀ (m : MemoryState) (ws : List (BitVec 64)) (i : Nat) (r : String) (w : BitVec 64),
    argRegs[i]? = some r → ws[i]? = some w → X.regs (entry m ws) r = w
  mem : ∀ m ws, Room (X.regs (entry m ws) "%rsp") m → Represents m (X.mem (entry m ws))
  call : ∀ n ∈ kernelNames, ∀ a m r, K (sym n) a m = .ok r →
    ∃ ws s', argVals a = some ws ∧ Room (X.regs (entry m ws) "%rsp") m ∧ X.run n (entry m ws) s' ∧
      storeRet m (ws.getD 0 0).toNat (outList (X.mem s') (ws.getD 0 0) (outWords n ws))
        (.int 64 (.val (X.regs s' "%rax"))) = .ok r
  noUB : ∀ n ∈ kernelNames, ∀ a m e, K (sym n) a m ≠ .ub e

/-! ## 4. Addresses and words -/

theorem ix_ofNat (a i : Nat) (hi : i < 2 ^ 64) :
    ix (BitVec.ofNat 64 a) (BitVec.ofNat 64 i) = BitVec.ofNat 64 (a + 8 * i) := by
  simp only [ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.ofInt_natCast, BitVec.ofNat_add]

theorem toNat_ix (B : BitVec 64) (i : Nat) (h : B.toNat + 8 * i < 2 ^ 64) :
    (ix B (BitVec.ofNat 64 i)).toNat = B.toNat + 8 * i := by
  have hi : i < 2 ^ 64 := by omega
  simp only [ix, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi, BitVec.ofInt_natCast, BitVec.toNat_add]
  omega

theorem toNat_at' (p : BitVec 64) (o : Int) (h0 : 0 ≤ (p.toNat : Int) + o)
    (h1 : (p.toNat : Int) + o < 2 ^ 64) : ((at' p o).toNat : Int) = p.toNat + o := by
  have hp := p.isLt
  simp only [at', BitVec.toNat_add, BitVec.toNat_ofInt]
  omega

theorem disj_of_toNat (a b : BitVec 64) (ha : a.toNat + 8 ≤ 2 ^ 64) (hb : b.toNat + 8 ≤ 2 ^ 64)
    (h : a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) : Disjoint8 a b := by
  simp only [Disjoint8, BitVec.toNat_sub, Nat.reducePow] at ha hb ⊢
  omega

theorem read64_of_bytes {am : AMem} {a w : Nat} (hw : w < 2 ^ 64)
    (h : ∀ j, j < 8 → am (BitVec.ofNat 64 (a + j)) = BitVec.ofNat 8 (w / 2 ^ (8 * j))) :
    read64 am (BitVec.ofNat 64 a) = BitVec.ofNat 64 w := by
  have h0 := h 0 (by decide)
  rw [Nat.add_zero] at h0
  simp only [read64, ← BitVec.ofNat_add, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, Nat.reduceMul, Nat.reducePow, Nat.div_one]
  omega

theorem byte_of_read64 (am : AMem) (a j : Nat) (hj : j < 8) :
    BitVec.ofNat 8 ((read64 am (BitVec.ofNat 64 a)).toNat / 2 ^ (8 * j)) =
      am (BitVec.ofNat 64 (a + j)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [read64, ← BitVec.ofNat_add, BitVec.toNat_ofNat]
  have b0 := (am (BitVec.ofNat 64 a)).isLt
  have b1 := (am (BitVec.ofNat 64 (a + 1))).isLt
  have b2 := (am (BitVec.ofNat 64 (a + 2))).isLt
  have b3 := (am (BitVec.ofNat 64 (a + 3))).isLt
  have b4 := (am (BitVec.ofNat 64 (a + 4))).isLt
  have b5 := (am (BitVec.ofNat 64 (a + 5))).isLt
  have b6 := (am (BitVec.ofNat 64 (a + 6))).isLt
  have b7 := (am (BitVec.ofNat 64 (a + 7))).isLt
  match j, hj with
  | 0, _ => simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]; omega
  | 1, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 2, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 3, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 4, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 5, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 6, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega
  | 7, _ => simp only [Nat.reduceMul, Nat.reducePow]; omega

/-- The words of an array of `m`, read in the machine memory. -/
theorem Represents.word {m : MemoryState} {am : AMem} (h : Represents m am) {a : Nat} {ls : List Nat}
    (hw : WordsAt m a ls) {i : Nat} (hi : i < ls.length) :
    wordsOf am (BitVec.ofNat 64 a) i = BitVec.ofNat 64 ls[i] := by
  have hlt := hw.1.lt
  rw [wordsOf, ix_ofNat _ _ (by omega)]
  refine read64_of_bytes (hw.2.1 _ (List.getElem_mem hi)) fun j hj => ?_
  have hb := hw.2.2 i hi j hj
  rw [h _ (hw.1.sub (by omega) (by omega)) (by rw [hb]), hb]
  rfl

theorem bignumVal_map (f : Nat → BitVec 64) (n : Nat) :
    bignumVal ((List.range n).map f) = lval ((List.range n).map fun i => (f i).toNat) := by
  generalize List.range n = l
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, bignumVal, lval_cons, ih]

theorem Represents.val {m : MemoryState} {am : AMem} (h : Represents m am) {a : Nat} {ls : List Nat}
    (hw : WordsAt m a ls) {n : Nat} (hn : ls.length = n) :
    bignumVal ((List.range n).map (wordsOf am (BitVec.ofNat 64 a))) = lval ls := by
  rw [bignumVal_map]
  congr 1
  refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range]
  rw [h.word hw h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hw.2.1 _ (List.getElem_mem h2))]

theorem outList_length (am : AMem) (p : BitVec 64) (k : Nat) : (outList am p k).length = k := by
  simp [outList]

theorem outList_limbs (am : AMem) (p : BitVec 64) (k : Nat) : Limbs (outList am p k) := by
  intro x hx
  simp only [outList, List.mem_map] at hx
  obtain ⟨i, -, rfl⟩ := hx
  exact BitVec.isLt _

theorem outList_val (am : AMem) (p : BitVec 64) (k : Nat) :
    lval (outList am p k) = bignumVal ((List.range k).map (wordsOf am p)) := (bignumVal_map _ _).symm

/-! ## 5. The effect of a call -/

theorem Room.of_live {E : BitVec 64} {m : MemoryState} (h : Room E m) {a n : Nat}
    (hl : LiveHolds m a n) : a + n ≤ E.toNat - 152 ∨ E.toNat ≤ a := by
  obtain ⟨o, ho, hlo, h1, h2, -⟩ := hl
  have := h.2 o ho hlo
  omega

/-- What a returning `storeRet` into a live array did. -/
theorem storeRet_inv {m : MemoryState} {rp : Nat} {ws : List Nat} {rv : RuntimeValue}
    {r : MemoryState × Array RuntimeValue} (hinv : HeapInv m) (hl : Limbs ws)
    (hr : LiveHolds m rp (8 * ws.length)) (h : storeRet m rp ws rv = .ok r) :
    r.2 = #[rv] ∧ Writes m r.1 rp (8 * ws.length) ∧ WordsAt r.1 rp ws := by
  obtain ⟨m', h1, h2, h3⟩ := storeRet_ok rv hinv hl hr
  rw [h1] at h
  cases h
  exact ⟨rfl, h2, h3⟩

theorem at'_at' (E : BitVec 64) (D lo : Int) : at' (at' E D) lo = at' E (D + lo) := by
  simp only [at', BitVec.add_assoc, ← BitVec.ofInt_add]

/-- **The machine memory after a run represents VeIR's memory after the call.** -/
theorem Represents.after {m : MemoryState} {E : BitVec 64} {am am' : AMem} (h : Represents m am)
    (hroom : Room E m) {D lo : Int} {F k rp : Nat} (hF : D + lo = -(F : Int)) (hF' : F ≤ 152)
    (hk : Keeps lo F (at' E D) (BitVec.ofNat 64 rp) k am am')
    (hr : LiveHolds m rp (8 * k)) {m' : MemoryState} (hw : Writes m m' rp (8 * k))
    (hws : WordsAt m' rp (outList am' (BitVec.ofNat 64 rp) k)) : Represents m' am' := by
  intro a ha hp
  have ha' : LiveHolds m a 1 := ha.congr hw.objects.symm
  have halt := ha'.lt
  have hrlt := hr.lt
  by_cases hin : rp ≤ a ∧ a < rp + 8 * k
  · have hi : (a - rp) / 8 < k := by omega
    have e : a = rp + 8 * ((a - rp) / 8) + (a - rp) % 8 := by omega
    have hb := hws.2.2 ((a - rp) / 8) (by rw [outList_length]; exact hi) ((a - rp) % 8) (by omega)
    rw [← e] at hb
    rw [hb]
    simp only [outList, List.getElem_map, List.getElem_range]
    rw [wordsOf, ix_ofNat _ _ (by omega)]
    have := byte_of_read64 am' (rp + 8 * ((a - rp) / 8)) ((a - rp) % 8) (by omega)
    rw [← e] at this
    rw [← this]; rfl
  · have hbyte := hw.bytes a (by omega) (by omega)
    rw [hbyte] at hp ⊢
    rw [← h a ha' hp]
    have hE := E.isLt
    have hfr := hroom.1
    have hd := hroom.of_live ha'
    have hx : (BitVec.ofNat 64 a).toNat = a := word_toNat (by omega)
    refine hk _ ?_ ?_
    · intro hf
      unfold InFrB at hf
      have hs := toNat_at' E (-(F : Int)) (by omega) (by omega)
      rw [at'_at', hF, BitVec.toNat_sub, hx] at hf
      omega
    · rintro ⟨j, hj, hf⟩
      unfold InRange8 at hf
      rw [ix_ofNat _ _ (by omega), BitVec.toNat_sub, hx, word_toNat (by omega)] at hf
      omega

variable {X : Machine σ} {K : CallOracle}

theorem argVal_ptr {a : Nat} (h : a < 2 ^ 64) : argVal (argPtr a) = some (BitVec.ofNat 64 a) := by
  simp only [argPtr, argVal, argPtr_addr h]

theorem argVal_word (n : Nat) : argVal (argWord n) = some (BitVec.ofNat 64 n) := rfl

theorem argVals_args3 {rp ap bp : Nat} (n : Nat) (h1 : rp < 2 ^ 64) (h2 : ap < 2 ^ 64)
    (h3 : bp < 2 ^ 64) : argVals (args3 rp ap bp n) =
      some [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp, BitVec.ofNat 64 n] := by
  simp [argVals, args3, argVal_ptr h1, argVal_ptr h2, argVal_ptr h3, argVal_word]

theorem argVals_mul {rp up vp : Nat} (un vn : Nat) (h1 : rp < 2 ^ 64) (h2 : up < 2 ^ 64)
    (h3 : vp < 2 ^ 64) : argVals (mulArgs rp up vp un vn) =
      some [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 vp, BitVec.ofNat 64 un,
        BitVec.ofNat 64 vn] := by
  simp [argVals, mulArgs, argVal_ptr h1, argVal_ptr h2, argVal_ptr h3, argVal_word]

theorem argVals_shift {rp up : Nat} (n sh : Nat) (h1 : rp < 2 ^ 64) (h2 : up < 2 ^ 64) :
    argVals (shiftArgs rp up n sh) =
      some [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 n, BitVec.ofNat 64 sh] := by
  simp [argVals, shiftArgs, argVal_ptr h1, argVal_ptr h2, argVal_word]

/-- A call, with its arguments. -/
theorem KernelLink.call_at (L : KernelLink X K) {n : String} (hn : n ∈ kernelNames)
    {a : Array RuntimeValue} {ws : List (BitVec 64)} (hws : argVals a = some ws) {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : K (sym n) a m = .ok r) :
    ∃ s', Room (X.regs (L.entry m ws) "%rsp") m ∧ X.run n (L.entry m ws) s' ∧
      storeRet m (ws.getD 0 0).toNat (outList (X.mem s') (ws.getD 0 0) (outWords n ws))
        (.int 64 (.val (X.regs s' "%rax"))) = .ok r := by
  obtain ⟨ws', s', h1, h2, h3, h4⟩ := L.call n hn a m r h
  rw [hws] at h1; cases h1
  exact ⟨s', h2, h3, h4⟩

/-- **The premise `KernelNLA`** of the runtime, on every argument: a call changes bytes only. -/
theorem KernelLink.nla (L : KernelLink X K) : KernelNLA K := by
  intro n hn a m r h hm
  obtain ⟨ws, s', -, -, -, h4⟩ := L.call n hn a m r h
  exact storeRet_nla h4 hm

/-! ## 6. The eight kernels -/

theorem _root_.PureVeir.Proof.Mpn.LinearPre.lts {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    rp + 8 * n < 2 ^ 64 ∧ ap + 8 * n < 2 ^ 64 ∧ bp + 8 * n < 2 ^ 64 := by
  have h1 := h.r.lt
  have h2 := h.a.1.lt
  have h3 := h.b.1.lt
  rw [h.la] at h2; rw [h.lb] at h3
  exact ⟨h1, h2, h3⟩

theorem _root_.PureVeir.Proof.Mpn.LinearPre.layout {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) {E : BitVec 64} (hr : Room E m) {F : Nat} (hF : F ≤ 152) :
    ArgLayout F E (BitVec.ofNat 64 rp) (BitVec.ofNat 64 ap) (BitVec.ofNat 64 bp) n := by
  obtain ⟨h1, h2, h3⟩ := h.lts
  have h4 := hr.of_live h.r
  have h5 := hr.of_live h.a.1
  have h6 := hr.of_live h.b.1
  rw [h.la] at h5; rw [h.lb] at h6
  have h7 := hr.1
  have h8 := h.oa
  have h9 := h.ob
  unfold BelowOrPast at h8 h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [word_toNat (show rp < 2 ^ 64 by omega)]) <;>
    (try rw [word_toNat (show ap < 2 ^ 64 by omega)]) <;>
    (try rw [word_toNat (show bp < 2 ^ 64 by omega)]) <;> omega

/-- The common part of the kernels `(rp, ap, bp, n)` that write `n` words: from the byte theorem's
    run `s₀`, the result of the call. -/
theorem KernelLink.linear (hB : KernelBytes X) (L : KernelLink X K) {name : String}
    (hn : name ∈ kernelNames) (ho : ∀ ws, outWords name ws = (ws.getD 3 0).toNat) {D lo : Int}
    {F : Nat} (hF : D + lo = -(F : Int)) (hF' : F ≤ 152) {Q : σ → σ → Nat → Prop}
    (hb : ∀ (s : σ) (n : Nat), X.regs s "%rcx" = BitVec.ofNat 64 n →
      ArgLayout F (X.regs s "%rsp") (X.regs s "%rdi") (X.regs s "%rsi") (X.regs s "%rdx") n →
      ∃ s', X.run name s s' ∧ Q s s' n ∧ Restores X D lo F n s s')
    {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat} (h : LinearPre m rp ap bp as bs n)
    {r : MemoryState × Array RuntimeValue} (hK : K (sym name) (args3 rp ap bp n) m = .ok r) :
    ∃ s s', X.run name s s' ∧ X.regs s "%rdi" = BitVec.ofNat 64 rp ∧
      X.regs s "%rsi" = BitVec.ofNat 64 ap ∧ X.regs s "%rdx" = BitVec.ofNat 64 bp ∧
      Represents m (X.mem s) ∧ Q s s' n ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[.int 64 (.val (X.regs s' "%rax"))] ∧ Writes m r.1 rp (8 * n) ∧
      WordsAt r.1 rp (outList (X.mem s') (BitVec.ofNat 64 rp) n) := by
  obtain ⟨h1, h2, h3⟩ := h.lts
  obtain ⟨s', hroom, hrun, hst⟩ := L.call_at hn
    (argVals_args3 n (show rp < 2 ^ 64 by omega) (show ap < 2 ^ 64 by omega)
      (show bp < 2 ^ 64 by omega)) hK
  have hargs := L.args m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp,
    BitVec.ofNat 64 n]
  have hmem := L.mem m _ hroom
  generalize L.entry m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp,
    BitVec.ofNat 64 n] = s at *
  have e1 := hargs 0 _ _ rfl rfl
  have e2 := hargs 1 _ _ rfl rfl
  have e3 := hargs 2 _ _ rfl rfl
  have e4 := hargs 3 _ _ rfl rfl
  obtain ⟨s'', hrun', hQ, -, -, hkeep⟩ := hb s n e4 (by rw [e1, e2, e3]; exact h.layout hroom hF')
  obtain rfl := hB.det _ _ _ _ hrun hrun'
  rw [ho] at hst
  simp only [List.getD_cons_zero, List.getD_cons_succ, word_toNat (show rp < 2 ^ 64 by omega),
    word_toNat (show n < 2 ^ 64 by omega)] at hst
  obtain ⟨r1, r2, r3⟩ := storeRet_inv h.inv (outList_limbs _ _ _)
    (by rw [outList_length]; exact h.r) hst
  rw [outList_length] at r2
  rw [e1] at hkeep
  exact ⟨s, s', hrun, e1, e2, e3, hmem, hQ, hmem.after hroom hF hF' hkeep h.r r2 r3, r1, r2, r3⟩

theorem pow64_pow (n : Nat) : (2 ^ 64) ^ n = 2 ^ (64 * n) := (Nat.pow_mul 2 64 n).symm

theorem word_ret (x : BitVec 64) : RuntimeValue.int 64 (.val x) = argWord x.toNat := by
  rw [argWord, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Addition**: the content of the byte theorem on VeIR's memory, and the machine memory after it. -/
theorem KernelLink.add_sound (hB : KernelBytes X) (L : KernelLink X K) {m : MemoryState}
    {rp ap bp n : Nat} {as bs : List Nat} (h : LinearPre m rp ap bp as bs n)
    {r : MemoryState × Array RuntimeValue} (hK : K (sym addName) (args3 rp ap bp n) m = .ok r) :
    ∃ s s' rs cy, X.run addName s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[argWord cy] ∧ Writes m r.1 rp (8 * n) ∧ rs.length = n ∧ WordsAt r.1 rp rs ∧ cy ≤ 1 ∧
      lval rs + cy * 2 ^ (64 * n) = lval as + lval bs := by
  obtain ⟨s, s', h1, e1, e2, e3, h2, ⟨q1, q2⟩, h3, h4, h5, h6⟩ := L.linear hB (name := addName)
    (by decide) (fun _ => rfl) (D := -64) (lo := -16) (F := 80) (by decide) (by decide)
    (Q := fun s s' n =>
      bignumVal ((List.range n).map (wordsOf (X.mem s') (X.regs s "%rdi")))
          + (X.regs s' "%rax").toNat * (2 ^ 64) ^ n
        = bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi")))
          + bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rdx"))) ∧
      (X.regs s' "%rax").toNat ≤ 1)
    (fun s n a b => have ⟨s', c, d, e, f⟩ := hB.add s n a b; ⟨s', c, ⟨d, e⟩, f⟩) h hK
  rw [e1, e2, e3, h2.val h.a h.la, h2.val h.b h.lb, ← outList_val, pow64_pow] at q1
  exact ⟨s, s', _, _, h1, h2, h3, by rw [h4, word_ret], h5, outList_length _ _ _, h6, q2, q1⟩

/-- **Subtraction.** -/
theorem KernelLink.sub_sound (hB : KernelBytes X) (L : KernelLink X K) {m : MemoryState}
    {rp ap bp n : Nat} {as bs : List Nat} (h : LinearPre m rp ap bp as bs n)
    {r : MemoryState × Array RuntimeValue} (hK : K (sym subName) (args3 rp ap bp n) m = .ok r) :
    ∃ s s' rs bw, X.run subName s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[argWord bw] ∧ Writes m r.1 rp (8 * n) ∧ rs.length = n ∧ WordsAt r.1 rp rs ∧ bw ≤ 1 ∧
      lval rs + lval bs = lval as + bw * 2 ^ (64 * n) := by
  obtain ⟨s, s', h1, e1, e2, e3, h2, ⟨q1, q2⟩, h3, h4, h5, h6⟩ := L.linear hB (name := subName)
    (by decide) (fun _ => rfl) (D := -80) (lo := -16) (F := 96) (by decide) (by decide)
    (Q := fun s s' n =>
      bignumVal ((List.range n).map (wordsOf (X.mem s') (X.regs s "%rdi")))
          + bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rdx")))
        = bignumVal ((List.range n).map (wordsOf (X.mem s) (X.regs s "%rsi")))
          + (X.regs s' "%rax").toNat * (2 ^ 64) ^ n ∧
      (X.regs s' "%rax").toNat ≤ 1)
    (fun s n a b => have ⟨s', c, d, e, f⟩ := hB.sub s n a b; ⟨s', c, ⟨d, e⟩, f⟩) h hK
  rw [e1, e2, e3, h2.val h.a h.la, h2.val h.b h.lb, ← outList_val, pow64_pow] at q1
  exact ⟨s, s', _, _, h1, h2, h3, by rw [h4, word_ret], h5, outList_length _ _ _, h6, q2, q1⟩

/-- **The bitwise kernels.** -/
theorem KernelLink.bit_sound (hB : KernelBytes X) (L : KernelLink X K) {name : String}
    (hn : name ∈ kernelNames) (ho : ∀ ws, outWords name ws = (ws.getD 3 0).toNat)
    {f : BitVec 64 → BitVec 64 → BitVec 64} {op : Nat → Nat → Nat} (hb : BitBytes X name f)
    (hf : ∀ x y, (f x y).toNat = op x.toNat y.toNat) {m : MemoryState}
    {rp ap bp n : Nat} {as bs : List Nat} (h : LinearPre m rp ap bp as bs n)
    {r : MemoryState × Array RuntimeValue} (hK : K (sym name) (args3 rp ap bp n) m = .ok r) :
    ∃ s s' rv, X.run name s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[rv] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (List.zipWith op as bs) := by
  obtain ⟨s, s', h1, e1, e2, e3, h2, q1, h3, h4, h5, h6⟩ := L.linear hB hn ho (D := -64)
    (lo := -16) (F := 80) (by decide) (by decide)
    (Q := fun s s' n => ∀ j, j < n → wordsOf (X.mem s') (X.regs s "%rdi") j =
        f (wordsOf (X.mem s) (X.regs s "%rsi") j) (wordsOf (X.mem s) (X.regs s "%rdx") j)) hb h hK
  have e : outList (X.mem s') (BitVec.ofNat 64 rp) n = List.zipWith op as bs := by
    refine List.ext_getElem (by simp [outList, h.la, h.lb]) fun i g1 g2 => ?_
    have hi : i < n := by simpa [outList] using g1
    have ia : i < as.length := by rw [h.la]; exact hi
    have ib : i < bs.length := by rw [h.lb]; exact hi
    have q := q1 i hi
    rw [e1, e2, e3, h2.word h.a ia, h2.word h.b ib] at q
    simp only [outList, List.getElem_map, List.getElem_range, List.getElem_zipWith]
    rw [q, hf, word_toNat (h.a.2.1 _ (List.getElem_mem ia)), word_toNat (h.b.2.1 _ (List.getElem_mem ib))]
  rw [e] at h6
  exact ⟨s, s', _, h1, h2, h3, h4, h5, h6⟩

theorem _root_.PureVeir.Proof.Mpn.MulPre.layout {m : MemoryState} {rp up vp : Nat} {us vs : List Nat}
    (h : MulPre m rp up vp us vs) {E : BitVec 64} (hr : Room E m) :
    MulLayout E (BitVec.ofNat 64 rp) (BitVec.ofNat 64 up) (BitVec.ofNat 64 vp) us.length
      vs.length := by
  have h1 := h.r.1.lt
  have h4 := hr.of_live h.r.1
  rw [List.length_replicate] at h1 h4
  have h2 := h.u.1.lt
  have h3 := h.v.1.lt
  have h5 := hr.of_live h.u.1
  have h6 := hr.of_live h.v.1
  have h7 := hr.1
  have h8 := h.ou
  have h9 := h.ov
  unfold Apart at h8 h9
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try rw [word_toNat (show rp < 2 ^ 64 by omega)]) <;>
    (try rw [word_toNat (show up < 2 ^ 64 by omega)]) <;>
    (try rw [word_toNat (show vp < 2 ^ 64 by omega)]) <;> omega

/-- **Multiplication.** -/
theorem KernelLink.mul_sound (hB : KernelBytes X) (L : KernelLink X K) {m : MemoryState}
    {rp up vp : Nat} {us vs : List Nat} (h : MulPre m rp up vp us vs)
    {r : MemoryState × Array RuntimeValue}
    (hK : K (sym mulName) (mulArgs rp up vp us.length vs.length) m = .ok r) :
    ∃ s s' ps rv, X.run mulName s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[rv] ∧ Writes m r.1 rp (8 * (us.length + vs.length + 1)) ∧
      ps.length = us.length + vs.length ∧ WordsAt r.1 rp (ps ++ [0]) ∧
      lval ps = lval us * lval vs := by
  have h1 := h.r.1.lt
  have hlive := h.r.1
  rw [List.length_replicate] at h1 hlive
  have h2 := h.u.1.lt
  have h3 := h.v.1.lt
  obtain ⟨s', hroom, hrun, hst⟩ := L.call_at (by decide)
    (argVals_mul us.length vs.length (show rp < 2 ^ 64 by omega) (show up < 2 ^ 64 by omega)
      (show vp < 2 ^ 64 by omega)) hK
  have hargs := L.args m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 vp,
    BitVec.ofNat 64 us.length, BitVec.ofNat 64 vs.length]
  have hmem := L.mem m _ hroom
  generalize L.entry m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 vp,
    BitVec.ofNat 64 us.length, BitVec.ofNat 64 vs.length] = s at *
  have e1 := hargs 0 _ _ rfl rfl
  have e2 := hargs 1 _ _ rfl rfl
  have e3 := hargs 2 _ _ rfl rfl
  have e4 := hargs 3 _ _ rfl rfl
  have e5 := hargs 4 _ _ rfl rfl
  obtain ⟨s'', hrun', q1, q2, -, -, hkeep⟩ := hB.mul s us.length vs.length e4 e5
    (by rw [e1, e2, e3]; exact h.layout hroom) (fun i hi => by
      rw [e1, hmem.word h.r (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl)
  obtain rfl := hB.det _ _ _ _ hrun hrun'
  have ho : outWords mulName [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 vp,
      BitVec.ofNat 64 us.length, BitVec.ofNat 64 vs.length] = us.length + vs.length + 1 := by
    simp only [outWords, ite_true, List.getD_cons_zero, List.getD_cons_succ,
      word_toNat (show us.length < 2 ^ 64 by omega), word_toNat (show vs.length < 2 ^ 64 by omega)]
  rw [ho] at hst
  simp only [List.getD_cons_zero, word_toNat (show rp < 2 ^ 64 by omega)] at hst
  obtain ⟨r1, r2, r3⟩ := storeRet_inv h.inv (outList_limbs _ _ _)
    (by rw [outList_length]; exact hlive) hst
  rw [outList_length] at r2
  rw [e1] at hkeep q1 q2
  rw [e2, e3, hmem.val h.u rfl, hmem.val h.v rfl, ← outList_val] at q1
  have e : outList (X.mem s') (BitVec.ofNat 64 rp) (us.length + vs.length + 1) =
      outList (X.mem s') (BitVec.ofNat 64 rp) (us.length + vs.length) ++ [0] := by
    simp only [outList, List.range_succ, List.map_append, List.map_cons, List.map_nil, q2]; rfl
  refine ⟨s, s', _, _, hrun, hmem, hmem.after hroom (by decide) (by decide) hkeep hlive r2 r3, r1,
    r2, outList_length _ _ _, by rw [← e]; exact r3, q1⟩

theorem _root_.PureVeir.Proof.Mpn.CmpPre.sep {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : CmpPre m rp ap bp as bs n) {E : BitVec 64} (hr : Room E m) :
    CmpSep (at' E (-80)) (BitVec.ofNat 64 rp) (BitVec.ofNat 64 ap) (BitVec.ofNat 64 bp) n := by
  have h1 := h.r.1.lt
  have h2 := h.a.1.lt
  have h3 := h.b.1.lt
  have h4 := hr.of_live h.r.1
  have h5 := hr.of_live h.a.1
  have h6 := hr.of_live h.b.1
  simp only [List.length_cons, List.length_nil] at h1 h4
  rw [h.la] at h2 h5; rw [h.lb] at h3 h6
  have h7 := hr.1
  have hE := E.isLt
  have h8 := h.oa
  have h9 := h.ob
  unfold Apart at h8 h9
  have xr : (BitVec.ofNat 64 rp).toNat = rp := word_toNat (by omega)
  have xa : (BitVec.ofNat 64 ap).toNat = ap := word_toNat (by omega)
  have xb : (BitVec.ofNat 64 bp).toNat = bp := word_toNat (by omega)
  have r0 : (ix (BitVec.ofNat 64 rp) (BitVec.ofNat 64 0)).toNat = rp := by
    rw [toNat_ix _ _ (by omega), xr]; omega
  have ra : ∀ j, j < n → (ix (BitVec.ofNat 64 ap) (BitVec.ofNat 64 j)).toNat = ap + 8 * j :=
    fun j hj => by rw [toNat_ix _ _ (by omega), xa]
  have rb : ∀ j, j < n → (ix (BitVec.ofNat 64 bp) (BitVec.ofNat 64 j)).toNat = bp + 8 * j :=
    fun j hj => by rw [toNat_ix _ _ (by omega), xb]
  have ho : ∀ o ∈ cmpOffs, -16 ≤ o ∧ o ≤ 72 := by decide
  have hs : ∀ o : Int, -16 ≤ o ∧ o ≤ 72 → ((at' (at' E (-80)) o).toNat : Int) = E.toNat - 80 + o :=
    fun o hoo => by rw [at'_at', toNat_at' _ _ (by omega) (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro o hoo
    have g1 := ho o hoo
    have g2 := hs o g1
    apply disj_of_toNat <;> (try rw [r0]) <;> omega
  · intro j hj
    apply disj_of_toNat <;> (try rw [r0]) <;> (try rw [ra j hj]) <;> omega
  · intro j hj
    apply disj_of_toNat <;> (try rw [r0]) <;> (try rw [rb j hj]) <;> omega
  · intro j hj o hoo
    have g1 := ho o hoo
    have g2 := hs o g1
    apply disj_of_toNat <;> (try rw [ra j hj]) <;> omega
  · intro j hj o hoo
    have g1 := ho o hoo
    have g2 := hs o g1
    apply disj_of_toNat <;> (try rw [rb j hj]) <;> omega
  · intro o hoo x hx
    have g1 := ho o hoo
    have g2 := hs o g1
    have g3 := hs (-16) (by omega)
    have hxl := x.isLt
    unfold InRange8 at hx
    unfold InFrB
    rw [BitVec.toNat_sub] at hx ⊢
    omega

theorem cmpSign_toNat (x y : Nat) : (cmpSign x y).toNat = signWord (compare x y) := by
  unfold cmpSign
  rcases Nat.lt_trichotomy x y with h | h | h
  · rw [ite_eq_left h, Nat.compare_eq_lt.mpr h]; rfl
  · subst h; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_right (Nat.lt_irrefl _),
      Nat.compare_eq_eq.mpr rfl]; rfl
  · rw [ite_eq_right (Nat.lt_asymm h), ite_eq_left h, Nat.compare_eq_gt.mpr h]; rfl

/-- **Comparison.** -/
theorem KernelLink.cmp_sound (hB : KernelBytes X) (L : KernelLink X K) {m : MemoryState}
    {rp ap bp n : Nat} {as bs : List Nat} (h : CmpPre m rp ap bp as bs n)
    {r : MemoryState × Array RuntimeValue} (hK : K (sym cmpName) (args3 rp ap bp n) m = .ok r) :
    ∃ s s' rv, X.run cmpName s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[rv] ∧ Writes m r.1 rp 8 ∧
      WordsAt r.1 rp [signWord (compare (lval as) (lval bs))] := by
  have h1 := h.r.1.lt
  have h2 := h.a.1.lt
  have h3 := h.b.1.lt
  obtain ⟨s', hroom, hrun, hst⟩ := L.call_at (by decide)
    (argVals_args3 n (show rp < 2 ^ 64 by omega) (show ap < 2 ^ 64 by omega)
      (show bp < 2 ^ 64 by omega)) hK
  have hargs := L.args m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp,
    BitVec.ofNat 64 n]
  have hmem := L.mem m _ hroom
  generalize L.entry m [BitVec.ofNat 64 rp, BitVec.ofNat 64 ap, BitVec.ofNat 64 bp,
    BitVec.ofNat 64 n] = s at *
  have e1 := hargs 0 _ _ rfl rfl
  have e2 := hargs 1 _ _ rfl rfl
  have e3 := hargs 2 _ _ rfl rfl
  have e4 := hargs 3 _ _ rfl rfl
  obtain ⟨s'', hrun', q1, -, -, hkeep⟩ := hB.cmp s n e4
    (by rw [e1, hmem.word h.r (by simp)]; rfl) (by rw [e1, e2, e3]; exact h.sep hroom)
  obtain rfl := hB.det _ _ _ _ hrun hrun'
  have ho : ∀ ws, outWords cmpName ws = 1 := fun _ => rfl
  rw [ho] at hst
  simp only [List.getD_cons_zero, word_toNat (show rp < 2 ^ 64 by omega)] at hst
  have hlive : LiveHolds m rp (8 * 1) := h.r.1
  obtain ⟨r1, r2, r3⟩ := storeRet_inv h.inv (outList_limbs _ _ _)
    (by rw [outList_length]; exact hlive) hst
  rw [outList_length] at r2
  rw [e1] at hkeep q1
  rw [e2, e3, hmem.val h.a h.la, hmem.val h.b h.lb] at q1
  have e : outList (X.mem s') (BitVec.ofNat 64 rp) 1 =
      [signWord (compare (lval as) (lval bs))] := by
    rw [← cmpSign_toNat, ← q1]; rfl
  exact ⟨s, s', _, hrun, hmem, hmem.after hroom (by decide) (by decide) hkeep hlive r2 r3, r1, r2,
    by rw [← e]; exact r3⟩

theorem _root_.PureVeir.Proof.Mpn.ShiftPre.sep {m : MemoryState} {rp up : Nat} {us : List Nat} {sh lo : Nat}
    (h : ShiftPre m rp up us sh lo) {E : BitVec 64} (hr : Room E m) :
    ShSep (at' E (-64)) (BitVec.ofNat 64 rp) (BitVec.ofNat 64 up) us.length := by
  have h1 := h.r.lt
  have h2 := h.u.1.lt
  have h4 := hr.of_live h.r
  have h5 := hr.of_live h.u.1
  have h7 := hr.1
  have hE := E.isLt
  have h8 := h.ou
  have xr : (BitVec.ofNat 64 rp).toNat = rp := word_toNat (by omega)
  have xu : (BitVec.ofNat 64 up).toNat = up := word_toNat (by omega)
  have rr : ∀ i, i ≤ us.length → (ix (BitVec.ofNat 64 rp) (BitVec.ofNat 64 i)).toNat = rp + 8 * i :=
    fun i hi => by rw [toNat_ix _ _ (by omega), xr]
  have ru : ∀ j, j < us.length → (ix (BitVec.ofNat 64 up) (BitVec.ofNat 64 j)).toNat = up + 8 * j :=
    fun j hj => by rw [toNat_ix _ _ (by omega), xu]
  have ho : ∀ o ∈ addOffs, -16 ≤ o ∧ o ≤ 56 := by decide
  have hs : ∀ o : Int, -16 ≤ o ∧ o ≤ 56 → ((at' (at' E (-64)) o).toNat : Int) = E.toNat - 64 + o :=
    fun o hoo => by rw [at'_at', toNat_at' _ _ (by omega) (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, by omega, ?_⟩
  · intro i j hi hj hij
    apply disj_of_toNat <;> (try rw [rr i hi]) <;> (try rw [rr j hj]) <;> omega
  · intro i hi o hoo
    have g1 := ho o hoo
    have g2 := hs o g1
    apply disj_of_toNat <;> (try rw [rr i hi]) <;> omega
  · intro i j hij hj
    apply disj_of_toNat <;> (try rw [rr i (by omega)]) <;> (try rw [ru j hj]) <;> omega
  · intro j hj o hoo
    have g1 := ho o hoo
    have g2 := hs o g1
    apply disj_of_toNat <;> (try rw [ru j hj]) <;> omega
  · intro o hoo x hx
    have g1 := ho o hoo
    have g2 := hs o g1
    have g3 := hs (-16) (by omega)
    have hxl := x.isLt
    unfold InRange8 at hx
    unfold InFrB
    rw [BitVec.toNat_sub] at hx ⊢
    omega

/-- **Shift.** -/
theorem KernelLink.shift_sound (hB : KernelBytes X) (L : KernelLink X K) {m : MemoryState}
    {rp up : Nat} {us : List Nat} {sh lo : Nat} (h : ShiftPre m rp up us sh lo)
    {r : MemoryState × Array RuntimeValue}
    (hK : K (sym shiftName) (shiftArgs rp up us.length sh) m = .ok r) :
    ∃ s s' rs rv, X.run shiftName s s' ∧ Represents m (X.mem s) ∧ Represents r.1 (X.mem s') ∧
      r.2 = #[rv] ∧ Writes m r.1 rp (8 * (us.length + 1)) ∧ rs.length = us.length + 1 ∧
      WordsAt r.1 rp rs ∧ lval rs = lval us * 2 ^ sh + lo := by
  have h1 := h.r.lt
  have h2 := h.u.1.lt
  have h3 := h.sh64
  obtain ⟨s', hroom, hrun, hst⟩ := L.call_at (by decide)
    (argVals_shift us.length sh (show rp < 2 ^ 64 by omega) (show up < 2 ^ 64 by omega)) hK
  have hargs := L.args m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 us.length,
    BitVec.ofNat 64 sh]
  have hmem := L.mem m _ hroom
  generalize L.entry m [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 us.length,
    BitVec.ofNat 64 sh] = s at *
  have e1 := hargs 0 _ _ rfl rfl
  have e2 := hargs 1 _ _ rfl rfl
  have e3 := hargs 2 _ _ rfl rfl
  have e4 := hargs 3 _ _ rfl rfl
  have es : (X.regs s "%rcx").toNat = sh := by rw [e4, word_toNat (by omega)]
  have hlo : lo < 2 ^ 64 := h.r0.2.1 lo (by simp)
  have e0 : (wordsOf (X.mem s) (X.regs s "%rdi") 0).toNat = lo := by
    rw [e1, hmem.word h.r0 (by simp), word_toNat (by simpa using hlo)]; rfl
  obtain ⟨s'', hrun', q1, -, -, hkeep⟩ := hB.shift s us.length e3 (by rw [es]; exact ⟨h.sh0, h3⟩)
    (by rw [es, e0]; exact h.lo_lt) (by rw [e1, e2]; exact h.sep hroom)
  obtain rfl := hB.det _ _ _ _ hrun hrun'
  have ho : outWords shiftName [BitVec.ofNat 64 rp, BitVec.ofNat 64 up, BitVec.ofNat 64 us.length,
      BitVec.ofNat 64 sh] = us.length + 1 := by
    simp only [outWords, show (shiftName = mulName) = False from by decide, ite_false, ite_true,
      List.getD_cons_zero, List.getD_cons_succ, word_toNat (show us.length < 2 ^ 64 by omega)]
  rw [ho] at hst
  simp only [List.getD_cons_zero, word_toNat (show rp < 2 ^ 64 by omega)] at hst
  obtain ⟨r1, r2, r3⟩ := storeRet_inv h.inv (outList_limbs _ _ _)
    (by rw [outList_length]; exact h.r) hst
  rw [outList_length] at r2
  rw [es, e0, e1, e2, hmem.val h.u rfl, ← outList_val] at q1
  rw [e1] at hkeep
  exact ⟨s, s', _, _, hrun, hmem, hmem.after hroom (by decide) (by decide) hkeep h.r r2 r3, r1, r2,
    outList_length _ _ _, r3, q1⟩

/-! ## 7. The premises of the runtime -/

/-- A run that is `.ok` or `.fail` with a postcondition on `.ok`. -/
theorem okOrFail_of {f : Ext} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (hub : ∀ e, f a m ≠ .ub e)
    (h : ∀ r, f a m = .ok r → Q r) : OkOrFail (f a m) Q := by
  cases hx : f a m with
  | ok r => exact .inr ⟨r, rfl, h r hx⟩
  | fail e => exact .inl ⟨e, rfl⟩
  | ub e => exact absurd hx (hub e)

/-- **`KernelRuns` from the byte theorems and the link**: what the runtime needs of the kernels. -/
theorem KernelLink.runs (hB : KernelBytes X) (L : KernelLink X K) : KernelRuns K where
  add m rp ap bp as bs n h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rs, cy, -, -, -, h4, h5, h6, h7, -, h9⟩ := L.add_sound hB h hr
    have e := kAdd_unique h7.2.1 (h6.trans h.la.symm) (by rw [h.la]; exact h9)
    rw [← e]; exact ⟨h4, h5, h7⟩
  sub m rp ap bp as bs n h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rs, bw, -, -, -, h4, h5, h6, h7, h8, h9⟩ := L.sub_sound hB h hr
    have e := kSub_unique h.a.2.1 h.b.2.1 h7.2.1 (h6.trans h.la.symm) (h.la.trans h.lb.symm) h8
      (by rw [h.la]; exact h9)
    rw [← e]; exact ⟨h4, h5, h7⟩
  mul m rp up vp us vs h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, ps, rv, -, -, -, h4, h5, h6, h7, h8⟩ := L.mul_sound hB h hr
    refine ⟨rv, h4, h5, ?_⟩
    have e : ps ++ [0] = kMul us vs := by
      refine lval_inj h7.2.1 (limbs_toWords _ _) (by simp [kMul, h6]) ?_
      rw [lval_kMul h.u.2.1 h.v.2.1, lval_append, h8]; simp
    rw [← e]; exact h7
  and m rp ap bp as bs n h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rv, -, -, -, h4, h5, h6⟩ := L.bit_sound hB (by decide) (fun _ => rfl) hB.and
      (fun x y => BitVec.toNat_and x y) h hr
    exact ⟨rv, h4, h5, h6⟩
  ior m rp ap bp as bs n h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rv, -, -, -, h4, h5, h6⟩ := L.bit_sound hB (by decide) (fun _ => rfl) hB.ior
      (fun x y => BitVec.toNat_or x y) h hr
    exact ⟨rv, h4, h5, h6⟩
  xor m rp ap bp as bs n h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rv, -, -, -, h4, h5, h6⟩ := L.bit_sound hB (by decide) (fun _ => rfl) hB.xor
      (fun x y => BitVec.toNat_xor x y) h hr
    exact ⟨rv, h4, h5, h6⟩
  shift m rp up us sh lo h := okOrFail_of (L.noUB _ (by decide) _ _) fun r hr => by
    obtain ⟨-, -, rs, rv, -, -, -, h4, h5, h6, h7, h8⟩ := L.shift_sound hB h hr
    refine ⟨rv, h4, h5, ?_⟩
    have e : rs = kShl us sh lo := by
      refine lval_inj h7.2.1 (limbs_toWords _ _) (by simp [kShl, h6]) ?_
      rw [lval_kShl h.u.2.1 (Nat.le_of_lt h.sh64) h.lo_lt, h8]
    rw [← e]; exact h7

/-! ## 8. `KernelModels` is too strong for linked code -/

/-- A memory whose one object fills the address space from 1. -/
def fullMem : MemoryState :=
  { MemoryState.empty with objects := #[{ base := 1, size := 2 ^ 64 - 2, live := true, frame := none }] }

/-- **`KernelModels` fails for every linked `K`**: it asks `mpn_add_n_loop_owned` to return on every
    memory with `HeapInv`, and `fullMem` leaves no room for the stack frame. `KernelRuns`, which the
    runtime needs, allows the failure. -/
theorem KernelLink.not_models (L : KernelLink X K) : ¬ KernelModels K := by
  intro hM
  have hl : LiveHolds fullMem 1 0 :=
    ⟨_, by simp [fullMem]; rfl, rfl, by decide, by decide, by decide⟩
  have hinv : HeapInv fullMem := by
    refine ⟨fun s i h => ?_, fun o ho => ?_⟩
    · simp [fullMem, MemoryState.empty] at h
    · simp only [fullMem, List.mem_toArray, List.mem_singleton] at ho
      subst ho; decide
  have hw : WordsAt fullMem 1 [] := ⟨hl, Limbs.nil, fun k hk => absurd hk (by simp)⟩
  obtain ⟨m', rs, cy, h, -⟩ := hM.add fullMem 1 1 1 [] [] 0
    ⟨hinv, rfl, rfl, hw, hw, hl, .inl (by decide), .inl (by decide)⟩
  obtain ⟨ws, s', -, ⟨h1, h2⟩, -⟩ := L.call _ (by decide) _ _ _ h
  have h3 := h2 _ (by simp [fullMem]; rfl) rfl
  have h4 := (X.regs (L.entry fullMem ws) "%rsp").isLt
  have h5 : (1 : UInt64).toNat = 1 := rfl
  simp only [h5] at h3
  omega

end PureVeir.Proof.Mpn.X86
