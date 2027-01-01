module

public import PureVeir.Proof.Mpn.Mem
public import PureVeir.Proof.KnotRt
public import PureVeir.Proof.InlineDec.Basic
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The mpn kernels as effects on VeIR's memory

`KernelModels E`: the oracle `E` (the external functions of a module) runs the eight linked mpn
kernels as their byte theorems state, for every run-time limb count. Each field gives, from a
precondition on the arrays, the result words, the returned word (carry or borrow), and that every
byte outside the result array and the rest of the memory state are unchanged (`Writes`).

`KernelReads E` is the read footprint: the outcome of a kernel depends only on the bytes it may
read. It is a structure of its own, because no kernel theorem gives it.

The names, the argument order and the sign word of `mpn_cmp_ct` are those of the byte theorems of
the compiler's repository. The value returned by the
kernels without a result is open.

`kernelOracle` is an oracle that meets both structures (`kernelOracle_models`,
`kernelOracle_reads`), so they are satisfiable, together, by an oracle that returns.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Proof

/-! ## Calling convention (compared with the byte theorems by the bridge the kernel-bridge development)

The order of the arguments is that of the registers `%rdi, %rsi, %rdx, %rcx, %r8` in the byte
theorems of the kernels. The kernel-bridge development corrected `mulArgs`: `mpn_mul_basecase_rt` takes
`(rp, up, vp, un, vn)`. The other orders and the sign word of `mpn_cmp_ct` agree with the byte
theorems. Pointers and counts are 64-bit words. The kernels without a result (all but add and subtract) are called at a type with
one result, because the emitter's syntax has no call without a result (`MOp.call`); the models
leave that value open. -/

def addName : String := "mpn_add_n_loop_owned"
def subName : String := "mpn_sub_n_loop_owned"
def mulName : String := "mpn_mul_basecase_rt"
def cmpName : String := "mpn_cmp_ct"
def andName : String := "mpn_and_n_loop_owned"
def iorName : String := "mpn_ior_n_loop_owned"
def xorName : String := "mpn_xor_n_loop_owned"
def shiftName : String := "mpn_shift_rt"

/-- An address as an argument. -/
def argPtr (a : Nat) : RuntimeValue := .addr (.val (ptrAt a))
/-- A count or a word as an argument or a result. -/
def argWord (n : Nat) : RuntimeValue := .int 64 (.val (BitVec.ofNat 64 n))

/-- `(rp, ap, bp, n)`: add, subtract, compare, and the bitwise kernels. -/
def args3 (rp ap bp n : Nat) : Array RuntimeValue := #[argPtr rp, argPtr ap, argPtr bp, argWord n]
/-- `(rp, up, vp, un, vn)`: both pointers before both counts, unlike GMP's `mpn_mul_basecase`. -/
def mulArgs (rp up vp un vn : Nat) : Array RuntimeValue :=
  #[argPtr rp, argPtr up, argPtr vp, argWord un, argWord vn]
/-- `(rp, up, n, sh)`. -/
def shiftArgs (rp up n sh : Nat) : Array RuntimeValue :=
  #[argPtr rp, argPtr up, argWord n, argWord sh]

/-- The word `mpn_cmp_ct` leaves in `rp[0]`: the sign of the difference in two's complement. -/
def signWord : Ordering → Nat
  | .lt => 2 ^ 64 - 1
  | .eq => 0
  | .gt => 1

/-! ## Preconditions -/

/-- The result array is equal to or below the source, or above its words. -/
def BelowOrPast (rp sp n : Nat) : Prop := rp ≤ sp ∨ sp + 8 * n ≤ rp

/-- Two byte ranges are disjoint. -/
def Apart (a la b lb : Nat) : Prop := a + la ≤ b ∨ b + lb ≤ a

/-- The arrays of a kernel `(rp, ap, bp, n)` that writes `n` words from low to high. -/
structure LinearPre (m : MemoryState) (rp ap bp : Nat) (as bs : List Nat) (n : Nat) : Prop where
  inv : HeapInv m
  la : as.length = n
  lb : bs.length = n
  a : WordsAt m ap as
  b : WordsAt m bp bs
  r : LiveHolds m rp (8 * n)
  oa : BelowOrPast rp ap n
  ob : BelowOrPast rp bp n

/-- The arrays of `mpn_mul_basecase_rt`: `un + vn + 1` zero words at `rp`, disjoint from both
    sources. -/
structure MulPre (m : MemoryState) (rp up vp : Nat) (us vs : List Nat) : Prop where
  inv : HeapInv m
  u : WordsAt m up us
  v : WordsAt m vp vs
  r : WordsAt m rp (List.replicate (us.length + vs.length + 1) 0)
  ou : Apart rp (8 * (us.length + vs.length + 1)) up (8 * us.length)
  ov : Apart rp (8 * (us.length + vs.length + 1)) vp (8 * vs.length)

/-- The arrays of `mpn_cmp_ct`: a zero word at `rp`, outside both sources. -/
structure CmpPre (m : MemoryState) (rp ap bp : Nat) (as bs : List Nat) (n : Nat) : Prop where
  inv : HeapInv m
  la : as.length = n
  lb : bs.length = n
  a : WordsAt m ap as
  b : WordsAt m bp bs
  r : WordsAt m rp [0]
  oa : Apart rp 8 ap (8 * n)
  ob : Apart rp 8 bp (8 * n)

/-- The arrays of `mpn_shift_rt`: `n + 1` words at `rp`, of which `rp[0] = lo < 2^sh`; the source
    disjoint from them or at least one word above `rp`. -/
structure ShiftPre (m : MemoryState) (rp up : Nat) (us : List Nat) (sh lo : Nat) : Prop where
  inv : HeapInv m
  u : WordsAt m up us
  r : LiveHolds m rp (8 * (us.length + 1))
  r0 : WordsAt m rp [lo]
  sh0 : 0 < sh
  sh64 : sh < 64
  lo_lt : lo < 2 ^ sh
  ou : rp + 8 ≤ up ∨ up + 8 * us.length ≤ rp

/-! ## The models -/

/-- The external functions of a module, for one symbol. -/
abbrev Ext := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- `rp + cy·2^(64n) = ap + bp`, the carry `cy ≤ 1` returned. -/
def AddModel (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    ∃ m' rs cy, f (args3 rp ap bp n) m = .ok (m', #[argWord cy]) ∧ Writes m m' rp (8 * n) ∧
      rs.length = n ∧ WordsAt m' rp rs ∧ cy ≤ 1 ∧
      lval rs + cy * 2 ^ (64 * n) = lval as + lval bs

/-- `rp + bp = ap + bw·2^(64n)`, the borrow `bw ≤ 1` returned. -/
def SubModel (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    ∃ m' rs bw, f (args3 rp ap bp n) m = .ok (m', #[argWord bw]) ∧ Writes m m' rp (8 * n) ∧
      rs.length = n ∧ WordsAt m' rp rs ∧ bw ≤ 1 ∧
      lval rs + lval bs = lval as + bw * 2 ^ (64 * n)

/-- The product in the first `un + vn` words, 0 in the last. -/
def MulModel (f : Ext) : Prop :=
  ∀ m rp up vp us vs, MulPre m rp up vp us vs →
    ∃ m' ps rv, f (mulArgs rp up vp us.length vs.length) m = .ok (m', #[rv]) ∧
      Writes m m' rp (8 * (us.length + vs.length + 1)) ∧
      ps.length = us.length + vs.length ∧ WordsAt m' rp (ps ++ [0]) ∧
      lval ps = lval us * lval vs

/-- `rp[0]` is the sign of `ap - bp`. -/
def CmpModel (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, CmpPre m rp ap bp as bs n →
    ∃ m' rv, f (args3 rp ap bp n) m = .ok (m', #[rv]) ∧ Writes m m' rp 8 ∧
      WordsAt m' rp [signWord (compare (lval as) (lval bs))]

/-- `rp[i] = op ap[i] bp[i]`. -/
def BitModel (op : Nat → Nat → Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    ∃ m' rv, f (args3 rp ap bp n) m = .ok (m', #[rv]) ∧ Writes m m' rp (8 * n) ∧
      WordsAt m' rp (List.zipWith op as bs)

/-- `rp[0..n] = up·2^sh + rp[0]`. -/
def ShiftModel (f : Ext) : Prop :=
  ∀ m rp up us sh lo, ShiftPre m rp up us sh lo →
    ∃ m' rs rv, f (shiftArgs rp up us.length sh) m = .ok (m', #[rv]) ∧
      Writes m m' rp (8 * (us.length + 1)) ∧ rs.length = us.length + 1 ∧ WordsAt m' rp rs ∧
      lval rs = lval us * 2 ^ sh + lo

/-- **The eight kernels as effects on VeIR's memory**, one field per linked kernel. -/
structure KernelModels (E : CallOracle) : Prop where
  add : AddModel (E (sym addName))
  sub : SubModel (E (sym subName))
  mul : MulModel (E (sym mulName))
  cmp : CmpModel (E (sym cmpName))
  and : BitModel (· &&& ·) (E (sym andName))
  ior : BitModel (· ||| ·) (E (sym iorName))
  xor : BitModel (· ^^^ ·) (E (sym xorName))
  shift : ShiftModel (E (sym shiftName))

/-- The names of the linked kernels. -/
def kernelNames : List String :=
  [addName, subName, mulName, cmpName, andName, iorName, xorName, shiftName]

/-- **The kernels keep `NLA` and the depth**, on every argument. On arguments that meet
    the precondition of a kernel this follows from its model (`Writes`); the model says nothing on
    other arguments, so this is a premise of its own for the bridge the kernel-bridge development. -/
def KernelNLA (E : CallOracle) : Prop :=
  ∀ n ∈ kernelNames, ∀ a m r, E (sym n) a m = .ok r → NLA m → NLA r.1 ∧ r.1.depth = m.depth

/-! ## The read footprint -/

/-- The bytes of the range `[a, a + len)`. -/
def InRange (a len b : Nat) : Prop := a ≤ b ∧ b < a + len

/-- The outcome of `f args` depends only on the bytes in `foot` (and on the objects): from two
    memories with the same objects that agree on `foot`, if one run returns, the other returns the
    same value and writes the same bytes in `[a, a + len)`, and nothing else. -/
def ReadsOnly (f : Ext) (args : Array RuntimeValue) (m₁ : MemoryState) (foot : Nat → Prop)
    (a len : Nat) : Prop :=
  ∀ m₂ m₁' rs, m₂.objects = m₁.objects → m₂.globals = m₁.globals →
    m₂.heapLimit = m₁.heapLimit → m₂.depth = m₁.depth →
    (∀ b, b < 2 ^ 64 → foot b → m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) →
    f args m₁ = .ok (m₁', rs) →
    ∃ m₂', f args m₂ = .ok (m₂', rs) ∧ Writes m₂ m₂' a len ∧
      ∀ b, InRange a len b → m₂'.byte (UInt64.ofNat b) = m₁'.byte (UInt64.ofNat b)

/-- The footprint of a kernel `(rp, ap, bp, n)` that writes `n` words: the two sources. -/
def LinearReads (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    ReadsOnly f (args3 rp ap bp n) m (fun b => InRange ap (8 * n) b ∨ InRange bp (8 * n) b)
      rp (8 * n)

/-- **The read footprint of the kernels.** No kernel theorem gives it: the bridge to the byte theorems has to prove
    it or to keep it as a hypothesis. The entry points of the runtime do not need it. -/
structure KernelReads (E : CallOracle) : Prop where
  add : LinearReads (E (sym addName))
  sub : LinearReads (E (sym subName))
  mul : ∀ m rp up vp us vs, MulPre m rp up vp us vs →
    ReadsOnly (E (sym mulName)) (mulArgs rp up vp us.length vs.length) m
      (fun b => InRange up (8 * us.length) b ∨ InRange vp (8 * vs.length) b ∨
        InRange rp (8 * (us.length + vs.length + 1)) b) rp (8 * (us.length + vs.length + 1))
  cmp : ∀ m rp ap bp as bs n, CmpPre m rp ap bp as bs n →
    ReadsOnly (E (sym cmpName)) (args3 rp ap bp n) m
      (fun b => InRange ap (8 * n) b ∨ InRange bp (8 * n) b ∨ InRange rp 8 b) rp 8
  and : LinearReads (E (sym andName))
  ior : LinearReads (E (sym iorName))
  xor : LinearReads (E (sym xorName))
  shift : ∀ m rp up us sh lo, ShiftPre m rp up us sh lo →
    ReadsOnly (E (sym shiftName)) (shiftArgs rp up us.length sh) m
      (fun b => InRange up (8 * us.length) b ∨ InRange rp 8 b) rp (8 * (us.length + 1))

/-! ## An oracle that meets the models -/

/-- Stores the words `ws` at `rp` and returns `rv`. -/
def storeRet (m : MemoryState) (rp : Nat) (ws : List Nat) (rv : RuntimeValue) :
    Interp (MemoryState × Array RuntimeValue) := do
  let m ← storeLimbs m rp ws
  return (m, #[rv])

/-- A kernel `(rp, ap, bp, n)`: result words and returned value from the two source arrays. -/
def linearK (g : Nat → List Nat → List Nat → List Nat × RuntimeValue) : Ext := fun args m =>
  match args.toList with
  | [.addr (.val rp), .addr (.val ap), .addr (.val bp), .int 64 (.val n)] =>
    let r := g n.toNat (readWords m ap.address.toNat n.toNat) (readWords m bp.address.toNat n.toNat)
    storeRet m rp.address.toNat r.1 r.2
  | _ => .fail none

def addK (n : Nat) (as bs : List Nat) : List Nat × RuntimeValue :=
  (toWords n (lval as + lval bs), argWord ((lval as + lval bs) / 2 ^ (64 * n)))

def subK (n : Nat) (as bs : List Nat) : List Nat × RuntimeValue :=
  (toWords n (lval as + 2 ^ (64 * n) - lval bs), argWord (if lval as < lval bs then 1 else 0))

def cmpK (_ : Nat) (as bs : List Nat) : List Nat × RuntimeValue :=
  ([signWord (compare (lval as) (lval bs))], argWord 0)

def bitK (op : Nat → Nat → Nat) (_ : Nat) (as bs : List Nat) : List Nat × RuntimeValue :=
  (List.zipWith op as bs, argWord 0)

def mulK : Ext := fun args m =>
  match args.toList with
  | [.addr (.val rp), .addr (.val up), .addr (.val vp), .int 64 (.val un), .int 64 (.val vn)] =>
    storeRet m rp.address.toNat (toWords (un.toNat + vn.toNat)
      (lval (readWords m up.address.toNat un.toNat) *
        lval (readWords m vp.address.toNat vn.toNat)) ++ [0]) (argWord 0)
  | _ => .fail none

def shiftK : Ext := fun args m =>
  match args.toList with
  | [.addr (.val rp), .addr (.val up), .int 64 (.val n), .int 64 (.val sh)] =>
    storeRet m rp.address.toNat (toWords (n.toNat + 1)
      (lval (readWords m up.address.toNat n.toNat) * 2 ^ sh.toNat +
        readLE m rp.address.toNat 8)) (argWord 0)
  | _ => .fail none

/-- The kernels, computed on numbers; every other symbol fails. -/
def kernelOracle : CallOracle := fun s =>
  if s = sym addName then linearK addK
  else if s = sym subName then linearK subK
  else if s = sym mulName then mulK
  else if s = sym cmpName then linearK cmpK
  else if s = sym andName then linearK (bitK (· &&& ·))
  else if s = sym iorName then linearK (bitK (· ||| ·))
  else if s = sym xorName then linearK (bitK (· ^^^ ·))
  else if s = sym shiftName then shiftK
  else fun _ _ => .fail none

theorem kernelOracle_eqs :
    kernelOracle (sym addName) = linearK addK ∧ kernelOracle (sym subName) = linearK subK ∧
    kernelOracle (sym mulName) = mulK ∧ kernelOracle (sym cmpName) = linearK cmpK ∧
    kernelOracle (sym andName) = linearK (bitK (· &&& ·)) ∧
    kernelOracle (sym iorName) = linearK (bitK (· ||| ·)) ∧
    kernelOracle (sym xorName) = linearK (bitK (· ^^^ ·)) ∧
    kernelOracle (sym shiftName) = shiftK := by
  have h : ∀ {a b : String}, a ≠ b → (sym a = sym b) = False := fun h => eq_false (sym_ne h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := decide) only [kernelOracle, h, ite_true, ite_false]

theorem argPtr_addr {a : Nat} (h : a < 2 ^ 64) : (ptrAt a).address.toNat = a := ptrAt_address h

theorem word_toNat {n : Nat} (h : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem live_ne_zero {m : MemoryState} {a k : Nat} (hinv : HeapInv m) (h : LiveHolds m a k)
    (hk : 0 < k) : a ≠ 0 := by
  obtain ⟨o, ho, -, h1, h2, -⟩ := h
  have := (hinv.2 o ho).2
  omega

/-- `storeRet` into a live array: it returns, writes the words, and nothing else. -/
theorem storeRet_ok {m : MemoryState} {rp : Nat} {ws : List Nat} (rv : RuntimeValue)
    (hinv : HeapInv m) (hl : Limbs ws) (hr : LiveHolds m rp (8 * ws.length)) :
    ∃ m', storeRet m rp ws rv = .ok (m', #[rv]) ∧ Writes m m' rp (8 * ws.length) ∧
      WordsAt m' rp ws := by
  cases ws with
  | nil =>
    exact ⟨m, rfl, Writes.refl _ _ _, hr, hl, fun k hk => absurd hk (by simp)⟩
  | cons w ws =>
    obtain ⟨m', h1, h2, h3⟩ := storeLimbs_ok hl hr (live_ne_zero hinv hr (by simp))
    exact ⟨m', by simp only [storeRet, h1, Interp.bind_ok]; rfl, h2, hr.congr h2.objects, hl, h3⟩

/-- A byte of an array of words. -/
theorem WordsAt.byte_eq {m m' : MemoryState} {a b : Nat} {ws : List Nat} (h : WordsAt m a ws)
    (h' : WordsAt m' a ws) (hb : InRange a (8 * ws.length) b) :
    m'.byte (UInt64.ofNat b) = m.byte (UInt64.ofNat b) := by
  obtain ⟨h1, h2⟩ := hb
  have hk : (b - a) / 8 < ws.length := by omega
  have e : b = a + 8 * ((b - a) / 8) + (b - a) % 8 := by omega
  rw [e, h.2.2 _ hk _ (by omega), h'.2.2 _ hk _ (by omega)]

/-- The footprint of a function that stores words computed from the bytes in `foot`. -/
theorem reads_of_store {f : Ext} {args : Array RuntimeValue} {m₁ : MemoryState}
    {foot : Nat → Prop} {rp len : Nat} {ws : List Nat} {rv : RuntimeValue} (hinv : HeapInv m₁)
    (hl : Limbs ws) (hr : LiveHolds m₁ rp (8 * ws.length)) (hlen : 8 * ws.length = len)
    (hf : ∀ m₂, (∀ b, b < 2 ^ 64 → foot b →
      m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) → f args m₂ = storeRet m₂ rp ws rv) :
    ReadsOnly f args m₁ foot rp len := by
  subst hlen
  intro m₂ m₁' rs ho hg _ _ hb h1
  have hinv₂ : HeapInv m₂ := by unfold HeapInv GlobalsInRange; rw [ho, hg]; exact hinv
  rw [hf m₁ fun _ _ _ => rfl] at h1
  obtain ⟨m₁'', e1, -, w1⟩ := storeRet_ok rv hinv hl hr
  rw [e1] at h1
  obtain ⟨rfl, rfl⟩ : m₁'' = m₁' ∧ #[rv] = rs := by cases h1; exact ⟨rfl, rfl⟩
  obtain ⟨m₂', e2, hw2, w2⟩ := storeRet_ok rv hinv₂ hl (hr.congr ho)
  exact ⟨m₂', by rw [hf m₂ hb, e2], hw2, fun b hb' => w1.byte_eq w2 hb'⟩

/-- The run of `linearK g` from arrays that hold `as` and `bs`. -/
theorem linearK_run {g : Nat → List Nat → List Nat → List Nat × RuntimeValue}
    {m₁ m₂ : MemoryState} {rp ap bp n : Nat} {as bs : List Nat} (la : as.length = n)
    (lb : bs.length = n) (ha : WordsAt m₁ ap as) (hb : WordsAt m₁ bp bs) (hrp : rp < 2 ^ 64)
    (hbt : ∀ b, b < 2 ^ 64 → (InRange ap (8 * n) b ∨ InRange bp (8 * n) b) →
      m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) :
    linearK g (args3 rp ap bp n) m₂ = storeRet m₂ rp (g n as bs).1 (g n as bs).2 := by
  have h1 := ha.1.lt
  have h2 := hb.1.lt
  rw [la] at h1; rw [lb] at h2
  have ra : readWords m₂ ap n = as := by
    rw [readWords_congr n ap fun b hb1 hb2 => hbt b (by omega) (.inl ⟨hb1, hb2⟩), ← la]
    exact ha.readWords_eq
  have rb : readWords m₂ bp n = bs := by
    rw [readWords_congr n bp fun b hb1 hb2 => hbt b (by omega) (.inr ⟨hb1, hb2⟩), ← lb]
    exact hb.readWords_eq
  simp only [linearK, args3, argPtr, argWord, argPtr_addr hrp,
    argPtr_addr (show ap < 2 ^ 64 by omega), argPtr_addr (show bp < 2 ^ 64 by omega),
    word_toNat (show n < 2 ^ 64 by omega), ra, rb]

theorem LinearPre.run {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n)
    (g : Nat → List Nat → List Nat → List Nat × RuntimeValue) (hl : Limbs (g n as bs).1)
    (hlen : (g n as bs).1.length = n) :
    (∃ m', linearK g (args3 rp ap bp n) m = .ok (m', #[(g n as bs).2]) ∧
      Writes m m' rp (8 * n) ∧ WordsAt m' rp (g n as bs).1) ∧
    ReadsOnly (linearK g) (args3 rp ap bp n) m
      (fun b => InRange ap (8 * n) b ∨ InRange bp (8 * n) b) rp (8 * n) := by
  have hrp : rp < 2 ^ 64 := by have := h.r.lt; omega
  have hr : LiveHolds m rp (8 * (g n as bs).1.length) := by rw [hlen]; exact h.r
  constructor
  · obtain ⟨m', h1, h2, h3⟩ := storeRet_ok (g n as bs).2 h.inv hl hr
    rw [hlen] at h2
    exact ⟨m', by rw [linearK_run h.la h.lb h.a h.b hrp fun _ _ _ => rfl, h1], h2, h3⟩
  · exact reads_of_store h.inv hl hr (by rw [hlen]) fun m₂ hb =>
      linearK_run h.la h.lb h.a h.b hrp hb

theorem limbs_zipWith {op : Nat → Nat → Nat} (hop : ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 →
    op x y < 2 ^ 64) : ∀ {as bs : List Nat}, Limbs as → Limbs bs → Limbs (List.zipWith op as bs)
  | [], _, _, _ => by simpa using Limbs.nil
  | _ :: _, [], _, _ => by simpa using Limbs.nil
  | x :: xs, y :: ys, ha, hb => by
    obtain ⟨h1, h2⟩ := limbs_cons.mp ha
    obtain ⟨h3, h4⟩ := limbs_cons.mp hb
    rw [List.zipWith_cons_cons]
    exact limbs_cons.mpr ⟨hop x y h1 h3, limbs_zipWith hop h2 h4⟩

theorem signWord_lt (o : Ordering) : signWord o < 2 ^ 64 := by cases o <;> decide

theorem bit_run {op : Nat → Nat → Nat} (hop : ∀ x y, x < 2 ^ 64 → y < 2 ^ 64 → op x y < 2 ^ 64)
    {m : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : LinearPre m rp ap bp as bs n) :
    (∃ m', linearK (bitK op) (args3 rp ap bp n) m = .ok (m', #[argWord 0]) ∧
      Writes m m' rp (8 * n) ∧ WordsAt m' rp (List.zipWith op as bs)) ∧
    ReadsOnly (linearK (bitK op)) (args3 rp ap bp n) m
      (fun b => InRange ap (8 * n) b ∨ InRange bp (8 * n) b) rp (8 * n) :=
  h.run (bitK op) (limbs_zipWith hop h.a.2.1 h.b.2.1) (by simp [bitK, h.la, h.lb])

theorem and_lt (x y : Nat) (hx : x < 2 ^ 64) (_ : y < 2 ^ 64) : x &&& y < 2 ^ 64 :=
  Nat.lt_of_le_of_lt Nat.and_le_left hx
theorem or_lt (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x ||| y < 2 ^ 64 :=
  Nat.or_lt_two_pow hx hy
theorem xor_lt (x y : Nat) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : x ^^^ y < 2 ^ 64 :=
  Nat.xor_lt_two_pow hx hy

theorem cmp_run {m₁ m₂ : MemoryState} {rp ap bp n : Nat} {as bs : List Nat}
    (h : CmpPre m₁ rp ap bp as bs n)
    (hbt : ∀ b, b < 2 ^ 64 → (InRange ap (8 * n) b ∨ InRange bp (8 * n) b ∨ InRange rp 8 b) →
      m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) :
    linearK cmpK (args3 rp ap bp n) m₂ =
      storeRet m₂ rp [signWord (compare (lval as) (lval bs))] (argWord 0) :=
  linearK_run h.la h.lb h.a h.b (by have := h.r.1.lt; simp at this; omega)
    fun b hb hr => hbt b hb (hr.imp id .inl)

theorem mul_lt {us vs : List Nat} (hu : Limbs us) (hv : Limbs vs) :
    lval us * lval vs < 2 ^ (64 * (us.length + vs.length)) := by
  rw [Nat.mul_add, Nat.pow_add]
  exact Nat.mul_lt_mul'' (lval_lt hu) (lval_lt hv)

theorem mul_run {m₁ m₂ : MemoryState} {rp up vp : Nat} {us vs : List Nat}
    (h : MulPre m₁ rp up vp us vs)
    (hbt : ∀ b, b < 2 ^ 64 → (InRange up (8 * us.length) b ∨ InRange vp (8 * vs.length) b ∨
      InRange rp (8 * (us.length + vs.length + 1)) b) →
      m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) :
    mulK (mulArgs rp up vp us.length vs.length) m₂ =
      storeRet m₂ rp (toWords (us.length + vs.length) (lval us * lval vs) ++ [0]) (argWord 0) := by
  have h1 := h.u.1.lt
  have h2 := h.v.1.lt
  have h3 := h.r.1.lt
  have ru : readWords m₂ up us.length = us := by
    rw [readWords_congr _ up fun b hb1 hb2 => hbt b (by omega) (.inl ⟨hb1, hb2⟩)]
    exact h.u.readWords_eq
  have rv : readWords m₂ vp vs.length = vs := by
    rw [readWords_congr _ vp fun b hb1 hb2 => hbt b (by omega) (.inr (.inl ⟨hb1, hb2⟩))]
    exact h.v.readWords_eq
  simp only [mulK, mulArgs, argPtr, argWord, argPtr_addr (show rp < 2 ^ 64 by omega),
    argPtr_addr (show up < 2 ^ 64 by omega), argPtr_addr (show vp < 2 ^ 64 by omega),
    word_toNat (show us.length < 2 ^ 64 by omega), word_toNat (show vs.length < 2 ^ 64 by omega),
    ru, rv]

theorem MulPre.facts {m : MemoryState} {rp up vp : Nat} {us vs : List Nat}
    (h : MulPre m rp up vp us vs) :
    Limbs (toWords (us.length + vs.length) (lval us * lval vs) ++ [0]) ∧
      (toWords (us.length + vs.length) (lval us * lval vs) ++ [0]).length =
        us.length + vs.length + 1 ∧ LiveHolds m rp (8 * (us.length + vs.length + 1)) := by
  refine ⟨limbs_append.mpr ⟨limbs_toWords _ _, limbs_replicate_zero 1⟩, by simp, ?_⟩
  have := h.r.1
  rwa [List.length_replicate] at this

theorem shift_run {m₁ m₂ : MemoryState} {rp up : Nat} {us : List Nat} {sh lo : Nat}
    (h : ShiftPre m₁ rp up us sh lo)
    (hbt : ∀ b, b < 2 ^ 64 → (InRange up (8 * us.length) b ∨ InRange rp 8 b) →
      m₂.byte (UInt64.ofNat b) = m₁.byte (UInt64.ofNat b)) :
    shiftK (shiftArgs rp up us.length sh) m₂ =
      storeRet m₂ rp (toWords (us.length + 1) (lval us * 2 ^ sh + lo)) (argWord 0) := by
  have h1 := h.u.1.lt
  have h3 := h.r.lt
  have hs := h.sh64
  have ru : readWords m₂ up us.length = us := by
    rw [readWords_congr _ up fun b hb1 hb2 => hbt b (by omega) (.inl ⟨hb1, hb2⟩)]
    exact h.u.readWords_eq
  have r0 : readLE m₂ rp 8 = lo := by
    rw [readLE_congr 8 rp fun b hb1 hb2 => hbt b (by omega) (.inr ⟨hb1, hb2⟩)]
    have := h.r0.readWords_eq
    simpa [readWords] using this
  simp only [shiftK, shiftArgs, argPtr, argWord, argPtr_addr (show rp < 2 ^ 64 by omega),
    argPtr_addr (show up < 2 ^ 64 by omega), word_toNat (show us.length < 2 ^ 64 by omega),
    word_toNat (show sh < 2 ^ 64 by omega), ru, r0]

theorem shift_lt {us : List Nat} {sh lo : Nat} (hu : Limbs us) (hs : sh < 64)
    (hlo : lo < 2 ^ sh) : lval us * 2 ^ sh + lo < 2 ^ (64 * (us.length + 1)) := by
  have h1 := lval_lt hu
  calc lval us * 2 ^ sh + lo < lval us * 2 ^ sh + 2 ^ sh := by omega
    _ = (lval us + 1) * 2 ^ sh := by rw [Nat.add_mul, Nat.one_mul]
    _ ≤ 2 ^ (64 * us.length) * 2 ^ 64 :=
      Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 2 ^ (64 * (us.length + 1)) := by rw [pow64_succ, Nat.mul_comm]

/-- **`KernelModels` is satisfiable** by an oracle whose kernels return. -/
theorem kernelOracle_models : KernelModels kernelOracle := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := kernelOracle_eqs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := (h.run addK (limbs_toWords _ _) (toWords_length _ _)).1
    have ha := lval_lt h.a.2.1
    have hb := lval_lt h.b.2.1
    rw [h.la] at ha; rw [h.lb] at hb
    refine ⟨m', _, _, h1, h2, toWords_length _ _, h3, ?_, ?_⟩
    · exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
    · rw [lval_toWords, Nat.mul_comm (_ / _)]; exact Nat.mod_add_div _ _
  · rw [e2]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := (h.run subK (limbs_toWords _ _) (toWords_length _ _)).1
    have ha := lval_lt h.a.2.1
    have hb := lval_lt h.b.2.1
    rw [h.la] at ha; rw [h.lb] at hb
    refine ⟨m', _, _, h1, h2, toWords_length _ _, h3, by split <;> omega, ?_⟩
    rw [lval_toWords]
    split
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show lval as + 2 ^ (64 * n) - lval bs = lval as - lval bs + 2 ^ (64 * n) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      omega
  · rw [e3]
    intro m rp up vp us vs h
    obtain ⟨f1, f2, f3⟩ := h.facts
    obtain ⟨m', h1, h2, h3⟩ := storeRet_ok (argWord 0) h.inv f1 (by rw [f2]; exact f3)
    rw [f2] at h2
    exact ⟨m', _, _, by rw [mul_run h fun _ _ _ => rfl, h1], h2, toWords_length _ _, h3,
      lval_toWords_of_lt (mul_lt h.u.2.1 h.v.2.1)⟩
  · rw [e4]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := storeRet_ok (argWord 0) h.inv
      (ws := [signWord (compare (lval as) (lval bs))])
      (limbs_cons.mpr ⟨signWord_lt _, Limbs.nil⟩) (by simpa using h.r.1)
    exact ⟨m', _, by rw [cmp_run h fun _ _ _ => rfl, h1], h2, h3⟩
  · rw [e5]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := (bit_run and_lt h).1
    exact ⟨m', _, h1, h2, h3⟩
  · rw [e6]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := (bit_run or_lt h).1
    exact ⟨m', _, h1, h2, h3⟩
  · rw [e7]
    intro m rp ap bp as bs n h
    obtain ⟨m', h1, h2, h3⟩ := (bit_run xor_lt h).1
    exact ⟨m', _, h1, h2, h3⟩
  · rw [e8]
    intro m rp up us sh lo h
    obtain ⟨m', h1, h2, h3⟩ := storeRet_ok (argWord 0) h.inv
      (limbs_toWords (us.length + 1) (lval us * 2 ^ sh + lo))
      (by rw [toWords_length]; exact h.r)
    rw [toWords_length] at h2
    exact ⟨m', _, _, by rw [shift_run h fun _ _ _ => rfl, h1], h2, toWords_length _ _, h3,
      lval_toWords_of_lt (shift_lt h.u.2.1 h.sh64 h.lo_lt)⟩

theorem storeLimbs_keeps : ∀ {ls : List Nat} {m m' : MemoryState} {a : Nat},
    storeLimbs m a ls = .ok m' → m'.objects = m.objects ∧ m'.depth = m.depth
  | [], _, _, _, h => by cases h; exact ⟨rfl, rfl⟩
  | x :: xs, m, m', a, h => by
    simp only [storeLimbs] at h
    obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
    obtain ⟨o1, -, -, d1⟩ := MemoryState.llvmStore_objects h1
    obtain ⟨o2, d2⟩ := storeLimbs_keeps h2
    exact ⟨o2.trans o1, d2.trans d1⟩

theorem storeRet_nla {m : MemoryState} {rp : Nat} {ws : List Nat} {rv : RuntimeValue}
    {r : MemoryState × Array RuntimeValue} (h : storeRet m rp ws rv = .ok r) (hm : NLA m) :
    NLA r.1 ∧ r.1.depth = m.depth := by
  unfold storeRet at h
  obtain ⟨m1, h1, h2⟩ := Interp.bind_eq_ok h
  cases h2
  obtain ⟨o, d⟩ := storeLimbs_keeps h1
  exact ⟨hm.of_objects o d, d⟩

theorem linearK_nla {g : Nat → List Nat → List Nat → List Nat × RuntimeValue}
    {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : linearK g a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold linearK at h
  split at h
  · exact storeRet_nla h hm
  · cases h

theorem mulK_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : mulK a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold mulK at h
  split at h
  · exact storeRet_nla h hm
  · cases h

theorem shiftK_nla {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : shiftK a m = .ok r) (hm : NLA m) : NLA r.1 ∧ r.1.depth = m.depth := by
  unfold shiftK at h
  split at h
  · exact storeRet_nla h hm
  · cases h

/-- **`KernelNLA` is satisfiable**, by the same oracle. -/
theorem kernelOracle_nla : KernelNLA kernelOracle := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := kernelOracle_eqs
  intro n hn a m r h hm
  simp only [kernelNames, List.mem_cons, List.not_mem_nil, or_false] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [e1] at h; exact linearK_nla h hm
  · rw [e2] at h; exact linearK_nla h hm
  · rw [e3] at h; exact mulK_nla h hm
  · rw [e4] at h; exact linearK_nla h hm
  · rw [e5] at h; exact linearK_nla h hm
  · rw [e6] at h; exact linearK_nla h hm
  · rw [e7] at h; exact linearK_nla h hm
  · rw [e8] at h; exact shiftK_nla h hm

/-- **`KernelReads` is satisfiable**, by the same oracle. -/
theorem kernelOracle_reads : KernelReads kernelOracle := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := kernelOracle_eqs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact fun m rp ap bp as bs n h =>
      (h.run addK (limbs_toWords _ _) (toWords_length _ _)).2
  · rw [e2]; exact fun m rp ap bp as bs n h =>
      (h.run subK (limbs_toWords _ _) (toWords_length _ _)).2
  · rw [e3]
    intro m rp up vp us vs h
    obtain ⟨f1, f2, f3⟩ := h.facts
    exact reads_of_store h.inv f1 (by rw [f2]; exact f3) (by rw [f2]) fun m₂ hb => mul_run h hb
  · rw [e4]
    intro m rp ap bp as bs n h
    exact reads_of_store h.inv (limbs_cons.mpr ⟨signWord_lt _, Limbs.nil⟩)
      (by simpa using h.r.1) rfl fun m₂ hb => cmp_run h hb
  · rw [e5]; exact fun m rp ap bp as bs n h => (bit_run and_lt h).2
  · rw [e6]; exact fun m rp ap bp as bs n h => (bit_run or_lt h).2
  · rw [e7]; exact fun m rp ap bp as bs n h => (bit_run xor_lt h).2
  · rw [e8]
    intro m rp up us sh lo h
    exact reads_of_store h.inv (limbs_toWords _ _) (by rw [toWords_length]; exact h.r)
      (by rw [toWords_length]) fun m₂ hb => shift_run h hb

end PureVeir.Proof.Mpn
