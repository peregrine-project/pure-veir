module

public import PureVeir.Proof.RcMain.PrimKnot
public import PureVeir.Proof.RcBig.PrimBig
public import PureVeir.Proof.RcFree.KnotDef
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all PureVeir.Compiler.Mlir
import all Lean.Compiler.LCNF.Basic

/-!
# The contract of a runtime with counted numbers, and the emitted builtins over it

The entry points borrow their arguments and return one owned result. `CntMem A m r`: the memory `r.1` after
a call in `m` whose result is `r.2`; `A` are the pointers among the arguments. In each case every heap
object that the call made is dead at the end, but the new number and its digits:
* the memory only grew, and a returned pointer is a box;
* the result is an argument, which has one reference more;
* the result is a new number object with count 1.

In a mode with uncounted numbers (`NumM`) the counts are those of `CntOK`, and only a tidy mode says which
objects are dead.

`RtCnt N E`: the oracle `E` meets this at the entry points that the builtins of `natPrimsC` call, for
arguments that are boxes or counted number objects (`NumArg`), and that a number it returns is the right one. A run may
fail (`OkOrFail`): an oracle that always fails meets `RtCnt` (`rtCnt_fail`). `RcRet.RtCnt` says that the runs return.

`builtinRun_lit`: every emitted builtin of `natPrimsC` meets the same contract.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (Grow enterF)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

/-! ## The contract -/

variable [NumM]

/-- The memory grew, and every new heap object is dead (in a tidy mode). Nothing is said of new objects that belong to a
    frame; `RcRet.NoFrame` excludes them. -/
structure Quiet (m m' : MemoryState) : Prop where
  grow : Grow m m'
  dead : NumM.tidy → ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    o.frame = none → o.live = false

/-- The entry `e` is a new number object of `m'` with the count of one reference; it and its digits are, in a
    tidy mode, the only new live
    heap objects. -/
structure NewNum (m m' : MemoryState) (e : CEnt) : Prop where
  grow : Grow m m'
  num : ∃ c, CNum m' e c ∧ CntOK 1 c
  new : ∀ i ∈ idxs e, m.objects.size ≤ i
  dead : NumM.tidy → ∀ (j : Nat) (o : MemoryObject), m'.objects[j]? = some o → m.objects.size ≤ j →
    o.frame = none → o.live = true → j ∈ idxs e

/-- The memory after a call of an entry point. -/
def CntMem (A : Pointer → Prop) (m : MemoryState) (r : MemoryState × Array RuntimeValue) : Prop :=
  HeapInv r.1 ∧
  ((Quiet m r.1 ∧ ∀ p : Pointer, r.2 = #[.addr (.val p)] → p.address.toNat % 2 = 1) ∨
   (∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ A p ∧ p.address.toNat % 2 = 0 ∧ ∃ m₁, Quiet m m₁ ∧
      SameOutside m₁ r.1 p.address.toNat 4 ∧
      ∀ n c, BytesVal m p.address.toNat 4 c → CntOK n c →
        ∃ c', BytesVal r.1 p.address.toNat 4 c' ∧ CntOK (n + 1) c') ∨
   (∃ (p : Pointer) (e : CEnt), r.2 = #[.addr (.val p)] ∧ e.a = p.address.toNat ∧ NewNum m r.1 e))

theorem CntMem.mono {A A' : Pointer → Prop} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : CntMem A m r) (hA : ∀ p, A p → A' p) : CntMem A' m r :=
  ⟨h.1, h.2.imp id (.imp (fun ⟨p, h1, h2, h3⟩ => ⟨p, h1, hA p h2, h3⟩) id)⟩

/-- An argument: a box, or a number object with `n ≥ 1` references; under `inc` their number can grow. -/
def NumArg (inc : Prop) (m : MemoryState) (p : Pointer) : Prop :=
  p.address.toNat % 2 = 1 ∨ ∃ (e : CEnt) (n c : Nat), e.a = p.address.toNat ∧ CNum m e c ∧ CntOK n c ∧ 1 ≤ n ∧
    (inc → n + 1 < 2 ^ 32)

theorem NumArg.imp {i i' : Prop} (hi : i' → i) {m : MemoryState} {p : Pointer} (h : NumArg i m p) :
    NumArg i' m p :=
  Or.imp id (fun ⟨e, n, c, h1, h2, h4, h5, h3⟩ => ⟨e, n, c, h1, h2, h4, h5, fun h => h3 (hi h)⟩) h

theorem NumArg.enter {i : Prop} {m : MemoryState} {p : Pointer} (h : NumArg i m p) :
    NumArg i (enterF m) p :=
  Or.imp id (fun ⟨e, n, c, h1, h2, h3⟩ => ⟨e, n, c, h1, (DFrame.depth [] m _).cNum h2 (by simp) (by simp), h3⟩) h

/-- Two arguments that are different number objects have different heap objects, digits included. -/
def NumSep (m : MemoryState) (p q : Pointer) : Prop :=
  p.address.toNat % 2 = 1 ∨ q.address.toNat % 2 = 1 ∨ p = q ∨ ∃ (e e' : CEnt) (n n' : Nat),
    e.a = p.address.toNat ∧ e'.a = q.address.toNat ∧ CNum m e n ∧ CNum m e' n' ∧ Sep e e'

theorem NumSep.enter {m : MemoryState} {p q : Pointer} (h : NumSep m p q) : NumSep (enterF m) p q :=
  Or.imp id (Or.imp id (Or.imp id fun ⟨e, e', n, n', h1, h2, h3, h4, h5⟩ =>
    ⟨e, e', n, n', h1, h2, (DFrame.depth [] m _).cNum h3 (by simp) (by simp),
      (DFrame.depth [] m _).cNum h4 (by simp) (by simp), h5⟩)) h

/-- An entry point of the runtime. -/
abbrev Entry := Array RuntimeValue → MemoryState → Interp (MemoryState × Array RuntimeValue)

/-- A binary entry point with a number result, for operands with `P`. -/
def CFn2 (N : NatRep) (f : Entry) (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NatObj N m p.address.toNat a →
    NatObj N m q.address.toNat b → NumArg True m p → NumArg True m q → NumSep m p q → P a b →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      CntMem (fun x => x = p ∨ x = q) m r ∧
        ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op a b)

/-- As `CFn2`, for an entry point of one number. -/
def CFn1 (N : NatRep) (f : Entry) (op : Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (p : Pointer) (a : Nat), HeapInv m → NatObj N m p.address.toNat a → NumArg True m p →
    OkOrFail (f #[.addr (.val p)] m) fun r =>
      CntMem (fun x => x = p) m r ∧ ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj N r.1 x.address.toNat (op a)

/-- A comparison. -/
def CCmp2 (N : NatRep) (f : Entry) (rel : Nat → Nat → Bool) : Prop :=
  ∀ (m : MemoryState) (p q : Pointer) (a b : Nat), HeapInv m → NatObj N m p.address.toNat a →
    NatObj N m q.address.toNat b → NumArg False m p → NumArg False m q → NumSep m p q →
    (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[.addr (.val p), .addr (.val q)] m) fun r =>
      CntMem (fun _ => False) m r ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0)))]

/-- One operand is a number object. -/
def BigArg (a b : Nat) : Prop := 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b

/-- **The contract of a runtime with counted numbers.** -/
structure RtCnt (N : NatRep) (E : CallOracle) : Prop where
  add : CFn2 N (E (sym "lean_nat_big_add")) BigArg (· + ·)
  sub : CFn2 N (E (sym "lean_nat_big_sub")) BigArg (· - ·)
  mul : CFn2 N (E (sym "lean_nat_big_mul")) BigArg (· * ·)
  div : CFn2 N (E (sym "lean_nat_big_div")) BigArg (· / ·)
  mod : CFn2 N (E (sym "lean_nat_big_mod")) BigArg (· % ·)
  eq : CCmp2 N (E (sym "lean_nat_big_eq")) fun a b => decide (a = b)
  lt : CCmp2 N (E (sym "lean_nat_big_lt")) fun a b => decide (a < b)
  le : CCmp2 N (E (sym "lean_nat_big_le")) fun a b => decide (a ≤ b)
  word : ∀ (m : MemoryState) (x : BitVec 64), HeapInv m → 2 ^ 63 ≤ x.toNat →
    OkOrFail (E (sym "lean_big_usize_to_nat") #[.int 64 (.val x)] m) fun r =>
      CntMem (fun _ => False) m r ∧
        ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ NatObj N r.1 p.address.toNat x.toNat
  ovf : ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m →
    OkOrFail (E (sym "lean_nat_overflow_mul") #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      CntMem (fun _ => False) m r ∧
        ∃ p : Pointer, r.2 = #[.addr (.val p)] ∧ NatObj N r.1 p.address.toNat (x.toNat * y.toNat)
  pow : CFn2 N (E (sym "lean_nat_pow")) (fun _ _ => True) (· ^ ·)
  shiftl : CFn2 N (E (sym "lean_nat_shiftl")) (fun _ _ => True) (· <<< ·)
  shiftr : CFn2 N (E (sym "lean_nat_big_shiftr")) BigArg (· >>> ·)
  bit : ∀ o : BitOp, CFn2 N (E (sym o.big)) BigArg o.sem
  gcd : CFn2 N (E (sym "lean_nat_gcd")) (fun _ _ => True) Nat.gcd
  log2 : CFn1 N (E (sym "lean_nat_log2")) Nat.log2

/-- Whether the digits of every number of a runtime with counts are the start of a heap object: so for the
    runtime of VeIR functions (`Proof/RcNumRt`), not for the wrapper `cntRt`, whose long division leaves them
    inside a work array. -/
class StartM where
  start : Prop
  /-- The addresses of a number object and of its digits are 8 modulo 16. -/
  al : Prop

/-- **The mode of `compileProgRCN`**: `pg_dec` frees numbers, their counts are exact, and the runtime leaves
    no work object. -/
def cntMode [StartM] : NumM := ⟨false, .counted, True, StartM.start, StartM.al, fun h => nomatch h⟩

/-- The names of `RtCnt`. -/
def cntNames : List String :=
  ["lean_nat_big_add", "lean_nat_big_sub", "lean_nat_big_mul", "lean_nat_big_div", "lean_nat_big_mod",
   "lean_nat_big_eq", "lean_nat_big_lt", "lean_nat_big_le", "lean_big_usize_to_nat",
   "lean_nat_overflow_mul", "lean_nat_pow", "lean_nat_shiftl", "lean_nat_big_shiftr",
   "lean_nat_big_land", "lean_nat_big_lor", "lean_nat_big_xor", "lean_nat_gcd", "lean_nat_log2"]

/-- An oracle that fails or answers as `E` at each entry point keeps the contract. -/
theorem RtCnt.of_failOr {N : NatRep} {E E' : CallOracle} (h : RtCnt N E)
    (he : ∀ s ∈ cntNames, ∀ a m, (∃ op, E' (sym s) a m = .fail op) ∨ E' (sym s) a m = E (sym s) a m) :
    RtCnt N E' := by
  have k : ∀ s ∈ cntNames, ∀ a m (Q : MemoryState × Array RuntimeValue → Prop),
      OkOrFail (E (sym s) a m) Q → OkOrFail (E' (sym s) a m) Q := fun s hs a m Q hq => by
    rcases he s hs a m with ⟨op, h1⟩ | h1
    · exact .inl ⟨op, h1⟩
    · rw [h1]; exact hq
  exact ⟨fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.add m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.sub m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.mul m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.div m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.mod m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.eq m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.lt m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.le m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m x h1 h2 => k _ (by simp [cntNames]) _ _ _ (h.word m x h1 h2),
    fun m x y h1 => k _ (by simp [cntNames]) _ _ _ (h.ovf m x y h1),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.pow m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.shiftl m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.shiftr m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun o m p q a b h1 h2 h3 h4 h5 h6 h7 =>
      k _ (by cases o <;> simp [cntNames, BitOp.big]) _ _ _ (h.bit o m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p q a b h1 h2 h3 h4 h5 h6 h7 => k _ (by simp [cntNames]) _ _ _ (h.gcd m p q a b h1 h2 h3 h4 h5 h6 h7),
    fun m p a h1 h2 h3 => k _ (by simp [cntNames]) _ _ _ (h.log2 m p a h1 h2 h3)⟩

theorem Quiet.refl (m : MemoryState) : Quiet m m :=
  ⟨Grow.refl m, fun _ j o hj hs => by have := (Array.getElem?_eq_some_iff.mp hj).1; omega⟩

/-! ## The builtins -/

/-- The result `r` of a builtin called in `m` on `args`. -/
def BuiltinPost (R : RtCtx) (rt : RTy) (w : IVal) (args : Array RuntimeValue) (m : MemoryState)
    (r : MemoryState × Array RuntimeValue) : Prop :=
  ∃ m', r.1 = m'.popFrame m.depth ∧ CntMem (fun p => RuntimeValue.addr (.val p) ∈ args) (enterF m) (m', r.2) ∧
    ∃ rv, r.2 = #[rv] ∧ Rv R m' rt w rv

/-- The specification of an emitted builtin function on numbers of any size. -/
def BuiltinRun (R : RtCtx) (T : MTy → TypeAttr) (f : Name) (ps : List RTy) (rt : RTy) (fn : MFunc) :
    Prop :=
  ∀ (call : CallOracle), RtCnt R.nat call → ∀ (k : Nat) (m : MemoryState)
    (vs : List IVal) (args : List RuntimeValue) (w : IVal), HeapInv m → RvListT R m ps vs args →
    (∀ p : Pointer, .addr (.val p) ∈ args → NumArg (rt = .obj) m p) →
    (∀ p q : Pointer, .addr (.val p) ∈ args → .addr (.val q) ∈ args → NumSep m p q) →
    primRes f vs = some w → OkOrFail (runFuncCFG T call k fn args.toArray m)
      (BuiltinPost R rt w args.toArray m)

section
variable {R : RtCtx} {rt : RTy} {w : IVal} {args : Array RuntimeValue} {m : MemoryState}

/-- A builtin that returns the result of a runtime call. -/
theorem callB {call : CallOracle} {s : String} {a : Array RuntimeValue} {A : Pointer → Prop}
    (ha : ∀ p : Pointer, A p → .addr (.val p) ∈ args)
    (hc : OkOrFail (call (sym s) a (enterF m)) fun r => CntMem A (enterF m) r ∧
      ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) :
    OkOrFail ((call (sym s) a { m with depth := m.depth + 1 }) >>= fun r => match r.2.toList with
        | [rv] => .ok (r.1.popFrame m.depth, #[rv])
        | _ => .fail none) (BuiltinPost R rt w args m) := by
  rcases hc with ⟨e, he⟩ | ⟨⟨m', rs⟩, he, hi, rv, hrs, hq⟩
  · exact .inl ⟨e, by rw [he]; rfl⟩
  · simp only at hrs; subst hrs
    exact .inr ⟨(m'.popFrame m.depth, #[rv]), by rw [he]; rfl, m', rfl, hi.mono ha, rv, rfl, hq⟩

/-- A builtin that changes no memory and returns a value related to `w` in every memory. -/
theorem immB (hinv : HeapInv m) {rv : RuntimeValue} (hrv : ∀ m', Rv R m' rt w rv)
    (hp : ∀ p : Pointer, rv = .addr (.val p) → p.address.toNat % 2 = 1) :
    BuiltinPost R rt w args m (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[rv]) :=
  ⟨enterF m, rfl, ⟨heapInv_depth hinv _, .inl ⟨Quiet.refl _, fun p h => hp p (by simpa using h)⟩⟩, rv, rfl,
    hrv _⟩

theorem boxB (hinv : HeapInv m) {p : Pointer} {c : Nat} (hp : p.address.toNat = 2 * c + 1) :
    BuiltinPost R .obj (.num c) args m
      (({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth, #[.addr (.val p)]) := by
  have h64 := p.address.toNat_lt
  refine immB hinv (fun m' => ?_) fun q h => by cases h; omega
  simp only [Rv, RObj, NatObj, boxWord]
  exact .inl ⟨by omega, hp⟩

theorem imm_of {e : Interp (MemoryState × Array RuntimeValue)} {c : Nat} (hinv : HeapInv m)
    (h : OkOrFail e fun r => r.1 = ({ m with depth := m.depth + 1 } : MemoryState).popFrame m.depth ∧
        ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧ p'.address.toNat = 2 * c + 1) :
    OkOrFail e (BuiltinPost R .obj (.num c) args m) := by
  refine h.imp id fun ⟨r, hr, hm, p', hrs, hp'⟩ => ⟨r, hr, ?_⟩
  obtain ⟨m', rs⟩ := r
  simp only at hm hrs; subst hm hrs
  exact boxB hinv hp'

/-- The model of an entry point with a number result. -/
theorem natRes {n : Nat} {x : Interp (MemoryState × Array RuntimeValue)} {A : Pointer → Prop}
    (h : OkOrFail x fun r => CntMem A m r ∧ ∃ p' : Pointer, r.2 = #[.addr (.val p')] ∧
      NatObj R.nat r.1 p'.address.toNat n) :
    OkOrFail x fun r => CntMem A m r ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj (.num n) rv :=
  h.imp id fun ⟨r, hr, ha, p', hp, hn⟩ => ⟨r, hr, ha, _, hp, by simp only [Rv, RObj]; exact hn⟩

end

variable {R : RtCtx} (T : MTy → TypeAttr)

/-- The slow path of a binary builtin: an argument is a number object. -/
theorem big2B {rt : RTy} {w : IVal} {call : CallOracle} {fn : MFunc} {rty : MTy}
    {g : String} {rest : List MBlock} {A : Pointer → Prop}
    (hb : fn.blocks = natEntry :: natBig rty g :: rest) (k : Nat) (m : MemoryState) (p q : Pointer)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1)) (hA : ∀ x, A x → x = p ∨ x = q)
    (hc : OkOrFail (call (sym g) #[.addr (.val p), .addr (.val q)] (enterF m))
      fun r => CntMem A (enterF m) r ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      (BuiltinPost R rt w #[.addr (.val p), .addr (.val q)] m) := by
  match k with
  | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
  | 1 => exact .inl (run_big2_one T call fn rty g rest hb m p q)
  | k + 2 =>
    rw [run_big2 T call fn rty g rest hb k m p q hev]
    exact callB (fun x hx => by rcases hA x hx with rfl | rfl <;> simp) hc

/-- The slow path with a number result. -/
theorem big2N {call : CallOracle} {fn : MFunc} {g : String} {rest : List MBlock}
    (hb : fn.blocks = natEntry :: natBig .ptr g :: rest) (k : Nat) {m : MemoryState} (hinv : HeapInv m)
    {p q : Pointer} {a b : Nat} (hp : NatObj R.nat m p.address.toNat a)
    (hq : NatObj R.nat m q.address.toNat b) (hap : NumArg (RTy.obj = .obj) m p) (haq : NumArg (RTy.obj = .obj) m q)
    (hsep : NumSep m p q) (hbig : 2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b)
    (hev : ¬ (p.address.toNat % 2 = 1 ∧ q.address.toNat % 2 = 1))
    {op : Nat → Nat → Nat} (hm : CFn2 R.nat (call (sym g)) BigArg op) :
    OkOrFail (runFuncCFG T call k fn #[.addr (.val p), .addr (.val q)] m)
      (BuiltinPost R .obj (.num (op a b)) #[.addr (.val p), .addr (.val q)] m) :=
  big2B T hb k m p q hev (fun _ h => h) (natRes (hm _ p q a b (heapInv_depth hinv _)
    (hp.mono (extends_depth m _)) (hq.mono (extends_depth m _)) (hap.imp fun _ => rfl).enter (haq.imp fun _ => rfl).enter hsep.enter hbig))

theorem cmpB {g : Name} (name : String) {pred : Nat} {pr : LLVM.IntPred}
    (hpr : LLVM.IntPred.fromNat pred = some pr) (gs : String)
    (rel : Nat → Nat → Bool) (hrt : ∀ {N E}, RtCnt N E → CCmp2 N (E (sym gs)) rel)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    {f : Nat → Nat → Val} (hf : natPrims false g = some (nat2 f))
    (hsem : ∀ a b w, a < 2 ^ 63 → b < 2 ^ 63 → ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w →
      w = .num (if LLVM.IntPred.eval pr (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) then 1 else 0))
    (hsemB : ∀ a b w, ofMono? (match f a b with
      | .ctor ``Decidable.intro [_, b, _] => b
      | v => v) = some w → w = .num (if rel a b then 1 else 0)) :
    BuiltinRun R T g [.obj, .obj] (.u 8) (cmpFn name pred gs) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  · have hw' := hsem a b w ha hb hw
    match k with
    | 0 => exact .inl (runFuncCFG_zero T call _ _ m)
    | 1 => exact .inl (run_cmp1 T call name pred pr hpr m hp hq gs)
    | k + 2 =>
      refine .inr ⟨_, run_cmp T call (k + 2) (by omega) name pred pr hpr gs m hp hq, ?_⟩
      refine immB hinv (fun m' => ?_) fun p h => by cases h
      rw [hw']
      exact ⟨rfl, toNat_zext_ofBool _⟩
  · have hw' := hsemB a b w hw
    subst hw'
    refine big2B T rfl k m p q hev (A := fun _ => False) (fun _ h => h.elim) ?_
    rcases hrt hc (enterF m) p q a b (heapInv_depth hinv _)
      (hp0.mono (extends_depth m _)) (hq0.mono (extends_depth m _)) ((hna p (by simp)).imp fun h => h.elim).enter
      ((hna q (by simp)).imp fun h => h.elim).enter (hns p q (by simp) (by simp)).enter hbig with
      h | ⟨⟨m', rs⟩, he, h1, h2⟩
    · exact .inl h
    · simp only at h2; subst h2
      exact .inr ⟨_, he, h1, _, rfl, rfl, by cases rel a b <;> rfl⟩

theorem addB (name : String) : BuiltinRun R T ``Nat.add [.obj, .obj] .obj (addFn name) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_add rfl hres
  have hw' := ofMono_nat hw
  simp only [Bool.false_eq_true, ite_false, Nat.add_zero] at hw'
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.add
  by_cases hk : k < 3
  · exact .inl (run_add_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hab : a + b < 2 ^ 63
  · cases k with
    | zero => exact .inl (run_add_three T call _ m hp hq hab)
    | succ k =>
      obtain ⟨e, he, hok⟩ := run_add T call k name m hp hq ha hb hab
      show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
      rw [he]
      exact imm_of hinv hok
  · show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_add_ovf T call k _ m hp hq ha hb (by omega)]
    have hx : (BitVec.ofNat 64 (a + b)).toNat = a + b := by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hc.word (enterF m) (BitVec.ofNat 64 (a + b)) (heapInv_depth hinv _) (by omega)
    rw [hx] at h1
    exact callB (fun _ h => h.elim) (natRes h1)

theorem subB (name : String) : BuiltinRun R T ``Nat.sub [.obj, .obj] .obj (subFn name) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_sub rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.sub
  by_cases hk : k < 4
  · exact .inl (run_sub_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_sub T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

theorem mulB (name : String) : BuiltinRun R T ``Nat.mul [.obj, .obj] .obj (mulFn name) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_mul rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.mul
  by_cases hk : k < 3
  · exact .inl (run_mul_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  by_cases hs : a ||| b < 2 ^ 31
  case neg =>
    show OkOrFail (runFuncCFG T call (k + 3) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_mul_ovf T call k _ m hp hq ha hb hs]
    have hx : ∀ n, n < 2 ^ 63 → (BitVec.ofNat 64 n).toNat = n := fun n hn => by
      simp only [BitVec.toNat_ofNat]; omega
    have h1 := hc.ovf (enterF m) (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) (heapInv_depth hinv _)
    rw [hx a ha, hx b hb] at h1
    exact callB (fun _ h => h.elim) (natRes h1)
  cases k with
  | zero => exact .inl (run_mul_three T call _ m hp hq ha hb hs)
  | succ k =>
    obtain ⟨e, he, hok⟩ := run_mul T call k name m hp hq ha hb hs
    show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [he]
    exact imm_of hinv hok

theorem divmodB (name : String) (g : Name) (isDiv : Bool)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (if isDiv then a / b else a % b))) :
    BuiltinRun R T g [.obj, .obj] .obj
      (divFn name (if isDiv then "udiv" else "urem") (if isDiv then "c11" else "v9")
        (if isDiv then "lean_nat_big_div" else "lean_nat_big_mod")) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr =>
    cases isDiv with
    | true => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.div
    | false => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.mod
  by_cases hk : k < 4
  · exact .inl (run_div_low T call k hk _ isDiv m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_div T call k name isDiv m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

theorem shrB (name : String) : BuiltinRun R T ``Nat.shiftRight [.obj, .obj] .obj (shrFn name) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims impurePrims_shiftRight rfl hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev hc.shiftr
  by_cases hk : k < 4
  · exact .inl (run_shr_low T call k hk _ m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 4 := ⟨k - 4, by omega⟩
  obtain ⟨e, he, hok⟩ := run_shr T call k name m hp hq ha hb
  show OkOrFail (runFuncCFG T call (k + 4) _ #[.addr (.val p), .addr (.val q)] m) _
  rw [he]
  exact imm_of hinv hok

/-- The builtins of the table `BitOp`. -/
theorem bitB (o : BitOp) (name : String) :
    BuiltinRun R T o.prim [.obj, .obj] .obj (bitFn name o.word o.big) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims o.prim_impure o.prim_nat hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  rcases natObj2_cases hp0 hq0 with ⟨hp, hq, ha, hb⟩ | ⟨hbig, hev⟩
  case inr => exact big2N T rfl k hinv hp0 hq0 (hna p (by simp)) (hna q (by simp)) (hns p q (by simp) (by simp)) hbig hev (hc.bit o)
  by_cases hk : k < 3
  · exact .inl (run_bit_low T call k hk _ _ o.hop m hp hq)
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  obtain ⟨p', he, hp'⟩ := run_bit T call k name _ o.hop m hp hq ha hb (o.sem_lt ha hb)
  exact .inr ⟨_, he, boxB hinv hp'⟩

/-- A builtin that is one call of a runtime entry point. -/
theorem callFnB (name gs : String) (g : Name) (op : Nat → Nat → Nat)
    (hg : impurePrims false g = (Mono.monoNatPrims false g).map ofMono)
    (hf : natPrims false g = some (nat2 fun a b => .nat (op a b)))
    (hmodel : ∀ {N : NatRep} {E : CallOracle}, RtCnt N E → CFn2 N (E (sym gs)) (fun _ _ => True) op) :
    BuiltinRun R T g [.obj, .obj] .obj (callFn name gs) := by
  intro call hc k m vs args w hinv hrl hna hns hres
  obtain ⟨a, b, rfl, hw⟩ := primRes_natPrims hg hf hres
  have hw' := ofMono_nat hw
  subst hw'
  obtain ⟨p, q, rfl, hp0, hq0⟩ := rvList_num2 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p), .addr (.val q)] m) _
    rw [run_call]
    exact callB (fun x hx => by rcases hx with rfl | rfl <;> simp)
      (natRes (hmodel hc _ p q a b (heapInv_depth hinv _) (hp0.mono (extends_depth m _))
        (hq0.mono (extends_depth m _)) ((hna p (by simp)).imp fun _ => rfl).enter
        ((hna q (by simp)).imp fun _ => rfl).enter (hns p q (by simp) (by simp)).enter trivial))

/-- As `callFnB`, for `Nat.log2`. -/
theorem log2B (name : String) : BuiltinRun R T ``Nat.log2 [.obj] .obj (call1Fn name "lean_nat_log2") := by
  intro call hc k m vs args w hinv hrl hna _ hres
  obtain ⟨a, rfl, rfl⟩ := primRes_log2 hres
  obtain ⟨p, rfl, hp0⟩ := rvList_num1 hrl
  cases k with
  | zero => exact .inl (runFuncCFG_zero T call _ _ m)
  | succ k =>
    show OkOrFail (runFuncCFG T call (k + 1) _ #[.addr (.val p)] m) _
    rw [run_call1]
    exact callB (fun x hx => by rw [hx]; simp) (natRes (hc.log2 _ p a (heapInv_depth hinv _)
      (hp0.mono (extends_depth m _)) ((hna p (by simp)).imp fun _ => rfl).enter))

/-- **The emitted function of each builtin of `natPrimsC` meets `BuiltinRun`** at its signature. -/
theorem builtinRun_lit {f : Name} (hf : f ∈ natPrimsC) {ps : List RTy} {rt : RTy}
    (hs : builtinSig f = some (ps, rt)) :
    ∃ fn, primLit f = some fn ∧ BuiltinRun R T f ps rt fn := by
  -- one goal per entry of the list, whatever its length
  revert f
  simp only [natPrimsC, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;>
    (intro hs; simp only [builtinSig, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs)
  · exact ⟨_, rfl, cmpB T _ (pr := .eq) rfl _ (fun a b => decide (a = b))
      (fun h => h.eq) impurePrims_decEq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .eq) rfl _ (fun a b => decide (a = b))
      (fun h => h.eq) impurePrims_beq rfl (fun a b w ha hb h => by
        rw [eval_eq_ofNat ha hb]
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a = b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ult) rfl _ (fun a b => decide (a < b))
      (fun h => h.lt) impurePrims_decLt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ult) rfl _ (fun a b => decide (a < b))
      (fun h => h.lt) impurePrims_blt rfl (fun a b w ha hb h => by
        rw [eval_ult_ofNat ha hb]
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a < b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ule) rfl _ (fun a b => decide (a ≤ b))
      (fun h => h.le) impurePrims_decLe rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [decV, boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, cmpB T _ (pr := .ule) rfl _ (fun a b => decide (a ≤ b))
      (fun h => h.le) impurePrims_ble rfl (fun a b w ha hb h => by
        rw [eval_ule_ofNat ha hb]
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h])
      fun a b w h => by
        by_cases hab : a ≤ b <;> simp [boolV, ofMono?, hab] at h <;> simp [hab, ← h]⟩
  · exact ⟨_, rfl, addB T _⟩
  · exact ⟨_, rfl, subB T _⟩
  · exact ⟨_, rfl, mulB T _⟩
  · exact ⟨_, rfl, divmodB T _ ``Nat.div true impurePrims_div rfl⟩
  · exact ⟨_, rfl, divmodB T _ ``Nat.mod false impurePrims_mod rfl⟩
  · exact ⟨_, rfl, callFnB T _ _ ``Nat.pow (· ^ ·) impurePrims_pow rfl fun h => h.pow⟩
  · exact ⟨_, rfl, callFnB T _ _ ``Nat.shiftLeft (· <<< ·) impurePrims_shiftLeft rfl fun h => h.shiftl⟩
  · exact ⟨_, rfl, shrB T _⟩
  · exact ⟨_, rfl, bitB T .land _⟩
  · exact ⟨_, rfl, bitB T .lor _⟩
  · exact ⟨_, rfl, bitB T .xor _⟩
  · exact ⟨_, rfl, callFnB T _ _ ``Nat.gcd Nat.gcd impurePrims_gcd rfl fun h => h.gcd⟩
  · exact ⟨_, rfl, log2B T _⟩

end PureVeir.Proof.RcMain.Free
