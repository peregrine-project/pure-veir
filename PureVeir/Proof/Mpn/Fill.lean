module

public import PureVeir.Proof.Mpn.AddSub
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Further rules for the functions of the runtime

* `MulRun`, `BitRun`, `ShiftRun`: the kernels without a result, as specifications of runs that may
  fail, with the result words as the list functions `kMul`, `List.zipWith`, `kShl` of `Glue.lean`.
  They follow from `MulModel`, `BitModel`, `ShiftModel` (`MulModel.run`, …). The models leave the
  value returned open, so a run that checks its type may fail; the specification allows that.
* `zeroFn`, `pg_limbs_zero(rp, n)`: `n` zero words.
* `lowFn`, `pg_nat_low(x)`: the lowest limb of a number.
* `incr_zero`: carry propagation with the carry 0 is a copy, so `pg_limbs_incr` copies arrays.
* `oomB`: a block that asks `pg_alloc` for `2^64 - 1` bytes. That fails (`oom_enters`); it is the
  failure of the runtime for a result that cannot be stored.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Words -/

theorem word_div64 {x : Nat} (h : x < 2 ^ 64) :
    LLVM.Int.lshr (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 6)) =
      .val (BitVec.ofNat 64 (x / 64)) := by
  simp [LLVM.Int.lshr, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem word_mod64 (x : Nat) :
    LLVM.Int.and (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 63)) =
      .val (BitVec.ofNat 64 (x % 64)) := by
  simp only [LLVM.Int.and]
  refine congrArg LLVM.Int.val (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show (63 % 2 ^ 64 : Nat) = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

/-! ## Kernels without a result -/

/-- `mpn_mul_basecase_rt` on lists. -/
def MulRun (f : Ext) : Prop :=
  ∀ m rp up vp us vs, MulPre m rp up vp us vs →
    OkOrFail (f (mulArgs rp up vp us.length vs.length) m) fun r => ∃ rv, r.2 = #[rv] ∧
      Writes m r.1 rp (8 * (us.length + vs.length + 1)) ∧ WordsAt r.1 rp (kMul us vs)

/-- A bitwise kernel on lists. -/
def BitRun (op : Nat → Nat → Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, LinearPre m rp ap bp as bs n →
    OkOrFail (f (args3 rp ap bp n) m) fun r => ∃ rv, r.2 = #[rv] ∧ Writes m r.1 rp (8 * n) ∧
      WordsAt r.1 rp (List.zipWith op as bs)

/-- `mpn_shift_rt` on lists. -/
def ShiftRun (f : Ext) : Prop :=
  ∀ m rp up us sh lo, ShiftPre m rp up us sh lo →
    OkOrFail (f (shiftArgs rp up us.length sh) m) fun r => ∃ rv, r.2 = #[rv] ∧
      Writes m r.1 rp (8 * (us.length + 1)) ∧ WordsAt r.1 rp (kShl us sh lo)

theorem MulModel.run {f : Ext} (h : MulModel f) : MulRun f := by
  intro m rp up vp us vs hp
  obtain ⟨m', ps, rv, h1, h2, h3, h4, h5⟩ := h m rp up vp us vs hp
  refine .inr ⟨_, h1, rv, rfl, h2, ?_⟩
  have e : ps ++ [0] = kMul us vs := by
    refine lval_inj h4.2.1 (limbs_toWords _ _) (by simp [kMul, h3]) ?_
    rw [lval_kMul hp.u.2.1 hp.v.2.1, lval_append, h5]; simp
  rw [← e]; exact h4

theorem BitModel.run {op : Nat → Nat → Nat} {f : Ext} (h : BitModel op f) : BitRun op f := by
  intro m rp ap bp as bs n hp
  obtain ⟨m', rv, h1, h2, h3⟩ := h m rp ap bp as bs n hp
  exact .inr ⟨_, h1, rv, rfl, h2, h3⟩

theorem ShiftModel.run {f : Ext} (h : ShiftModel f) : ShiftRun f := by
  intro m rp up us sh lo hp
  obtain ⟨m', rs, rv, h1, h2, h3, h4, h5⟩ := h m rp up us sh lo hp
  refine .inr ⟨_, h1, rv, rfl, h2, ?_⟩
  have e : rs = kShl us sh lo := by
    refine lval_inj h4.2.1 (limbs_toWords _ _) (by simp [kShl, h3]) ?_
    rw [lval_kShl hp.u.2.1 (Nat.le_of_lt hp.sh64) hp.lo_lt, h5]
  rw [← e]; exact h4

/-! ## Copies -/

theorem incr_zero : ∀ {xs : List Nat}, Limbs xs → incr xs 0 = (xs, 0)
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨hx, hxs⟩ := limbs_cons.mp h
    simp only [incr, Nat.add_zero, Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, incr_zero hxs]

/-- `pg_limbs_incr(rp, sp, n, 0)` copies `n` words. -/
theorem copy_rule {f : Ext} (h : ScanSpec incrStep (· ≤ 1) f) {m : MemoryState} {rp sp n : Nat}
    {xs : List Nat} (hinv : HeapInv m) (hn : NLA m) (hl : xs.length = n) (hs : WordsAt m sp xs)
    (hr : LiveHolds m rp (8 * n)) (ho : BelowOrPast rp sp n) :
    OkOrFail (f #[argPtr rp, argPtr sp, argWord n, argWord 0] m) fun r =>
      r.2 = #[argWord 0] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp xs := by
  have := h m rp sp n 0 xs hinv hn hl hs hr ho (by decide)
  rw [scan_incr, incr_zero hs.2.1] at this
  exact this

/-! ## Failure -/

/-- A request for `2^64 - 1` bytes. -/
def oomB : MBlock :=
  { label := "oom", args := [],
    ops := #[.const "big" (.i 64) ((2 ^ 64 - 1 : Nat) : Int),
      .call "none" .ptr "pg_alloc" [("big", .i 64)]],
    term := .ret ("none", .ptr) }

/-- **The block `oom` fails**, so it is safe for every postcondition. -/
theorem oom_enters (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) {bs : List MBlock}
    {Q : RuntimeValue × MemoryState → Prop} (hb : blockOf bs "oom" = some oomB) {regs : Regs}
    {m : MemoryState} (hinv : HeapInv m) (hn : NLA m) : Enters T call bs Q regs m "oom" [] := by
  simp only [Enters, hb, oomB]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (2 ^ 64 - 1)] (by run_ops []) (by
    rw [hal]; exact alloc_rule (RtAlloc.refl hinv) hn (n := 2 ^ 64 - 1) (by decide)) ?_
  rintro m1 rs ⟨-, -, -, a, -, -, h1, h2, -⟩
  omega

/-! ## `pg_limbs_zero` -/

def zeroEntry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("n", .i 64)], ops := #[.const "z" (.i 64) 0],
    term := .br "head" [("z", .i 64)] }
def zeroHead : MBlock :=
  { label := "head", args := [("i", .i 64)], ops := #[.icmp "d" 0 (.i 64) "i" "n"],
    term := .condBr "d" "done" [] "body" [] }
def zeroBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "i", .gepDyn "r" "rp" "o",
      .store "z" (.i 64) "r", .const "c1" (.i 64) 1, .binop "i1" "add" (.i 64) "i" "c1"],
    term := .br "head" [("i1", .i 64)] }
def zeroDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("i", .i 64) }

/-- `pg_limbs_zero(rp, n)`: `rp[0..n] = 0`. It returns `n`. -/
def zeroFn : MFunc :=
  { name := "pg_limbs_zero", params := [.ptr, .i 64], ret := .i 64,
    blocks := [zeroEntry, zeroHead, zeroBody, zeroDone] }

def ZeroSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp n : Nat), HeapInv m → NLA m → LiveHolds m rp (8 * n) →
    OkOrFail (f #[argPtr rp, argWord n] m) fun r =>
      r.2 = #[argWord n] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (List.replicate n 0)

/-- The invariant of the loop: `k` words are left. -/
structure ZeroInv (m₀ : MemoryState) (rp n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rrp : regs "rp" = some (argPtr rp)
  rn : regs "n" = some (argWord n)
  rz : regs "z" = some (argWord 0)
  le : k ≤ n
  ri : regs "i" = some (argWord (n - k))
  filled : Filled m₀ m rp n (List.replicate (n - k) 0)

/-- **Zero words, for every number of words.** -/
theorem zeroFn_spec (F : Nat) : ZeroSpec (runFuncCFG T call F zeroFn) := by
  intro m rp n hinv hnla hr
  have hn : n < 2 ^ 61 := by have := hr.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine Safe.func (b := zeroEntry) (rest := [zeroHead, zeroBody, zeroDone]) rfl rfl
    (P := fun r => r.2 = #[argWord n] ∧ Writes m r.1 rp (8 * n) ∧
      WordsAt r.1 rp (List.replicate n 0)) ?_ F
  have b1 : blockOf zeroFn.blocks "head" = some zeroHead := rfl
  have b2 : blockOf zeroFn.blocks "body" = some zeroBody := rfl
  have b3 : blockOf zeroFn.blocks "done" = some zeroDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := zeroFn.blocks)
    (Q := fun r => #[r.1] = #[argWord n] ∧ Writes m (r.2.popFrame m.depth) rp (8 * n) ∧
      WordsAt (r.2.popFrame m.depth) rp (List.replicate n 0))
    (ops := zeroHead.ops.toList) (term := zeroHead.term) (I := ZeroInv (enter m) rp n) ?_ ?_
  · refine Safe.step ?_
    simp only [zeroEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, zeroHead]
    run_ops [Option.map_some]
    refine hloop n _ _ ⟨by run_ops [], by run_ops [], by run_ops [], Nat.le_refl _, ?_, ?_⟩
    · rw [Nat.sub_self]; run_ops []
    · rw [Nat.sub_self]; exact Filled.start hr
  · intro regs m' h
    have h1 := h.ri
    have h3 := h.filled
    rw [Nat.sub_zero] at h1 h3
    refine Safe.step ?_
    simp only [zeroHead]
    run_ops [h1, h.rn, word_eq (show n < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n = n, inferInstance, by simp [Regs.set, argBit], fun _ => ?_,
      fun h => absurd rfl h⟩
    simp only [Enters, b3, zeroDone]
    run_ops []
    refine Safe.step (.ok ⟨argWord n, by run_ops [h1], rfl, ?_, h3.words.popFrame hnla h3.writes⟩)
    have := h3.writes
    rw [List.length_replicate] at this
    exact writes_return hnla this
  · intro k ih regs m' h
    have hle := h.le
    refine Safe.step ?_
    simp only [zeroHead]
    run_ops [h.ri, h.rn, word_eq (show n - (k + 1) < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n - (k + 1) = n, inferInstance, by simp [Regs.set, argBit],
      fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b2, zeroBody]
    run_ops []
    refine Safe.step ?_
    obtain ⟨m1, hst, hf⟩ := h.filled.snoc hinv' (by rw [List.length_replicate]; omega) (w := 0)
      (by decide)
    rw [List.length_replicate] at hst
    simp only [argWord] at hst
    run_ops [h.rrp, h.ri, h.rz, hst]
    refine .ok ?_
    simp only [Exits, Enters, b1, zeroHead]
    run_ops [Option.map_some]
    have e : n - k = n - (k + 1) + 1 := by omega
    refine ih _ _ ⟨by run_ops [h.rrp], by run_ops [h.rn], by run_ops [h.rz], by omega, ?_, ?_⟩
    · rw [e]; run_ops []
    · rw [e, List.replicate_succ']; exact hf

/-! ## `pg_nat_low` -/

def lowEntry : MBlock :=
  { label := "entry", args := [("x", .ptr)],
    ops := (isObjOps "x" "w" "o" "b" "z" "e").toArray, term := .condBr "e" "obj" [] "box" [] }
def lowObj : MBlock :=
  { label := "obj", args := [],
    ops := #[.gep "a" "x" digitsOff, .load "d" .ptr "a", .load "v" (.i 64) "d"],
    term := .ret ("v", .i 64) }
def lowBox : MBlock :=
  { label := "box", args := [], ops := #[.const "s" (.i 64) 1, .binop "v2" "lshr" (.i 64) "w" "s"],
    term := .ret ("v2", .i 64) }

/-- `pg_nat_low(x)`: the lowest limb of a number. -/
def lowFn : MFunc :=
  { name := "pg_nat_low", params := [.ptr], ret := .i 64, blocks := [lowEntry, lowObj, lowBox] }

def LowSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → View m a ls →
    OkOrFail (f #[argPtr a] m) fun r => r = (m, #[argWord (ls.headD 0)])

theorem lowFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    LowSpec (runFuncCFG T call F lowFn) := by
  intro m a ls hinv hnla ha hv
  have hpos := hv.length_pos
  refine Safe.func (b := lowEntry) (rest := [lowObj, lowBox]) rfl rfl
    (P := fun r => r = (m, #[argWord (ls.headD 0)])) ?_ F
  have hb1 : blockOf lowFn.blocks "obj" = some lowObj := rfl
  have hb2 : blockOf lowFn.blocks "box" = some lowBox := rfl
  refine Safe.step ?_
  simp only [lowEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · rcases hv with ⟨n, -, rfl, -⟩ | ⟨d, ho, -⟩
    · simp only [boxWord] at h0; omega
    have ho' := ho.mono (extends_depth m (m.depth + 1))
    have hl := ho'.load_digits hP
    have hl2 := load_limb hT (heapInv_depth hinv (m.depth + 1)) ho'.limbs.words (k := 0) hpos
    simp only [Nat.mul_zero, Nat.add_zero] at hl2
    simp only [Enters, hb1]
    run_ops [bindInto]
    refine Safe.step ?_
    simp only [lowObj]
    simp only [argPtr] at hl
    run_ops [gep_ptr a digitsOff ha, hl, hl2]
    refine .ok ⟨argWord ls[0], by run_ops [], ?_⟩
    have e : ls.headD 0 = ls[0] := by cases ls with
      | nil => simp at hpos
      | cons x xs => rfl
    rw [e]; exact return_self hnla _
  · rcases hv with ⟨n, -, rfl, rfl⟩ | ⟨d, ho, -⟩
    · have hh : boxWord n / 2 = n := by simp only [boxWord]; omega
      simp only [Enters, hb2]
      run_ops [bindInto]
      refine Safe.step ?_
      simp only [lowBox]
      run_ops [word_half ha, hh]
      exact .ok ⟨argWord n, by run_ops [], return_self hnla _⟩
    · exact absurd ho.even h0

/-! ## The calls of the functions of this file -/

/-- The functions that multiplication, the bitwise operations, the shifts and the power call. -/
structure MulCalls (call : CallOracle) : Prop where
  limb : LimbCalls call
  zero : ZeroSpec (call (sym "pg_limbs_zero"))
  low : LowSpec (call (sym "pg_nat_low"))
  mul : MulRun (call (sym mulName))
  and : BitRun (· &&& ·) (call (sym andName))
  ior : BitRun (· ||| ·) (call (sym iorName))
  xor : BitRun (· ^^^ ·) (call (sym xorName))
  shift : ShiftRun (call (sym shiftName))

/-- `NatFnAllN` from a specification on views. -/
theorem natFnAll_of_views {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → View m x as → View m y bs →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetNum m (op (lval as) (lval bs)))) :
    NatFnAllN limbRep f op := by
  intro m p q a b hinv hnla ha hb
  obtain ⟨as, va, rfl⟩ := ha.view
  obtain ⟨bs, vb, rfl⟩ := hb.view
  have := h m _ _ as bs hinv hnla (UInt64.toNat_lt p.address) (UInt64.toNat_lt q.address) va vb
  simp only [argPtr, ptrAt_self] at this
  refine this.mono fun r ⟨h1, p', h2, h3, h4⟩ => ⟨h1, ptrAt p', h3, ?_⟩
  rw [ptrAt_address h2]; exact h4

theorem NatFnAllN.fn2 {N : NatRep} {f : Ext} {op : Nat → Nat → Nat} (h : NatFnAllN N f op) :
    NatFn2N N f op := fun m p q a b h1 h2 h3 h4 _ => h m p q a b h1 h2 h3 h4

/-- An array that is new with respect to `m₀` is disjoint from the arrays of `m₀`. -/
theorem FreshIn.apart {m : MemoryState} {a n b k : Nat} (h : FreshIn m a n) (hl : LiveHolds m b k) :
    Apart a n b k := by
  obtain ⟨o, ho, hlo, g1, g2, -⟩ := hl
  have := h o ho hlo; unfold Apart; omega

/-- An array of the first memory, heap or frame, is kept by an allocating function. -/
theorem WordsAt.rt {m m1 : MemoryState} {a : Nat} {ls : List Nat} (h : WordsAt m a ls)
    (hr : RtAlloc m m1) : WordsAt m1 a ls := by
  obtain ⟨⟨o, ho, hlo, g1, g2, g3⟩, h2, h3⟩ := h
  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem ho
  refine ⟨⟨_, Array.mem_of_getElem? (hr.objects i _ (Array.getElem?_eq_getElem hi)), hlo, g1, g2,
    g3⟩, h2, fun k hk j hj => ?_⟩
  rw [hr.bytes _ ⟨_, ho, hlo, by omega, by omega⟩]
  exact h3 k hk j hj

/-- The block that returns the box 0. -/
theorem zero_enters {bs : List MBlock} (hb : blockOf bs "zero" = some natZero) {m m1 : MemoryState}
    (hnla : NLA m) (hr : RtAlloc (enter m) m1) {n : Nat} (h0 : n = 0) {regs : Regs} :
    Enters T call bs (fun r => RetNum m n (r.2.popFrame m.depth, #[r.1])) regs m1 "zero" [] := by
  subst h0
  simp only [Enters, hb, natZero]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord],
    ret_num hnla hr (RtAlloc.refl hr.heap) (by decide) (.inl ⟨by decide, rfl⟩)⟩

end PureVeir.Proof.Mpn
