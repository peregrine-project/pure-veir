module

public import PureVeir.Proof.Mpn.Operand
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The comparisons as VeIR functions

* `cmpWordsFn`, `pg_limbs_cmp(ap, bp, n)`: the comparison of two arrays of `n` words from the top
  word (`cmpSame` of `Limbs.lean`), as 0 (equal), 1 (less), 2 (greater).
* `natCmpFn`, `pg_nat_cmp(x, y)`: the comparison of two numbers, not both boxes: a box is less than
  an object; two objects by length, then by `pg_limbs_cmp`.
* `eqFn`, `ltFn`, `leFn`: `lean_nat_big_eq`, `_lt`, `_le`.

**No kernel.** `NatCmp2` asks for the memory of the call as the memory of the return. `mpn_cmp_ct`
writes its result to `rp[0]`, so a caller needs a writable word, and has none: an allocation, also
one in the frame of the function, stays in the list of objects (`alloc_not_same`). The comparison is
therefore the load-only loop of `cmpLimbs`, not the kernel.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **No allocation returns to the same memory**: after an allocation, on the heap or in the frame,
    and the return, the memory is not that of the call. -/
theorem alloc_not_same {m m1 m2 : MemoryState} {n : UInt64} {f : Option Nat} {p : Pointer}
    (h : (enter m).alloc n f = .ok (m1, p)) (hs : m1.objects.size ≤ m2.objects.size) :
    m2.popFrame m.depth ≠ m := by
  intro e
  have h1 : m1.objects.size = m.objects.size + 1 := by
    unfold MemoryState.alloc at h
    dsimp only at h
    split at h
    · cases h
    · simp only [pure, Interp.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      simp
  have h2 : (m2.popFrame m.depth).objects.size = m2.objects.size := by
    simp [MemoryState.popFrame]
  rw [e] at h2
  omega

/-! ## Words -/

/-- The result of a comparison as a word. -/
def ordCode : Ordering → Nat
  | .eq => 0
  | .lt => 1
  | .gt => 2

theorem cmpSame_snoc (x y : Nat) : ∀ {xs ys : List Nat}, xs.length = ys.length →
    cmpSame (xs ++ [x]) (ys ++ [y]) = (compare x y).then (cmpSame xs ys)
  | [], [], _ => by simp [cmpSame]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: xs, b :: ys, h => by
    rw [List.cons_append, List.cons_append, cmpSame, cmpSame_snoc x y (by simpa using h), cmpSame]
    cases compare x y <;> rfl

def cmpEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("bp", .ptr), ("n", .i 64)], ops := #[],
    term := .br "head" [("n", .i 64)] }
def cmpHead : MBlock :=
  { label := "head", args := [("k", .i 64)],
    ops := #[.const "z0" (.i 64) 0, .icmp "e0" 0 (.i 64) "k" "z0"],
    term := .condBr "e0" "same" [] "test" [] }
def cmpTest : MBlock :=
  { label := "test", args := [],
    ops := #[.const "o1" (.i 64) 1, .binop "j" "sub" (.i 64) "k" "o1", .const "c8" (.i 64) 8,
      .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "p" "ap" "o", .load "u" (.i 64) "p",
      .gepDyn "q" "bp" "o", .load "v" (.i 64) "q", .icmp "e1" 0 (.i 64) "u" "v"],
    term := .condBr "e1" "next" [] "diff" [] }
def cmpDiff : MBlock :=
  { label := "diff", args := [], ops := #[.icmp "e2" 6 (.i 64) "u" "v"],
    term := .condBr "e2" "less" [] "more" [] }
def cmpSameB : MBlock :=
  { label := "same", args := [], ops := #[.const "r0" (.i 64) 0], term := .ret ("r0", .i 64) }
def cmpLess : MBlock :=
  { label := "less", args := [], ops := #[.const "r1" (.i 64) 1], term := .ret ("r1", .i 64) }
def cmpMore : MBlock :=
  { label := "more", args := [], ops := #[.const "r2" (.i 64) 2], term := .ret ("r2", .i 64) }

/-- `pg_limbs_cmp(ap, bp, n)`. -/
def cmpWordsFn : MFunc :=
  { name := "pg_limbs_cmp", params := [.ptr, .ptr, .i 64], ret := .i 64,
    blocks := [cmpEntry, cmpHead, cmpTest, hopBlock "next" "head" [("j", .i 64)], cmpDiff, cmpSameB,
      cmpLess, cmpMore] }

def CmpWordsSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (ap bp n : Nat) (as bs : List Nat), HeapInv m → NLA m → as.length = n →
    bs.length = n → WordsAt m ap as → WordsAt m bp bs →
    OkOrFail (f #[argPtr ap, argPtr bp, argWord n] m) fun r =>
      r = (m, #[argWord (ordCode (cmpSame as bs))])

/-- **The comparison of two arrays, for every number of words.** -/
theorem cmpWordsFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (F : Nat) :
    CmpWordsSpec (runFuncCFG T call F cmpWordsFn) := by
  intro m ap bp n as bs hinv hnla la lb ha hb
  have hn : n < 2 ^ 61 := by have := ha.1.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine Safe.func (b := cmpEntry)
    (rest := [cmpHead, cmpTest, hopBlock "next" "head" [("j", .i 64)], cmpDiff, cmpSameB, cmpLess,
      cmpMore]) rfl rfl
    (P := fun r => r = (m, #[argWord (ordCode (cmpSame as bs))])) ?_ F
  have b1 : blockOf cmpWordsFn.blocks "head" = some cmpHead := rfl
  have b2 : blockOf cmpWordsFn.blocks "test" = some cmpTest := rfl
  have b3 : blockOf cmpWordsFn.blocks "diff" = some cmpDiff := rfl
  have b4 : blockOf cmpWordsFn.blocks "same" = some cmpSameB := rfl
  have b5 : blockOf cmpWordsFn.blocks "less" = some cmpLess := rfl
  have b6 : blockOf cmpWordsFn.blocks "more" = some cmpMore := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := cmpWordsFn.blocks)
    (Q := fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (ordCode (cmpSame as bs))]))
    (ops := cmpHead.ops.toList) (term := cmpHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "ap" = some (argPtr ap) ∧
      regs "bp" = some (argPtr bp) ∧ regs "k" = some (argWord k) ∧ k ≤ n ∧
      cmpSame as bs = cmpSame (as.take k) (bs.take k)) ?_ ?_
  · refine Safe.step ?_
    simp only [cmpEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, cmpHead]
    run_ops [Option.map_some]
    refine hloop n _ _ ⟨rfl, by run_ops [], by run_ops [], by run_ops [], Nat.le_refl _, ?_⟩
    rw [← la, List.take_length, la, ← lb, List.take_length]
  · rintro regs m' ⟨rfl, r1, r2, r3, -, hc⟩
    refine Safe.step ?_
    simp only [cmpHead]
    run_ops [r3, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b4, cmpSameB]
    run_ops []
    refine Safe.step ?_
    run_ops []
    rw [hc]
    exact .ok ⟨argWord 0, by run_ops [], return_self hnla _⟩
  · rintro k ih regs m' ⟨rfl, r1, r2, r3, hk, hc⟩
    have hka : k < as.length := by omega
    have hkb : k < bs.length := by omega
    have hu := ha.2.1 _ (List.getElem_mem hka)
    have hv := hb.2.1 _ (List.getElem_mem hkb)
    rw [List.take_succ_eq_append_getElem hka, List.take_succ_eq_append_getElem hkb,
      cmpSame_snoc _ _ (by rw [List.length_take, List.length_take]; omega)] at hc
    refine Safe.step ?_
    simp only [cmpHead]
    run_ops [r3, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, cmpTest]
    run_ops []
    refine Safe.step ?_
    have l1 := load_limb hT hinv' ha.enter hka
    have l2 := load_limb hT hinv' hb.enter hkb
    simp only [argWord] at l1 l2
    run_ops [r1, r2, r3, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, l1, l2,
      word_eq hu hv]
    refine .ok ⟨as[k] = bs[k], inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
      simp only [Enters, b1, cmpHead]
      run_ops [Option.map_some]
      refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [r2], by run_ops [], by omega, ?_⟩
      rw [hc, Nat.compare_eq_eq.mpr h]; rfl
    · simp only [Enters, b3, cmpDiff]
      run_ops []
      refine Safe.step ?_
      run_ops [word_ult hu hv]
      refine .ok ⟨as[k] < bs[k], inferInstance, by run_ops [argBit], fun h' => ?_, fun h' => ?_⟩
      · simp only [Enters, b5, cmpLess]
        run_ops []
        refine Safe.step ?_
        run_ops []
        rw [hc, Nat.compare_eq_lt.mpr h']
        exact .ok ⟨argWord 1, by run_ops [], return_self hnla _⟩
      · simp only [Enters, b6, cmpMore]
        run_ops []
        refine Safe.step ?_
        run_ops []
        rw [hc, Nat.compare_eq_gt.mpr (by omega)]
        exact .ok ⟨argWord 2, by run_ops [], return_self hnla _⟩

/-! ## Numbers -/

def ncEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("y", .ptr)],
    ops := (isObjOps "x" "w1" "o1" "b1" "z1" "e1").toArray, term := .condBr "e1" "xobj" [] "less" [] }
def ncX : MBlock :=
  { label := "xobj", args := [], ops := (isObjOps "y" "w2" "o2" "b2" "z2" "e2").toArray,
    term := .condBr "e2" "both" [] "more" [] }
def ncBoth : MBlock :=
  { label := "both", args := [],
    ops := #[.gep "a1" "x" sizeOff, .load "xn" (.i 64) "a1", .gep "a2" "y" sizeOff,
      .load "yn" (.i 64) "a2", .icmp "e3" 6 (.i 64) "xn" "yn"],
    term := .condBr "e3" "less" [] "ge" [] }
def ncGe : MBlock :=
  { label := "ge", args := [], ops := #[.icmp "e4" 6 (.i 64) "yn" "xn"],
    term := .condBr "e4" "more" [] "eqlen" [] }
def ncEqlen : MBlock :=
  { label := "eqlen", args := [],
    ops := #[.gep "a3" "x" digitsOff, .load "xp" .ptr "a3", .gep "a4" "y" digitsOff,
      .load "yp" .ptr "a4",
      .call "r" (.i 64) "pg_limbs_cmp" [("xp", .ptr), ("yp", .ptr), ("xn", .i 64)]],
    term := .ret ("r", .i 64) }

/-- `pg_nat_cmp(x, y)`, for numbers that are not both boxes. -/
def natCmpFn : MFunc :=
  { name := "pg_nat_cmp", params := [.ptr, .ptr], ret := .i 64,
    blocks := [ncEntry, ncX, ncBoth, ncGe, ncEqlen, cmpLess, cmpMore] }

/-- The comparison of two numbers, not both boxes. -/
def NatCmpSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj limbRep m x a → NatObj limbRep m y b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[argPtr x, argPtr y] m) fun r => r = (m, #[argWord (ordCode (compare a b))])

theorem natCmpFn_spec {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hP : (T .ptr).val = .llvmPointerType pa)
    (hc : CmpWordsSpec (call (sym "pg_limbs_cmp"))) (F : Nat) :
    NatCmpSpec (runFuncCFG T call F natCmpFn) := by
  intro m x y a b hinv hnla hx hy hxa hyb hab
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have ex := natObj_box_iff hxa
  have ey := natObj_box_iff hyb
  refine Safe.func (b := ncEntry) (rest := [ncX, ncBoth, ncGe, ncEqlen, cmpLess, cmpMore]) rfl rfl
    (P := fun r => r = (m, #[argWord (ordCode (compare a b))])) ?_ F
  have b1 : blockOf natCmpFn.blocks "xobj" = some ncX := rfl
  have b2 : blockOf natCmpFn.blocks "both" = some ncBoth := rfl
  have b3 : blockOf natCmpFn.blocks "ge" = some ncGe := rfl
  have b4 : blockOf natCmpFn.blocks "eqlen" = some ncEqlen := rfl
  have b5 : blockOf natCmpFn.blocks "less" = some cmpLess := rfl
  have b6 : blockOf natCmpFn.blocks "more" = some cmpMore := rfl
  -- the two exits
  have hless : ∀ regs, a < b → Enters T call natCmpFn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (ordCode (compare a b))]))
      regs (enter m) "less" [] := fun regs h => by
    simp only [Enters, b5, cmpLess]
    run_ops []
    refine Safe.step ?_
    run_ops []
    rw [Nat.compare_eq_lt.mpr h]
    exact .ok ⟨argWord 1, by run_ops [], return_self hnla _⟩
  have hmore : ∀ regs, b < a → Enters T call natCmpFn.blocks
      (fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (ordCode (compare a b))]))
      regs (enter m) "more" [] := fun regs h => by
    simp only [Enters, b6, cmpMore]
    run_ops []
    refine Safe.step ?_
    run_ops []
    rw [Nat.compare_eq_gt.mpr h]
    exact .ok ⟨argWord 2, by run_ops [], return_self hnla _⟩
  refine Safe.step ?_
  simp only [ncEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨x % 2 = 0, inferInstance, by run_ops [argBit], fun h1 => ?_,
    fun h1 => hless _ (by omega)⟩
  simp only [Enters, b1, ncX, isObjOps]
  run_ops []
  refine Safe.step ?_
  run_ops [even_test]
  refine .ok ⟨y % 2 = 0, inferInstance, by run_ops [argBit], fun h2 => ?_,
    fun h2 => hmore _ (by omega)⟩
  rcases hxa with ⟨h3, -⟩ | ⟨h3, -, d, as, hoa, hNa, hva⟩
  · omega
  rcases hyb with ⟨h4, -⟩ | ⟨h4, -, e, bs, hob, hNb, hvb⟩
  · omega
  have hla : as.length < 2 ^ 64 := hoa.size.1
  have hlb : bs.length < 2 ^ 64 := hob.size.1
  have oa := hoa.mono (extends_depth m (m.depth + 1))
  have ob := hob.mono (extends_depth m (m.depth + 1))
  have s1 := oa.load_size hT
  have s2 := ob.load_size hT
  have s3 := oa.load_digits hP
  have s4 := ob.load_digits hP
  simp only [argWord, argPtr] at s1 s2 s3 s4
  have hcmp := cmpLimbs_eq hNa hNb
  rw [hva, hvb] at hcmp
  simp only [Enters, b2, ncBoth]
  run_ops []
  refine Safe.step ?_
  run_ops [gep_ptr x sizeOff hx, gep_ptr y sizeOff hy, s1, s2, word_ult hla hlb]
  refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h5 => ?_,
    fun h5 => ?_⟩
  · exact hless _ (by rw [← hva, ← hvb]; exact lval_lt_of_length_lt hNa.1 hNb h5)
  simp only [Enters, b3, ncGe]
  run_ops []
  refine Safe.step ?_
  run_ops [word_ult hlb hla]
  refine .ok ⟨bs.length < as.length, inferInstance, by run_ops [argBit], fun h6 => ?_,
    fun h6 => ?_⟩
  · exact hmore _ (by rw [← hva, ← hvb]; exact lval_lt_of_length_lt hNb.1 hNa h6)
  have hlen : bs.length = as.length := by omega
  simp only [Enters, b4, ncEqlen]
  run_ops []
  refine Safe.step ?_
  run_ops [gep_ptr x digitsOff hx, gep_ptr y digitsOff hy, s3, s4]
  refine okOrFail_call [argPtr d, argPtr e, argWord as.length] (by run_ops [])
    (hc _ d e as.length as bs hinv' hnla.depth_succ rfl hlen oa.limbs.words ob.limbs.words) ?_
  intro m' rs h
  cases h
  refine ⟨_, rfl, .ok ⟨argWord (ordCode (cmpSame as bs)), by run_ops [], ?_⟩⟩
  have : cmpLimbs as bs = cmpSame as bs := by
    unfold cmpLimbs; rw [Nat.compare_eq_eq.mpr hlen.symm]; rfl
  rw [← hcmp, this]
  exact return_self hnla _

/-! ## The entry points -/

/-- `name(x, y)`: the code of the comparison tested by `pred` against `k`. -/
def relFn (name : String) (pred k : Nat) : MFunc :=
  { name := name, params := [.ptr, .ptr], ret := .i 8,
    blocks := [
      { label := "entry", args := [("x", .ptr), ("y", .ptr)],
        ops := #[.call "c" (.i 64) "pg_nat_cmp" [("x", .ptr), ("y", .ptr)],
          .const "k" (.i 64) (k : Int), .icmp "t" pred (.i 64) "c" "k",
          .cast "r" "zext" (.i 1) (.i 8) "t"],
        term := .ret ("r", .i 8) }] }

/-- `lean_nat_big_eq`: the code is 0. -/
def eqFn : MFunc := relFn "lean_nat_big_eq" 0 0
/-- `lean_nat_big_lt`: the code is 1. -/
def ltFn : MFunc := relFn "lean_nat_big_lt" 0 1
/-- `lean_nat_big_le`: the code is below 2. -/
def leFn : MFunc := relFn "lean_nat_big_le" 6 2

theorem ordCode_lt (o : Ordering) : ordCode o < 2 ^ 64 := by cases o <;> decide

theorem relFn_spec (hc : NatCmpSpec (call (sym "pg_nat_cmp"))) {name : String} {pred k : Nat}
    {pr : LLVM.IntPred} {rel : Nat → Nat → Bool} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (htest : ∀ a b, LLVM.Int.icmp (.val (BitVec.ofNat 64 (ordCode (compare a b))))
      (.val (BitVec.ofNat 64 k)) pr = .val (if rel a b = true then 1#1 else 0#1)) (F : Nat) :
    NatCmp2N limbRep (runFuncCFG T call F (relFn name pred k)) rel := by
  intro m p q a b hinv hnla ha hb hab
  have hp : #[RuntimeValue.addr (.val p), .addr (.val q)] =
      #[argPtr p.address.toNat, argPtr q.address.toNat] := by
    simp only [argPtr, ptrAt_self]
  rw [hp]
  refine Safe.func (b := (relFn name pred k).blocks.head (by simp [relFn])) (rest := []) rfl rfl
    (P := fun r => r.1 = m ∧ r.2 = #[.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0)))])
    ?_ F
  refine Safe.step ?_
  simp only [relFn, List.head_cons]
  refine okOrFail_call [argPtr p.address.toNat, argPtr q.address.toNat] (by run_ops [])
    (hc _ _ _ a b (heapInv_depth hinv _) hnla.depth_succ (UInt64.toNat_lt _) (UInt64.toNat_lt _)
      (ha.mono (extends_depth m _)) (hb.mono (extends_depth m _)) hab) ?_
  intro m' rs h
  cases h
  refine ⟨_, rfl, ?_⟩
  simp only [LLVM.IntPred.fromNat] at hpr
  run_ops [hpr, htest, byte_zext, Nat.reduceLT]
  refine .ok ⟨.int 8 (.val (BitVec.ofNat 8 (if rel a b then 1 else 0))), by run_ops [], ?_, rfl⟩
  exact popFrame_depth_nla hnla

/-- **`lean_nat_big_eq`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem eqFn_spec (hc : NatCmpSpec (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N limbRep (runFuncCFG T call F eqFn) fun a b => decide (a = b) :=
  relFn_spec hc rfl (fun a b => by
    rw [word_eq (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_left (by decide), ite_eq_left h]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

/-- **`lean_nat_big_lt`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem ltFn_spec (hc : NatCmpSpec (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N limbRep (runFuncCFG T call F ltFn) fun a b => decide (a < b) :=
  relFn_spec hc rfl (fun a b => by
    rw [word_eq (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_left (by decide), ite_eq_left h]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

/-- **`lean_nat_big_le`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem leFn_spec (hc : NatCmpSpec (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N limbRep (runFuncCFG T call F leFn) fun a b => decide (a ≤ b) :=
  relFn_spec hc rfl (fun a b => by
    rw [word_ult (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_left (by decide), ite_eq_left (by omega)]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_left (by decide), ite_eq_left (by omega)]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

end PureVeir.Proof.Mpn
