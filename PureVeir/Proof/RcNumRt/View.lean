module

public import PureVeir.Proof.RcNumRt.Own
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Numbers with any count as operands

`ViewC` is `Mpn.View` over `CntObj` in place of `LimbObj`: the header word is not fixed, so the count of an
operand is free. The functions that only read numbers (`pg_nat_len`, `pg_nat_limbs`, `pg_nat_low`,
`pg_nat_cmp`, the three comparisons) do not read the count; their code is that of `Proof/Mpn`, and the proofs
are the ones there over `CntObj`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Views -/

section
variable {m m' : MemoryState} {a d d' : Nat} {ls ls' : List Nat}

theorem cntObj_mono (he : Extends m m') (h : CntObj m a d ls) : CntObj m' a d ls :=
  ⟨h.even, h.holds.mono he, h.tag.mono he, h.sign.mono he, h.size.mono he, h.digits.mono he,
    h.limbs.mono he, h.low⟩

theorem cntObj_unique (h : CntObj m a d ls) (h' : CntObj m a d' ls') : d = d' ∧ ls = ls' := by
  have hd : d = d' := scalarAt_unique h.digits h'.digits
  subst hd
  exact ⟨rfl, h.limbs.words.unique h'.limbs.words (scalarAt_unique h.size h'.size)⟩

theorem cntObj_load_size {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (h : CntObj m a d ls) : m.llvmLoad (ptrAt (a + sizeOff)) (T (.i 64)) = .ok (argWord ls.length) :=
  llvmLoad_i64_of_wordAt (show WordAt m (a + sizeOff) ls.length from h.size) (by simp [sizeOff]) hT

theorem cntObj_load_digits {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa)
    (h : CntObj m a d ls) : m.llvmLoad (ptrAt (a + digitsOff)) (T .ptr) = .ok (argPtr d) :=
  llvmLoad_ptr_of_wordAt (show PtrAt m (a + digitsOff) d from h.digits) (by simp [digitsOff]) hP

/-- The number at `a`, with any count, as an array of at least one limb. -/
def ViewC (m : MemoryState) (a : Nat) (ls : List Nat) : Prop :=
  (∃ n, n < 2 ^ 63 ∧ a = boxWord n ∧ ls = [n]) ∨
    (∃ d, CntObj m a d ls ∧ Norm ls ∧ 2 ^ 63 ≤ lval ls)

theorem natObj_viewC {n : Nat} (h : NatObj cntRep m a n) : ∃ ls, ViewC m a ls ∧ lval ls = n := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨[n], .inl ⟨n, h1, h2, rfl⟩, lval_singleton n⟩
  · obtain ⟨h3, d, ls, h4, h5, h6⟩ := h2
    exact ⟨ls, .inr ⟨d, h4, h5, by rw [h6]; exact h1⟩, h6⟩

theorem ViewC.natObj (h : ViewC m a ls) : NatObj cntRep m a (lval ls) := by
  rcases h with ⟨n, h1, h2, rfl⟩ | ⟨d, h1, h2, h3⟩
  · exact .inl ⟨by rw [lval_singleton]; exact h1, by rw [lval_singleton]; exact h2⟩
  · exact .inr ⟨h3, h3, d, ls, h1, h2, rfl⟩

theorem ViewC.limbs (h : ViewC m a ls) : Limbs ls := by
  rcases h with ⟨n, h1, -, rfl⟩ | ⟨d, -, h, -⟩
  · exact limbs_cons.mpr ⟨by omega, Limbs.nil⟩
  · exact h.1

theorem ViewC.length_pos (h : ViewC m a ls) : 0 < ls.length := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, -, h⟩
  · simp
  · cases ls with
    | nil => simp at h
    | cons x xs => simp

/-- The size of the array, with `2^16` bytes to spare. -/
theorem ViewC.size (h : ViewC m a ls) : 8 * ls.length + 65536 < 2 ^ 64 := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, h, -, -⟩
  · simp
  · have := h.limbs.1.lt; have := h.low; omega

theorem ViewC.mono (he : Extends m m') (h : ViewC m a ls) : ViewC m' a ls :=
  h.imp id fun ⟨d, h1, h2⟩ => ⟨d, cntObj_mono he h1, h2⟩

theorem ViewC.norm (h : ViewC m a ls) (h2 : 2 ≤ ls.length) : Norm ls := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, h, -⟩
  · simp at h2
  · exact h

/-- A number of `2^63` or more is an object, a smaller one a box. -/
theorem natObj_parity {n : Nat} (h : NatObj cntRep m a n) : a % 2 = 0 ↔ 2 ^ 63 ≤ n := by
  rcases h with ⟨h1, rfl⟩ | ⟨h1, h2⟩
  · simp only [boxWord]; omega
  · have := (cntRep.tag h2).2.1; omega

end

/-! ## `pg_nat_len` -/

def LenSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → ViewC m a ls →
    OkOrFail (f #[argPtr a] m) fun r => r = (m, #[argWord ls.length])

theorem lenFn_specC {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : LenSpecC (runFuncCFG T call F lenFn) := by
  intro m a ls hinv hnla ha hv
  refine Safe.func (b := lenEntry) (rest := [lenObj, lenBox]) rfl rfl
    (P := fun r => r = (m, #[argWord ls.length])) ?_ F
  have hb1 : blockOf lenFn.blocks "obj" = some lenObj := rfl
  have hb2 : blockOf lenFn.blocks "box" = some lenBox := rfl
  refine Safe.step ?_
  simp only [lenEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · run_ops [argBit]
  · rcases hv with ⟨n, -, rfl, -⟩ | ⟨d, ho, -⟩
    · simp only [boxWord] at h0; omega
    simp only [Enters, hb1]
    run_ops []
    refine Safe.step ?_
    simp only [lenObj]
    have hl := cntObj_load_size hT (cntObj_mono (extends_depth m (m.depth + 1)) ho)
    run_ops [gep_ptr a sizeOff ha, hl]
    refine .ok ⟨argWord ls.length, ?_, ?_⟩
    · run_ops []
    · exact return_self hnla _
  · rcases hv with ⟨n, -, -, rfl⟩ | ⟨d, ho, -⟩
    · simp only [Enters, hb2]
      run_ops []
      refine Safe.step ?_
      simp only [lenBox]
      run_ops []
      refine .ok ⟨argWord 1, ?_, ?_⟩
      · run_ops []
      · exact return_self hnla _
    · exact absurd ho.even h0

/-! ## `pg_nat_limbs` -/

def LimbsSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a buf : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 →
    ViewC m a ls → LiveHolds m buf 8 →
    OkOrFail (f #[argPtr a, argPtr buf] m) fun r =>
      (r.1 = m ∧ ∃ d, r.2 = #[argPtr d] ∧ CntObj m a d ls) ∨
      (r.2 = #[argPtr buf] ∧ Writes m r.1 buf 8 ∧ WordsAt r.1 buf ls ∧
        ∃ n, n < 2 ^ 63 ∧ a = boxWord n ∧ ls = [n])

theorem limbsFn_specC {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    LimbsSpecC (runFuncCFG T call F limbsFn) := by
  intro m a buf ls hinv hnla ha hv hbuf
  refine Safe.func (b := limbsEntry) (rest := [limbsObj, limbsBox]) rfl rfl ?_ F
  have hb1 : blockOf limbsFn.blocks "obj" = some limbsObj := rfl
  have hb2 : blockOf limbsFn.blocks "box" = some limbsBox := rfl
  refine Safe.step ?_
  simp only [limbsEntry, isObjOps]
  run_ops [even_test]
  refine .ok ⟨a % 2 = 0, inferInstance, ?_, fun h0 => ?_, fun h0 => ?_⟩
  · run_ops [argBit]
  · rcases hv with ⟨n, -, rfl, -⟩ | ⟨d, ho, -⟩
    · simp only [boxWord] at h0; omega
    simp only [Enters, hb1]
    run_ops []
    refine Safe.step ?_
    simp only [limbsObj]
    have hl := cntObj_load_digits hP (cntObj_mono (extends_depth m (m.depth + 1)) ho)
    run_ops [gep_ptr a digitsOff ha, hl]
    refine .ok ⟨argPtr d, ?_, .inl ⟨popFrame_depth_nla hnla, d, rfl, ho⟩⟩
    run_ops []
  · rcases hv with ⟨n, hn, rfl, rfl⟩ | ⟨d, ho, -⟩
    · simp only [Enters, hb2]
      run_ops []
      refine Safe.step ?_
      simp only [limbsBox]
      have hinv' : HeapInv (enter m) := heapInv_depth hinv _
      have hbuf' : LiveHolds (enter m) buf (8 * 1) := hbuf
      obtain ⟨m1, hst, hf⟩ := (Filled.start hbuf').snoc hinv' (by simp) (w := n) (by omega)
      simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append, argWord] at hst hf
      have hh : boxWord n / 2 = n := by simp only [boxWord]; omega
      run_ops [word_half ha, hh, hst]
      have hw : Writes (enter m) m1 buf 8 := hf.writes
      refine .ok ⟨argPtr buf, ?_, .inr ⟨rfl, writes_return hnla hw, hf.words.popFrame hnla hw,
        n, hn, rfl, rfl⟩⟩
      run_ops []
    · exact absurd ho.even h0

/-! ## `pg_nat_low` -/

def LowSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (a : Nat) (ls : List Nat), HeapInv m → NLA m → a < 2 ^ 64 → ViewC m a ls →
    OkOrFail (f #[argPtr a] m) fun r => r = (m, #[argWord (ls.headD 0)])

theorem lowFn_specC {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa) (F : Nat) :
    LowSpecC (runFuncCFG T call F lowFn) := by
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
    have ho' := cntObj_mono (extends_depth m (m.depth + 1)) ho
    have hl := cntObj_load_digits hP ho'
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

/-! ## Comparisons -/

/-- The comparison of two numbers, not both boxes. -/
def NatCmpSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj cntRep m x a → NatObj cntRep m y b → (2 ^ 63 ≤ a ∨ 2 ^ 63 ≤ b) →
    OkOrFail (f #[argPtr x, argPtr y] m) fun r => r = (m, #[argWord (ordCode (compare a b))])

theorem natCmpFn_specC {sg : IntegerType.Signedness} {pa : LLVM.PointerType}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hP : (T .ptr).val = .llvmPointerType pa)
    (hc : CmpWordsSpec (call (sym "pg_limbs_cmp"))) (F : Nat) :
    NatCmpSpecC (runFuncCFG T call F natCmpFn) := by
  intro m x y a b hinv hnla hx hy hxa hyb hab
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have ex := natObj_parity hxa
  have ey := natObj_parity hyb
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
  have oa := cntObj_mono (extends_depth m (m.depth + 1)) hoa
  have ob := cntObj_mono (extends_depth m (m.depth + 1)) hob
  have s1 := cntObj_load_size hT oa
  have s2 := cntObj_load_size hT ob
  have s3 := cntObj_load_digits hP oa
  have s4 := cntObj_load_digits hP ob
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

theorem relFn_specC (hc : NatCmpSpecC (call (sym "pg_nat_cmp"))) {name : String} {pred k : Nat}
    {pr : LLVM.IntPred} {rel : Nat → Nat → Bool} (hpr : LLVM.IntPred.fromNat pred = some pr)
    (htest : ∀ a b, LLVM.Int.icmp (.val (BitVec.ofNat 64 (ordCode (compare a b))))
      (.val (BitVec.ofNat 64 k)) pr = .val (if rel a b = true then 1#1 else 0#1)) (F : Nat) :
    NatCmp2N cntRep (runFuncCFG T call F (relFn name pred k)) rel := by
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

theorem eqFn_specC (hc : NatCmpSpecC (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N cntRep (runFuncCFG T call F eqFn) fun a b => decide (a = b) :=
  relFn_specC hc rfl (fun a b => by
    rw [word_eq (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_left (by decide), ite_eq_left h]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

theorem ltFn_specC (hc : NatCmpSpecC (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N cntRep (runFuncCFG T call F ltFn) fun a b => decide (a < b) :=
  relFn_specC hc rfl (fun a b => by
    rw [word_eq (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_left (by decide), ite_eq_left h]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

theorem leFn_specC (hc : NatCmpSpecC (call (sym "pg_nat_cmp"))) (F : Nat) :
    NatCmp2N cntRep (runFuncCFG T call F leFn) fun a b => decide (a ≤ b) :=
  relFn_specC hc rfl (fun a b => by
    rw [word_ult (ordCode_lt _) (by decide)]
    simp only [decide_eq_true_eq]
    rcases Nat.lt_trichotomy a b with h | h | h
    · rw [Nat.compare_eq_lt.mpr h, ite_eq_left (by decide), ite_eq_left (by omega)]
    · rw [Nat.compare_eq_eq.mpr h, ite_eq_left (by decide), ite_eq_left (by omega)]
    · rw [Nat.compare_eq_gt.mpr h, ite_eq_right (by decide), ite_eq_right (by omega)]) F

/-! ## The limbs of an operand, with a new array -/

/-- `pg_nat_limbs` with a word at the start of a new array for the limb of a box (`Mpn.limbs_rule`). -/
theorem limbs_ruleC {f : Ext} (hf : LimbsSpecC f) {m₀ m : MemoryState} {L : List Nat} (hinv : HeapInv m₀)
    (hr : Own m₀ m L) (hn : NLA m) {rp N a : Nat} {as : List Nat} (hN : 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : Fresh m₀ rp N) (ha : a < 2 ^ 64) (hv : ViewC m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr rp] m) fun r => ∃ p, r.2 = #[argPtr p] ∧ Own m₀ r.1 L ∧
      NLA r.1 ∧ HeapHolds r.1 rp N ∧ Writes m r.1 rp 8 ∧ Source r.1 rp N p as ∧
      ((a % 2 = 0 ∧ r.1 = m ∧ Apart rp N p (8 * as.length)) ∨ a % 2 = 1) := by
  have hb := LiveHolds.of_heapHolds (hh.sub (Nat.le_refl _) (by omega : rp + 8 ≤ rp + N))
  refine (hf m a rp as hr.heap hn ha (hv.mono hr.ext) hb).mono fun r hR => ?_
  rcases hR with ⟨h1, d, h2, h3⟩ | ⟨h2, h3, h4, n, h5, h6, h7⟩
  · obtain ⟨m', rs⟩ := r
    obtain rfl : m' = m := h1
    have hap : Apart rp N d (8 * as.length) := by
      rcases hv with ⟨n, -, h6, -⟩ | ⟨d', ho, -, -⟩
      · have := h3.even; simp only [h6, boxWord] at this; omega
      · obtain ⟨rfl, -⟩ := cntObj_unique h3 (cntObj_mono hr.ext ho)
        exact hfr.apart (LiveHolds.of_heapHolds ho.limbs.1)
    exact ⟨d, h2, hr, hn, hh, Writes.refl _ _ _, ⟨h3.limbs.words, .inr hap⟩,
      .inl ⟨h3.even, rfl, hap⟩⟩
  · exact ⟨rp, h2, hr.writes h3 (hfr.sub (Nat.le_refl _) (by omega)) hinv, h3.nla hn,
      h3.heapHolds hh, h3, ⟨h4, .inl ⟨rfl, by rw [h7]; rfl⟩⟩, .inr (by rw [h6]; simp only [boxWord]; omega)⟩

/-- The same with a word inside the array (`Mpn.limbs_in`). -/
theorem limbs_inC {f : Ext} (hf : LimbsSpecC f) {m₀ m : MemoryState} {L : List Nat} (hinv : HeapInv m₀)
    (hr : Own m₀ m L) (hn : NLA m) {rp N off a : Nat} {as : List Nat} (hN : off + 8 ≤ N)
    (hh : HeapHolds m rp N) (hfr : Fresh m₀ rp N) (ha : a < 2 ^ 64) (hv : ViewC m₀ a as) :
    OkOrFail (f #[argPtr a, argPtr (rp + off)] m) fun r => ∃ p, r.2 = #[argPtr p] ∧
      Own m₀ r.1 L ∧ NLA r.1 ∧ Writes m r.1 (rp + off) 8 ∧ WordsAt r.1 p as ∧
      ((p = rp + off ∧ as.length = 1) ∨ Apart rp N p (8 * as.length)) := by
  refine (hf m a (rp + off) as hr.heap hn ha (hv.mono hr.ext)
    (LiveHolds.of_heapHolds (hh.sub (by omega) (by omega)))).mono fun r hR => ?_
  rcases hR with ⟨h1, d, h2, h3⟩ | ⟨h2, h3, h4, n, -, -, h7⟩
  · obtain ⟨m', rs⟩ := r
    obtain rfl : m' = m := h1
    refine ⟨d, h2, hr, hn, Writes.refl _ _ _, h3.limbs.words, .inr ?_⟩
    rcases hv with ⟨n, -, h6, -⟩ | ⟨d', ho, -, -⟩
    · have := h3.even; simp only [h6, boxWord] at this; omega
    · obtain ⟨rfl, -⟩ := cntObj_unique h3 (cntObj_mono hr.ext ho)
      exact hfr.apart (LiveHolds.of_heapHolds ho.limbs.1)
  · exact ⟨_, h2, hr.writes h3 (hfr.sub (by omega) (by omega)) hinv, h3.nla hn, h3, h4,
      .inl ⟨rfl, by rw [h7]; rfl⟩⟩

/-- **The two operands of a function** (`Mpn.operands_rule`). -/
theorem operands_ruleC (hf : LimbsSpecC (call (sym "pg_nat_limbs"))) {m₀ m : MemoryState} {L : List Nat}
    (hinv : HeapInv m₀) (hr : Own m₀ m L) (hn : NLA m) {rp N a b : Nat} {as bs : List Nat}
    (hN : 8 ≤ N) (hh : HeapHolds m rp N) (hfr : Fresh m₀ rp N) (ha : a < 2 ^ 64)
    (hb : b < 2 ^ 64) (hva : ViewC m₀ a as) (hvb : ViewC m₀ b bs) (hab : a % 2 = 0 ∨ b % 2 = 0)
    {ra rb rr ap bp : String} {os : List MOp} {regs : Regs} {R : Regs × MemoryState → Prop}
    (r1 : regs ra = some (argPtr a)) (r2 : regs rb = some (argPtr b))
    (r3 : regs rr = some (argPtr rp)) (n1 : rb ≠ ap) (n2 : rr ≠ ap)
    (h : ∀ m' p q, Own m₀ m' L → NLA m' → HeapHolds m' rp N → m'.objects = m.objects →
      Source m' rp N p as → Source m' rp N q bs →
      OkOrFail (execOps T call os ((regs.set ap (argPtr p)).set bp (argPtr q), m')) R) :
    OkOrFail (execOps T call (.call ap .ptr "pg_nat_limbs" [(ra, .ptr), (rr, .ptr)] ::
      .call bp .ptr "pg_nat_limbs" [(rb, .ptr), (rr, .ptr)] :: os) (regs, m)) R := by
  refine okOrFail_call [argPtr a, argPtr rp] (by simp [r1, r3])
    (limbs_ruleC hf hinv hr hn hN hh hfr ha hva) ?_
  rintro m1 rs ⟨p, rfl, hr1, hn1, hh1, hw1, hs1, hc1⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr b, argPtr rp]
    (by simp [Regs.set_other _ _ n1, Regs.set_other _ _ n2, r2, r3])
    (limbs_ruleC hf hinv hr1 hn1 hN hh1 hfr hb hvb) ?_
  rintro m2 rs ⟨q, rfl, hr2, hn2, hh2, hw2, hs2, hc2⟩
  refine ⟨_, rfl, h m2 p q hr2 hn2 hh2 (hw2.objects.trans hw1.objects) ?_ hs2⟩
  rcases hc2 with ⟨-, h1, -⟩ | h1
  · have h1 : m2 = m1 := h1
    subst h1; exact hs1
  · rcases hc1 with ⟨-, -, h3⟩ | h3
    · exact ⟨hw2.wordsAt hs1.words (by unfold Apart at h3; omega), .inr h3⟩
    · omega

end PureVeir.Proof.Mpn.Cnt
