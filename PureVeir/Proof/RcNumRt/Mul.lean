module

public import PureVeir.Proof.RcNumRt.AddSub
public import PureVeir.Proof.Mpn.Mul
public import PureVeir.Proof.Mpn.BitOp
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Multiplication with counts

The proofs of `RcBig/MpnG/Mul.lean` over `Own`. The array for the limbs of boxes is freed after the product.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- New objects have no frame, so a function leaves no dead frame alive. -/
theorem Own.nla {m₀ m : MemoryState} {L : List Nat} (h : Own m₀ m L) (hn : NLA m₀) : NLA m := by
  intro o ho k hk hlt
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem ho
  rcases Nat.lt_or_ge j m₀.objects.size with h1 | h1
  · have h2 := h.grow.objs j _ (Array.getElem?_eq_getElem h1)
    rw [Array.getElem?_eq_getElem hj] at h2
    injection h2 with h2
    rw [h2] at hk ⊢
    exact hn _ (Array.getElem_mem h1) k hk (by rw [← h.depth]; exact hlt)
  · have := (h.new j _ (Array.getElem?_eq_getElem hj) h1).1
    rw [this] at hk; cases hk

/-- **An array is freed after a call**: the result of the call stays. -/
theorem free_after {m₀ m₃ : MemoryState} {j buf s n : Nat} (hn0 : NLA m₀) (hO : Own m₀ m₃ [j])
    (ho : ObjAt m₃ j buf s) (hj : m₀.objects.size ≤ j) (hs : 0 < s)
    {r : MemoryState × Array RuntimeValue} (h : RetN m₃ n r) :
    ∃ p, r.2 = #[argPtr p] ∧ OkOrFail (pgFreeModel #[argPtr buf] r.1) fun r' =>
      r'.2 = #[argPtr buf] ∧ RetN m₀ n (r'.1, #[argPtr p]) := by
  obtain ⟨L, p, hp, h2, h3, h4⟩ := h
  have hO' := hO.trans h3
  have hjl := objAt_idx ho
  refine ⟨p, h2, (free_rule (L' := L) hO' (hO'.nla hn0) (h3.grow.objAt ho) hj hs (by simp)).mono ?_⟩
  rintro r' ⟨rfl, h5, -⟩
  refine ⟨rfl, L, p, hp, rfl, h5, (h4.congr (fun k hk a s h => objAt_kill h ?_) fun _ => rfl).weaken hO.size⟩
  have := (h4.idx k hk).1; omega

/-- What multiplication, the shift and the power use. -/
structure MulCallsC (call : CallOracle) : Prop where
  limb : CallsC call
  zero : ZeroSpec (call (sym "pg_limbs_zero"))
  low : LowSpecC (call (sym "pg_nat_low"))
  mul : MulRun (call (sym mulName))
  shift : ShiftRun (call (sym shiftName))
  bit : ∀ o : BitOp, BitRun o.sem (call (sym o.kern))

/-- `lean_nat_overflow_mul`. -/
def OvfSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) (RetN m (x.toNat * y.toNat))

theorem fnC2_of_views_all {f : Ext} {op : Nat → Nat → Nat}
    (h : ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 →
      y < 2 ^ 64 → ViewC m x as → ViewC m y bs →
      OkOrFail (f #[argPtr x, argPtr y] m) (RetN m (op (lval as) (lval bs)))) :
    FnC2 f (fun _ _ => True) op := by
  intro m x y a b hinv hnla hx hy ha hb _
  obtain ⟨as, va, rfl⟩ := natObj_viewC ha
  obtain ⟨bs, vb, rfl⟩ := natObj_viewC hb
  exact h m _ _ as bs hinv hnla hx hy va vb

def LimbsMulSpecC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp : Nat) (us vs : List Nat), HeapInv m → NLA m → WordsAt m up us →
    WordsAt m vp vs →
    OkOrFail (f #[argPtr up, argWord us.length, argPtr vp, argWord vs.length] m)
      (RetN m (lval us * lval vs))

/-- **The product of two arrays, for all lengths.** -/
theorem limbsMulFn_specC (hC : MulCallsC call) (F : Nat) :
    LimbsMulSpecC (runFuncCFG T call F limbsMulFn) := by
  intro m up vp us vs hinv hnla hu hv
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hul := hu.1.lt
  have hvl := hv.1.lt
  refine Safe.func (b := lmEntry) (rest := [lmGo, oomB]) rfl rfl
    (P := RetN m (lval us * lval vs)) ?_ F
  have b1 : blockOf limbsMulFn.blocks "go" = some lmGo := rfl
  refine Safe.step ?_
  simp only [lmEntry]
  run_ops [word_ult (show us.length + vs.length + 1 < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨us.length + vs.length + 1 < 2 ^ 60, inferInstance, by run_ops [argBit], fun h => ?_,
    fun _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
  simp only [Enters, b1, lmGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (8 * (us.length + vs.length + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ
      (n := 8 * (us.length + vs.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have hh1 := objAt_holds ho1
  have ou : Apart rp (8 * (us.length + vs.length + 1)) up (8 * us.length) := hfr.apart hu.1
  have ov : Apart rp (8 * (us.length + vs.length + 1)) vp (8 * vs.length) := hfr.apart hv.1
  have hu1 : WordsAt m1 up us := hu.enter.rt hr1.rt.rt
  have hv1 : WordsAt m1 vp vs := hv.enter.rt hr1.rt.rt
  refine okOrFail_call [argPtr rp, argWord (us.length + vs.length + 1)] (by run_ops [])
    (hC.zero m1 rp _ hr1.heap hn1 (LiveHolds.of_heapHolds hh1)) ?_
  rintro m2 rs ⟨h1, w2, d2⟩
  refine ⟨_, h1, ?_⟩
  have hr2 := hr1.writes w2 hfr hinv'
  refine okOrFail_call [argPtr rp, argPtr up, argPtr vp, argWord us.length, argWord vs.length]
    (by run_ops [])
    (hC.mul m2 rp up vp us vs ⟨hr2.heap, w2.wordsAt hu1 (by unfold Apart at ou; omega),
      w2.wordsAt hv1 (by unfold Apart at ov; omega), d2, ou, ov⟩) ?_
  rintro m3 rs ⟨rv, h2, w3, d3⟩
  refine ⟨_, h2, ?_⟩
  have hr3 := hr2.writes w3 hfr hinv'
  have hlen : (kMul us vs).length = us.length + vs.length + 1 := by simp [kMul]
  exact nat_retC hC.limb.nat hinv hnla hr3 (w3.nla (w2.nla hn1)) (j := m.objects.size) (Nat.le_refl _)
    (objAt_congr ho1 (w3.objects.trans w2.objects)) (by omega) (Nat.le_refl _) d3.2.1 d3.2.2 hlen hrp
    (lval_kMul hu.2.1 hv.2.1) (by simp) (fun _ h => h) (by run_ops []) (by run_ops [])

/-- **`lean_nat_big_mul` on all numbers**, two boxes included. -/
theorem mulFnC_all (hC : MulCallsC call) (hM : LimbsMulSpecC (call (sym "pg_limbs_mul"))) (F : Nat) :
    FnC2 (runFuncCFG T call F mulFnC) (fun _ _ => True) (· * ·) := by
  refine fnC2_of_views_all fun m x y as bs hinv hnla hx hy hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  refine Safe.func (b := { mulEntry with ops := mulEntry.ops.push freeBuf }) (rest := []) rfl rfl
    (P := RetN m (lval as * lval bs)) ?_ F
  refine Safe.step ?_
  simp only [mulEntry, freeBuf, List.push_toArray, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := 16) (by decide)) ?_
  rintro m1 rs ⟨hr1, hn1, -, buf, rfl, -, hb64, hblt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have hh1 := objAt_holds ho1
  run_ops []
  refine okOrFail_call [argPtr x] (by run_ops [])
    (hC.limb.len _ x as hr1.heap hn1 hx (hva'.mono hr1.ext)) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y] (by run_ops [])
    (hC.limb.len _ y bs hr1.heap hn1 hy (hvb'.mono hr1.ext)) ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr x, argPtr buf] (by run_ops [])
    (limbs_ruleC hC.limb.limbs hinv' hr1 hn1 (by decide) hh1 hfr hx hva') ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, hh2, hw2, hs2, -⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr y, argPtr (buf + 8)] (by run_ops [])
    (limbs_ruleC hC.limb.limbs hinv' hr2 hn2 (N := 8) (by decide)
      (hh2.sub (by omega) (by omega)) (hfr.sub (by omega) (by omega)) hy hvb') ?_
  rintro m3 rs ⟨q, rfl, hr3, hn3, -, hw3, hs3, -⟩
  refine ⟨_, rfl, ?_⟩
  have hs2' : WordsAt m3 p as := hw3.wordsAt hs2.words (by
    rcases hs2.place with ⟨rfl, h⟩ | h | h <;> omega)
  refine okOrFail_call [argPtr p, argWord as.length, argPtr q, argWord bs.length] (by run_ops [])
    (hM m3 p q as bs hr3.heap hn3 hs2' hs3.words) ?_
  intro m4 rs h
  obtain ⟨v, h1, h2⟩ := free_after hnla.depth_succ hr3 (objAt_congr ho1 (hw3.objects.trans hw2.objects))
    (Nat.le_refl _) (by decide) h
  refine ⟨argPtr v, h1, ?_⟩
  refine okOrFail_call [argPtr buf] (by run_ops []) (by rw [hC.limb.free]; exact h2) ?_
  rintro m5 rs ⟨h3, h4⟩
  refine ⟨_, h3, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr v, by run_ops [], h4.ret hnla⟩

/-- `pg_free` keeps the number of objects. -/
theorem pgFreeModel_size {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : pgFreeModel a m = .ok r) : r.1.objects.size = m.objects.size := by
  unfold pgFreeModel at h
  split at h
  · split at h
    · cases h; simp
    · cases h
  · cases h

/-- What a run of `lean_nat_overflow_mul` returns, and that the memory has a new object (its work array). -/
def OvfNewC (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) fun r =>
      RetN m (x.toNat * y.toNat) r ∧ m.objects.size < r.1.objects.size

/-- **`lean_nat_overflow_mul`**, with the new object. -/
theorem ovfMulFnC_new (hC : MulCallsC call) (hM : LimbsMulSpecC (call (sym "pg_limbs_mul")))
    (F : Nat) : OvfNewC (runFuncCFG T call F ovfMulFnC) := by
  intro m x y hinv hnla
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  suffices h : OkOrFail (runFuncCFG T call F ovfMulFnC #[argWord x.toNat, argWord y.toNat] m)
      (fun r => RetN m (x.toNat * y.toNat) r ∧ m.objects.size < r.1.objects.size) by
    simp only [argWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  have hx := x.isLt
  have hy := y.isLt
  generalize x.toNat = x at hx ⊢
  generalize y.toNat = y at hy ⊢
  refine Safe.func (b := { ovfEntry with ops := ovfEntry.ops.push freeBuf }) (rest := []) rfl rfl
    (P := fun r => RetN m (x * y) r ∧ m.objects.size < r.1.objects.size) ?_ F
  refine Safe.step ?_
  simp only [ovfEntry, freeBuf, List.push_toArray, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := 16) (by decide)) ?_
  rintro m1 rs ⟨hr1, hn1, -, buf, rfl, -, hb64, hblt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have hroom : LiveHolds m1 buf (8 * 2) := LiveHolds.of_heapHolds (objAt_holds ho1)
  obtain ⟨m2, s2, f2⟩ := (Filled.start hroom).snoc hr1.heap (by decide) hx
  obtain ⟨m3, s3, f3⟩ := f2.snoc hr1.heap (by simp) hy
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append, argWord,
    List.length_singleton, Nat.mul_one, List.cons_append] at s2 s3 f3
  run_ops [s2, s3]
  have hw : Writes m1 m3 buf 16 := f3.writes
  have hr3 := hr1.writes hw hfr hinv'
  obtain ⟨d1, d2⟩ := wordsAt_append (xs := [x]) (ys := [y]) f3.words
  refine okOrFail_call [argPtr buf, argWord [x].length, argPtr (buf + 8), argWord [y].length]
    (by run_ops [List.length_singleton]) (hM m3 buf (buf + 8) [x] [y] hr3.heap (hw.nla hn1) d1 d2) ?_
  intro m4 rs h
  rw [lval_singleton, lval_singleton] at h
  have hsz : m.objects.size < m4.objects.size := by
    obtain ⟨L, p, -, -, hO, -⟩ := id h
    exact Nat.lt_of_lt_of_le (objAt_idx (objAt_congr ho1 hw.objects)) hO.size
  obtain ⟨v, h1, h2⟩ := free_after hnla.depth_succ hr3 (objAt_congr ho1 hw.objects)
    (Nat.le_refl _) (by decide) h
  refine ⟨argPtr v, h1, ?_⟩
  refine okOrFail_call (P := fun r => (r.2 = #[argPtr buf] ∧ RetN (enter m) (x * y) (r.1, #[argPtr v])) ∧
    m.objects.size < r.1.objects.size) [argPtr buf] (by run_ops []) (by
      rw [hC.limb.free]
      rcases h2 with h2 | ⟨r, hr, h2⟩
      · exact .inl h2
      · exact .inr ⟨r, hr, h2, by rw [pgFreeModel_size hr]; exact hsz⟩) ?_
  rintro m5 rs ⟨⟨h3, h4⟩, h5⟩
  refine ⟨_, h3, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr v, by run_ops [], h4.ret hnla, by simpa [MemoryState.popFrame] using h5⟩

/-- **`lean_nat_overflow_mul`.** -/
theorem ovfMulFnC_spec (hC : MulCallsC call) (hM : LimbsMulSpecC (call (sym "pg_limbs_mul")))
    (F : Nat) : OvfSpecC (runFuncCFG T call F ovfMulFnC) :=
  fun m x y h1 h2 => (ovfMulFnC_new hC hM F m x y h1 h2).mono fun _ h => h.1

end PureVeir.Proof.Mpn.Cnt
