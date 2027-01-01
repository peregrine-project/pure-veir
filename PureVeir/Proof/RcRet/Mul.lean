module

public import PureVeir.Proof.RcRet.AddSub
public import PureVeir.Proof.Mpn.Mul
public import PureVeir.Proof.Mpn.BitOp
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Multiplication returns

Restated from `RcNumRt/Mul.lean` for runs that return, with the bytes `limbsB`, `mulB` and `ovfB`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {call : CallOracle} {lim c : Nat}

/-- **An array is freed after a call**: the result of the call stays. The credit left is the one of the call. -/
theorem free_after {c' : Nat} {m₀ m₃ : MemoryState} {j buf s n : Nat} (hn0 : NLA m₀) (hO : Own lim c' m₀ m₃ [j])
    (ho : ObjAt m₃ j buf s) (hj : m₀.objects.size ≤ j) (hs : 0 < s)
    {r : MemoryState × Array RuntimeValue} (h : RetN lim c m₃ n r) :
    ∃ p, r.2 = #[argPtr p] ∧ OkOrFail (pgFreeModel #[argPtr buf] r.1) fun r' =>
      r'.2 = #[argPtr buf] ∧ RetN lim c m₀ n (r'.1, #[argPtr p]) := by
  obtain ⟨L, p, hp, h2, h3, h4⟩ := h
  have hO' := hO.trans h3
  have hjl := objAt_idx ho
  refine ⟨p, h2, (free_rule (L' := L) hO' (hO'.nla hn0) (h3.grow.objAt ho) hj hs (by simp)).mono ?_⟩
  rintro r' ⟨rfl, h5, -⟩
  refine ⟨rfl, L, p, hp, rfl, h5, (h4.congr (fun k hk a s h => objAt_kill h ?_) fun _ => rfl).weaken hO.size⟩
  have := (h4.idx k hk).1; omega

/-- What multiplication, the shift and the power use. -/
structure MulCallsC (lim : Nat) (call : CallOracle) : Prop where
  limb : CallsC lim call
  zero : ZeroSpec (call (sym "pg_limbs_zero"))
  low : LowSpecC (call (sym "pg_nat_low"))
  mul : MulRun lim (call (sym mulName))
  shift : ShiftRun lim (call (sym shiftName))
  bit : ∀ o : BitOp, BitRun lim o.sem (call (sym o.kern))

/-- `lean_nat_overflow_mul`. -/
def OvfSpecC (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (x y : BitVec 64), HeapInv m → NLA m → Room lim (ovfB + c) m →
    OkOrFail (f #[.int 64 (.val x), .int 64 (.val y)] m) (RetN lim c m (x.toNat * y.toNat))

/-- `pg_limbs_mul` on arrays of limbs. -/
def LimbsMulSpecC (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (up vp : Nat) (us vs : List Nat), HeapInv m → NLA m →
    Room lim (limbsB us.length vs.length + c) m → WordsAt m up us → WordsAt m vp vs →
    OkOrFail (f #[argPtr up, argWord us.length, argPtr vp, argWord vs.length] m)
      (RetN lim c m (lval us * lval vs))

/-- **The product of two arrays, for all lengths.** -/
theorem limbsMulFn_specC (hC : MulCallsC lim call) (F : Nat) :
    LimbsMulSpecC lim (runFuncCFG T call F limbsMulFn) := by
  intro c m up vp us vs hinv hnla hrm hu hv
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hul := hu.1.lt
  have hvl := hv.1.lt
  refine Safe.func (b := lmEntry) (rest := [lmGo, oomB]) rfl rfl
    (P := RetN lim c m (lval us * lval vs)) ?_ F
  have b1 : blockOf limbsMulFn.blocks "go" = some lmGo := rfl
  refine Safe.step ?_
  simp only [lmEntry]
  run_ops [word_ult (show us.length + vs.length + 1 < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨us.length + vs.length + 1 < 2 ^ 60, inferInstance, by run_ops [argBit], fun h => ?_,
    fun h => (hrm.absurd (by simp only [limbsB, ite_eq_right h]; omega)).elim⟩
  simp only [limbsB, ite_eq_left h] at hrm
  simp only [Enters, b1, lmGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops []
  refine okOrFail_call [argWord (8 * (us.length + vs.length + 1))] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (c := 48 + c) (Own.refl hinv' (hrm.enter.sub (by omega))) hnla.depth_succ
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
    (hC.mul m2 rp up vp us vs hr2.next ⟨hr2.heap, w2.wordsAt hu1 (by unfold Apart at ou; omega),
      w2.wordsAt hv1 (by unfold Apart at ov; omega), d2, ou, ov⟩) ?_
  rintro m3 rs ⟨rv, h2, w3, d3⟩
  refine ⟨_, h2, ?_⟩
  have hr3 := hr2.writes w3 hfr hinv'
  have hlen : (kMul us vs).length = us.length + vs.length + 1 := by simp [kMul]
  exact nat_retC hC.limb.nat hinv hnla hr3 (w3.nla (w2.nla hn1)) (j := m.objects.size) (Nat.le_refl _)
    (objAt_congr ho1 (w3.objects.trans w2.objects)) (by omega) (Nat.le_refl _) d3.2.1 d3.2.2 hlen hrp
    (lval_kMul hu.2.1 hv.2.1) (by simp) (fun _ h => h) (by run_ops []) (by run_ops [])

/-- **`lean_nat_big_mul` on all numbers**, two boxes included. -/
theorem mulFnC_all (hC : MulCallsC lim call) (hM : LimbsMulSpecC lim (call (sym "pg_limbs_mul"))) (F : Nat) :
    FnC2 lim (runFuncCFG T call F mulFnC) (fun _ _ => True) mulB (· * ·) := by
  refine fnC2_of_views_all fun c m x y as bs hinv hnla hrm hx hy hva hvb => ?_
  simp only [mulB, ← viewC_wl hva, ← viewC_wl hvb] at hrm
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  refine Safe.func (b := { mulEntry with ops := mulEntry.ops.push freeBuf }) (rest := []) rfl rfl
    (P := RetN lim c m (lval as * lval bs)) ?_ F
  refine Safe.step ?_
  simp only [mulEntry, freeBuf, List.push_toArray, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (c := limbsB as.length bs.length + c)
      (Own.refl hinv' (hrm.enter.sub (by unfold cell; omega))) hnla.depth_succ (n := 16) (by decide)) ?_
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
    (hM c m3 p q as bs hr3.heap hn3 hr3.room hs2' hs3.words) ?_
  intro m4 rs h
  obtain ⟨v, h1, h2⟩ := free_after hnla.depth_succ hr3 (objAt_congr ho1 (hw3.objects.trans hw2.objects))
    (Nat.le_refl _) (by decide) h
  refine ⟨argPtr v, h1, ?_⟩
  refine okOrFail_call [argPtr buf] (by run_ops []) (by rw [hC.limb.free]; exact h2) ?_
  rintro m5 rs ⟨h3, h4⟩
  refine ⟨_, h3, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr v, by run_ops [], h4.ret hnla⟩


/-- **`lean_nat_overflow_mul`.** -/
theorem ovfMulFnC_spec (hC : MulCallsC lim call) (hM : LimbsMulSpecC lim (call (sym "pg_limbs_mul")))
    (F : Nat) : OvfSpecC lim (runFuncCFG T call F ovfMulFnC) := by
  intro c m x y hinv hnla hrm
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  suffices h : OkOrFail (runFuncCFG T call F ovfMulFnC #[argWord x.toNat, argWord y.toNat] m)
      (RetN lim c m (x.toNat * y.toNat)) by
    simp only [argWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  have hx := x.isLt
  have hy := y.isLt
  generalize x.toNat = x at hx ⊢
  generalize y.toNat = y at hy ⊢
  refine Safe.func (b := { ovfEntry with ops := ovfEntry.ops.push freeBuf }) (rest := []) rfl rfl
    (P := RetN lim c m (x * y)) ?_ F
  refine Safe.step ?_
  simp only [ovfEntry, freeBuf, List.push_toArray, List.cons_append, List.nil_append]
  run_ops []
  refine okOrFail_call [argWord 16] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (c := limbsB 1 1 + c) (Own.refl hinv' (hrm.enter.sub (by unfold ovfB cell; omega)))
      hnla.depth_succ (n := 16) (by decide)) ?_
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
    (by run_ops [List.length_singleton]) (hM c m3 buf (buf + 8) [x] [y] hr3.heap (hw.nla hn1) hr3.room d1 d2) ?_
  intro m4 rs h
  rw [lval_singleton, lval_singleton] at h
  obtain ⟨v, h1, h2⟩ := free_after hnla.depth_succ hr3 (objAt_congr ho1 hw.objects)
    (Nat.le_refl _) (by decide) h
  refine ⟨argPtr v, h1, ?_⟩
  refine okOrFail_call [argPtr buf] (by run_ops []) (by rw [hC.limb.free]; exact h2) ?_
  rintro m5 rs ⟨h3, h4⟩
  refine ⟨_, h3, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr v, by run_ops [], h4.ret hnla⟩

end PureVeir.Proof.RcRet
