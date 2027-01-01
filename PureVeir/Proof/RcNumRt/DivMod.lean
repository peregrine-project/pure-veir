module

public import PureVeir.Proof.RcNumRt.Mul
public import PureVeir.Proof.Mpn.DivMod
public import PureVeir.Proof.RCLink
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Division with counts

The proofs of `RcBig/MpnG/DivMod.lean` over `Own`. Two differences:

* The digits of long division lie inside the work array. The block `own` copies them to an array of their own
  and frees the work array (`dmOwn_safe`).
* The remainder of a dividend below the divisor is the dividend itself; its count goes up by 1 (`ArgInc`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- What division uses. -/
structure DivCallsC (call : CallOracle) : Prop where
  mul : MulCallsC call
  word : DivWordSpec (call (sym "pg_div_word"))
  clz : ClzSpec (call (sym "pg_limb_clz"))
  shl1 : Shl1Spec (call (sym "pg_limbs_shl1"))
  loop : DivLoopSpec (call (sym "pg_div_loop"))

/-- The count of the number object `a`, a 32-bit word of 1 or more. -/
def HasCount (m : MemoryState) (a : Nat) : Prop := a % 2 = 0 → ∃ k, BytesVal m a 4 (k + 1) ∧ k + 1 < 2 ^ 32

/-- The argument `a` is returned with one more in its count; nothing else changes. -/
def ArgInc (m : MemoryState) (a n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  r.2 = #[argPtr a] ∧ a % 2 = 0 ∧ NatObj cntRep m a n ∧ Writes m r.1 a 4 ∧
    ∃ k, BytesVal m a 4 (k + 1) ∧ BytesVal r.1 a 4 (k + 2)

/-- A new number, or the argument `a`. -/
def RetA (a : Nat) (m : MemoryState) (n : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  RetN m n r ∨ ArgInc m a n r

/-- When the code returns its first argument: the remainder of an object, by 0 or by a number with more limbs. -/
def DmCase (a : Nat) (w : Bool) (as bs : List Nat) : Prop :=
  w = false ∧ a % 2 = 0 ∧ (lval bs = 0 ∨ as.length < bs.length)

/-- `RetA` with the case of the result: the first argument exactly if `DmCase`. -/
def RetM (a : Nat) (m : MemoryState) (w : Bool) (as bs : List Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  (RetN m (dmOp w (lval as) (lval bs)) r ∧ ¬ DmCase a w as bs) ∨
    (ArgInc m a (dmOp w (lval as) (lval bs)) r ∧ DmCase a w as bs)

theorem RetM.retA {a : Nat} {m : MemoryState} {w : Bool} {as bs : List Nat} {r : MemoryState × Array RuntimeValue}
    (h : RetM a m w as bs r) : RetA a m (dmOp w (lval as) (lval bs)) r := h.imp And.left And.left

/-! ## The blocks -/

section Blocks
variable {name : String} {w : Bool} {m : MemoryState} {a b : Nat} {as bs : List Nat}

/-- The result, as the postcondition of a run inside the function. -/
abbrev DmQC (a : Nat) (m : MemoryState) (w : Bool) (as bs : List Nat) (r : RuntimeValue × MemoryState) :
    Prop :=
  RetM a m w as bs (r.2.popFrame m.depth, #[r.1])

/-- Divisor 0, or dividend below the divisor. -/
theorem dmSmallC_enters {sg32 : IntegerType.Signedness}
    (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (halloc : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64)
    (hva : ViewC m a as) (hc : w = false → HasCount m a)
    (h : lval bs = 0 ∨ lval as < lval bs) (h' : lval bs = 0 ∨ as.length < bs.length) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) :
    Enters T call (divModFnC name w).blocks (DmQC a m w as bs) regs (enter m) "small" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  cases w with
  | true =>
    have h0 : dmOp true (lval as) (lval bs) = 0 := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.div_eq_of_lt h]
    have b1 : blockOf (divModFnC name true).blocks "small" = some (dmSmall true) := rfl
    simp only [Enters, b1, dmSmall]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], .inl ⟨?_, fun h => by cases h.1⟩⟩
    rw [h0]
    exact (retN_box (m₀ := enter m) (Own.refl hinv') (by decide) rfl).ret hnla
  | false =>
    have h0 : dmOp false (lval as) (lval bs) = lval as := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.mod_eq_of_lt h]
    have b1 : blockOf (divModFnC name false).blocks "small" = some (dmSmallC false) := rfl
    have b2 : blockOf (divModFnC name false).blocks "inc" = some dmInc := rfl
    have b3 : blockOf (divModFnC name false).blocks "same" = some dmSame := rfl
    have b4 : blockOf (divModFnC name false).blocks "ovf" = some dmOvf := rfl
    simp only [Enters, b1, dmSmallC, isObjOps]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, even_test]
    refine .ok ⟨a % 2 = 0, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
    · -- an object: the count goes up
      obtain ⟨k, hk, hk2⟩ := hc rfl h1
      have hN := hva.natObj
      rcases hva with ⟨n, -, rfl, -⟩ | ⟨d, ho, -, -⟩
      · simp only [boxWord] at h1; omega
      have hb : HeapHolds (enter m) a 4 := ho.holds.sub (Nat.le_refl _) (by omega)
      have hs : ScalarAt (enter m) a 4 (k + 1) := ⟨hk.1, by simpa using hb, hk.2⟩
      have hne : a ≠ 0 := live_ne_zero hinv' (LiveHolds.of_heapHolds hb) (by decide)
      have hlt := hb.lt
      have hld := llvmLoad_i32_of_scalarAt hs hne hT32
      have hadd : LLVM.Int.add (.val (BitVec.ofNat 32 (k + 1))) (.val (BitVec.ofNat 32 1)) =
          .val (BitVec.ofNat 32 (k + 2)) := by
        simp [LLVM.Int.add, Id.run, ofNat32_add_one]
      simp only [Enters, b2, dmInc]
      run_ops [bindInto]
      refine Safe.step ?_
      by_cases hroom : k + 2 < 2 ^ 32
      · obtain ⟨m', hst, hsc, -⟩ := store_count hs hne hroom
        have hw : Writes (enter m) m' a 4 := writes_llvmStore hst ha (by simp [storeBytes]; omega)
        have hnz := ofNat32_succ_ne_zero (k := k + 1) hroom
        run_ops [r1, hld, hadd, hst]
        refine .ok ⟨False, inferInstance, by
          simp [argBit, LLVM.Int.icmp, LLVM.IntPred.eval, hnz, Id.run], fun h => h.elim, fun _ => ?_⟩
        simp only [Enters, b3, dmSame]
        run_ops [bindInto]
        refine Safe.step (.ok ⟨argPtr a, by run_ops [r1], .inr ⟨⟨rfl, h1, ?_, writes_return hnla hw, k, hk,
          hsc.1, hsc.2.2⟩, rfl, h1, h'⟩⟩)
        rw [h0]; exact hN
      · -- the `2^32`-th reference: the new count is 0, and the allocator refuses
        have hz : BitVec.ofNat 32 (k + 2) = BitVec.ofNat 32 0 := by
          have : k + 2 = 2 ^ 32 := by omega
          rw [this]; rfl
        obtain ⟨m', hst, -, -⟩ := store_count hs hne (c := 0) (by decide)
        rw [← hz] at hst
        run_ops [r1, hld, hadd, hst]
        refine .ok ⟨True, inferInstance, by
          simp [argBit, LLVM.Int.icmp, LLVM.IntPred.eval, hz, Id.run], fun _ => ?_,
            fun h => (h trivial).elim⟩
        simp only [Enters, b4, dmOvf]
        run_ops [bindInto]
        refine Safe.step ?_
        run_ops []
        refine okOrFail_call (P := fun _ => False) [argWord (2 ^ 64 - 1)] (by run_ops [])
          (.inl ⟨none, by rw [halloc]; exact pgAlloc_max_fail _ rfl⟩) fun _ _ h => h.elim
    · -- a box
      simp only [Enters, b3, dmSame]
      run_ops [bindInto]
      refine Safe.step (.ok ⟨argPtr a, by run_ops [r1], .inl ⟨?_, fun h => h1 h.2.1⟩⟩)
      rw [h0]
      rcases hva with ⟨n, h2, rfl, rfl⟩ | ⟨d, ho, -, -⟩
      · exact (retN_box (m₀ := enter m) (Own.refl hinv') h2 (lval_singleton n)).ret hnla
      · exact absurd ho.even h1

/-- **The digits get an array of their own**, and the work array `vp` is freed. -/
theorem dmOwn_safe (hC : DivCallsC call) (hinv : HeapInv m) (hnla : NLA m) {m1 : MemoryState}
    {vp N src n : Nat} {ls : List Nat} (hr : Own (enter m) m1 [m.objects.size])
    (ho : ObjAt m1 m.objects.size vp N) (hN : 0 < N) (hs : WordsAt m1 src ls) (hlen : ls.length = n)
    (h0 : 0 < n) (hcase : ¬ DmCase a w as bs) {fs : List MBlock} (hv : lval ls = dmOp w (lval as) (lval bs))
    {regs : Regs}
    (r1 : regs "src" = some (argPtr src)) (r2 : regs "len" = some (argWord n))
    (r3 : regs "d8" = some (argWord 8)) (r4 : regs "z" = some (argWord 0))
    (r5 : regs "vp" = some (argPtr vp)) :
    Safe T call fs (DmQC a m w as bs) dmOwn.ops.toList dmOwn.term regs m1 := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn1 := hr.nla hnla.depth_succ
  have hsl := hs.1.lt
  have hidx := objAt_idx ho
  have hsz : m.objects.size ≤ m1.objects.size := hr.size
  refine Safe.step ?_
  simp only [dmOwn]
  run_ops [r2, r3]
  refine okOrFail_call [argWord (8 * n)] (by run_ops []) (by
    rw [hC.mul.limb.alloc]
    exact alloc_ruleC hr hn1 (n := 8 * n) (by omega)) ?_
  rintro m2 rs ⟨hr2, hn2, hr12, q, rfl, -, hq, -, hoq, hf1, hf2⟩
  refine ⟨_, rfl, ?_⟩
  have hs2 : WordsAt m2 src ls := hs.rt hr12.rt.rt
  have hap := hf1.apart hs.1
  refine okOrFail_call [argPtr q, argPtr src, argWord n, argWord 0] (by run_ops [r1, r2, r4])
    (copy_rule hC.mul.limb.incr hr2.heap hn2 hlen hs2 (LiveHolds.of_heapHolds (objAt_holds hoq))
      (by unfold Apart at hap; unfold BelowOrPast; omega)) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hr3 := hr2.writes w3 hf2 hinv'
  have ho3 : ObjAt m3 m.objects.size vp N := objAt_congr (hr12.grow.objAt ho) w3.objects
  refine okOrFail_call [argPtr vp] (by run_ops [r5]) (by
    rw [hC.mul.limb.free]
    exact free_rule (L' := [m1.objects.size]) hr3 (w3.nla hn2) ho3 (Nat.le_refl _) hN fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk ⊢; exact hk.symm) ?_
  rintro m4 rs ⟨he, hr4, hn4⟩
  cases he
  refine ⟨_, rfl, ?_⟩
  exact nat_retC hC.mul.limb.nat hinv hnla hr4 hn4 (j := m1.objects.size) hsz
    (objAt_kill (objAt_congr hoq w3.objects) (by omega)) (by omega) (Nat.le_refl _) d3.2.1 d3.2.2 hlen hq hv
    (by simp) (fun _ h => .inl ⟨h, hcase⟩) (by run_ops []) (by run_ops [r2])

/-- Divisor of one limb. -/
theorem dmShortC_enters (hC : DivCallsC call) (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64)
    (hva : ViewC m a as) {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 64) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "an" = some (argWord as.length))
    (r3 : regs "o1" = some (argWord 1)) (r4 : regs "v" = some (argWord v)) :
    Enters T call (divModFnC name w).blocks (DmQC a m w as [v]) regs (enter m) "short" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have has := hva.size
  have hap := hva.length_pos
  have hcase : ¬ DmCase a w as [v] := fun h => by
    rcases h.2.2 with h | h
    · rw [lval_singleton] at h; omega
    · simp only [List.length_singleton] at h; omega
  have b1 : blockOf (divModFnC name w).blocks "short" = some (dmShort w) := by cases w <;> rfl
  obtain ⟨s1, s2, s3⟩ := divShort_spec hv h0 hva.limbs
  have hq : lval (divShort v as).1 = lval as / v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt s2, Nat.add_zero]
  have hr : (divShort v as).2 = lval as % v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s2]
  have hsl := divShort_length v as
  simp only [Enters, b1, dmShort]
  run_ops [bindInto]
  refine Safe.step ?_
  simp only [dmShortPre, List.cons_append, List.nil_append]
  run_ops [r2, r3]
  refine okOrFail_call [argWord (8 * (as.length + 1))] (by run_ops []) (by
    rw [hC.mul.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := 8 * (as.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  have hh1 := objAt_holds ho1
  run_ops []
  refine okOrFail_call [argPtr a, argPtr (rp + 8 * as.length)] (by run_ops [r1])
    (limbs_inC hC.mul.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  refine okOrFail_call [argPtr rp, argPtr p, argWord as.length, argWord v] (by run_ops [r2, r4])
    (hC.word m2 rp p v as hr2.heap hn2 hs2
      (LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)))
      (by unfold Apart at hp2 ⊢; omega) h0 hv) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hr3 := hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
  have hh3 := w3.heapHolds hh2
  have ho3 := objAt_congr ho1 (w3.objects.trans w2.objects)
  cases w with
  | true =>
    simp only [dmShortFin]
    refine nat_retC hC.mul.limb.nat hinv hnla hr3 (w3.nla hn2) (j := m.objects.size)
      (ls := (divShort v as).1) (n := as.length) (Nat.le_refl _) ho3 (by omega) (by omega) d3.2.1 d3.2.2 hsl
      hrp ?_ (by simp) (fun _ h => .inl ⟨h, hcase⟩) (by run_ops []) (by run_ops [r2])
    simp only [dmOp, ite_true, lval_singleton, hq]
  | false =>
    obtain ⟨m4, st, w4, d4⟩ := store_limb hr3.heap
      (LiveHolds.of_heapHolds (hh3.sub (Nat.le_refl rp) (by omega : rp + 8 ≤ _)))
      (Nat.lt_trans s2 hv)
    simp only [argWord] at st
    simp only [dmShortFin]
    run_ops [st]
    refine nat_retC hC.mul.limb.nat hinv hnla (hr3.writes w4 (hfr.sub (Nat.le_refl _) (by omega)) hinv')
      (w4.nla (w3.nla hn2)) (j := m.objects.size) (ls := [(divShort v as).2]) (n := 1) (Nat.le_refl _)
      (objAt_congr ho3 w4.objects) (by omega) (by omega) d4.2.1 d4.2.2 rfl hrp ?_ (by simp)
      (fun _ h => .inl ⟨h, hcase⟩) (by run_ops []) (by run_ops [r3])
    simp only [dmOp, Bool.false_eq_true, ite_false, lval_singleton, hr]

/-- The blocks after the digit loop: `p` is the pair of remainder and quotient digits. -/
theorem dmFinC_enters (hC : DivCallsC call) (hinv : HeapInv m) (hnla : NLA m) {m1 : MemoryState}
    (hr : Own (enter m) m1 [m.objects.size]) (hn : NLA m1) {vp N₀ tp up qp N k sh : Nat}
    {p : List Nat × List Nat} (ho : ObjAt m1 m.objects.size vp N₀) (hN₀ : 0 < N₀)
    (hh : HeapHolds m1 tp N) (hfr : Fresh (enter m) tp N) (htp : 65536 ≤ tp)
    (hup : tp + 8 * (bs.length + 3) ≤ up) (hqp : up + 8 * bs.length ≤ qp)
    (hN : qp + 8 * k ≤ tp + N) (hbs : bs.length < 2 ^ 61) (hb0 : 0 < bs.length) (hk0 : 0 < k)
    (h1 : WordsAt m1 up p.1) (h2 : WordsAt m1 qp p.2)
    (l1 : p.1.length = bs.length) (l2 : p.2.length = k) (hsh : sh < 64) (hcase : ¬ DmCase a w as bs)
    (hdiv : lval p.2 = lval as / lval bs)
    (hmod : lval (if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1) = lval as % lval bs)
    {regs : Regs} (r1 : regs "up" = some (argPtr up)) (r2 : regs "qp" = some (argPtr qp))
    (r3 : regs "tp" = some (argPtr tp)) (r4 : regs "k" = some (argWord k))
    (r5 : regs "bn" = some (argWord bs.length)) (r6 : regs "sh" = some (argWord sh))
    (r7 : regs "z" = some (argWord 0)) (r8 : regs "d8" = some (argWord 8))
    (r9 : regs "vp" = some (argPtr vp)) :
    Enters T call (divModFnC name w).blocks (DmQC a m w as bs) regs m1 "fin" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have bo : blockOf (divModFnC name w).blocks "own" = some dmOwn := by cases w <;> rfl
  cases w with
  | true =>
    refine Enters.hop (t := "own") (args := [("qp", .ptr), ("k", .i 64)]) rfl ?_
    simp only [Enters, bo]
    run_ops [bindInto, r2, r4, dmOwn, Option.map_some]
    exact dmOwn_safe hC hinv hnla hr ho hN₀ h2 l2 hk0 hcase (by simp only [dmOp, ite_true, hdiv]) (by run_ops [])
      (by run_ops []) (by run_ops [r8]) (by run_ops [r7]) (by run_ops [r9])
  | false =>
    have b1 : blockOf (divModFnC name false).blocks "fin" = some (dmFin false) := rfl
    have b3 : blockOf (divModFnC name false).blocks "bits" = some dmBitsC := rfl
    simp only [Enters, b1, dmFin]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r6, r7, word_eq (show sh < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨sh = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · rw [ite_eq_left h0] at hmod
      refine Enters.hop (t := "own") (args := [("up", .ptr), ("bn", .i 64)]) rfl ?_
      simp only [Enters, bo]
      run_ops [bindInto, r1, r5, dmOwn, Option.map_some]
      exact dmOwn_safe hC hinv hnla hr ho hN₀ h1 l1 hb0 hcase
        (by simp only [dmOp, Bool.false_eq_true, ite_false, hmod]) (by run_ops [])
        (by run_ops []) (by run_ops [r8]) (by run_ops [r7]) (by run_ops [r9])
    · rw [ite_eq_right h0] at hmod
      simp only [Enters, b3, dmBitsC]
      run_ops [bindInto]
      refine Safe.step ?_
      obtain ⟨m2, st, w2, d2⟩ := store_limb hr.heap (w := 0)
        (LiveHolds.of_heapHolds (hh.sub (Nat.le_refl tp) (by omega : tp + 8 ≤ _))) (by decide)
      simp only [argWord] at st
      run_ops [r3, r7, st, r6, word_sub (show sh ≤ 64 by omega)]
      have hr2 := hr.writes w2 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
      have hh2 := w2.heapHolds hh
      refine okOrFail_call [argPtr tp, argPtr up, argWord p.1.length, argWord (64 - sh)]
        (by rw [l1]; run_ops [r3, r1, r5])
        (hC.mul.shift m2 tp up p.1 (64 - sh) 0 ⟨hr2.heap, w2.wordsAt h1 (by omega),
          LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by rw [l1]; omega)), d2, by omega,
          by omega, Nat.pow_pos (by decide), by omega⟩) ?_
      rintro m3 rs ⟨rv, h3, w3, d3⟩
      refine ⟨_, h3, ?_⟩
      rw [l1] at w3
      have d4 := d3.drop (k := 1) (by simp [kShl])
      have hdl : ((kShl p.1 (64 - sh) 0).drop 1).length = bs.length := by
        simp only [List.length_drop, kShl, toWords_length, l1]; omega
      run_ops [r3, r8]
      refine .ok ?_
      simp only [Exits, Enters, bo]
      run_ops [bindInto, r5, dmOwn, Option.map_some]
      exact dmOwn_safe hC hinv hnla (hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv')
        (objAt_congr ho (w3.objects.trans w2.objects)) hN₀ d4 hdl hb0 hcase
        (by simp only [dmOp, Bool.false_eq_true, ite_false, hmod]) (by run_ops [])
        (by run_ops []) (by run_ops [r8]) (by run_ops [r7]) (by run_ops [r9])

/-- The normalising shift and the digit loop, in the new array of `N` bytes at `vp`. -/
theorem dmRunC_enters {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCallsC call) (hinv : HeapInv m)
    (hnla : NLA m) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : ViewC m a as) (hvb : ViewC m b bs)
    (h2 : 2 ≤ bs.length) (hl : bs.length ≤ as.length) (hsz : as.length < 2 ^ 58) {m1 : MemoryState}
    (hr1 : Own (enter m) m1 [m.objects.size]) (hn1 : NLA m1) {vp tp up qp N : Nat}
    (ho1 : ObjAt m1 m.objects.size vp N) (hfr : Fresh (enter m) vp N) (hvp : 65536 ≤ vp)
    (etp : tp = vp + 8 * (bs.length + 1)) (eup : up = tp + 8 * (bs.length + 3))
    (eqp : qp = up + 8 * (as.length + 2)) (hN : qp + 8 * (as.length + 2 - bs.length) = vp + N)
    {regs : Regs} (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length))
    (r5 : regs "o1" = some (argWord 1)) (r6 : regs "d8" = some (argWord 8))
    (r7 : regs "vp" = some (argPtr vp)) (r8 : regs "tp" = some (argPtr tp))
    (r9 : regs "up" = some (argPtr up)) (r10 : regs "qp" = some (argPtr qp))
    (r11 : regs "k" = some (argWord (as.length + 2 - bs.length))) :
    Enters T call (divModFnC name w).blocks (DmQC a m w as bs) regs m1 "run" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hh1 := objAt_holds ho1
  have b1 : blockOf (divModFnC name w).blocks "run" = some dmRun := by cases w <;> rfl
  have hNb := hvb.norm h2
  have hNa := hva.norm (Nat.le_trans h2 hl)
  have ht0 := (knuth_divisor hNb (by omega)).1
  have ht64 := hNb.1 _ (List.getElem_mem (show bs.length - 1 < bs.length by omega))
  obtain ⟨sh, v, xs, r, hsh, hs64, hve, hvl, hvt, hxr, u2, hxl, hrl, k3, k4⟩ :=
    knuth_lists hNa hNb (by omega) hl
  simp only [Enters, b1, dmRun]
  run_ops [bindInto]
  refine Safe.step ?_
  -- the limbs of the operands
  refine okOrFail_call [argPtr b, argPtr tp] (by run_ops [r2, r8]) (by
    rw [etp]
    exact limbs_inC hC.mul.limb.limbs hinv' hr1 hn1 (N := N) (by omega) hh1 hfr hb
      (hvb.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨q, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  have hqa : Apart vp N q (8 * bs.length) := hp2.resolve_left fun h => by omega
  refine okOrFail_call [argPtr a, argPtr tp] (by run_ops [r1, r8]) (by
    rw [etp]
    exact limbs_inC hC.mul.limb.limbs hinv' hr2 hn2 (N := N) (by omega) hh2 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m3 rs ⟨p, rfl, hr3, hn3, w3, hs3, hp3⟩
  refine ⟨_, rfl, ?_⟩
  have hh3 := w3.heapHolds hh2
  have hpa : Apart vp N p (8 * as.length) := hp3.resolve_left fun h => by omega
  unfold Apart at hqa hpa
  have hb3 : WordsAt m3 q bs := w3.wordsAt hs2 (by omega)
  have live : ∀ {m' : MemoryState} {c n : Nat}, HeapHolds m' vp N → vp ≤ c → c + n ≤ vp + N →
      LiveHolds m' c n := fun h h1 h2 => LiveHolds.of_heapHolds (h.sub h1 h2)
  -- the shift
  have hld := load_limb hT hr3.heap hb3 (k := bs.length - 1) (by omega)
  simp only [argWord] at hld
  run_ops [r4, r5, r6, word_sub (show 1 ≤ bs.length by omega), hld]
  refine okOrFail_call [argWord bs[bs.length - 1]] (by run_ops []) (hC.clz m3 _ hn3 ht0 ht64) ?_
  intro m' rs hE; cases hE
  refine ⟨_, rfl, ?_⟩
  rw [← hsh]
  -- the shifted operands
  refine okOrFail_call [argPtr vp, argPtr q, argWord bs.length, argWord sh]
    (by run_ops [r7, r4])
    (hC.shl1 m3 vp q sh bs hr3.heap hn3 hb3 (live hh3 (Nat.le_refl _) (by omega))
      (by unfold Apart; omega) hs64) ?_
  rintro m4 rs ⟨h4, w4, d4⟩
  refine ⟨_, h4, ?_⟩
  have hh4 := w4.heapHolds hh3
  refine okOrFail_call [argPtr up, argPtr p, argWord as.length, argWord sh]
    (by run_ops [r9, r3])
    (hC.shl1 m4 up p sh as (w4.heapInv hr3.heap) (w4.nla hn3)
      (w4.wordsAt hs3 (by omega)) (live hh4 (by omega) (by omega)) (by unfold Apart; omega) hs64) ?_
  rintro m5 rs ⟨h5, w5, d5⟩
  refine ⟨_, h5, ?_⟩
  have hh5 := w5.heapHolds hh4
  obtain ⟨m6, st, w6, d6⟩ := store_limb (w5.heapInv (w4.heapInv hr3.heap)) (w := 0)
    (p := up + 8 * (as.length + 1)) (live hh5 (by omega) (by omega)) (by decide)
  simp only [argWord] at st
  run_ops [r3, r5, r6, r9, st]
  have hh6 := w6.heapHolds hh5
  -- the digits
  rw [hve] at d4
  have hl' : (v ++ [0]).length = bs.length + 1 := by rw [List.length_append, hvl]; rfl
  have hvw : WordsAt m6 vp (v ++ [0]) :=
    w6.wordsAt (w5.wordsAt d4 (by rw [hl']; omega)) (by rw [hl']; omega)
  have huw : WordsAt m6 up (shl1 as sh ++ [0]) :=
    wordsAt_join (live hh6 (by omega) (by rw [u2]; simp; omega))
      (w6.wordsAt d5 (by rw [u2]; omega)) (by rw [u2]; exact d6)
  rw [hxr] at huw
  refine okOrFail_call [argPtr up, argWord xs.length, argPtr vp, argWord v.length, argPtr qp, argPtr tp]
    (by rw [hxl, hvl]; run_ops [r9, r11, r7, r4, r10, r8])
    (hC.loop m6 up vp qp tp v r xs ⟨w6.heapInv (w5.heapInv (w4.heapInv hr3.heap)),
      w6.nla (w5.nla (w4.nla hn3)), huw, hvw, live hh6 (by omega) (by omega),
      live hh6 (by omega) (by omega), hrl, by omega, hvt, by omega, by omega,
      by omega⟩) ?_
  rintro m7 rs ⟨h7, w7, d7, e7⟩
  refine ⟨_, h7, ?_⟩
  have hw : Writes m3 m7 vp N :=
    ((((w4.widen (Nat.le_refl _) (by omega)).trans (w5.widen (by omega) (by omega))).trans
      (w6.widen (by omega) (by omega))).trans (w7.widen (by omega) (by omega)))
  obtain ⟨g1, g2⟩ := divLoop_length hrl xs
  rw [execOps_nil]
  refine .ok ?_
  simp only [Exits]
  exact dmFinC_enters hC hinv hnla (hr3.writes hw hfr hinv') (hw.nla hn3) (N := vp + N - tp)
    (vp := vp) (N₀ := N) (tp := tp) (up := up) (qp := qp) (k := as.length + 2 - bs.length) (sh := sh)
    (p := divLoop v r xs) (objAt_congr ho1 (hw.objects.trans (w3.objects.trans w2.objects))) (by omega)
    ((hw.heapHolds hh3).sub (by omega) (by omega)) (hfr.sub (by omega) (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) d7 e7 (by rw [g1, hvl])
    (by rw [g2, hxl]) hs64 (fun h => by
      rcases h.2.2 with h | h
      · have := hNb.lval_eq_zero.1 h; rw [this] at h2; simp at h2
      · omega) k3 k4
    (by run_ops [r9]) (by run_ops [r10]) (by run_ops [r8]) (by run_ops [r11]) (by run_ops [r4])
    (by run_ops []) (by run_ops []) (by run_ops [r6]) (by run_ops [r7])

end Blocks

/-! ## The entry points -/

/-- `lean_nat_big_div`, `lean_nat_big_mod`: a new number, or the first argument with one more in its count. -/
def FnA2 (f : Ext) (op : Nat → Nat → Nat) : Prop :=
  ∀ (m : MemoryState) (x y a b : Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    NatObj cntRep m x a → NatObj cntRep m y b → HasCount m x →
    OkOrFail (f #[argPtr x, argPtr y] m) (RetA x m (op a b))

/-- `FnA2` with the case of the result. Only the remainder (`w = false`) needs the count of its argument. -/
def FnM2 (f : Ext) (w : Bool) : Prop :=
  ∀ (m : MemoryState) (x y : Nat) (as bs : List Nat), HeapInv m → NLA m → x < 2 ^ 64 → y < 2 ^ 64 →
    ViewC m x as → ViewC m y bs → (w = false → HasCount m x) → OkOrFail (f #[argPtr x, argPtr y] m) (RetM x m w as bs)

theorem FnM2.fnA2 {f : Ext} {w : Bool} (h : FnM2 f w) : FnA2 f (dmOp w) := by
  intro m a b va vb hinv hnla ha hb hoa hob hcn
  obtain ⟨as, hva, rfl⟩ := natObj_viewC hoa
  obtain ⟨bs, hvb, rfl⟩ := natObj_viewC hob
  exact (h m a b as bs hinv hnla ha hb hva hvb fun _ => hcn).mono fun _ h => h.retA

/-- **Quotient and remainder on all numbers**, with the case of the result. -/
theorem divModFnC_case {sg sg32 : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hC : DivCallsC call) (name : String) (w : Bool)
    (F : Nat) : FnM2 (runFuncCFG T call F (divModFnC name w)) w := by
  intro m a b as bs hinv hnla ha hb hva hvb hcn
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hbs := hvb.size
  have hbp := hvb.length_pos
  refine Safe.func (b := dmEntry) (rest := (divModFnC name w).blocks.tail) rfl rfl
    (P := RetM a m w as bs) ?_ F
  have b1 : blockOf (divModFnC name w).blocks "one" = some dmOne := by cases w <;> rfl
  have b2 : blockOf (divModFnC name w).blocks "many" = some dmMany := by cases w <;> rfl
  have b3 : blockOf (divModFnC name w).blocks "size" = some dmSize := by cases w <;> rfl
  have b4 : blockOf (divModFnC name w).blocks "long" = some dmLong := by cases w <;> rfl
  have b5 : blockOf (divModFnC name w).blocks "oom" = some oomB := by cases w <;> rfl
  refine Safe.step ?_
  simp only [dmEntry]
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.mul.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.mul.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  · -- one limb
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv := (limbs_cons.mp hvb.limbs).1
    simp only [Enters, b1, dmOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr b] (by run_ops [])
      (hC.mul.low _ b [v] hinv' hnla.depth_succ hb hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · exact dmSmallC_enters hT32 hC.mul.limb.alloc hinv hnla ha hva hcn (.inl (by rw [lval_singleton]; exact h0))
        (.inl (by rw [lval_singleton]; exact h0))
        (by run_ops [])
    · exact dmShortC_enters hC hinv hnla ha hva (by omega) hv (by run_ops []) (by run_ops [])
        (by run_ops []) (by run_ops [])
  · -- two limbs or more
    simp only [Enters, b2, dmMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
    refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h2 => ?_,
      fun h2 => ?_⟩
    · exact dmSmallC_enters hT32 hC.mul.limb.alloc hinv hnla ha hva hcn
        (.inr (lval_lt_of_length_lt hva.limbs (hvb.norm (by omega)) h2)) (.inr h2) (by run_ops [])
    simp only [Enters, b3, dmSize]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 58 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 58, inferInstance, by run_ops [argBit], fun h3 => ?_,
      fun _ => oom_enters hC.mul.limb.alloc b5 hinv' hnla.depth_succ⟩
    simp only [Enters, b4, dmLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_sub (show bs.length ≤ as.length + 2 by omega)]
    refine okOrFail_call [argWord (8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
        (as.length + 2 - bs.length)))] (by run_ops []) (by
      rw [hC.mul.limb.alloc]
      exact alloc_ruleC (Own.refl hinv') hnla.depth_succ
        (n := 8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
          (as.length + 2 - bs.length))) (by omega)) ?_
    rintro m1 rs ⟨hr1, hn1, -, vp, rfl, -, hvp, hlt, ho1, -, hfr⟩
    refine ⟨_, rfl, ?_⟩
    run_ops []
    refine .ok ?_
    simp only [Exits]
    exact dmRunC_enters hT hC hinv hnla ha hb hva hvb (by omega) (by omega) h3 hr1 hn1 ho1 hfr hvp
      rfl rfl rfl (by omega) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops [])

/-- **Quotient and remainder on all numbers.** -/
theorem divModFnC_all {sg sg32 : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    (hC : DivCallsC call) (name : String) (w : Bool)
    (F : Nat) : FnA2 (runFuncCFG T call F (divModFnC name w)) (dmOp w) := (divModFnC_case hT hT32 hC name w F).fnA2

end PureVeir.Proof.Mpn.Cnt
