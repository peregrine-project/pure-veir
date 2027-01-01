module

public import PureVeir.Proof.RcRet.Rules
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The functions on arrays of words return

Restated from `Mpn/Scan.lean`, `Mpn/Cmp.lean`, `Mpn/Fill.lean` and `Mpn/DivWord.lean` for runs that return. These
functions allocate nothing. The scripts are those of the originals.

`WordCalls lim call`: the kernels return in memories with `nextBase ≤ lim`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

export PureVeir.Proof.Mpn (WordsAt)

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Kernels -/

/-- A kernel `(rp, ap, bp, n)` returns the words and the carry of `K`. -/
def LinRun (lim : Nat) (K : List Nat → List Nat → List Nat × Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, m.nextBase ≤ lim → LinearPre m rp ap bp as bs n →
    OkOrFail (f (args3 rp ap bp n) m) fun r => r.2 = #[argWord (K as bs).2] ∧
      Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (K as bs).1

/-- `mpn_mul_basecase_rt` returns. -/
def MulRun (lim : Nat) (f : Ext) : Prop :=
  ∀ m rp up vp us vs, m.nextBase ≤ lim → MulPre m rp up vp us vs →
    OkOrFail (f (mulArgs rp up vp us.length vs.length) m) fun r => ∃ rv, r.2 = #[rv] ∧
      Writes m r.1 rp (8 * (us.length + vs.length + 1)) ∧ WordsAt r.1 rp (kMul us vs)

/-- `mpn_shift_rt` returns. -/
def ShiftRun (lim : Nat) (f : Ext) : Prop :=
  ∀ m rp up us sh lo, m.nextBase ≤ lim → ShiftPre m rp up us sh lo →
    OkOrFail (f (shiftArgs rp up us.length sh) m) fun r => ∃ rv, r.2 = #[rv] ∧
      Writes m r.1 rp (8 * (us.length + 1)) ∧ WordsAt r.1 rp (kShl us sh lo)

/-- A kernel `(rp, ap, bp, n)` that works word by word returns. -/
def BitRun (lim : Nat) (op : Nat → Nat → Nat) (f : Ext) : Prop :=
  ∀ m rp ap bp as bs n, m.nextBase ≤ lim → LinearPre m rp ap bp as bs n →
    OkOrFail (f (args3 rp ap bp n) m) fun r => ∃ rv, r.2 = #[rv] ∧
      Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (List.zipWith op as bs)

/-- The specification of the loop, for a function `f` of `(rp, sp, n, c)`. -/
def ScanSpec (g : Nat → Nat → Nat × Nat) (P : Nat → Prop) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp sp n c : Nat) (xs : List Nat), HeapInv m → NLA m → xs.length = n →
    WordsAt m sp xs → LiveHolds m rp (8 * n) → BelowOrPast rp sp n → P c →
    OkOrFail (f #[argPtr rp, argPtr sp, argWord n, argWord c] m) fun r =>
      r.2 = #[argWord (scan g xs c).2] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (scan g xs c).1

/-- The invariant of the loop: `k` words are left. -/
structure ScanInv (g : Nat → Nat → Nat × Nat) (P : Nat → Prop) (m₀ : MemoryState)
    (rp sp n c : Nat) (xs : List Nat) (k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rrp : regs "rp" = some (argPtr rp)
  rsp : regs "sp" = some (argPtr sp)
  rn : regs "n" = some (argWord n)
  le : k ≤ n
  ri : regs "i" = some (argWord (n - k))
  rcy : regs "cy" = some (argWord (scan g (xs.take (n - k)) c).2)
  carry : P (scan g (xs.take (n - k)) c).2
  filled : Filled m₀ m rp n (scan g (xs.take (n - k)) c).1

/-- **The specification of the loop, for every number of words.** -/
theorem scan_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {step : List MOp} {P : Nat → Prop} {g : Nat → Nat → Nat × Nat}
    (hstep : StepOps T call step P g)
    (hP : ∀ x c, x < 2 ^ 64 → P c → (g x c).1 < 2 ^ 64 ∧ P (g x c).2) (name : String) (F : Nat) :
    ScanSpec g P (runFuncCFG T call F (scanFn name step)) := by
  intro m rp sp n c xs hinv hnla hl hs hr ho hc
  have hn : n < 2 ^ 61 := by have := hs.1.lt; omega
  refine Safe.func (b := scanEntry) (rest := [scanHead, scanBody step, scanDone]) rfl rfl
    (P := fun r => r.2 = #[argWord (scan g xs c).2] ∧ Writes m r.1 rp (8 * n) ∧
      WordsAt r.1 rp (scan g xs c).1) ?_ F
  have hb1 : blockOf (scanFn name step).blocks "head" = some scanHead := rfl
  have hb2 : blockOf (scanFn name step).blocks "body" = some (scanBody step) := rfl
  have hb3 : blockOf (scanFn name step).blocks "done" = some scanDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := (scanFn name step).blocks)
    (Q := fun r => #[r.1] = #[argWord (scan g xs c).2] ∧ Writes m (r.2.popFrame m.depth) rp (8 * n) ∧
      WordsAt (r.2.popFrame m.depth) rp (scan g xs c).1)
    (ops := scanHead.ops.toList) (term := scanHead.term)
    (I := ScanInv g P (enter m) rp sp n c xs) ?_ ?_
  · -- the entry
    refine Safe.step ?_
    simp only [scanEntry]
    run_ops [bindArgs]
    refine .ok ?_
    simp only [Exits, Enters, hb1, scanHead]
    run_ops [Option.map_some]
    refine hloop n _ _ ⟨?_, ?_, ?_, Nat.le_refl _, ?_, ?_, ?_, ?_⟩
    all_goals simp only [Nat.sub_self, List.take_zero, scan]
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · exact hc
    · exact Filled.start hr
  · -- the end
    intro regs m' h
    refine Safe.step ?_
    have h1 := h.ri
    have h2 := h.rcy
    have h3 := h.filled
    rw [Nat.sub_zero] at h1 h2 h3
    rw [← hl, List.take_length] at h2 h3
    simp only [scanHead]
    run_ops [h1, h.rn, word_eq (show n < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n = n, inferInstance, ?_, fun _ => ?_, fun h => absurd rfl h⟩
    · simp [Regs.set, argBit]
    · simp only [Enters, hb3, scanDone]
      run_ops []
      refine Safe.step (.ok ⟨argWord (scan g xs c).2, ?_, rfl, ?_, ?_⟩)
      · run_ops [h2]
      · have := h3.writes
        rw [scan_length, hl] at this
        exact writes_return hnla this
      · exact h3.words.popFrame hnla h3.writes
  · -- one word
    intro k ih regs m' h
    refine Safe.step ?_
    have hle := h.le
    have hi : n - (k + 1) < n := by omega
    have hsl := scan_length g (xs.take (n - (k + 1))) c
    rw [List.length_take, Nat.min_eq_left (by omega)] at hsl
    simp only [scanHead]
    run_ops [h.ri, h.rn, word_eq (show n - (k + 1) < 2 ^ 64 by omega) (show n < 2 ^ 64 by omega)]
    refine .ok ⟨n - (k + 1) = n, inferInstance, ?_, fun h => absurd h (by omega), fun _ => ?_⟩
    · simp [Regs.set, argBit]
    simp only [Enters, hb2]
    run_ops [scanBody]
    refine Safe.step ?_
    -- the word read
    have hsrc := h.filled.source hs.enter hl ho
    rw [hsl] at hsrc
    have hx : xs[n - (k + 1)] < 2 ^ 64 := hs.2.1 _ (List.getElem_mem (by omega))
    have hld := load_limb hT (h.filled.writes.heapInv (heapInv_depth hinv _)) hsrc (k := 0)
      (by rw [List.length_drop]; omega)
    simp only [Nat.mul_zero, Nat.add_zero, List.getElem_drop] at hld
    rw [execOps_append]
    run_ops [scanPre, h.rsp, h.ri, hld]
    -- the step
    rw [execOps_append]
    generalize hR : Regs.set (Regs.set _ "q" _) "x" _ = R
    have q1 : R "x" = some (argWord xs[n - (k + 1)]) := by rw [← hR]; rfl
    have q2 : R "cy" = some (argWord (scan g (xs.take (n - (k + 1))) c).2) := by
      rw [← hR]; exact h.rcy
    have q3 : R "rp" = some (argPtr rp) := by rw [← hR]; exact h.rrp
    have q4 : R "sp" = some (argPtr sp) := by rw [← hR]; exact h.rsp
    have q5 : R "n" = some (argWord n) := by rw [← hR]; exact h.rn
    have q6 : R "i" = some (argWord (n - (k + 1))) := by rw [← hR]; exact h.ri
    have q7 : R "o" = some (argWord (8 * (n - (k + 1)))) := by rw [← hR]; rfl
    clear hR
    obtain ⟨regs', e1, e2, e3, e4⟩ := hstep R m' _ _ q1 q2 hx h.carry
    rw [e1, Interp.bind_ok]
    obtain ⟨hw1, hw2⟩ := hP _ _ hx h.carry
    -- the store
    obtain ⟨m1, hst, hf⟩ := h.filled.snoc (heapInv_depth hinv _) (by rw [hsl]; exact hi) hw1
    rw [hsl] at hst
    have r1 := (e4 "rp" (by simp)).trans q3
    have r2 := (e4 "o" (by simp)).trans q7
    have r3 := (e4 "i" (by simp)).trans q6
    simp only [argWord] at hst
    run_ops [scanPost, r1, r2, r3, e2, hst]
    refine .ok ?_
    simp only [Exits, Enters, hb1]
    run_ops [e3, scanHead, Option.map_some]
    have htk : xs.take (n - k) = xs.take (n - (k + 1)) ++ [xs[n - (k + 1)]] := by
      rw [show n - k = n - (k + 1) + 1 by omega, List.take_succ_eq_append_getElem (by omega)]
    have hsn := scan_snoc g xs[n - (k + 1)] (xs.take (n - (k + 1))) c
    rw [← htk] at hsn
    refine ih _ _ ⟨?_, ?_, ?_, by omega, ?_, ?_, ?_, ?_⟩
    · run_ops [r1]
    · run_ops [(e4 "sp" (by simp)).trans q4]
    · run_ops [(e4 "n" (by simp)).trans q5]
    · run_ops []; rw [show n - k = n - (k + 1) + 1 by omega]
    · rw [hsn]; run_ops []
    · rw [hsn]; exact hw2
    · rw [hsn]; exact hf

/-- **Carry propagation**, for every number of words. -/
theorem incrFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : ScanSpec incrStep (· ≤ 1) (runFuncCFG T call F incrFn) :=
  scan_spec hT incr_stepOps (fun x c hx hc =>
    ⟨Nat.mod_lt _ (by decide), by simp only [incrStep]; omega⟩) _ F

/-- **Borrow propagation**, for every number of words. -/
theorem decrFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (F : Nat) : ScanSpec decrStep (· ≤ 1) (runFuncCFG T call F decrFn) :=
  scan_spec hT decr_stepOps (fun x c hx hc =>
    ⟨Nat.mod_lt _ (by decide), by simp only [decrStep]; split <;> omega⟩) _ F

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

/-- `pg_limbs_incr(rp, sp, n, 0)` copies `n` words. -/
theorem copy_rule {f : Ext} (h : ScanSpec incrStep (· ≤ 1) f) {m : MemoryState} {rp sp n : Nat}
    {xs : List Nat} (hinv : HeapInv m) (hn : NLA m) (hl : xs.length = n) (hs : WordsAt m sp xs)
    (hr : LiveHolds m rp (8 * n)) (ho : BelowOrPast rp sp n) :
    OkOrFail (f #[argPtr rp, argPtr sp, argWord n, argWord 0] m) fun r =>
      r.2 = #[argWord 0] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp xs := by
  have := h m rp sp n 0 xs hinv hn hl hs hr ho (by decide)
  rw [scan_incr, incr_zero hs.2.1] at this
  exact this


def ZeroSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp n : Nat), HeapInv m → NLA m → LiveHolds m rp (8 * n) →
    OkOrFail (f #[argPtr rp, argWord n] m) fun r =>
      r.2 = #[argWord n] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (List.replicate n 0)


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


def Div2Spec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (hi lo d : Nat), NLA m → hi < d → lo < 2 ^ 64 → d < 2 ^ 64 →
    OkOrFail (f #[argWord hi, argWord lo, argWord d] m) fun r =>
      r = (m, #[argWord ((lo + 2 ^ 64 * hi) / d)])

theorem div2Fn_spec (F : Nat) : Div2Spec (runFuncCFG T call F div2Fn) := by
  intro m hi lo d hnla hh hl hd
  refine Safe.func (b := div2Entry) (rest := []) rfl rfl
    (P := fun r => r = (m, #[argWord ((lo + 2 ^ 64 * hi) / d)])) ?_ F
  refine Safe.step ?_
  simp only [div2Entry]
  run_ops [Nat.reduceLT, wide_zext (show hi < 2 ^ 64 by omega), wide_zext hl, wide_zext hd, wide_shl,
    wide_add, wide_ub (show 0 < d by omega) hd, Bool.false_eq_true,
    wide_udiv (show lo + 2 ^ 64 * hi < 2 ^ 128 by omega) (show 0 < d by omega) hd, wide_trunc]
  exact .ok ⟨argWord ((lo + 2 ^ 64 * hi) / d), by run_ops [], return_self hnla _⟩


def ClzSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (v : Nat), NLA m → 0 < v → v < 2 ^ 64 →
    OkOrFail (f #[argWord v] m) fun r => r = (m, #[argWord (63 - v.log2)])


theorem clzFn_spec (F : Nat) : ClzSpec (runFuncCFG T call F clzFn) := by
  intro m v hnla h0 h64
  refine Safe.func (b := clzEntry) (rest := [clzHead, clzBody, clzDone]) rfl rfl
    (P := fun r => r = (m, #[argWord (63 - v.log2)])) ?_ F
  have b1 : blockOf clzFn.blocks "head" = some clzHead := rfl
  have b2 : blockOf clzFn.blocks "body" = some clzBody := rfl
  have b3 : blockOf clzFn.blocks "done" = some clzDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := clzFn.blocks)
    (Q := fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (63 - v.log2)]))
    (ops := clzHead.ops.toList) (term := clzHead.term)
    (I := fun k regs m' => m' = enter m ∧ k ≤ 63 - v.log2 ∧
      regs "x" = some (argWord (v * 2 ^ (63 - v.log2 - k))) ∧
      regs "s" = some (argWord (63 - v.log2 - k))) ?_ ?_
  · refine Safe.step ?_
    simp only [clzEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, clzHead]
    run_ops [Option.map_some]
    refine hloop (63 - v.log2) _ _ ⟨rfl, Nat.le_refl _, ?_, ?_⟩
    · rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]; run_ops []
    · rw [Nat.sub_self]; run_ops []
  · rintro regs m' ⟨rfl, hk, r1, r2⟩
    obtain ⟨h1, h2⟩ := clz_value h0 h64 hk
    simp only [Nat.sub_zero] at h1 h2 r1 r2
    refine Safe.step ?_
    simp only [clzHead]
    run_ops [r1, word_ult h1 (show 2 ^ 63 < 2 ^ 64 by decide)]
    refine .ok ⟨v * 2 ^ (63 - v.log2) < 2 ^ 63, inferInstance, by run_ops [argBit],
      fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b3, clzDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord (63 - v.log2), by run_ops [r2], return_self hnla _⟩)
  · rintro k ih regs m' ⟨rfl, hk, r1, r2⟩
    obtain ⟨h1, -⟩ := clz_value h0 h64 hk
    have h3 : v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 63 :=
      Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have e : v * 2 ^ (63 - v.log2 - k) =
        v * 2 ^ (63 - v.log2 - (k + 1)) + v * 2 ^ (63 - v.log2 - (k + 1)) := by
      rw [show 63 - v.log2 - k = 63 - v.log2 - (k + 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    refine Safe.step ?_
    simp only [clzHead]
    run_ops [r1, word_ult (show v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 64 by omega)
      (show 2 ^ 63 < 2 ^ 64 by decide)]
    refine .ok ⟨v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 63, inferInstance, by run_ops [argBit],
      fun _ => ?_, fun h => absurd h3 h⟩
    simp only [Enters, b2, clzBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, r2]
    refine .ok ?_
    simp only [Exits, Enters, b1, clzHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨rfl, by omega, ?_, ?_⟩
    · rw [e]; run_ops []
    · rw [show 63 - v.log2 - k = 63 - v.log2 - (k + 1) + 1 by omega]; run_ops []


def DivWordSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (qp ap v : Nat) (as : List Nat), HeapInv m → NLA m → WordsAt m ap as →
    LiveHolds m qp (8 * as.length) → Apart qp (8 * as.length) ap (8 * as.length) → 0 < v →
    v < 2 ^ 64 →
    OkOrFail (f #[argPtr qp, argPtr ap, argWord as.length, argWord v] m) fun r =>
      r.2 = #[argWord (divShort v as).2] ∧ Writes m r.1 qp (8 * as.length) ∧
        WordsAt r.1 qp (divShort v as).1

/-- The invariant at the head: `k` limbs are left. -/
structure DivWordInv (m₀ : MemoryState) (qp ap v : Nat) (as : List Nat) (k : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  rq : regs "qp" = some (argPtr qp)
  ra : regs "ap" = some (argPtr ap)
  rv : regs "v" = some (argWord v)
  rz : regs "z" = some (argWord 0)
  rk : regs "k" = some (argWord k)
  rr : regs "r" = some (argWord (divShort v (as.drop k)).2)
  le : k ≤ as.length
  writes : Writes m₀ m qp (8 * as.length)
  words : WordsAt m (qp + 8 * k) (divShort v (as.drop k)).1

/-- **Division by one limb, for every number of limbs.** -/
theorem divWordFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hD : Div2Spec (call (sym "pg_div2"))) (F : Nat) :
    DivWordSpec (runFuncCFG T call F divWordFn) := by
  intro m qp ap v as hinv hnla ha hq hap h0 hv
  have hn : as.length < 2 ^ 61 := by have := ha.1.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hq' : LiveHolds (enter m) qp (8 * as.length) := hq
  refine Safe.func (b := dwEntry) (rest := [dwHead, dwBody, dwDone]) rfl rfl
    (P := fun r => r.2 = #[argWord (divShort v as).2] ∧ Writes m r.1 qp (8 * as.length) ∧
        WordsAt r.1 qp (divShort v as).1) ?_ F
  have b1 : blockOf divWordFn.blocks "head" = some dwHead := rfl
  have b2 : blockOf divWordFn.blocks "body" = some dwBody := rfl
  have b3 : blockOf divWordFn.blocks "done" = some dwDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := divWordFn.blocks)
    (Q := fun r => #[r.1] = #[argWord (divShort v as).2] ∧
      Writes m (r.2.popFrame m.depth) qp (8 * as.length) ∧
      WordsAt (r.2.popFrame m.depth) qp (divShort v as).1)
    (ops := dwHead.ops.toList) (term := dwHead.term) (I := DivWordInv (enter m) qp ap v as) ?_ ?_
  · refine Safe.step ?_
    simp only [dwEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, dwHead]
    run_ops [Option.map_some]
    refine hloop as.length _ _ ⟨by run_ops [], by run_ops [], by run_ops [], by run_ops [],
      by run_ops [], ?_, Nat.le_refl _, Writes.refl _ _ _, ?_⟩
    · rw [List.drop_length]; run_ops [divShort]
    · rw [List.drop_length]
      exact ⟨hq'.sub (by omega) (by simp [divShort]), Limbs.nil, fun k hk => absurd hk (by simp [divShort])⟩
  · intro regs m' h
    have h1 := h.rr
    have h2 := h.words
    rw [List.drop_zero] at h1 h2
    refine Safe.step ?_
    simp only [dwHead]
    run_ops [h.rk, h.rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b3, dwDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord (divShort v as).2, by run_ops [h1], rfl,
      writes_return hnla h.writes, h2.popFrame hnla h.writes⟩)
  · intro k ih regs m' h
    have hk : k < as.length := h.le
    have hx := ha.2.1 _ (List.getElem_mem hk)
    have hd : as.drop k = as[k] :: as.drop (k + 1) := List.drop_eq_getElem_cons hk
    have hr := (divShort_spec hv h0 (ha.2.1.drop (k + 1))).2.1
    have hlen : (divShort v (as.drop (k + 1))).1.length = as.length - (k + 1) := by
      rw [divShort_length, List.length_drop]
    have hm : HeapInv m' := h.writes.heapInv hinv'
    have hs : WordsAt m' ap as := h.writes.wordsAt ha.enter (by unfold Apart at hap; omega)
    refine Safe.step ?_
    simp only [dwHead]
    run_ops [h.rk, h.rz, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, dwBody]
    run_ops [bindInto]
    refine Safe.step ?_
    have hld := load_limb hT hm hs hk
    simp only [argWord] at hld
    run_ops [h.rk, h.ra, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld]
    refine okOrFail_call [argWord (divShort v (as.drop (k + 1))).2, argWord as[k], argWord v]
      (by run_ops [h.rr, h.rv]) (hD m' _ _ _ (h.writes.nla hnla.depth_succ) hr hx hv) ?_
    intro m1 rs h1; cases h1
    refine ⟨_, rfl, ?_⟩
    have hstep : divShort v (as.drop k) =
        ((as[k] + 2 ^ 64 * (divShort v (as.drop (k + 1))).2) / v :: (divShort v (as.drop (k + 1))).1,
          (as[k] + 2 ^ 64 * (divShort v (as.drop (k + 1))).2) % v) := by rw [hd, divShort]
    have hwds := h.words
    generalize divShort v (as.drop (k + 1)) = p at *
    have hqw : (as[k] + 2 ^ 64 * p.2) / v < 2 ^ 64 := by
      refine Nat.div_lt_of_lt_mul ?_
      have : 2 ^ 64 * (p.2 + 1) ≤ 2 ^ 64 * v := Nat.mul_le_mul_left _ hr
      rw [Nat.mul_comm v]; omega
    have hroom : LiveHolds m' (qp + 8 * k) (8 * (as.length - k)) :=
      h.writes.live (hq'.sub (by omega) (by omega))
    obtain ⟨m1, hst, hw, hwd⟩ := store_limb hm (hroom.sub (Nat.le_refl _) (by omega)) hqw
    simp only [argWord] at hst
    run_ops [h.rq, h.rv, hst, word_rem h0]
    refine .ok ?_
    simp only [Exits, Enters, b1, dwHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨by run_ops [h.rq], by run_ops [h.ra], by run_ops [h.rv], by run_ops [h.rz],
      by run_ops [], ?_, by omega, h.writes.trans (hw.widen (by omega) (by omega)), ?_⟩
    · rw [hstep]; run_ops []
    · rw [hstep]
      refine wordsAt_join (xs := [_]) ?_ hwd ?_
      · rw [hlen, List.length_singleton]
        exact hw.live (hroom.sub (Nat.le_refl _) (by omega))
      · rw [List.length_singleton, show qp + 8 * k + 8 * 1 = qp + 8 * (k + 1) by omega]
        exact hw.wordsAt hwds (by omega)

end PureVeir.Proof.RcRet
