module

public import PureVeir.Proof.Mpn.Kara
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `pg_mul_long` meets its contract

The loop over the pieces of the longer operand: after `j` words the result array has the value `(u mod 2^(64j)) * v`
(`long_add`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- **One piece of `k` words is added at the word `j`.** -/
theorem long_add {m m' : MemoryState} {rp j k i n N u v : Nat} (hN : N = j + ((k + n) + i)) (hv : v < 2 ^ (64 * n))
    (hR : WordsAt m rp (toWords N (u % 2 ^ (64 * j) * v))) (W : Writes m m' (rp + 8 * j) (8 * (k + n)))
    (D : WordsAt m' (rp + 8 * j) (toWords (k + n)
      (u % 2 ^ (64 * j) * v / 2 ^ (64 * j) + u / 2 ^ (64 * j) % 2 ^ (64 * k) * v))) :
    WordsAt m' rp (toWords N (u % 2 ^ (64 * (j + k)) * v)) := by
  subst hN
  have hfit := long_fit (j := j) (k := k) (u := u) hv
  have D2 := wv_low (wv_split hR).2 W D hfit
  rw [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hfit), Nat.mul_zero, Nat.add_zero] at D2
  have D3 := wv_high hR (W.widen (Nat.le_refl _) (by omega)) D2
  rwa [add_high, long_step] at D3

/-- What `pg_mul_long` returns. -/
def LongPost (m : MemoryState) (rp tp un vn u v : Nat) (r : MemoryState × Array RuntimeValue) : Prop :=
  r.2 = #[argWord un] ∧ WritesD m r.1 rp (8 * (un + vn + 1)) tp (8 * (10 * vn + 3)) ∧
    WordsAt r.1 rp (toWords (un + vn + 1) (u * v))

/-- The registers that the loop keeps. -/
structure LongRegs (vp tp un vn t pp : Nat) (regs : Regs) : Prop where
  run : regs "un" = some (argWord un)
  rvp : regs "vp" = some (argPtr vp)
  rvn : regs "vn" = some (argWord vn)
  rtp : regs "tp" = some (argPtr tp)
  r8 : regs "c8" = some (argWord 8)
  r1 : regs "c1" = some (argWord 1)
  rz : regs "z" = some (argWord 0)
  rv2 : regs "v2" = some (argWord (vn + vn))
  rwn : regs "wn" = some (argWord (vn + vn + 3))
  rov : regs "ov" = some (argWord (8 * vn))
  rt : regs "t" = some (argPtr t)
  rpp : regs "pp" = some (argPtr pp)

/-- The invariant at the head: the words below `j` are multiplied, `k` words and `q` whole pieces are left. -/
structure LongInv (m₀ : MemoryState) (rp up vp tp un vn t pp u v q : Nat) (regs : Regs) (m : MemoryState) : Prop where
  keep : LongRegs vp tp un vn t pp regs
  st : ∃ j k, j + k = un ∧ k / vn = q ∧ regs "r" = some (argPtr (rp + 8 * j)) ∧
    regs "x" = some (argPtr (up + 8 * j)) ∧ regs "k" = some (argWord k) ∧
    WordsAt m rp (toWords (un + vn + 1) (u % 2 ^ (64 * j) * v))
  writes : WritesD m₀ m rp (8 * (un + vn + 1)) tp (8 * (10 * vn + 3))

/-- **`pg_mul_long`.** -/
theorem mulLongFn_spec {cut : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hC : KaraCalls call)
    (hK : KaraSpec (call (sym karaName))) (F : Nat) : MulLongSpec cut (runFuncCFG T call F (mulLongFn cut)) := by
  intro m rp up vp tp un vn u v hinv hnla hcv hvu hu hv wu wv wr ht a1 a2 a3 a4 a5
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' := hnla.depth_succ
  have hvn : 80 * vn < 2 ^ 64 := by have := ht.lt; omega
  have hun : 8 * (un + vn + 1) < 2 ^ 64 := by have := wr.1.lt; rw [toWords_length] at this; omega
  have wu : WordsAt (enter m) up (toWords un u) := wu
  have wv : WordsAt (enter m) vp (toWords vn v) := wv
  have wr : WordsAt (enter m) rp (toWords (un + vn + 1) 0) := wr
  have ht : LiveHolds (enter m) tp (8 * (10 * vn + 3)) := ht
  unfold Apart at a1 a2 a3 a4 a5
  refine Safe.func (b := mgEntry) (rest := (mulLongFn cut).blocks.tail) rfl rfl
    (P := LongPost m rp tp un vn u v) ?_ F
  have b1 : blockOf (mulLongFn cut).blocks "head" = some mgHead := rfl
  have b2 : blockOf (mulLongFn cut).blocks "piece" = some mgPiece := rfl
  have b3 : blockOf (mulLongFn cut).blocks "last" = some (mgLast cut) := rfl
  have b4 : blockOf (mulLongFn cut).blocks "small" = some mgSmall := rfl
  have b5 : blockOf (mulLongFn cut).blocks "pad" = some mgPad := rfl
  have b6 : blockOf (mulLongFn cut).blocks "fin" = some mgFin := rfl
  obtain ⟨t, ht'⟩ : ∃ t, tp + 8 * (vn + vn + 3) = t := ⟨_, rfl⟩
  obtain ⟨pp, hpp⟩ : ∃ pp, t + 7 * (8 * vn) = pp := ⟨_, rfl⟩
  have hloop := Safe.loop (T := T) (call := call) (bs := (mulLongFn cut).blocks)
    (Q := fun r => LongPost m rp tp un vn u v (r.2.popFrame m.depth, #[r.1]))
    (ops := mgHead.ops.toList) (term := mgHead.term)
    (I := LongInv (enter m) rp up vp tp un vn t pp u v) ?_ ?_
  · refine Safe.step ?_
    simp only [mgEntry]
    run_ops [ht', hpp]
    refine .ok ?_
    simp only [Exits, Enters, b1, mgHead]
    run_ops [Option.map_some]
    refine hloop (un / vn) _ _ ⟨⟨by run_ops [], by run_ops [], by run_ops [], by run_ops [], by run_ops [],
      by run_ops [], by run_ops [], by run_ops [], by run_ops [], by run_ops [], by run_ops [], by run_ops []⟩,
      ⟨0, un, by omega, rfl, by run_ops [Nat.mul_zero, Nat.add_zero], by run_ops [Nat.mul_zero, Nat.add_zero],
        by run_ops [], ?_⟩, ⟨rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl⟩⟩
    rw [Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_mul]; exact wr
  · -- the last piece
    intro regs m' h
    obtain ⟨j, k, hjk, hq, rr, rx, rk, R⟩ := h.st
    have g := h.keep
    have H := h.writes
    have hkv : k < vn := (Nat.div_eq_zero_iff.mp hq).resolve_left (by omega)
    have X := wu
    rw [← hjk] at X
    have X := (wv_split X).2
    have hX : u / 2 ^ (64 * j) < 2 ^ (64 * k) := by
      refine Nat.div_lt_of_lt_mul ?_
      rwa [← Nat.pow_add, ← Nat.mul_add, hjk]
    refine Safe.step ?_
    simp only [mgHead]
    run_ops [rk, g.rvn, word_ult (show k < 2 ^ 64 by omega) (show vn < 2 ^ 64 by omega)]
    refine .ok ⟨k < vn, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd hkv h⟩
    -- the addition
    have hfin : ∀ (R' : Regs) (m2 : MemoryState), R' "r" = some (argPtr (rp + 8 * j)) → R' "tp" = some (argPtr tp) →
        R' "s" = some (argWord (k + vn)) → R' "un" = some (argWord un) → WritesD m' m2 rp 0 tp (8 * (10 * vn + 3)) →
        WordsAt m2 tp (toWords (k + vn) (u / 2 ^ (64 * j) * v)) →
        Enters T call (mulLongFn cut).blocks (fun r => LongPost m rp tp un vn u v (r.2.popFrame m.depth, #[r.1]))
          R' m2 "fin" [] := by
      intro R' m2 r1 r2 r3 r4 W D
      have H2 := H.trans (W.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      have R2 := W.wordsAt R (by unfold Apart; simp only [toWords_length]; omega)
        (by unfold Apart; simp only [toWords_length]; omega)
      have R2a := R2
      rw [show un + vn + 1 = j + ((k + vn) + 1) by omega] at R2a
      have R2a := (wv_split (wv_split R2a).2).1
      simp only [Enters, b6, mgFin]
      run_ops [bindInto]
      refine Safe.step ?_
      refine okOrFail_call [argPtr (rp + 8 * j), argPtr (rp + 8 * j), argPtr tp, argWord (k + vn)]
        (by run_ops [r1, r2, r3])
        (hC.add m2 _ _ tp _ _ (k + vn) ⟨H2.heapInv hinv', toWords_length _ _, toWords_length _ _, R2a, D,
          by simpa using R2a.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
      rintro m3 rs ⟨e3, W3, D3⟩
      refine ⟨_, e3, ?_⟩
      rw [kAdd_fst, ← Nat.mod_eq_of_lt hX] at D3
      have H3 := H2.trans (.fst W3 (by omega) (by omega))
      have D4 := long_add (i := 1) (by omega) hv R2 W3 D3
      rw [hjk, Nat.mod_eq_of_lt hu] at D4
      rw [execOps_nil]
      exact .ok ⟨argWord un, by run_ops [r4], rfl, (H3.return hnla).1, (H3.return hnla).2 D4⟩
    simp only [Enters, b3, mgLast]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [rk, g.rvn, word_ult (show k < 2 ^ 64 by omega) (show cut < 2 ^ 64 by omega)]
    refine .ok ⟨k < cut, inferInstance, by run_ops [argBit], fun _ => ?_, fun hge => ?_⟩
    · -- the kernel
      simp only [Enters, b4, mgSmall]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [g.r1]
      refine okOrFail_call [argPtr tp, argWord (k + vn + 1)] (by run_ops [g.rtp])
        (hC.zero m' tp _ (H.heapInv hinv') (H.nla hnla') (H.live (ht.sub (Nat.le_refl _) (by omega)))) ?_
      rintro m1 rs ⟨e1, W1, Z⟩
      refine ⟨_, e1, ?_⟩
      have W1' : Writes m' m1 tp (8 * (k + vn + 1)) := W1
      have K1 : WritesD m' m1 rp 0 tp (8 * (10 * vn + 3)) := .snd W1' (Nat.le_refl _) (by omega)
      have H1 := H.trans (K1.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      refine okOrFail_call [argPtr tp, argPtr (up + 8 * j), argPtr vp, argWord k, argWord vn]
        (by run_ops [g.rtp, rx, g.rvp, rk, g.rvn]) (by
        have := hC.mul m1 tp (up + 8 * j) vp (toWords k (u / 2 ^ (64 * j))) (toWords vn v) ⟨H1.heapInv hinv',
          H1.wordsAt X (by unfold Apart; simp only [toWords_length]; omega)
            (by unfold Apart; simp only [toWords_length]; omega),
          H1.wordsAt wv (by unfold Apart; simp only [toWords_length]; omega)
            (by unfold Apart; simp only [toWords_length]; omega),
          by simpa using Z, by unfold Apart; simp only [toWords_length]; omega,
          by unfold Apart; simp only [toWords_length]; omega⟩
        simp only [toWords_length, mulArgs] at this
        exact this) ?_
      rintro m2 rs ⟨rv, e2, W2, D2⟩
      refine ⟨_, e2, ?_⟩
      rw [kMul_words hX hv] at D2
      rw [execOps_nil]
      exact .ok (hfin _ _ (by run_ops [rr]) (by run_ops [g.rtp]) (by run_ops []) (by run_ops [g.run])
        (K1.trans (.snd W2 (Nat.le_refl _) (by omega))) (wv_split D2).1)
    · -- a padded piece
      simp only [Enters, b5, mgPad]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [g.r8, rk, g.rpp, g.rvn, word_sub (show k ≤ vn by omega)]
      refine okOrFail_call [argPtr pp, argPtr (up + 8 * j), argWord k, argWord 0] (by run_ops [g.rpp, rx, rk, g.rz])
        (copy_rule hC.incr (H.heapInv hinv') (H.nla hnla') (toWords_length _ _)
          (H.wordsAt X (by unfold Apart; simp only [toWords_length]; omega)
            (by unfold Apart; simp only [toWords_length]; omega))
          (H.live (ht.sub (by omega) (by omega))) (by unfold BelowOrPast; omega)) ?_
      rintro m1 rs ⟨e1, W1, D1⟩
      refine ⟨_, e1, ?_⟩
      have W1' : Writes m' m1 pp (8 * k) := W1
      have K1 : WritesD m' m1 rp 0 tp (8 * (10 * vn + 3)) := .snd W1' (by omega) (by omega)
      have H1 := H.trans (K1.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      refine okOrFail_call [argPtr (pp + 8 * k), argWord (vn - k)] (by run_ops [])
        (hC.zero m1 _ _ (H1.heapInv hinv') (H1.nla hnla') (H1.live (ht.sub (by omega) (by omega)))) ?_
      rintro m2 rs ⟨e2, W2, D2⟩
      refine ⟨_, e2, ?_⟩
      have W2' : Writes m1 m2 (pp + 8 * k) (8 * (vn - k)) := W2
      have K2 := K1.trans (.snd W2' (by omega) (by omega))
      have H2 := H.trans (K2.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      rw [← toWords_zero] at D2
      have U := wv_low' (H2.live (ht.sub (by omega) (by omega)))
        (W2'.wordsAt D1 (by simp only [toWords_length]; omega)) hX D2
      simp only [Nat.mul_zero, Nat.add_zero, show k + (vn - k) = vn by omega] at U
      refine okOrFail_call [argPtr tp, argWord (vn + vn + 3)] (by run_ops [g.rtp, g.rwn])
        (hC.zero m2 _ _ (H2.heapInv hinv') (H2.nla hnla') (H2.live (ht.sub (by omega) (by omega)))) ?_
      rintro m3 rs ⟨e3, W3, D3⟩
      refine ⟨_, e3, ?_⟩
      have W3' : Writes m2 m3 tp (8 * (vn + vn + 3)) := W3
      have K3 := K2.trans (.snd W3' (by omega) (by omega))
      have H3 := H.trans (K3.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
      rw [← toWords_zero, show vn + vn + 3 = 2 * vn + 3 by omega] at D3
      refine okOrFail_call [argPtr tp, argPtr pp, argPtr vp, argWord vn, argPtr t]
        (by run_ops [g.rtp, g.rpp, g.rvp, g.rvn, g.rt])
        (hK vn m3 tp pp vp t _ _ (H3.heapInv hinv') (H3.nla hnla')
          (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega))) hv
          (W3'.wordsAt U (by simp only [toWords_length]; omega))
          (H3.wordsAt wv (by unfold Apart; simp only [toWords_length]; omega)
            (by unfold Apart; simp only [toWords_length]; omega)) D3 (H3.live (ht.sub (by omega) (by omega)))
          (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
          (by unfold Apart; omega)) ?_
      rintro m4 rs ⟨e4, W4, D4⟩
      refine ⟨_, e4, ?_⟩
      rw [execOps_nil]
      rw [show 2 * vn + 3 = (k + vn) + (vn - k + 3) by omega] at D4
      exact .ok (hfin _ _ (by run_ops [rr]) (by run_ops [g.rtp]) (by run_ops []) (by run_ops [g.run])
        (K3.trans (W4.widen (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))) (wv_split D4).1)
  · -- a whole piece
    intro q ih regs m' h
    obtain ⟨j, k, hjk, hq, rr, rx, rk, R⟩ := h.st
    have g := h.keep
    have H := h.writes
    have hkv : vn ≤ k := by
      rcases Nat.lt_or_ge k vn with h | h
      · rw [Nat.div_eq_of_lt h] at hq; omega
      · exact h
    obtain ⟨k', rfl⟩ : ∃ k', k = vn + k' := ⟨k - vn, by omega⟩
    rw [Nat.add_div_left _ (by omega)] at hq
    have X := wu
    rw [← hjk] at X
    have X := (wv_split (wv_split X).2).1
    rw [← toWords_mod] at X
    refine Safe.step ?_
    simp only [mgHead]
    run_ops [rk, g.rvn, word_ult (show vn + k' < 2 ^ 64 by omega) (show vn < 2 ^ 64 by omega)]
    refine .ok ⟨vn + k' < vn, inferInstance, by run_ops [argBit], fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b2, mgPiece]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr tp, argWord (vn + vn + 3)] (by run_ops [g.rtp, g.rwn])
      (hC.zero m' tp _ (H.heapInv hinv') (H.nla hnla') (H.live (ht.sub (Nat.le_refl _) (by omega)))) ?_
    rintro m1 rs ⟨e1, W1, Z⟩
    refine ⟨_, e1, ?_⟩
    have W1' : Writes m' m1 tp (8 * (vn + vn + 3)) := W1
    have K1 : WritesD m' m1 rp 0 tp (8 * (10 * vn + 3)) := .snd W1' (Nat.le_refl _) (by omega)
    have H1 := H.trans (K1.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    rw [← toWords_zero, show vn + vn + 3 = 2 * vn + 3 by omega] at Z
    refine okOrFail_call [argPtr tp, argPtr (up + 8 * j), argPtr vp, argWord vn, argPtr t]
      (by run_ops [g.rtp, rx, g.rvp, g.rvn, g.rt])
      (hK vn m1 tp (up + 8 * j) vp t _ _ (H1.heapInv hinv') (H1.nla hnla') (Nat.mod_lt _ (pow64_pos _)) hv
        (H1.wordsAt X (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
        (H1.wordsAt wv (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega)) Z (H1.live (ht.sub (by omega) (by omega)))
        (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)
        (by unfold Apart; omega)) ?_
    rintro m2 rs ⟨e2, W2, D2⟩
    refine ⟨_, e2, ?_⟩
    have K2 := K1.trans (W2.widen (a' := rp) (la' := 0) (b' := tp) (lb' := 8 * (10 * vn + 3))
      (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
    have H2 := H.trans (K2.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩))
    have R2 := K2.wordsAt R (by unfold Apart; simp only [toWords_length]; omega)
      (by unfold Apart; simp only [toWords_length]; omega)
    have R2a := R2
    rw [show un + vn + 1 = j + ((vn + vn) + (k' + 1)) by omega] at R2a
    have R2a := (wv_split (wv_split R2a).2).1
    rw [show 2 * vn + 3 = (vn + vn) + 3 by omega] at D2
    refine okOrFail_call [argPtr (rp + 8 * j), argPtr (rp + 8 * j), argPtr tp, argWord (vn + vn)]
      (by run_ops [rr, g.rtp, g.rv2])
      (hC.add m2 _ _ tp _ _ (vn + vn) ⟨H2.heapInv hinv', toWords_length _ _, toWords_length _ _, R2a,
        (wv_split D2).1, by simpa using R2a.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m3 rs ⟨e3, W3, D3⟩
    refine ⟨_, e3, ?_⟩
    rw [kAdd_fst] at D3
    have H3 := H2.trans (.fst W3 (by omega) (by omega))
    have D4 := long_add (i := k' + 1) (by omega) hv R2 W3 D3
    run_ops [rr, rx, rk, g.rov, g.rvn, word_sub (show vn ≤ vn + k' by omega), Nat.add_sub_cancel_left]
    refine .ok ?_
    simp only [Exits, Enters, b1, mgHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨⟨by run_ops [g.run], by run_ops [g.rvp], by run_ops [g.rvn], by run_ops [g.rtp], by run_ops [g.r8],
      by run_ops [g.r1], by run_ops [g.rz], by run_ops [g.rv2], by run_ops [g.rwn], by run_ops [g.rov],
      by run_ops [g.rt], by run_ops [g.rpp]⟩,
      ⟨j + vn, k', by omega, by omega, by run_ops [Nat.mul_add, Nat.add_assoc], by run_ops [Nat.mul_add, Nat.add_assoc],
        by run_ops [], D4⟩, H3⟩

end PureVeir.Proof.Mpn
