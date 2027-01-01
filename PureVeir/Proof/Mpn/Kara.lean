module

public import PureVeir.Proof.Mpn.KaraVal
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `pg_limbs_fold` and `pg_kara` meet their contracts

`foldFn_spec`; `karaFn_at`: `pg_kara` at the size `n`, from the contract of its calls at smaller sizes.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- What the functions of the product call, but for each other. -/
structure KaraCalls (call : CallOracle) : Prop where
  add : LinRun kAdd (call (sym addName))
  sub : LinRun kSub (call (sym subName))
  incr : ScanSpec incrStep (· ≤ 1) (call (sym "pg_limbs_incr"))
  zero : ZeroSpec (call (sym "pg_limbs_zero"))
  mul : MulRun (call (sym mulName))

/-- The return from a function that writes two arrays. -/
theorem WritesD.return {m m' : MemoryState} {a la b lb : Nat} (hn : NLA m) (h : WritesD (enter m) m' a la b lb) :
    WritesD m (m'.popFrame m.depth) a la b lb ∧
      ∀ {c : Nat} {ls : List Nat}, WordsAt m' c ls → WordsAt (m'.popFrame m.depth) c ls := by
  have ho : (m'.popFrame m.depth).objects = m.objects := by
    have h1 := popFrame_depth_nla hn
    have h2 : (m'.popFrame m.depth).objects = ((enter m).popFrame m.depth).objects := by
      simp only [MemoryState.popFrame, h.objects]
    rw [h2, h1]
  have h2 : m'.objects = m.objects := h.objects
  exact ⟨⟨ho, h.globals, h.heapLimit, rfl, fun x hx ha hb => h.bytes x hx ha hb⟩,
    fun h => ⟨h.1.congr (ho.trans h2.symm), h.2.1, h.2.2⟩⟩

/-- The words of a sum, without a bound on the addends. -/
theorem kAdd_fst (n x y : Nat) : (kAdd (toWords n x) (toWords n y)).1 = toWords n (x + y) := by
  simp only [kAdd, toWords_length, lval_toWords]
  exact toWords_congr (by rw [Nat.add_mod x y])

/-- An array from its two parts, with their values. -/
theorem wv_low' {m : MemoryState} {a j k w y : Nat} (hl : LiveHolds m a (8 * (j + k)))
    (h1 : WordsAt m a (toWords j w)) (hj : w < 2 ^ (64 * j)) (h2 : WordsAt m (a + 8 * j) (toWords k y)) :
    WordsAt m a (toWords (j + k) (w + 2 ^ (64 * j) * y)) := by
  rw [toWords_join hj]
  exact wordsAt_join (by simpa using hl) h1 (by rw [toWords_length]; exact h2)

/-- **`pg_limbs_fold`.** -/
theorem foldFn_spec (hC : KaraCalls call) (F : Nat) : FoldSpec (runFuncCFG T call F foldFn) := by
  intro m sp up h l u hinv hnla hl hu hw hs hap
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hs' : LiveHolds (enter m) sp (8 * (h + 1)) := hs
  have hsl := hs.lt
  unfold Apart at hap
  obtain ⟨d, rfl⟩ : ∃ d, h = l + d := ⟨h - l, by omega⟩
  have hx : u % 2 ^ (64 * (l + d)) < 2 ^ (64 * (l + d)) := Nat.mod_lt _ (pow64_pos _)
  have hy : u / 2 ^ (64 * (l + d)) < 2 ^ (64 * l) := by
    refine Nat.div_lt_of_lt_mul ?_
    rwa [← Nat.pow_add, ← Nat.mul_add]
  obtain ⟨w1, w2⟩ := wv_split (m := enter m) hw
  rw [← toWords_mod] at w1
  generalize u % 2 ^ (64 * (l + d)) = x at *
  generalize u / 2 ^ (64 * (l + d)) = y at *
  obtain ⟨w3, w4⟩ := wv_split w1
  have hfold := fold_words (d := d) hx hy
  have l1 : (kAdd (toWords l x) (toWords l y)).1.length = l := by simp [kAdd]
  refine Safe.func (rest := []) rfl rfl (P := fun r => (∃ c, r.2 = #[argWord c]) ∧
      Writes m r.1 sp (8 * (l + d + 1)) ∧ WordsAt r.1 sp (toWords (l + d + 1) (x + y))) ?_ F
  refine Safe.step ?_
  run_ops [word_sub (show l ≤ l + d by omega), Nat.add_sub_cancel_left]
  refine okOrFail_call [argPtr sp, argPtr up, argPtr (up + 8 * (l + d)), argWord l] (by run_ops [])
    (hC.add _ sp up (up + 8 * (l + d)) (toWords l x) (toWords l y) l ⟨hinv', by simp, by simp, w3, w2,
      hs'.sub (Nat.le_refl _) (by omega), by unfold BelowOrPast; omega, by unfold BelowOrPast; omega⟩) ?_
  rintro m1 rs ⟨e1, W1, D1⟩
  refine ⟨_, e1, ?_⟩
  generalize kAdd (toWords l x) (toWords l y) = lo at *
  obtain ⟨hc, hf⟩ := hfold
  have W1' : Writes (enter m) m1 sp (8 * l) := W1
  refine okOrFail_call [argPtr (sp + 8 * l), argPtr (up + 8 * l), argWord d, argWord lo.2] (by run_ops [])
    (hC.incr m1 _ _ d lo.2 (toWords d (x / 2 ^ (64 * l))) (W1'.heapInv hinv') (W1'.nla hnla.depth_succ) (by simp)
      (W1'.wordsAt w4 (by rw [toWords_length]; omega)) (W1'.live (hs'.sub (by omega) (by omega)))
      (by unfold BelowOrPast; omega) hc) ?_
  rintro m2 rs ⟨e2, W2, D2⟩
  rw [scan_incr] at e2 D2
  refine ⟨_, e2, ?_⟩
  have l2 : (incr (toWords d (x / 2 ^ (64 * l))) lo.2).1.length = d := by
    rw [← scan_incr, scan_length, toWords_length]
  generalize incr (toWords d (x / 2 ^ (64 * l))) lo.2 = hi at *
  have W2' : Writes m1 m2 (sp + 8 * l) (8 * d) := W2
  have hlt : hi.2 < 2 ^ 64 := by
    have h1 := limbs_toWords (l + d + 1) (x + y)
    rw [← hf] at h1
    exact h1 _ (by simp)
  obtain ⟨m3, st, W3, D3⟩ := store_limb (p := sp + 8 * (l + d)) (W2'.heapInv (W1'.heapInv hinv'))
    (W2'.live (W1'.live (hs'.sub (by omega) (by omega)))) hlt
  simp only [argWord] at st
  run_ops [st]
  have W : Writes (enter m) m3 sp (8 * (l + d + 1)) :=
    ((W1'.widen (Nat.le_refl _) (by omega)).trans (W2'.widen (by omega) (by omega))).trans
      (W3.widen (by omega) (by omega))
  refine .ok ⟨argWord hi.2, by run_ops [], ⟨_, rfl⟩, writes_return hnla W, WordsAt.popFrame hnla W ?_⟩
  rw [← hf]
  have D3' : WordsAt m3 (sp + 8 * l + 8 * hi.1.length) [hi.2] := by
    rw [l2, Nat.add_assoc, ← Nat.mul_add]; exact D3
  refine wordsAt_join ?_ (W3.wordsAt (W2'.wordsAt D1 (by omega)) (by omega)) (wordsAt_join ?_ ?_ ?_)
  · rw [l1, List.length_append, l2]
    exact W.live (hs'.sub (Nat.le_refl _) (by simp; omega))
  · rw [l1, l2]
    exact W.live (hs'.sub (by omega) (by simp; omega))
  · rw [l1]; exact W3.wordsAt D2 (by omega)
  · rw [l1]; exact D3'

/-- **`pg_kara` at the size `n`**, from the contract of its calls, which are at smaller sizes. -/
theorem karaFn_at {cut n : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hC : KaraCalls call)
    (hF : FoldSpec (call (sym foldName))) (hK : ∀ k, k < n → KaraAt k (call (sym karaName))) (F : Nat) :
    KaraAt n (runFuncCFG T call F (karaFn cut)) := by
  intro m rp up vp tp u v hinv hnla hu hv wu wv wr ht a1 a2 a3 a4 a5
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' := hnla.depth_succ
  have hn : 56 * n < 2 ^ 64 := by have := ht.lt; omega
  have wu : WordsAt (enter m) up (toWords n u) := wu
  have wv : WordsAt (enter m) vp (toWords n v) := wv
  have wr : WordsAt (enter m) rp (toWords (2 * n + 3) 0) := wr
  have ht : LiveHolds (enter m) tp (8 * (7 * n)) := ht
  refine Safe.func (b := kaEntry cut) (rest := [kaBase, kaRec]) rfl rfl
    (P := fun r => r.2 = #[argWord n] ∧ WritesD m r.1 rp (8 * (2 * n + 3)) tp (8 * (7 * n)) ∧
      WordsAt r.1 rp (toWords (2 * n + 3) (u * v))) ?_ F
  have b1 : blockOf (karaFn cut).blocks "base" = some kaBase := rfl
  have b2 : blockOf (karaFn cut).blocks "rec" = some kaRec := rfl
  have hret : ∀ {m' : MemoryState}, WritesD (enter m) m' rp (8 * (2 * n + 3)) tp (8 * (7 * n)) →
      WordsAt m' rp (toWords (2 * n + 3) (u * v)) →
      #[argWord n] = #[argWord n] ∧ WritesD m (m'.popFrame m.depth) rp (8 * (2 * n + 3)) tp (8 * (7 * n)) ∧
        WordsAt (m'.popFrame m.depth) rp (toWords (2 * n + 3) (u * v)) := fun W D =>
    ⟨rfl, (W.return hnla).1, (W.return hnla).2 D⟩
  unfold Apart at a1 a2 a3 a4 a5
  refine Safe.step ?_
  simp only [kaEntry]
  run_ops [word_ult (show n < 2 ^ 64 by omega) (show cut < 2 ^ 64 by omega)]
  refine .ok ⟨n < cut, inferInstance, by run_ops [argBit], fun _ => ?_, fun hge => ?_⟩
  · -- the kernel
    simp only [Enters, b1, kaBase]
    run_ops [bindInto]
    refine Safe.step ?_
    rw [show 2 * n + 3 = (n + n + 1) + 2 by omega] at wr
    have hz := (wv_split wr).1
    rw [toWords_zero] at hz
    refine okOrFail_call [argPtr rp, argPtr up, argPtr vp, argWord n, argWord n] (by run_ops []) (by
      have := hC.mul (enter m) rp up vp (toWords n u) (toWords n v) ⟨hinv', wu, wv,
        by simpa using hz, by unfold Apart; simp only [toWords_length]; omega,
        by unfold Apart; simp only [toWords_length]; omega⟩
      simp only [toWords_length, mulArgs] at this
      exact this) ?_
    rintro m1 rs ⟨rv, e1, W1, D1⟩
    refine ⟨_, e1, ?_⟩
    rw [kMul_words hu hv] at D1
    have W1' : Writes (enter m) m1 rp (8 * (n + n + 1)) := W1
    have D := wv_low wr W1' D1 (Nat.lt_of_lt_of_le (mul_lt_pow hu hv) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [Nat.zero_div, Nat.mul_zero, Nat.add_zero, show n + n + 1 + 2 = 2 * n + 3 by omega] at D
    rw [execOps_nil]
    exact .ok ⟨argWord n, by run_ops [], hret (.fst W1' (Nat.le_refl _) (by omega)) D⟩
  · -- the three products
    obtain ⟨s1, s2, s3, s4, s5⟩ := kara_scratch (n := n) (by omega)
    simp only [Enters, b2, kaRec]
    run_ops [bindInto]
    refine Safe.step ?_
    generalize hh : karaH n = h at *
    unfold karaH at hh
    obtain ⟨l, rfl⟩ : ∃ l, n = h + l := ⟨n - h, by omega⟩
    rw [Nat.add_sub_cancel_left] at s1 s4 s5
    run_ops [word_half (show h + l + 1 < 2 ^ 64 by omega), hh, word_sub (show h ≤ h + l by omega),
      Nat.add_sub_cancel_left]
    generalize hu1 : up + 8 * h = u1
    generalize hv1 : vp + 8 * h = v1
    generalize hr1 : rp + 8 * h = r1
    generalize hr2 : r1 + 8 * h = r2
    generalize hsb : tp + 8 * (h + 1) = sb
    generalize hz : sb + 8 * (h + 1) = z
    generalize ht' : z + 8 * (h + (l + l) + 3) = t
    -- the halves
    obtain ⟨u0w, u1w⟩ := wv_split wu
    obtain ⟨v0w, v1w⟩ := wv_split wv
    rw [← toWords_mod] at u0w v0w
    rw [hu1] at u1w
    rw [hv1] at v1w
    have hfin := kara_final (h := h) (u := u) (v := v) rfl
    have x0 : u % 2 ^ (64 * h) < 2 ^ (64 * h) := Nat.mod_lt _ (pow64_pos _)
    have y0 : v % 2 ^ (64 * h) < 2 ^ (64 * h) := Nat.mod_lt _ (pow64_pos _)
    have x1 : u / 2 ^ (64 * h) < 2 ^ (64 * l) := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.mul_add])
    have y1 : v / 2 ^ (64 * h) < 2 ^ (64 * l) := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.mul_add])
    -- the sums
    refine okOrFail_call [argPtr tp, argPtr up, argWord h, argWord l] (by run_ops [])
      (hF (enter m) tp up h l u hinv' hnla' s4 hu wu (ht.sub (Nat.le_refl _) (by omega))
        (by unfold Apart; omega)) ?_
    rintro m1 rs ⟨⟨c1, e1⟩, W1, SA⟩
    refine ⟨_, e1, ?_⟩
    have H1 : WritesD (enter m) m1 rp (8 * (2 * (h + l) + 3)) tp (8 * (7 * (h + l))) :=
      .snd W1 (Nat.le_refl _) (by omega)
    refine okOrFail_call [argPtr sb, argPtr vp, argWord h, argWord l] (by run_ops [])
      (hF m1 sb vp h l v (H1.heapInv hinv') (H1.nla hnla') s4 hv
        (H1.wordsAt wv (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
        (H1.live (ht.sub (by omega) (by omega))) (by unfold Apart; omega)) ?_
    rintro m2 rs ⟨⟨c2, e2⟩, W2, SB⟩
    refine ⟨_, e2, ?_⟩
    have H2 := H1.trans (.snd W2 (by omega) (by omega))
    have SA := W2.wordsAt SA (by simp only [toWords_length]; omega)
    -- the middle product
    refine okOrFail_call [argPtr z, argWord (h + (l + l) + 3)] (by run_ops [])
      (hC.zero m2 z _ (H2.heapInv hinv') (H2.nla hnla') (H2.live (ht.sub (by omega) (by omega)))) ?_
    rintro m3 rs ⟨e3, W3, Z⟩
    refine ⟨_, e3, ?_⟩
    have W3' : Writes m2 m3 z (8 * (h + (l + l) + 3)) := W3
    have H3 := H2.trans (.snd W3' (by omega) (by omega))
    have SA := W3'.wordsAt SA (by simp only [toWords_length]; omega)
    have SB := W3'.wordsAt SB (by simp only [toWords_length]; omega)
    have Z : WordsAt m3 z (toWords (h + (l + l) + 3) 0) := by rw [toWords_zero]; exact Z
    obtain ⟨k, hk⟩ : ∃ k, h + (l + l) + 3 = (2 * (h + 1) + 3) + k := ⟨h + (l + l) + 3 - (2 * (h + 1) + 3), by omega⟩
    have xl : u / 2 ^ (64 * h) < 2 ^ (64 * h) := Nat.lt_of_lt_of_le x1 (Nat.pow_le_pow_right (by decide) (by omega))
    have yl : v / 2 ^ (64 * h) < 2 ^ (64 * h) := Nat.lt_of_lt_of_le y1 (Nat.pow_le_pow_right (by decide) (by omega))
    have hmid := kara_mid_lt x0 xl y0 yl
    obtain ⟨le1, le2⟩ := kara_le (u % 2 ^ (64 * h)) (u / 2 ^ (64 * h)) (v % 2 ^ (64 * h)) (v / 2 ^ (64 * h))
    have q0 := mul_lt_pow x0 y0
    have q1 := mul_lt_pow x1 y1
    have sx : u % 2 ^ (64 * h) + u / 2 ^ (64 * h) < 2 ^ (64 * (h + 1)) := by rw [pow64_succ]; omega
    have sy : v % 2 ^ (64 * h) + v / 2 ^ (64 * h) < 2 ^ (64 * (h + 1)) := by rw [pow64_succ]; omega
    generalize u % 2 ^ (64 * h) = X0 at *
    generalize u / 2 ^ (64 * h) = X1 at *
    generalize v % 2 ^ (64 * h) = Y0 at *
    generalize v / 2 ^ (64 * h) = Y1 at *
    have Z' := Z
    rw [hk] at Z'
    refine okOrFail_call [argPtr z, argPtr tp, argPtr sb, argWord (h + 1), argPtr t] (by run_ops [])
      (hK (h + 1) s2 m3 z tp sb t _ _ (H3.heapInv hinv') (H3.nla hnla') sx sy SA SB (wv_split Z').1
        (H3.live (ht.sub (by omega) (by omega))) (by unfold Apart; omega) (by unfold Apart; omega)
        (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)) ?_
    rintro m4 rs ⟨e4, W4, Z4⟩
    refine ⟨_, e4, ?_⟩
    have H4 := H3.trans (W4.widen (.inr ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
    generalize hP : (X0 + X1) * (Y0 + Y1) = P at *
    have Z4 : WordsAt m4 z (toWords (h + (l + l) + 3) P) := by
      have := wv_low' (by rw [← hk]; exact W4.live (wv_live Z)) Z4
        (Nat.lt_of_lt_of_le hmid (Nat.pow_le_pow_right (by decide) (by omega)))
        (W4.wordsAt (wv_split Z').2 (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
      rwa [Nat.zero_div, Nat.mul_zero, Nat.add_zero, ← hk] at this
    have R4 : WordsAt m4 rp (toWords (2 * (h + l) + 3) 0) :=
      W4.wordsAt (W3'.wordsAt (W2.wordsAt (W1.wordsAt wr (by simp only [toWords_length]; omega))
        (by simp only [toWords_length]; omega)) (by simp only [toWords_length]; omega))
        (by unfold Apart; simp only [toWords_length]; omega) (by unfold Apart; simp only [toWords_length]; omega)
    -- the product of the low halves
    have R4' := R4
    rw [show 2 * (h + l) + 3 = (2 * h + 3) + 2 * l by omega] at R4'
    refine okOrFail_call [argPtr rp, argPtr up, argPtr vp, argWord h, argPtr t] (by run_ops [])
      (hK h (by omega) m4 rp up vp t _ _ (H4.heapInv hinv') (H4.nla hnla') x0 y0
        (H4.wordsAt u0w (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
        (H4.wordsAt v0w (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega)) (wv_split R4').1
        (H4.live (ht.sub (by omega) (by omega))) (by unfold Apart; omega) (by unfold Apart; omega)
        (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)) ?_
    rintro m5 rs ⟨e5, W5, R5⟩
    refine ⟨_, e5, ?_⟩
    have H5 := H4.trans (W5.widen (.inl ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
    have Z5 := W5.wordsAt Z4 (by unfold Apart; simp only [toWords_length]; omega)
      (by unfold Apart; simp only [toWords_length]; omega)
    have R5 : WordsAt m5 rp (toWords (2 * (h + l) + 3) (X0 * Y0)) := by
      have := wv_low' (by rw [show 2 * h + 3 + 2 * l = 2 * (h + l) + 3 by omega]; exact W5.live (wv_live R4)) R5
        (Nat.lt_of_lt_of_le q0 (Nat.pow_le_pow_right (by decide) (by omega)))
        (W5.wordsAt (wv_split R4').2 (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
      rwa [Nat.zero_div, Nat.mul_zero, Nat.add_zero, show 2 * h + 3 + 2 * l = 2 * (h + l) + 3 by omega] at this
    -- the first subtraction
    obtain ⟨k2, hk2⟩ : ∃ k, h + (l + l) + 3 = (h + (h + 1)) + k := ⟨h + (l + l) + 3 - (h + (h + 1)), by omega⟩
    have hmid : P < 2 ^ (64 * (h + (h + 1))) := by rwa [show h + (h + 1) = 2 * h + 1 by omega]
    have hmid0 : P / 2 ^ (64 * (h + (h + 1))) = 0 := Nat.div_eq_of_lt hmid
    rw [hk2] at Z5
    have R5a := R5
    rw [show 2 * (h + l) + 3 = (h + (h + 1)) + (2 * l + 2) by omega] at R5a
    refine okOrFail_call [argPtr z, argPtr z, argPtr rp, argWord (h + (h + 1))] (by run_ops [])
      (hC.sub m5 z z rp _ _ (h + (h + 1)) ⟨H5.heapInv hinv', toWords_length _ _, toWords_length _ _, (wv_split Z5).1,
        (wv_split R5a).1, by simpa using (wv_split Z5).1.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m6 rs ⟨e6, W6, Z6⟩
    refine ⟨_, e6, ?_⟩
    rw [kSub_words hmid le1] at Z6
    have H6 := H5.trans (.snd W6 (by omega) (by omega))
    have Z6 := wv_low Z5 W6 Z6 (by omega)
    simp only [hmid0, Nat.mul_zero, Nat.add_zero] at Z6
    have R6 := W6.wordsAt R5 (by simp only [toWords_length]; omega)
    -- the product of the high halves
    have R6' := R6
    rw [show 2 * (h + l) + 3 = (h + h) + (2 * l + 3) by omega] at R6'
    obtain ⟨R6a, R6b⟩ := wv_split R6'
    rw [Nat.div_eq_of_lt q0, show rp + 8 * (h + h) = r2 by omega] at R6b
    refine okOrFail_call [argPtr r2, argPtr u1, argPtr v1, argWord l, argPtr t] (by run_ops [])
      (hK l (by omega) m6 r2 u1 v1 t _ _ (H6.heapInv hinv') (H6.nla hnla') x1 y1
        (H6.wordsAt u1w (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega))
        (H6.wordsAt v1w (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega)) R6b
        (H6.live (ht.sub (by omega) (by omega))) (by unfold Apart; omega) (by unfold Apart; omega)
        (by unfold Apart; omega) (by unfold Apart; omega) (by unfold Apart; omega)) ?_
    rintro m7 rs ⟨e7, W7, R7b⟩
    refine ⟨_, e7, ?_⟩
    have H7 := H6.trans (W7.widen (.inl ⟨by omega, by omega⟩) (.inr ⟨by omega, by omega⟩))
    have Z7 := W7.wordsAt Z6 (by unfold Apart; simp only [toWords_length]; omega)
      (by unfold Apart; simp only [toWords_length]; omega)
    have R7 : WordsAt m7 rp (toWords (2 * (h + l) + 3) (X0 * Y0 + 2 ^ (64 * (2 * h)) * (X1 * Y1))) := by
      have := wv_low' (by rw [show h + h + (2 * l + 3) = 2 * (h + l) + 3 by omega]; exact W7.live (wv_live R6))
        (W7.wordsAt R6a (by unfold Apart; simp only [toWords_length]; omega)
          (by unfold Apart; simp only [toWords_length]; omega)) q0
        (by rw [show rp + 8 * (h + h) = r2 by omega]; exact R7b)
      rwa [show h + h + (2 * l + 3) = 2 * (h + l) + 3 by omega, show h + h = 2 * h by omega] at this
    -- the second subtraction
    obtain ⟨k3, hk3⟩ : ∃ k, 2 * l + 3 = (h + (h + 1)) + k := ⟨2 * l + 3 - (h + (h + 1)), by omega⟩
    rw [hk3] at R7b
    refine okOrFail_call [argPtr z, argPtr z, argPtr r2, argWord (h + (h + 1))] (by run_ops [])
      (hC.sub m7 z z r2 _ _ (h + (h + 1)) ⟨H7.heapInv hinv', toWords_length _ _, toWords_length _ _, (wv_split Z7).1,
        (wv_split R7b).1, by simpa using (wv_split Z7).1.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m8 rs ⟨e8, W8, Z8⟩
    refine ⟨_, e8, ?_⟩
    rw [kSub_words (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmid) le2] at Z8
    have H8 := H7.trans (.snd W8 (by omega) (by omega))
    have Z8 := wv_low Z7 W8 Z8 (by omega)
    simp only [Nat.div_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le P (X0 * Y0)) hmid), Nat.mul_zero, Nat.add_zero,
      ← hk2] at Z8
    have R8 := W8.wordsAt R7 (by simp only [toWords_length]; omega)
    -- the addition
    rw [show 2 * (h + l) + 3 = h + (h + (l + l) + 3) by omega] at R8
    have R8b := (wv_split R8).2
    rw [hr1] at R8b
    refine okOrFail_call [argPtr r1, argPtr r1, argPtr z, argWord (h + (l + l) + 3)] (by run_ops [])
      (hC.add m8 r1 r1 z _ _ (h + (l + l) + 3) ⟨H8.heapInv hinv', toWords_length _ _, toWords_length _ _, R8b,
        Z8, by simpa using R8b.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m9 rs ⟨e9, W9, R9⟩
    refine ⟨_, e9, ?_⟩
    rw [kAdd_fst] at R9
    have H9 := H8.trans (.fst W9 (by omega) (by omega))
    have R9 := wv_high R8 (by rw [hr1]; exact W9) (by rw [hr1]; exact R9)
    rw [hfin, show h + (h + (l + l) + 3) = 2 * (h + l) + 3 by omega] at R9
    rw [execOps_nil]
    exact .ok ⟨argWord (h + l), by run_ops [], hret H9 R9⟩

end PureVeir.Proof.Mpn
