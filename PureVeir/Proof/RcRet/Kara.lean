module

public import PureVeir.Proof.RcRet.Words
public import PureVeir.Proof.Mpn.MulLong
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The product by pieces returns

Restated from `Mpn/Kara.lean` and `Mpn/MulLong.lean` for runs that return, in memories with `nextBase ≤ lim`. The
functions allocate nothing, so `nextBase` stays (`WritesD.next`) and no credit is needed.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn

variable {T : MTy → TypeAttr} {call : CallOracle} {lim : Nat}

theorem _root_.PureVeir.Proof.Mpn.WritesD.next {m m' : MemoryState} {a la b lb : Nat} (h : WritesD m m' a la b lb)
    (hn : m.nextBase ≤ lim) : m'.nextBase ≤ lim := by rw [nextBase_congr h.objects]; exact hn

/-! ## The contracts -/

/-- `pg_limbs_fold`. -/
def FoldSpec (lim : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (sp up h l u : Nat), HeapInv m → NLA m → m.nextBase ≤ lim → l ≤ h → u < 2 ^ (64 * (h + l)) →
    WordsAt m up (toWords (h + l) u) → LiveHolds m sp (8 * (h + 1)) → Apart sp (8 * (h + 1)) up (8 * (h + l)) →
    OkOrFail (f #[argPtr sp, argPtr up, argWord h, argWord l] m) fun r => (∃ c, r.2 = #[argWord c]) ∧
      Writes m r.1 sp (8 * (h + 1)) ∧
      WordsAt r.1 sp (toWords (h + 1) (u % 2 ^ (64 * h) + u / 2 ^ (64 * h)))

/-- `pg_kara` at the size `n`. -/
def KaraAt (lim n : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp up vp tp u v : Nat), HeapInv m → NLA m → m.nextBase ≤ lim → u < 2 ^ (64 * n) →
    v < 2 ^ (64 * n) → WordsAt m up (toWords n u) → WordsAt m vp (toWords n v) →
    WordsAt m rp (toWords (2 * n + 3) 0) →
    LiveHolds m tp (8 * (7 * n)) → Apart rp (8 * (2 * n + 3)) up (8 * n) → Apart rp (8 * (2 * n + 3)) vp (8 * n) →
    Apart tp (8 * (7 * n)) up (8 * n) → Apart tp (8 * (7 * n)) vp (8 * n) →
    Apart rp (8 * (2 * n + 3)) tp (8 * (7 * n)) →
    OkOrFail (f #[argPtr rp, argPtr up, argPtr vp, argWord n, argPtr tp] m) fun r => r.2 = #[argWord n] ∧
      WritesD m r.1 rp (8 * (2 * n + 3)) tp (8 * (7 * n)) ∧ WordsAt r.1 rp (toWords (2 * n + 3) (u * v))

/-- `pg_mul_long`. -/
def MulLongSpec (lim cut : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp up vp tp un vn u v : Nat), HeapInv m → NLA m → m.nextBase ≤ lim → cut ≤ vn → vn ≤ un →
    u < 2 ^ (64 * un) → v < 2 ^ (64 * vn) → WordsAt m up (toWords un u) → WordsAt m vp (toWords vn v) →
    WordsAt m rp (toWords (un + vn + 1) 0) → LiveHolds m tp (8 * (10 * vn + 3)) →
    Apart rp (8 * (un + vn + 1)) up (8 * un) → Apart rp (8 * (un + vn + 1)) vp (8 * vn) →
    Apart tp (8 * (10 * vn + 3)) up (8 * un) → Apart tp (8 * (10 * vn + 3)) vp (8 * vn) →
    Apart rp (8 * (un + vn + 1)) tp (8 * (10 * vn + 3)) →
    OkOrFail (f #[argPtr rp, argPtr up, argWord un, argPtr vp, argWord vn, argPtr tp] m)
      (LongPost m rp tp un vn u v)

/-- What the functions of the product call, but for each other. -/
structure KaraCalls (lim : Nat) (call : CallOracle) : Prop where
  add : LinRun lim kAdd (call (sym addName))
  sub : LinRun lim kSub (call (sym subName))
  incr : ScanSpec incrStep (· ≤ 1) (call (sym "pg_limbs_incr"))
  zero : ZeroSpec (call (sym "pg_limbs_zero"))
  mul : MulRun lim (call (sym mulName))

/-! ## The functions -/

/-- **`pg_limbs_fold`.** -/
theorem foldFn_spec (hC : KaraCalls lim call) (F : Nat) : FoldSpec lim (runFuncCFG T call F foldFn) := by
  intro m sp up h l u hinv hnla hnb hl hu hw hs hap
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnb' : (enter m).nextBase ≤ lim := hnb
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
    (hC.add _ sp up (up + 8 * (l + d)) (toWords l x) (toWords l y) l hnb' ⟨hinv', by simp, by simp, w3, w2,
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
theorem karaFn_at {cut n : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hC : KaraCalls lim call)
    (hF : FoldSpec lim (call (sym foldName))) (hK : ∀ k, k < n → KaraAt lim k (call (sym karaName))) (F : Nat) :
    KaraAt lim n (runFuncCFG T call F (karaFn cut)) := by
  intro m rp up vp tp u v hinv hnla hnb hu hv wu wv wr ht a1 a2 a3 a4 a5
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' := hnla.depth_succ
  have hnb' : (enter m).nextBase ≤ lim := hnb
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
      have := hC.mul (enter m) rp up vp (toWords n u) (toWords n v) hnb' ⟨hinv', wu, wv,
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
      (hF (enter m) tp up h l u hinv' hnla' hnb' s4 hu wu (ht.sub (Nat.le_refl _) (by omega))
        (by unfold Apart; omega)) ?_
    rintro m1 rs ⟨⟨c1, e1⟩, W1, SA⟩
    refine ⟨_, e1, ?_⟩
    have H1 : WritesD (enter m) m1 rp (8 * (2 * (h + l) + 3)) tp (8 * (7 * (h + l))) :=
      .snd W1 (Nat.le_refl _) (by omega)
    refine okOrFail_call [argPtr sb, argPtr vp, argWord h, argWord l] (by run_ops [])
      (hF m1 sb vp h l v (H1.heapInv hinv') (H1.nla hnla') (H1.next hnb') s4 hv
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
      (hK (h + 1) s2 m3 z tp sb t _ _ (H3.heapInv hinv') (H3.nla hnla') (H3.next hnb') sx sy SA SB (wv_split Z').1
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
      (hK h (by omega) m4 rp up vp t _ _ (H4.heapInv hinv') (H4.nla hnla') (H4.next hnb') x0 y0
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
      (hC.sub m5 z z rp _ _ (h + (h + 1)) (H5.next hnb') ⟨H5.heapInv hinv', toWords_length _ _, toWords_length _ _,
        (wv_split Z5).1, (wv_split R5a).1, by simpa using (wv_split Z5).1.1, .inl (Nat.le_refl _),
        by unfold BelowOrPast; omega⟩) ?_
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
      (hK l (by omega) m6 r2 u1 v1 t _ _ (H6.heapInv hinv') (H6.nla hnla') (H6.next hnb') x1 y1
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
      (hC.sub m7 z z r2 _ _ (h + (h + 1)) (H7.next hnb') ⟨H7.heapInv hinv', toWords_length _ _, toWords_length _ _,
        (wv_split Z7).1, (wv_split R7b).1, by simpa using (wv_split Z7).1.1, .inl (Nat.le_refl _),
        by unfold BelowOrPast; omega⟩) ?_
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
      (hC.add m8 r1 r1 z _ _ (h + (l + l) + 3) (H8.next hnb') ⟨H8.heapInv hinv', toWords_length _ _,
        toWords_length _ _, R8b, Z8, by simpa using R8b.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m9 rs ⟨e9, W9, R9⟩
    refine ⟨_, e9, ?_⟩
    rw [kAdd_fst] at R9
    have H9 := H8.trans (.fst W9 (by omega) (by omega))
    have R9 := wv_high R8 (by rw [hr1]; exact W9) (by rw [hr1]; exact R9)
    rw [hfin, show h + (h + (l + l) + 3) = 2 * (h + l) + 3 by omega] at R9
    rw [execOps_nil]
    exact .ok ⟨argWord (h + l), by run_ops [], hret H9 R9⟩

/-- **`pg_mul_long`.** -/
theorem mulLongFn_spec {cut : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hC : KaraCalls lim call)
    (hK : ∀ n, KaraAt lim n (call (sym karaName))) (F : Nat) :
    MulLongSpec lim cut (runFuncCFG T call F (mulLongFn cut)) := by
  intro m rp up vp tp un vn u v hinv hnla hnb hcv hvu hu hv wu wv wr ht a1 a2 a3 a4 a5
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnla' := hnla.depth_succ
  have hnb' : (enter m).nextBase ≤ lim := hnb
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
        (hC.add m2 _ _ tp _ _ (k + vn) (H2.next hnb') ⟨H2.heapInv hinv', toWords_length _ _, toWords_length _ _,
          R2a, D, by simpa using R2a.1, .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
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
        have := hC.mul m1 tp (up + 8 * j) vp (toWords k (u / 2 ^ (64 * j))) (toWords vn v) (H1.next hnb')
          ⟨H1.heapInv hinv',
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
        (hK vn m3 tp pp vp t _ _ (H3.heapInv hinv') (H3.nla hnla') (H3.next hnb')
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
      (hK vn m1 tp (up + 8 * j) vp t _ _ (H1.heapInv hinv') (H1.nla hnla') (H1.next hnb')
        (Nat.mod_lt _ (pow64_pos _)) hv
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
      (hC.add m2 _ _ tp _ _ (vn + vn) (H2.next hnb') ⟨H2.heapInv hinv', toWords_length _ _, toWords_length _ _, R2a,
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

end PureVeir.Proof.RcRet
