module

public import PureVeir.Proof.RcNumRt.Mul
public import PureVeir.Proof.Mpn.MulLong
public import PureVeir.Proof.Mpn.MulPick
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `pg_limbs_mul` with a choice of the product

`limbsMulFnK_specC`: for every crossover `cut` from 16 to `2^56` and every crossover `fcut` up to `2^56`, `limbsMulFnK cut fcut` meets
the contract `LimbsMulSpecC` of `limbsMulFn`. The scratch is freed after the product.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

/-- One range that contains both. -/
theorem WritesD.cover {m m' : MemoryState} {a la b lb c n : Nat} (h : WritesD m m' a la b lb)
    (h1 : c ≤ a ∧ a + la ≤ c + n) (h2 : c ≤ b ∧ b + lb ≤ c + n) : Writes m m' c n :=
  ⟨h.objects, h.globals, h.heapLimit, h.depth, fun x hx hd => h.bytes x hx (by omega) (by omega)⟩

/-- The test of `pg_limbs_mul`: one subtraction that may wrap, and one comparison. -/
theorem word_pick {b cut top : Nat} (hc : cut ≤ 2 ^ 56) (ht : 2 ^ 56 - cut = top) (hb : b < 2 ^ 64) :
    ∃ g, LLVM.Int.sub (.val (BitVec.ofNat 64 b)) (.val (BitVec.ofNat 64 cut)) = .val (BitVec.ofNat 64 g) ∧
      g < 2 ^ 64 ∧ top < 2 ^ 64 ∧ (g < top ↔ cut ≤ b ∧ b < 2 ^ 56) :=
  ⟨(b + 2 ^ 64 - cut) % 2 ^ 64, word_sub_wrap (by omega), by omega, by omega, by omega⟩

end PureVeir.Proof.Mpn

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- Two new objects lie past the old ones, so one range that contains both is fresh. -/
theorem Own.fresh2 {m₀ m : MemoryState} {L : List Nat} (h : Own m₀ m L) {i j a la b lb : Nat} (ho : ObjAt m i a la)
    (hi : m₀.objects.size ≤ i) (ho' : ObjAt m j b lb) (hj : m₀.objects.size ≤ j) (n : Nat) :
    Fresh m₀ (min a b) n := by
  intro o hm
  obtain ⟨o₁, h1, -, -, h2, -⟩ := ho
  obtain ⟨o₂, h3, -, -, h4, -⟩ := ho'
  have h5 := h.grow.past i o₁ h1 hi o hm
  have h6 := h.grow.past j o₂ h3 hj o hm
  exact .inl (by omega)

/-- A write to two new objects. -/
theorem Own.writesD {m₀ m₁ m₂ : MemoryState} {L : List Nat} (h : Own m₀ m₁ L) {i j a la b lb : Nat}
    (hw : WritesD m₁ m₂ a la b lb) (ho : ObjAt m₁ i a la) (hi : m₀.objects.size ≤ i) (ho' : ObjAt m₁ j b lb)
    (hj : m₀.objects.size ≤ j) (hinv : HeapInv m₀) : Own m₀ m₂ L :=
  h.writes (hw.cover (c := min a b) (n := a + la + b + lb) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
    (h.fresh2 ho hi ho' hj _) hinv

theorem MulCallsC.kara (h : MulCallsC call) : KaraCalls call := ⟨h.limb.add, h.limb.sub, h.limb.incr, h.zero, h.mul⟩

/-- The block `kara`: the product by pieces, with a scratch array that is freed. -/
theorem lkKara_enters {cut : Nat} (h16 : 16 ≤ cut) (hC : MulCallsC call)
    (hM : MulLongSpec cut (call (sym mulLongName))) {B : List MBlock} (hB : blockOf B "kara" = some lkKara)
    {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {R : Regs} {ap bp an bn k a b : Nat}
    (hk : an + bn + 1 = k) (hk60 : k < 2 ^ 60) (hcb : cut ≤ bn) (h56 : bn < 2 ^ 56) (hle : bn ≤ an)
    (ha : WordsAt (enter m) ap (toWords an a)) (hb : WordsAt (enter m) bp (toWords bn b)) (hal : a < 2 ^ (64 * an))
    (hbl : b < 2 ^ (64 * bn)) (r1 : R "ap" = some (argPtr ap)) (r2 : R "an" = some (argWord an))
    (r3 : R "bp" = some (argPtr bp)) (r4 : R "bn" = some (argWord bn)) (r5 : R "k" = some (argWord k)) :
    Enters T call B (fun r => RetN m (a * b) (r.2.popFrame m.depth, #[r.1])) R (enter m) "kara" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  obtain ⟨st, hst⟩ : ∃ st, 8 * (10 * bn + 3) = st := ⟨_, rfl⟩
  obtain ⟨sk, hsk⟩ : ∃ sk, 8 * k = sk := ⟨_, rfl⟩
  simp only [Enters, hB, lkKara]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [r4, r5, hst, hsk]
  refine okOrFail_call [argWord sk] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := sk) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argWord st] (by run_ops []) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC hr1 hn1 (n := st) (by omega)) ?_
  rintro m2 rs ⟨hr2, hn2, hr12, tp, rfl, -, htp, htlt, ho2, hft1, hft⟩
  refine ⟨_, rfl, ?_⟩
  have ho1' : ObjAt m2 m.objects.size rp sk := hr12.grow.objAt ho1
  have hj2 : (enter m).objects.size ≤ m1.objects.size := hr1.size
  have hne : m.objects.size ≠ m1.objects.size := by have := objAt_idx ho1; grind
  have atr := hft1.apart (LiveHolds.of_heapHolds (objAt_holds ho1))
  have ara := hfr.apart (wv_live ha)
  have arb := hfr.apart (wv_live hb)
  have ata := hft.apart (wv_live ha)
  have atb := hft.apart (wv_live hb)
  refine okOrFail_call [argPtr rp, argWord k] (by run_ops [r5])
    (hC.zero m2 rp k hr2.heap hn2 (by rw [hsk]; exact LiveHolds.of_heapHolds (objAt_holds ho1'))) ?_
  rintro m3 rs ⟨e3, W3, Z⟩
  refine ⟨_, e3, ?_⟩
  have W3' : Writes m2 m3 rp sk := by rw [← hsk]; exact W3
  have hr3 := hr2.writes W3' hfr hinv'
  have hn3 := W3'.nla hn2
  have ha3 := W3'.wordsAt (ha.rt hr2.rt.rt) (by unfold Apart at ara; rw [toWords_length]; omega)
  have hb3 := W3'.wordsAt (hb.rt hr2.rt.rt) (by unfold Apart at arb; rw [toWords_length]; omega)
  have ho1a := objAt_congr ho1' W3'.objects
  have ho2a := objAt_congr ho2 W3'.objects
  rw [← toWords_zero, ← hk] at Z
  have hsk' : 8 * (an + bn + 1) = sk := by rw [hk]; exact hsk
  refine okOrFail_call [argPtr rp, argPtr ap, argWord an, argPtr bp, argWord bn, argPtr tp]
    (by run_ops [r1, r2, r3, r4])
    (hM m3 rp ap bp tp an bn a b hr3.heap hn3 hcb hle hal hbl ha3 hb3 Z
      (by rw [hst]; exact LiveHolds.of_heapHolds (objAt_holds ho2a)) (by rw [hsk']; exact ara)
      (by rw [hsk']; exact arb) (by rw [hst]; exact ata) (by rw [hst]; exact atb)
      (by rw [hsk', hst]; unfold Apart at atr ⊢; omega)) ?_
  rintro m4 rs ⟨e4, W4, D4⟩
  refine ⟨_, e4, ?_⟩
  rw [hk] at D4
  rw [hsk', hst] at W4
  have hr4 := hr3.writesD W4 ho1a (Nat.le_refl _) ho2a hj2 hinv'
  have hn4 := W4.nla hn3
  have ho1b := objAt_congr ho1a W4.objects
  have ho2b := objAt_congr ho2a W4.objects
  refine okOrFail_call [argPtr tp] (by run_ops []) (by
    rw [hC.limb.free]
    exact free_rule (L' := [m.objects.size]) hr4 hn4 ho2b hj2 (by omega) (by simp)) ?_
  rintro m5 rs ⟨h5, hr5, hn5⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  refine ⟨_, rfl, ?_⟩
  exact nat_retC hC.limb.nat hinv hnla hr5 hn5 (j := m.objects.size) (Nat.le_refl _)
    (objAt_kill ho1b hne) (by omega) (by omega) D4.2.1 D4.2.2 (toWords_length _ _) hrp
    (lval_toWords_of_lt (Nat.lt_of_lt_of_le (mul_lt_pow hal hbl) (Nat.pow_le_pow_right (by decide) (by omega))))
    (by simp) (fun _ h => h) (by run_ops []) (by run_ops [r5])

/-- What the block `fft` calls. -/
structure FftCall (tot : Bool) (call : CallOracle) : Prop where
  top : Fft.TopSpec tot (call (sym Fft.topName))
  whole : Fft.WholeSpec tot (call (sym Fft.wholeName))

/-- The block `fft`: the product by three primes, with a scratch array that is freed. -/
theorem lkFft_enters (hC : MulCallsC call) (hF : FftCall false call) {B : List MBlock} (hB : blockOf B "fft" = some lkFft)
    {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {R : Regs} {ap bp an bn k a b : Nat}
    (hk : an + bn + 1 = k) (h4 : 4 ≤ an + bn) (h0 : 0 < an) (h0' : 0 < bn) (hl : an + bn ≤ 2 ^ 32 + 1)
    (ha : WordsAt (enter m) ap (toWords an a)) (hb : WordsAt (enter m) bp (toWords bn b)) (hal : a < 2 ^ (64 * an))
    (hbl : b < 2 ^ (64 * bn)) (hK : Fft.Keep (("kn", argWord (an + bn)) :: Fft.lkK ap an bp bn k) R) :
    Enters T call B (fun r => RetN m (a * b) (r.2.popFrame m.depth, #[r.1])) R (enter m) "fft" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hs := Fft.fftScratch_le h4 h0 h0' hl
  simp only [Enters, hB, lkFft, List.mapM_nil, bindInto, Option.pure_def]
  refine Safe.step ?_
  refine Fft.lkFft_size (tot := false) hF.top hnla.depth_succ h4 hl hK fun R' K' => Fft.runs_false.mpr ?_
  obtain ⟨st, hst⟩ : ∃ st, 8 * fftScratch an bn = st := ⟨_, rfl⟩
  obtain ⟨sk, hsk⟩ : ∃ sk, 8 * k = sk := ⟨_, rfl⟩
  rw [hst, hsk] at K'
  obtain ⟨r6, r7, r0, r1, r2, r3, r4, -⟩ := K'
  dsimp only at r0 r1 r2 r3 r4 r6 r7
  refine okOrFail_call [argWord sk] (by run_ops [r6]) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC (Own.refl hinv') hnla.depth_succ (n := sk) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, ho1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argWord st] (by run_ops [r7]) (by
    rw [hC.limb.alloc]
    exact alloc_ruleC hr1 hn1 (n := st) (by omega)) ?_
  rintro m2 rs ⟨hr2, hn2, hr12, tp, rfl, -, htp, htlt, ho2, hft1, hft⟩
  refine ⟨_, rfl, ?_⟩
  have ho1' : ObjAt m2 m.objects.size rp sk := hr12.grow.objAt ho1
  have hj2 : (enter m).objects.size ≤ m1.objects.size := hr1.size
  have hne : m.objects.size ≠ m1.objects.size := by have := objAt_idx ho1; grind
  have atr := hft1.apart (LiveHolds.of_heapHolds (objAt_holds ho1))
  have ara := hfr.apart (wv_live ha)
  have arb := hfr.apart (wv_live hb)
  have ata := hft.apart (wv_live ha)
  have atb := hft.apart (wv_live hb)
  refine okOrFail_call [argPtr rp, argPtr ap, argWord an, argPtr bp, argWord bn, argPtr tp]
    (by run_ops [r1, r2, r3, r4])
    (hF.whole m2 rp ap bp tp an bn a b hr2.heap hn2 h4 h0 h0' hl hal hbl (ha.rt hr2.rt.rt) (hb.rt hr2.rt.rt)
      ((LiveHolds.of_heapHolds (objAt_holds ho1')).sub (Nat.le_refl _) (by omega))
      (by rw [hst]; exact LiveHolds.of_heapHolds (objAt_holds ho2)) (by unfold Apart at ara ⊢; omega)
      (by unfold Apart at arb ⊢; omega) (by rw [hst]; exact ata) (by rw [hst]; exact atb)
      (by rw [hst]; unfold Apart at atr ⊢; omega)) ?_
  rintro m4 rs ⟨e4, W4, D4⟩
  refine ⟨_, e4, ?_⟩
  rw [hst] at W4
  have W4 : WritesD m2 m4 rp sk tp st := W4.widen (.inl ⟨Nat.le_refl _, by omega⟩) (.inr ⟨Nat.le_refl _, Nat.le_refl _⟩)
  have hr4 := hr2.writesD W4 ho1' (Nat.le_refl _) ho2 hj2 hinv'
  have hn4 := W4.nla hn2
  have ho1b := objAt_congr ho1' W4.objects
  have ho2b := objAt_congr ho2 W4.objects
  refine okOrFail_call [argPtr tp] (by run_ops []) (by
    rw [hC.limb.free]
    exact free_rule (L' := [m.objects.size]) hr4 hn4 ho2b hj2 (by omega) (by simp)) ?_
  rintro m5 rs ⟨h5, hr5, hn5⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h5
  refine ⟨_, rfl, ?_⟩
  exact nat_retC hC.limb.nat hinv hnla hr5 hn5 (j := m.objects.size) (Nat.le_refl _)
    (objAt_kill ho1b hne) (by omega) (by omega) D4.2.1 D4.2.2 (toWords_length _ _) hrp
    (lval_toWords_of_lt (mul_lt_pow hal hbl)) (by simp) (fun _ h => h) (by run_ops []) (by run_ops [r0])

/-- The block `go`: the kernel, as in `limbsMulFn`. -/
theorem lmGo_enters (hC : MulCallsC call) {B : List MBlock} (hB : blockOf B "go" = some lmGo)
    {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {R : Regs} {up vp k : Nat} {us vs : List Nat}
    (hk : us.length + vs.length + 1 = k) (hk60 : k < 2 ^ 60) (hu : WordsAt m up us) (hv : WordsAt m vp vs)
    (r1 : R "up" = some (argPtr up)) (r2 : R "un" = some (argWord us.length)) (r3 : R "vp" = some (argPtr vp))
    (r4 : R "vn" = some (argWord vs.length)) (r5 : R "k" = some (argWord k)) :
    Enters T call B (fun r => RetN m (lval us * lval vs) (r.2.popFrame m.depth, #[r.1])) R (enter m) "go" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  subst hk
  simp only [Enters, hB, lmGo]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [r5]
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
  refine okOrFail_call [argPtr rp, argWord (us.length + vs.length + 1)] (by run_ops [r5])
    (hC.zero m1 rp _ hr1.heap hn1 (LiveHolds.of_heapHolds hh1)) ?_
  rintro m2 rs ⟨h1, w2, d2⟩
  refine ⟨_, h1, ?_⟩
  have hr2 := hr1.writes w2 hfr hinv'
  refine okOrFail_call [argPtr rp, argPtr up, argPtr vp, argWord us.length, argWord vs.length]
    (by run_ops [r1, r2, r3, r4])
    (hC.mul m2 rp up vp us vs ⟨hr2.heap, w2.wordsAt hu1 (by unfold Apart at ou; omega),
      w2.wordsAt hv1 (by unfold Apart at ov; omega), d2, ou, ov⟩) ?_
  rintro m3 rs ⟨rv, h2, w3, d3⟩
  refine ⟨_, h2, ?_⟩
  have hr3 := hr2.writes w3 hfr hinv'
  have hlen : (kMul us vs).length = us.length + vs.length + 1 := by simp [kMul]
  exact nat_retC hC.limb.nat hinv hnla hr3 (w3.nla (w2.nla hn1)) (j := m.objects.size) (Nat.le_refl _)
    (objAt_congr ho1 (w3.objects.trans w2.objects)) (by omega) (Nat.le_refl _) d3.2.1 d3.2.2 hlen hrp
    (lval_kMul hu.2.1 hv.2.1) (by simp) (fun _ h => h) (by run_ops []) (by run_ops [r5])

/-- The block `pick`: the two operands come with the longer one first, and the tests of `mulAlg` choose the product. -/
theorem lkPick_enters {cut fcut : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hf : fcut ≤ 2 ^ 56) (hC : MulCallsC call)
    (hM : MulLongSpec cut (call (sym mulLongName))) (hF : FftCall false call)
    {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) {R : Regs} {up vp ap bp k : Nat} {us vs as bs : List Nat}
    (hk : us.length + vs.length + 1 = k) (hk60 : k < 2 ^ 60) (hu : WordsAt m up us) (hv : WordsAt m vp vs)
    (ha : WordsAt m ap as) (hb : WordsAt m bp bs) (hl : as.length + bs.length + 1 = k)
    (hle : bs.length ≤ as.length) (hp : lval as * lval bs = lval us * lval vs)
    (r1 : R "up" = some (argPtr up)) (r2 : R "un" = some (argWord us.length)) (r3 : R "vp" = some (argPtr vp))
    (r4 : R "vn" = some (argWord vs.length)) (r5 : R "k" = some (argWord k))
    (s1 : R "ap" = some (argPtr ap)) (s2 : R "an" = some (argWord as.length)) (s3 : R "bp" = some (argPtr bp))
    (s4 : R "bn" = some (argWord bs.length)) :
    Safe T call (limbsMulFnK cut fcut).blocks (fun r => RetN m (lval us * lval vs) (r.2.popFrame m.depth, #[r.1]))
      (lkPick cut).ops.toList (lkPick cut).term R (enter m) := by
  have b1 : blockOf (limbsMulFnK cut fcut).blocks "go" = some lmGo := rfl
  have b2 : blockOf (limbsMulFnK cut fcut).blocks "kara" = some lkKara := rfl
  have b3 : blockOf (limbsMulFnK cut fcut).blocks "fft" = some lkFft := rfl
  have b4 : blockOf (limbsMulFnK cut fcut).blocks "long" = some (lkLong fcut) := rfl
  have b5 : blockOf (limbsMulFnK cut fcut).blocks "longa" = some lkLongA := rfl
  have b6 : blockOf (limbsMulFnK cut fcut).blocks "longb" = some lkLongB := rfl
  have b7 : blockOf (limbsMulFnK cut fcut).blocks "longc" = some (lkLongC fcut) := rfl
  generalize (limbsMulFnK cut fcut).blocks = B at b1 b2 b3 b4 b5 b6 b7 ⊢
  obtain ⟨top, ht⟩ : ∃ top, 2 ^ 56 - cut = top := ⟨_, rfl⟩
  obtain ⟨g, hg, hg64, ht64, hiff⟩ := word_pick hcut ht (b := bs.length) (by omega)
  simp only [lkPick, ht]
  refine Safe.step ?_
  run_ops [s4, hg, word_ult hg64 ht64]
  refine .ok ⟨g < top, inferInstance, by run_ops [argBit], fun h => ?_, fun _ => ?_⟩
  · have h' := hiff.mp h
    have ha' : WordsAt (enter m) ap (toWords as.length (lval as)) := by rw [← eq_toWords ha.2.1]; exact ha.enter
    have hb' : WordsAt (enter m) bp (toWords bs.length (lval bs)) := by rw [← eq_toWords hb.2.1]; exact hb.enter
    rw [← hp]
    refine Fft.enters_false.mp (Fft.lkLong_enters (ap := ap) (an := as.length) (bp := bp) (bn := bs.length) (k := k) b4 b5 b6 b7 hf h'.2
      (by omega) ⟨by run_ops [s1], by run_ops [s2], by run_ops [s3], by run_ops [s4], by run_ops [r5], trivial⟩
      (fun R' hq K' => Fft.enters_false.mpr ?_) (fun R' _ K' => Fft.enters_false.mpr ?_))
    · exact lkFft_enters hC hF b3 hinv hnla hl (by omega) (by omega) (by omega) hq.2.1 ha' hb' (lval_lt ha.2.1) (lval_lt hb.2.1) K'
    · exact lkKara_enters h16 hC hM b2 hinv hnla hl hk60 h'.1 h'.2 hle ha' hb' (lval_lt ha.2.1) (lval_lt hb.2.1)
        K'.1 K'.2.1 K'.2.2.1 K'.2.2.2.1 K'.2.2.2.2.1
  · exact lmGo_enters hC b1 hinv hnla hk hk60 hu hv
      (by run_ops [r1]) (by run_ops [r2]) (by run_ops [r3]) (by run_ops [r4]) (by run_ops [r5])

/-- **The product of two arrays, for all lengths and every two crossovers.** -/
theorem limbsMulFnK_specC {cut fcut : Nat} (h16 : 16 ≤ cut) (hcut : cut ≤ 2 ^ 56) (hf : fcut ≤ 2 ^ 56) (hC : MulCallsC call)
    (hM : MulLongSpec cut (call (sym mulLongName))) (hF : FftCall false call) (F : Nat) :
    LimbsMulSpecC (runFuncCFG T call F (limbsMulFnK cut fcut)) := by
  intro m up vp us vs hinv hnla hu hv
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hul := hu.1.lt
  have hvl := hv.1.lt
  refine Safe.func (b := lkEntry) (rest := (limbsMulFnK cut fcut).blocks.tail) rfl rfl
    (P := RetN m (lval us * lval vs)) ?_ F
  have b1 : blockOf (limbsMulFnK cut fcut).blocks "size" = some lkSize := rfl
  have b2 : blockOf (limbsMulFnK cut fcut).blocks "swap" =
    some (hopBlock "swap" "pick" [("vp", .ptr), ("vn", .i 64), ("up", .ptr), ("un", .i 64)]) := rfl
  have b3 : blockOf (limbsMulFnK cut fcut).blocks "keep" =
    some (hopBlock "keep" "pick" [("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64)]) := rfl
  have b4 : blockOf (limbsMulFnK cut fcut).blocks "pick" = some (lkPick cut) := rfl
  have b5 : blockOf (limbsMulFnK cut fcut).blocks "oom" = some oomB := rfl
  have hpick := @lkPick_enters T call cut fcut h16 hcut hf hC hM hF m hinv hnla
  generalize (limbsMulFnK cut fcut).blocks = B at b1 b2 b3 b4 b5 hpick ⊢
  refine Safe.step ?_
  simp only [lkEntry, lmEntry]
  run_ops [word_ult (show us.length + vs.length + 1 < 2 ^ 64 by omega)
    (show 2 ^ 60 < 2 ^ 64 by decide)]
  refine .ok ⟨us.length + vs.length + 1 < 2 ^ 60, inferInstance, by run_ops [argBit], fun h => ?_,
    fun _ => oom_enters hC.limb.alloc b5 hinv' hnla.depth_succ⟩
  simp only [Enters, b1, lkSize]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [word_ult (show us.length < 2 ^ 64 by omega) (show vs.length < 2 ^ 64 by omega)]
  refine .ok ⟨us.length < vs.length, inferInstance, by run_ops [argBit], fun hs => ?_, fun hs => ?_⟩
  · refine Enters.hop b2 ?_
    simp only [Enters, b4]
    run_ops [lkPick, bindInto]
    exact hpick rfl h hu hv hv hu (by omega) (by omega) (Nat.mul_comm _ _) (by run_ops []) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
  · refine Enters.hop b3 ?_
    simp only [Enters, b4]
    run_ops [lkPick, bindInto]
    exact hpick rfl h hu hv hu hv (by omega) (by omega) rfl (by run_ops []) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])

end PureVeir.Proof.Mpn.Cnt
