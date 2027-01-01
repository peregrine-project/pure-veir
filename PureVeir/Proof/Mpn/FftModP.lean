module

public import PureVeir.Proof.Mpn.FftCarry
public import PureVeir.Proof.Mpn.FftTab
public import PureVeir.Proof.Mpn.FftPoint
public import PureVeir.Proof.Mpn.Kara
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The product modulo one prime

`conv_post`: from the conditions of the loops, one after the other, follow the coefficients of the product modulo `p`. `pg_fft_conv` is the
function; its proof uses only the contracts of the loops (`ConvCalls`).
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

attribute [local instance] Semiring.natCast

/-! ## The value -/

/-- `n` words below `4p` that stand for the operand `us`. -/
def LoadIs (f : Prime) (n : Nat) (us zs : List Nat) : Prop :=
  zs.length = n ∧ ∀ j, j < n → zs.getD j 0 < 4 * f.p ∧ zs.getD j 0 % f.p = us.getD j 0 % f.p

theorem LoadIs.bound {f : Prime} {n : Nat} {us zs : List Nat} (h : LoadIs f n us zs) : ∀ x ∈ zs, x < 4 * f.p := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := (h.2 i (by rw [← h.1]; exact hi)).1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this

/-- The loaded words, with zeros behind them. -/
theorem load_is {f : Prime} (h0 : 0 < f.p) {n : Nat} {us zs : List Nat} (h : LoadPost f us zs) (hl : zs.length = us.length)
    (hn : us.length ≤ n) : LoadIs f n us (zs ++ List.replicate (n - us.length) 0) := by
  refine ⟨by simp; omega, fun j hj => ?_⟩
  by_cases h1 : j < us.length
  · rw [getD_append_lt (by omega)]; exact h j h1
  · obtain ⟨d, rfl⟩ : ∃ d, j = us.length + d := ⟨j - us.length, by omega⟩
    rw [getD_append_add hl, getD_ge (Nat.le_add_right _ _)]
    have e : (List.replicate (n - us.length) 0).getD d 0 = 0 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl
    rw [e]; exact ⟨by omega, rfl⟩

theorem LoadIs.rep {f : Prime} {R : Type} [CommRing R] (hp : (f.p : R) = 0) {n : Nat} {us zs : List Nat} (h : LoadIs f n us zs) :
    RepB f.p 4 n 1 (fun _ j => ((us.getD j 0 : Nat) : R)) zs := by
  refine repB_one.mpr ⟨h.1, fun j hj => ⟨(h.2 j hj).1, ?_⟩⟩
  show ((zs.getD j 0 : Nat) : R) = ((us.getD j 0 : Nat) : R)
  rw [← cast_mod hp (us.getD j 0), ← (h.2 j hj).2, cast_mod hp]

/-- **The coefficients modulo `p`**, from the conditions of the loops. -/
theorem conv_post {f : Prime} (hf : PrimeOk f) {k : Nat} {us vs lx ly xs ys zs ws ss : List Nat} (h2 : 2 ≤ k) (h32 : k ≤ 32)
    (hl : us.length + vs.length ≤ 2 ^ k + 1) (hu1 : us.length ≤ 2 ^ k)
    (hx : LoadIs f (2 ^ k) us lx) (hy : LoadIs f (2 ^ k) vs ly) (hX : FwdK f (k - 1) k 1 0 lx xs) (hY : FwdK f (k - 1) k 1 0 ly ys)
    (hZ : PointPost f (2 ^ k) xs ys zs) (hW : InvK f (k - 1) k 1 0 zs ws) (hS : ScalePost f.p (scale f k).w ws ss) :
    ∀ len, len ≤ 2 ^ k → ss.take len = (List.range len).map fun j => convN us.length (us.getD · 0) (vs.getD · 0) j % f.p := by
  intro len hlen
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  have hp : ((f.p : Nat) : Fin f.p) = 0 := Fin.ext (Nat.mod_self _)
  obtain ⟨v, hv⟩ := word_inv (R := Fin f.p) hf hp
  have hA := repB_one.mp (hX _ hp _ (hx.rep hp))
  have hB := repB_one.mp (hY _ hp _ (hy.rep hp))
  have hC := point_rep hp hv hA hB hZ
  have hD := repB_one.mp (hW _ hp (fun _ => _) (repB_one.mpr hC))
  have lw := hD.1
  obtain ⟨hs1, hs2⟩ := scale_lt hf h32
  unfold ScalePost at hS
  subst hS
  refine List.ext_getElem (by simp [lw]; omega) fun j h1 h1' => ?_
  simp only [List.length_map, List.length_range] at h1'
  simp only [List.getElem_take, List.getElem_map, List.getElem_range]
  have hj : j < 2 ^ k := by omega
  obtain ⟨c1, c2⟩ := coef_of_rep hf hp hv h2 h32 hl hu1 hj (hD.2 j hj)
  have hwj : ws.getD j 0 = ws[j]'(by omega) := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hb := (hD.2 j hj).1
  have hlt := hf.lt
  rw [hs2, scale_word hf (by omega) hs1, hwj] at c1 c2
  have h3 : ws[j]'(by omega) * (scale f k).w % f.p % f.p = _ % f.p := congrArg Fin.val c2
  rwa [Nat.mod_mod] at h3

theorem fwdK_bound {f : Prime} (hf : PrimeOk f) {L k n first : Nat} {as zs : List Nat} (h : FwdK f L k n first as zs)
    (la : as.length = n * 2 ^ k) (ha : ∀ x ∈ as, x < 4 * f.p) : ∀ x ∈ zs, x < 4 * f.p := by
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  exact (h (Fin f.p) (Fin.ext (Nat.mod_self _)) _ (rep_self la ha)).bound

theorem pointPost_bound {f : Prime} {n : Nat} {as bs zs : List Nat} (h : PointPost f n as bs zs) : ∀ x ∈ zs, x < 2 * f.p := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have := (h.2 i (by rw [← h.1]; exact hi)).1
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this

/-! ## The function -/

/-- `(rp, n)`: zero words, in both modes. -/
def ZeroT (tot : Bool) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (rp n : Nat), HeapInv m → NLA m → LiveHolds m rp (8 * n) →
    Runs tot (g #[argPtr rp, argWord n] m) fun r =>
      r.2 = #[argWord n] ∧ Writes m r.1 rp (8 * n) ∧ WordsAt r.1 rp (List.replicate n 0)

/-- The contracts of the loops. A linked kernel may take the place of a function. -/
structure ConvCalls (tot : Bool) (call : CallOracle) : Prop where
  scal : Scal tot call
  zero : ZeroT tot (call (sym "pg_limbs_zero"))
  roots : ∀ f, PrimeOk f → RootsSpec tot f (call (sym rootsName))
  table : ∀ f, PrimeOk f → TableSpec tot f (call (sym tableName))
  load : ∀ f, PrimeOk f → LoadSpec tot f (call (sym loadName))
  fwd : ∀ f, PrimeOk f → FwdAllSpec tot f (call (sym fwdAllName))
  point : ∀ f, PrimeOk f → PointSpec tot f (call (sym pointName))
  inv : ∀ f, PrimeOk f → InvAllSpec tot f (call (sym invAllName))
  fac : ∀ f, PrimeOk f → FacSpec tot f (call (sym facName))
  scale : ∀ f, PrimeOk f → ScaleSpec tot f (call (sym scaleName))

/-- The load of an operand to `x`, with zeros up to `m` words. -/
def cvLoad (x u n r r' o z d : String) : List MOp :=
  [.call r (.i 64) loadName [(x, .ptr), (u, .ptr), (n, .i 64), ("p", .i 64)], .binop o "mul" (.i 64) "c8" n, .gepDyn z x o,
    .binop d "sub" (.i 64) "m" n, .call r' (.i 64) "pg_limbs_zero" [(z, .ptr), (d, .i 64)]]

def cvEntry : MBlock :=
  { label := "entry",
    args := [("sp", .ptr), ("xp", .ptr), ("up", .ptr), ("un", .i 64), ("vp", .ptr), ("vn", .i 64), ("m", .i 64), ("L", .i 64), ("h", .i 64),
      ("s", .i 64), ("b", .i 64), ("p", .i 64), ("g", .i 64), ("d", .i 64), ("v", .i 64)],
    ops := (.const "e" (.i 64) 248 :: .gepDyn "tp" "sp" "e" :: .const "c8" (.i 64) 8 :: .binop "om" "mul" (.i 64) "c8" "m" ::
      .gepDyn "yp" "tp" "om" :: .const "c0" (.i 64) 0 :: .const "c1" (.i 64) 1 ::
      .call "r1" (.i 64) rootsName [("sp", .ptr), ("g", .i 64), ("p", .i 64), ("d", .i 64)] ::
      .call "r2" (.i 64) tableName [("tp", .ptr), ("L", .i 64), ("p", .i 64), ("d", .i 64), ("sp", .ptr)] ::
      (cvLoad "xp" "up" "un" "r3" "r4" "ou" "xz" "du" ++ (cvLoad "yp" "vp" "vn" "r5" "r6" "ov" "yz" "dv" ++
      [.call "r7" (.i 64) fwdAllName [("xp", .ptr), ("tp", .ptr), ("p", .i 64), ("m", .i 64), ("c1", .i 64), ("c0", .i 64), ("h", .i 64)],
        .call "r8" (.i 64) fwdAllName [("yp", .ptr), ("tp", .ptr), ("p", .i 64), ("m", .i 64), ("c1", .i 64), ("c0", .i 64), ("h", .i 64)],
        .call "r9" (.i 64) pointName [("xp", .ptr), ("yp", .ptr), ("m", .i 64), ("p", .i 64), ("v", .i 64)],
        .call "ra" (.i 64) invAllName [("xp", .ptr), ("tp", .ptr), ("p", .i 64), ("s", .i 64), ("b", .i 64), ("c0", .i 64), ("h", .i 64)],
        .call "w" (.i 64) facName [("m", .i 64), ("p", .i 64), ("d", .i 64)], shoupOp "q" "w",
        .call "rb" (.i 64) scaleName [("xp", .ptr), ("m", .i 64), ("p", .i 64), ("w", .i 64), ("q", .i 64)]])) : List MOp).toArray,
    term := .ret ("m", .i 64) }

def convName : String := "pg_fft_conv"
/-- `pg_fft_conv(sp, xp, up, un, vp, vn, m, L, h, s, b, p, g, d, pinv)`: the product modulo `p` to the `m = 2^k` words at `xp`. The scratch
    `sp` takes the 31 roots, the table and the transform of the second operand. -/
def convFn : MFunc :=
  { name := convName, params := [.ptr, .ptr, .ptr, .i 64, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64],
    ret := .i 64, blocks := [cvEntry] }

/-- **The contract of `pg_fft_conv`.** -/
def ConvSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (sp xp up vp un vn k : Nat) (us vs : List Nat), HeapInv m → NLA m → 2 ≤ k → k ≤ 32 → us.length = un →
    vs.length = vn → un ≤ 2 ^ k → vn ≤ 2 ^ k → un + vn ≤ 2 ^ k + 1 → WordsAt m up us → WordsAt m vp vs →
    LiveHolds m sp (8 * (31 + 2 * 2 ^ k)) → LiveHolds m xp (8 * 2 ^ k) → Apart sp (8 * (31 + 2 * 2 ^ k)) xp (8 * 2 ^ k) →
    Apart sp (8 * (31 + 2 * 2 ^ k)) up (8 * un) → Apart sp (8 * (31 + 2 * 2 ^ k)) vp (8 * vn) → Apart xp (8 * 2 ^ k) up (8 * un) →
    Apart xp (8 * 2 ^ k) vp (8 * vn) →
    Runs tot (g #[argPtr sp, argPtr xp, argPtr up, argWord un, argPtr vp, argWord vn, argWord (2 ^ k), argWord (k - 1), argWord (k / 2),
        argWord (2 ^ (k % 2)), argWord (4 ^ (k / 2)), argWord f.p, argWord f.g, argWord f.d, argWord f.pinv] m) fun r =>
      (∃ v, r.2 = #[argWord v]) ∧ WritesD m r.1 sp (8 * (31 + 2 * 2 ^ k)) xp (8 * 2 ^ k) ∧ ∃ zs, zs.length = 2 ^ k ∧ WordsAt r.1 xp zs ∧
        ∀ len, len ≤ 2 ^ k → zs.take len = (List.range len).map fun j => convN un (us.getD · 0) (vs.getD · 0) j % f.p

/-- A load, and what it leaves alone. -/
theorem cv_load (hC : ConvCalls tot call) {f : Prime} (hf : PrimeOk f) {x u n r r' o z d : String} {xp up M : Nat} {us : List Nat}
    {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop} (hinv : HeapInv m) (hN : NLA m)
    (hn : us.length ≤ M) (wu : WordsAt m up us) (hx : LiveHolds m xp (8 * M)) (hap : Apart xp (8 * M) up (8 * us.length))
    (e1 : regs x = some (argPtr xp)) (e2 : regs u = some (argPtr up)) (e3 : regs n = some (argWord us.length))
    (e4 : regs "p" = some (argWord f.p)) (e5 : regs "c8" = some (argWord 8)) (e6 : regs "m" = some (argWord M))
    (n1 : (x != r && n != r && n != o && n != z && z != d && "c8" != r && "m" != r && "m" != o && "m" != z && x != o) = true)
    (h : ∀ (v v' : RuntimeValue) (m' : MemoryState) (zs : List Nat), Writes m m' xp (8 * M) → WordsAt m' xp zs → LoadIs f M us zs →
      Runs tot (execOps T call os (((((regs.set r v).set o (argWord (8 * us.length))).set z (argPtr (xp + 8 * us.length))).set d
        (argWord (M - us.length))).set r' v', m')) R) :
    Runs tot (execOps T call (cvLoad x u n r r' o z d ++ os) (regs, m)) R := by
  have h64 := hx.lt
  unfold Apart at hap
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at n1
  simp only [cvLoad, List.cons_append, List.nil_append]
  obtain ⟨Wl, hl⟩ := hC.load f hf
  refine call_fills [argPtr xp, argPtr up, argWord us.length, argWord f.p] (by run_ops [e1, e2, e3, e4])
    (hl m xp up us.length us hinv hN rfl wu (hx.sub (Nat.le_refl _) (by omega)) (by unfold Apart; omega)) fun m1 v zs W lz w ⟨_, q⟩ => ?_
  refine op_mul (x := 8) (y := us.length) (by look [n1, e5]) (by look [n1, e3]) (op_gep (p := xp) (x := 8 * us.length) (by look [n1, e1])
    (by look []) (op_sub (x := M) (y := us.length) (by look [n1, e6]) (by look [n1, e3]) hn (by omega) ?_))
  have hx1 := W.live hx
  refine runs_call [argPtr (xp + 8 * us.length), argWord (M - us.length)] (by run_ops [n1])
    (hC.zero m1 (xp + 8 * us.length) (M - us.length) (W.heapInv hinv) (W.nla hN) (hx1.sub (by omega) (by omega))) ?_
  rintro m2 rs ⟨rfl, W2, w2⟩
  refine ⟨_, rfl, h v _ m2 _ ((W.widen (Nat.le_refl _) (by omega)).trans (W2.widen (by omega) (by omega))) ?_
    (load_is (by have := hf.six; omega) q lz hn)⟩
  refine wordsAt_join ((W2.live hx1).sub (Nat.le_refl _) (by simp [lz]; omega)) (W2.wordsAt w (.inl (by omega))) (by rwa [lz])

theorem convFn_spec {f : Prime} (hf : PrimeOk f) (hC : ConvCalls tot call) (G : Nat) : ConvSpec tot f (runFn tot T call G convFn) := by
  intro m sp xp up vp un vn k us vs hinv hnla h2 h32 lu lv hu hv huv wu wv hs hx a1 a2 a3 a4 a5
  subst lu lv
  have hlt := hf.lt
  have hd := hf.dlt
  have h6 := hf.six
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wu : WordsAt (enter m) up us := wu
  have wv : WordsAt (enter m) vp vs := wv
  have hs : LiveHolds (enter m) sp (8 * (31 + 2 * 2 ^ k)) := hs
  have hx : LiveHolds (enter m) xp (8 * 2 ^ k) := hx
  have h64 := hs.lt
  have hN0 := hnla.depth_succ
  have hk1 : 2 * 2 ^ (k - 1) = 2 ^ k := by rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
  have hkm := Nat.mod_add_div k 2
  have hM : 0 < k → (0 + 1) * 2 ^ (k - 1) ≤ 2 ^ (k - 1) := fun _ => by omega
  have post := @conv_post f hf k us vs
  have s1 := hs.sub (a' := sp) (n' := 8 * 31) (Nat.le_refl _) (by omega)
  have s2 := hs.sub (a' := sp + 248) (n' := 8 * (2 * 2 ^ (k - 1))) (by omega) (by omega)
  have s3 := hs.sub (a' := sp + 248 + 8 * 2 ^ k) (n' := 8 * 2 ^ k) (by omega) (by omega)
  unfold Apart at a1 a2 a3 a4 a5
  refine Safe.func (rest := []) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [cvEntry, shoupOp, List.toList_toArray]
  refine op_const (v := 248) (op_gep (p := sp) (x := 248) (by look []) (by look []) (op_const (v := 8) ?_))
  refine op_mul (x := 8) (y := 2 ^ k) (by look []) (by look []) (op_gep (p := sp + 248) (x := 8 * 2 ^ k) (by look []) (by look []) ?_)
  refine op_const (v := 0) (op_const (v := 1) ?_)
  -- the roots and the table
  refine call_fills [argPtr sp, argWord f.g, argWord f.p, argWord f.d] (by run_ops []) (hC.roots f hf _ sp hinv' hN0 s1)
    fun m1 v1 cs W1 _ w1 q1 => ?_
  subst q1
  have H1 : WritesD (enter m) m1 sp (8 * (31 + 2 * 2 ^ k)) xp (8 * 2 ^ k) := .fst W1 (Nat.le_refl _) (by omega)
  refine call_fills [argPtr (sp + 248), argWord (k - 1), argWord f.p, argWord f.d, argPtr sp] (by run_ops [])
    (hC.table f hf m1 (sp + 248) sp (k - 1) (H1.heapInv hinv') (H1.nla hN0) (by omega) (H1.live s2) (w1.take _) (by unfold Apart; omega))
    fun m2 v2 ts W2 lt w2 qt => ?_
  have H2 := H1.trans (.fst W2 (by omega) (by omega))
  clear W1 w1 W2
  -- the operands
  refine cv_load hC hf (M := 2 ^ k) (us := us) (H2.heapInv hinv') (H2.nla hN0) hu (H2.wordsAt wu (by unfold Apart; omega) (by unfold Apart; omega))
    (H2.live hx) (by unfold Apart; omega) (by look []) (by look []) (by look []) (by look []) (by look []) (by look []) rfl
    fun v3 v4 m3 lx W3 w3 q3 => ?_
  have H3 := H2.trans (.snd W3 (Nat.le_refl _) (by omega))
  have t3 := W3.wordsAt w2 (by omega)
  clear W3 w2
  refine cv_load hC hf (M := 2 ^ k) (us := vs) (H3.heapInv hinv') (H3.nla hN0) hv (H3.wordsAt wv (by unfold Apart; omega) (by unfold Apart; omega))
    (H3.live s3) (by unfold Apart; omega) (by look []) (by look []) (by look []) (by look []) (by look []) (by look []) rfl
    fun v5 v6 m4 ly W4 w4 q4 => ?_
  have H4 := H3.trans (.fst W4 (by omega) (by omega))
  have t4 := W4.wordsAt t3 (by omega)
  have x4 := W4.wordsAt w3 (by rw [q3.1]; omega)
  clear W4 t3 w3
  -- the transforms
  have hF := fun m' xp' as hi hN la ha wa wt hap => hC.fwd f hf m' xp' (sp + 248) (k - 1) k 1 0 as ts hi hN (by omega) (by decide) hM la ha
    qt wa wt hap
  refine call_fills [argPtr xp, argPtr (sp + 248), argWord f.p, argWord (2 ^ k), argWord 1, argWord 0, argWord (k / 2)] (by run_ops [])
    (hF m4 xp lx (H4.heapInv hinv') (H4.nla hN0) (by rw [q3.1, Nat.one_mul]) q3.bound x4 t4 (by unfold Apart; rw [q3.1]; omega))
    fun m5 v7 xs W5 l5 w5 q5 => ?_
  rw [q3.1] at W5 l5
  have H5 := H4.trans (.snd W5 (Nat.le_refl _) (by omega))
  have t5 := W5.wordsAt t4 (by omega)
  have y5 := W5.wordsAt w4 (by rw [q4.1]; omega)
  clear W5 t4 x4 w4
  refine call_fills [argPtr (sp + 248 + 8 * 2 ^ k), argPtr (sp + 248), argWord f.p, argWord (2 ^ k), argWord 1, argWord 0, argWord (k / 2)]
    (by run_ops [])
    (hF m5 (sp + 248 + 8 * 2 ^ k) ly (H5.heapInv hinv') (H5.nla hN0) (by rw [q4.1, Nat.one_mul]) q4.bound y5 t5
      (by unfold Apart; rw [q4.1]; omega))
    fun m6 v8 ys W6 l6 w6 q6 => ?_
  rw [q4.1] at W6 l6
  have H6 := H5.trans (.fst W6 (by omega) (by omega))
  have t6 := W6.wordsAt t5 (by omega)
  have x6 := W6.wordsAt w5 (by rw [l5]; omega)
  clear W6 t5 w5 y5 hF
  -- the products, and back
  obtain ⟨Wp, hpt⟩ := hC.point f hf
  refine call_fills [argPtr xp, argPtr (sp + 248 + 8 * 2 ^ k), argWord (2 ^ k), argWord f.p, argWord f.pinv] (by run_ops [])
    (hpt m6 xp (sp + 248 + 8 * 2 ^ k) (2 ^ k) xs ys (H6.heapInv hinv') (H6.nla hN0) (Nat.pow_pos (by decide)) l5 l6
      (fwdK_bound hf q5 (by rw [q3.1, Nat.one_mul]) q3.bound) (fwdK_bound hf q6 (by rw [q4.1, Nat.one_mul]) q4.bound) x6 w6
      (.inr (by unfold Apart; omega))) fun m7 v9 zs W7 l7 w7 ⟨_, q7⟩ => ?_
  have H7 := H6.trans (.snd W7 (Nat.le_refl _) (by omega))
  have t7 := W7.wordsAt t6 (by omega)
  clear W7 t6 x6 w6
  have hI := hC.inv f hf m7 xp (sp + 248) (k - 1) (k % 2) (k / 2) 1 0 zs ts (H7.heapInv hinv') (H7.nla hN0) (by omega) (by decide)
    (Nat.mod_lt _ (by decide)) (by rw [hkm]; exact hM) (by rw [hkm, Nat.one_mul, l7]) (pointPost_bound q7) qt w7 t7
    (by unfold Apart; rw [l7]; omega)
  rw [hkm, l7, Nat.mul_one, Nat.mul_zero] at hI
  refine call_fills [argPtr xp, argPtr (sp + 248), argWord f.p, argWord (2 ^ (k % 2)), argWord (4 ^ (k / 2)), argWord 0, argWord (k / 2)]
    (by run_ops []) hI fun m8 va ws W8 l8 w8 q8 => ?_
  have H8 := H7.trans (.snd W8 (Nat.le_refl _) (by omega))
  clear W8 t7 w7 hI
  -- the scaling
  obtain ⟨hs1, hs2⟩ := scale_lt hf h32
  have hs3 : (shoup f (scale f k).w).q = (scale f k).w * 2 ^ 64 / f.p := by rw [shoup_eq hf hs1]
  have hc := hC.scale f hf m8 xp (2 ^ k) (scale f k).w ws (H8.heapInv hinv') (H8.nla hN0) l8 hs1 w8
  rw [← hs3] at hc
  have hP := fun ss => post (ss := ss) h2 h32 huv hu q3 q4 q5 q6 q7 q8
  refine call_gives [argWord (2 ^ k), argWord f.p, argWord f.d] (by run_ops []) (H8.nla hN0) (hC.fac f hf k h32) ?_
  generalize (scale f k).w = w at hs1 hc hP ⊢
  refine call_shoup (f := f) (w := w) hC.scal (H8.nla hN0) (by look []) (by look []) (by look []) (by omega) hd ?_
  refine call_fills [argPtr xp, argWord (2 ^ k), argWord f.p, argWord w, argWord (shoup f w).q] (by run_ops []) hc
    fun m9 vb ss W9 l9 w9 q9 => op_nil ⟨argWord (2 ^ k), by look [], ?_⟩
  have H9 := H8.trans (.snd W9 (Nat.le_refl _) (by omega))
  obtain ⟨r1, r2⟩ := H9.return hnla
  exact ⟨⟨_, rfl⟩, r1, ss, l9, r2 w9, hP ss q9⟩

end PureVeir.Proof.Mpn.Fft
