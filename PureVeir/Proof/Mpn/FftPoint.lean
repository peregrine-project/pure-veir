module

public import PureVeir.Proof.Mpn.FftFor
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The pointwise product, the scaling and the loading as functions

* `pg_fft_point` meets `PointSpec`.
* `pg_fft_scale(ap, n, p, w, q)` multiplies `n` words by the factor `w` and reduces them; its contract `ScaleSpec` gives each word
  exactly, because the results are below `p`.
* `pg_fft_load(rp, up, n, p)` copies the `n` words of an operand below `4p`; `pg_limbs_zero` fills the rest of the array. Its contract
  `LoadSpec` gives the bound and the value modulo `p`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## The pointwise product -/

def ptEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("bp", .ptr), ("n", .i 64), ("p", .i 64), ("v", .i 64)],
    ops := #[.binop "p2" "add" (.i 64) "p" "p", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }
def ptBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "pa" "ap" "o", .gepDyn "pb" "bp" "o",
      .load "x" (.i 64) "pa", .load "y" (.i 64) "pb", .call "a" (.i 64) redName [("x", .i 64), ("p2", .i 64)],
      .call "b" (.i 64) redName [("y", .i 64), ("p2", .i 64)],
      .call "r" (.i 64) montName [("a", .i 64), ("b", .i 64), ("p", .i 64), ("v", .i 64)], .store "r" (.i 64) "pa",
      .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64)] }

def pointName : String := "pg_fft_point"
/-- `pg_fft_point(ap, bp, n, p, pinv)`. -/
def pointFn : MFunc :=
  { name := pointName, params := [.ptr, .ptr, .i 64, .i 64, .i 64], ret := .i 64, blocks := [ptEntry, forHead, ptBody, forDone] }

theorem pointFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (F : Nat) : PointSpec tot f (runFn tot T call F pointFn) := by
  refine ⟨pointW f, ?_⟩
  intro m ap bp n as bs hinv hnla _ la lb ha hb wa wb hap
  have hlt := hf.lt
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn : 8 * n < 2 ^ 64 := by have := wa.1.lt; omega
  have hpost := And.intro (show _ = pointW f as bs by unfold pointW; rw [la]) (point_post hf la lb ha hb)
  rw [arr_eq la] at wa
  rw [arr_eq lb] at wb
  obtain ⟨g, hg⟩ : ∃ g : Nat → Nat, g = fun j => mont f (red (as.getD j 0) (2 * f.p)) (red (bs.getD j 0) (2 * f.p)) := ⟨_, rfl⟩
  rw [← hg] at hpost
  obtain ⟨a, ha0⟩ : ∃ a : Nat → Nat, a = fun j => as.getD j 0 := ⟨_, rfl⟩
  obtain ⟨b, hb0⟩ : ∃ b : Nat → Nat, b = fun j => bs.getD j 0 := ⟨_, rfl⟩
  rw [← ha0] at wa
  rw [← hb0] at wb
  have wa : WordsAt (enter m) ap (arr n a) := wa
  have wb : WordsAt (enter m) bp (arr n b) := wb
  -- the word `j` of the second operand is still there, for a square as well
  have second : ∀ (m' : MemoryState) (j : Nat), j < n → HeapInv m' → WordsAt m' ap (mix n j g a) → Writes (enter m) m' ap (8 * n) →
      b j < 2 ^ 64 ∧ m'.llvmLoad (ptrAt (bp + 8 * j)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (b j)))) := by
    intro m' j hj hi D H
    have hb := arr_word wb hj
    rcases hap with rfl | hap
    · have l1 := load_arr hT hinv' wa hj
      rw [load_arr hT hinv' wb hj] at l1
      have e := congrArg BitVec.toNat (LLVM.Int.val.inj (eq_of_heq (RuntimeValue.int.inj (Interp.ok.inj l1)).2))
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (arr_word wa hj)] at e
      exact ⟨hb, by rw [e]; exact load_mix hT hi D hj⟩
    · unfold Apart at hap
      exact ⟨hb, load_arr hT hi (H.wordsAt wb (by simp only [arr_length]; omega)) hj⟩
  refine fills_func (b := ptEntry) (rest := [forHead, ptBody, forDone]) rfl rfl ?_ F
  refine Safe.step ?_
  simp only [ptEntry]
  run_ops [two_p]
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := ptBody) (n := n) (K := [("ap", argPtr ap), ("bp", argPtr bp), ("n", argWord n), ("p", argWord f.p),
      ("v", argWord f.pinv), ("p2", argWord (2 * f.p))])
    (D := fun j m' => WordsAt m' ap (mix n j g a) ∧ Writes (enter m) m' ap (8 * n))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ ⟨by rw [mix_zero]; exact wa, .refl _ _ _⟩
  · intro j regs m' hj rj hK ⟨D, H⟩
    have hK' := hK
    simp only [Keep, and_true] at hK'
    obtain ⟨rap, rbp, rn, rp, rv, rp2⟩ := hK'
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    obtain ⟨hbj, lbj⟩ := second m' j hj hi D H
    have haj := mix_word D hj
    simp only [ptBody]
    run_ops [rap, rbp, rj, load_mix hT hi D hj, lbj]
    refine call_red (y := 2 * f.p) hS hN (by run_ops []) (by run_ops [rp2]) haj (by omega) ?_
    refine call_red (y := 2 * f.p) hS hN (by run_ops []) (by run_ops [rp2]) hbj (by omega) ?_
    refine call_mont (f := f) (x := red (a j) (2 * f.p)) (y := red (b j) (2 * f.p)) hS hN (by run_ops []) (by run_ops [])
      (by run_ops [rp]) (by run_ops [rv]) (red_lt64 haj) (red_lt64 hbj) (by omega) ?_
    obtain ⟨m1, st, W, D'⟩ := store_mix hi D hj (mont_lt64 f _ _)
      (show mont f (red (a j) (2 * f.p)) (red (b j) (2 * f.p)) = g j by rw [hg, ha0, hb0])
    exact for_tail (by keep hK) rfl rfl (by run_ops []) (by run_ops []) (by run_ops [rj]) st
      (D := fun m' => WordsAt m' ap (mix n (j + 1) g a) ∧ Writes (enter m) m' ap (8 * n))
      ⟨D', H.trans (W.widen (by omega) (by omega))⟩
  · intro m' ⟨D, H⟩
    rw [mix_self] at D
    exact fills_ret hnla H D (by simp) hpost
  · run_ops [Keep]

/-! ## The scaling -/

def scBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "pa" "ap" "o", .load "x" (.i 64) "pa",
      .call "a" (.i 64) mulNameF [("x", .i 64), ("w", .i 64), ("q", .i 64), ("p", .i 64)],
      .call "r" (.i 64) redName [("a", .i 64), ("p", .i 64)], .store "r" (.i 64) "pa",
      .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64)] }
def scEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("n", .i 64), ("p", .i 64), ("w", .i 64), ("q", .i 64)],
    ops := #[.const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }

def scaleName : String := "pg_fft_scale"
/-- `pg_fft_scale(ap, n, p, w, q)`: `ap[j] = ap[j] * w` modulo `p`. -/
def scaleFn : MFunc :=
  { name := scaleName, params := [.ptr, .i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [scEntry, forHead, scBody, forDone] }

/-- The words of `as` times `w`, modulo `p`. (A name, because `run_ops` on a goal with this formula gives a term that the kernel does not
    get through.) -/
def ScalePost (p w : Nat) (as zs : List Nat) : Prop := zs = as.map (· * w % p)

/-- `(ap, n, p, w, q)`: the words times `w`, modulo `p`, for any words. -/
def ScaleSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (ap n w : Nat) (as : List Nat), HeapInv m → NLA m → as.length = n → w < f.p → WordsAt m ap as →
    Fills tot (g #[argPtr ap, argWord n, argWord f.p, argWord w, argWord (w * 2 ^ 64 / f.p)] m) m ap n (ScalePost f.p w as)

theorem scale_word {f : Prime} (hf : PrimeOk f) {x w : Nat} (hx : x < 2 ^ 64) (hw : w < f.p) :
    red (mulLazy x ⟨w, w * 2 ^ 64 / f.p⟩ f.p) f.p = x * w % f.p := by
  have hlt := hf.lt
  obtain ⟨h1, h2⟩ := mulLazy_spec hlt (by omega) (floor_ok (by omega) hw) hx
  dsimp only at h2
  generalize mulLazy x ⟨w, w * 2 ^ 64 / f.p⟩ f.p = y at h1 h2 ⊢
  rw [← h2, Nat.add_mul_mod_self_right]
  rcases red_spec (x := y) (m := f.p) (by omega) with h | h
  · rw [h.1, Nat.mod_eq_of_lt h.2]
  · conv => rhs; rw [← h.1, Nat.add_mod_right]
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- The loop for a variable `q`. (With the quotient in its place the kernel compares the arguments by unfolding numbers, without end.) -/
theorem scaleFn_run {f : Prime} (hlt : f.p < 2 ^ 62) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (F : Nat) {m : MemoryState} {ap n w q : Nat} {as : List Nat} (hinv : HeapInv m) (hnla : NLA m)
    (la : as.length = n) (hq : q < 2 ^ 64) (hg : ∀ x, x < 2 ^ 64 → red (mulLazy x ⟨w, q⟩ f.p) f.p = x * w % f.p)
    (wa : WordsAt m ap as) :
    Fills tot (runFn tot T call F scaleFn #[argPtr ap, argWord n, argWord f.p, argWord w, argWord q] m) m ap n
      (ScalePost f.p w as) := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn : 8 * n < 2 ^ 64 := by have := wa.1.lt; omega
  obtain ⟨a, rfl⟩ : ∃ a : Nat → Nat, as = arr n a := ⟨_, arr_eq la⟩
  obtain ⟨g, hg0⟩ : ∃ g : Nat → Nat, ∀ j, g j = a j * w % f.p := ⟨_, fun _ => rfl⟩
  have hpost : ScalePost f.p w (arr n a) (arr n g) := by
    unfold ScalePost
    rw [arr, arr, List.map_map]
    exact List.map_congr_left fun j _ => hg0 j
  have wa : WordsAt (enter m) ap (arr n a) := wa
  have hgj : ∀ j, a j < 2 ^ 64 → red (mulLazy (a j) ⟨w, q⟩ f.p) f.p = g j := fun j h => (hg _ h).trans (hg0 j).symm
  clear hg
  refine fills_func (b := scEntry) (rest := [forHead, scBody, forDone]) rfl rfl ?_ F
  refine Safe.step ?_
  simp only [scEntry]
  run_ops []
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := scBody) (n := n) (K := [("ap", argPtr ap), ("n", argWord n), ("p", argWord f.p),
      ("w", argWord w), ("q", argWord q)])
    (D := fun j m' => WordsAt m' ap (mix n j g a) ∧ Writes (enter m) m' ap (8 * n))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ ⟨by rw [mix_zero]; exact wa, .refl _ _ _⟩
  · intro j regs m' hj rj hK ⟨D, H⟩
    have hK' := hK
    simp only [Keep, and_true] at hK'
    obtain ⟨rap, rn, rp, rw', rq⟩ := hK'
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have haj := mix_word D hj
    simp only [scBody]
    run_ops [rap, rj, load_mix hT hi D hj]
    refine call_mul (x := a j) (t := ⟨w, q⟩) (p := f.p) hS hN (by run_ops []) (by run_ops [rw']) (by run_ops [rq])
      (by run_ops [rp]) haj hq ?_
    refine call_red (x := mulLazy (a j) ⟨w, q⟩ f.p) (y := f.p) hS hN (by run_ops []) (by run_ops [rp]) (mulLazy_lt64 _ _ _)
      (by omega) ?_
    obtain ⟨m1, st, W, D'⟩ := store_mix hi D hj (red_lt64 (mulLazy_lt64 _ _ _)) (hgj j haj)
    exact for_tail (by keep hK) rfl rfl (by run_ops []) (by run_ops []) (by run_ops [rj]) st
      (D := fun m' => WordsAt m' ap (mix n (j + 1) g a) ∧ Writes (enter m) m' ap (8 * n))
      ⟨D', H.trans (W.widen (by omega) (by omega))⟩
  · intro m' ⟨D, H⟩
    rw [mix_self] at D
    exact fills_ret hnla H D (by simp) hpost
  · run_ops [Keep]

theorem scaleFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (F : Nat) : ScaleSpec tot f (runFn tot T call F scaleFn) :=
  fun _ _ _ _ _ hinv hnla la hw wa =>
    scaleFn_run hf.lt hT hS F hinv hnla la (floor_lt hw) (fun _ hx => scale_word hf hx hw) wa

/-! ## The loading -/

def ldBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "pu" "up" "o", .load "x" (.i 64) "pu",
      .call "r" (.i 64) redName [("x", .i 64), ("p2", .i 64)], .gepDyn "pr" "rp" "o", .store "r" (.i 64) "pr",
      .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64)] }
def ldEntry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("up", .ptr), ("n", .i 64), ("p", .i 64)],
    ops := #[.binop "p2" "add" (.i 64) "p" "p", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }

def loadName : String := "pg_fft_load"
/-- `pg_fft_load(rp, up, n, p)`: the words of an operand, below `4p`. -/
def loadFn : MFunc :=
  { name := loadName, params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64, blocks := [ldEntry, forHead, ldBody, forDone] }

/-- The words `zs` are below `4p` and equal to those of `us` modulo `p`. -/
def LoadPost (f : Prime) (us zs : List Nat) : Prop :=
  ∀ j, j < us.length → zs.getD j 0 < 4 * f.p ∧ zs.getD j 0 % f.p = us.getD j 0 % f.p

/-- `(rp, up, n, p)`. -/
def LoadSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∃ W : List Nat → List Nat, ∀ (m : MemoryState) (rp up n : Nat) (us : List Nat), HeapInv m → NLA m → us.length = n → WordsAt m up us →
    LiveHolds m rp (8 * n) → Apart rp (8 * n) up (8 * n) →
    Fills tot (g #[argPtr rp, argPtr up, argWord n, argWord f.p] m) m rp n fun zs => zs = W us ∧ LoadPost f us zs

theorem loadFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (F : Nat) : LoadSpec tot f (runFn tot T call F loadFn) := by
  refine ⟨fun us => arr us.length fun j => red (us.getD j 0) (2 * f.p), ?_⟩
  intro m rp up n us hinv hnla la wu hr hap
  have hlt := hf.lt
  have h6 := hf.six
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn : 8 * n < 2 ^ 64 := by have := hr.lt; omega
  have hr' : LiveHolds (enter m) rp (8 * n) := hr
  have hu := wu.2.1
  rw [arr_eq la] at wu
  obtain ⟨a, ha0⟩ : ∃ a : Nat → Nat, a = fun j => us.getD j 0 := ⟨_, rfl⟩
  rw [← ha0] at wu
  have wu : WordsAt (enter m) up (arr n a) := wu
  unfold Apart at hap
  have hpost : LoadPost f us (arr n fun j => red (a j) (2 * f.p)) := by
    intro j hj
    rw [arr_getD _ _ _ (by omega)]
    have h1 := arr_word wu (show j < n by omega)
    rw [show us.getD j 0 = a j by rw [ha0]]
    rcases red_spec (x := a j) (m := 2 * f.p) h1 with h | h
    · exact ⟨by omega, by rw [h.1]⟩
    · refine ⟨by omega, ?_⟩
      conv => rhs; rw [← h.1, Nat.add_mul_mod_self_right]
  refine fills_func (b := ldEntry) (rest := [forHead, ldBody, forDone]) rfl rfl ?_ F
  refine Safe.step ?_
  simp only [ldEntry]
  run_ops [two_p]
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := ldBody) (n := n) (K := [("rp", argPtr rp), ("up", argPtr up), ("n", argWord n), ("p2", argWord (2 * f.p))])
    (D := fun j m' => Filled (enter m) m' rp n (arr j fun j => red (a j) (2 * f.p)))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ (Filled.start hr')
  · intro j regs m' hj rj hK D
    have hK' := hK
    simp only [Keep, and_true] at hK'
    obtain ⟨rrp, rup, rn, rp2⟩ := hK'
    have H := D.writes
    rw [arr_length] at H
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wu' := H.wordsAt wu (by simp only [arr_length]; omega)
    have haj := arr_word wu' hj
    simp only [ldBody]
    run_ops [rup, rj, load_arr hT hi wu' hj]
    refine call_red (y := 2 * f.p) hS hN (by run_ops []) (by run_ops [rp2]) haj (by omega) ?_
    obtain ⟨m1, st, D'⟩ := D.snoc hinv' (by simpa using hj) (red_lt64 (m := 2 * f.p) haj)
    rw [arr_length] at st
    simp only [argWord] at st
    run_ops [rrp, st, rj]
    exact .ok ⟨by run_ops [Keep, rrp, rup, rn, rp2], by run_ops [], by rw [arr_succ]; exact D'⟩
  · intro m' D
    have H := D.writes
    rw [arr_length] at H
    exact fills_ret hnla H D.words (by simp) ⟨by rw [la, ha0], hpost⟩
  · run_ops [Keep]

end PureVeir.Proof.Mpn.Fft
