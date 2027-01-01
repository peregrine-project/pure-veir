module

public import PureVeir.Proof.Mpn.FftInv
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# All layers of a transform

`pg_fft_fwdall` and `pg_fft_invall` run the layers of `n` blocks of `2^k` words, two at a time, with one layer of pairs when `k` is odd.
The proofs use only the contracts `FwdSpec`, `Fwd2Spec`, `InvSpec`, `Inv2Spec` of the loops, so they hold for linked kernels too. The
conditions `FwdK`, `InvK` say what the words stand for before and after.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

attribute [local instance] Semiring.natCast

/-! ## Division -/

theorem word_div {x y : Nat} (hx : x < 2 ^ 64) (h0 : 0 < y) (hy : y < 2 ^ 64) :
    (LLVM.Int.val (BitVec.ofNat 64 y)).isUnsignedDivisionUB = false ∧
      LLVM.Int.udiv (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 y)) = .val (BitVec.ofNat 64 (x / y)) := by
  have hn : BitVec.ofNat 64 y ≠ 0#64 := fun e => by
    have := congrArg BitVec.toNat e
    simp only [BitVec.toNat_ofNat] at this
    omega
  refine ⟨by simpa [LLVM.Int.isUnsignedDivisionUB] using hn, ?_⟩
  simp [LLVM.Int.udiv, Id.run, hn]
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_le_self x y
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (show x / y < 2 ^ 64 by omega)]

theorem op_udiv {r a b : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop} {x y : Nat}
    (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (h0 : 0 < y) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argWord (x / y)), m)) R) :
    Runs tot (execOps T call (.binop r "udiv" (.i 64) a b :: os) (regs, m)) R := by
  obtain ⟨e1, e2⟩ := word_div hx h0 hy
  run_ops [h1, h2, e1, e2, Bool.false_eq_true]
  exact h

/-- A comparison for a branch. -/
theorem op_cmp {r a b : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop} {x y : Nat}
    (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os (regs.set r (argBit (x = y)), m)) R) :
    Runs tot (execOps T call (.icmp r 0 (.i 64) a b :: os) (regs, m)) R := by
  run_ops [h1, h2, word_eq hx hy]
  simpa only [argBit] using h

/-! ## The conditions -/

/-- `k` layers forward on `n` blocks of `2^k` words, for the nodes from `first` on. -/
def FwdK (f : Prime) (L k n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 4 (2 ^ k) n F as →
    RepB f.p 4 (2 ^ k) n (fun b => fwdS (tabR (rootR R f) L) k (first + b) (F b)) zs
/-- `k` layers backward. -/
def InvK (f : Prime) (L k n first : Nat) (as zs : List Nat) : Prop :=
  ∀ (R : Type) [CommRing R], (f.p : R) = 0 → ∀ F : Nat → Nat → R, RepB f.p 2 (2 ^ k) n F as →
    RepB f.p 2 (2 ^ k) n (fun b => invS (invR (rootR R f) L) k (first + b) (F b)) zs

theorem fwdK_zero {f : Prime} {L n first : Nat} {as : List Nat} : FwdK f L 0 n first as as :=
  fun _ _ _ _ h => h.congr fun _ _ _ _ => rfl
theorem invK_zero {f : Prime} {L n first : Nat} {as : List Nat} : InvK f L 0 n first as as :=
  fun _ _ _ _ h => h.congr fun _ _ _ _ => rfl

theorem fwdK_step {f : Prime} {L k n first : Nat} {as cs zs : List Nat} (h : FwdPost f L (2 ^ k) n first as cs)
    (h' : FwdK f L k (4 * n) (4 * first) cs zs) : FwdK f L (k + 2) n first as zs := by
  intro R _ hp F ha
  rw [pow_two] at ha ⊢
  exact fwd_join (h' R hp _ (h R hp F ha))

theorem join4_congr {R : Type _} [CommRing R] {U : Nat → R} {i : Nat} {P P' : Nat → Nat → R} {j : Nat}
    (h : ∀ c, c < 4 → P c j = P' c j) : ∀ {c : Nat}, join4 U i P c j = join4 U i P' c j := by
  intro c
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  unfold join4
  split <;> rw [h0, h1, h2, h3]

theorem invK_step {f : Prime} {L k n first : Nat} {as cs zs : List Nat} (h : InvK f L k (4 * n) (4 * first) as cs)
    (h' : InvPost f L (2 ^ k) n first cs zs) : InvK f L (k + 2) n first as zs := by
  intro R _ hp F ha
  rw [pow_two] at ha ⊢
  have h2 := h' R hp _ (h R hp _ (repB_split.mp ha))
  refine inv_join (h2.congr fun b j hb hj => join4_congr fun c hc => ?_)
  simp only [show (4 * b + c) / 4 = b by omega, show (4 * b + c) % 4 = c by omega]

/-! ## The bounds -/

theorem RepB.bound {R : Type _} [CommRing R] {p c m n : Nat} {F : Nat → Nat → R} {zs : List Nat} (h : RepB p c m n F zs) :
    ∀ x ∈ zs, x < c * p := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have hi' := hi
  rw [h.1] at hi'
  have hm : 0 < m := Nat.pos_of_ne_zero fun e => by subst e; simp at hi'
  have := (h.2 (i / m) (i % m) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (Nat.mod_lt _ hm)).1
  rwa [Nat.div_add_mod', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this

theorem rep_self {R : Type _} [CommRing R] {p c m n : Nat} {as : List Nat} (la : as.length = n * m) (h : ∀ x ∈ as, x < c * p) :
    RepB p c m n (fun b j => ((as.getD (b * m + j) 0 : Nat) : R)) as :=
  ⟨la, fun b j hb hj => ⟨by
    have := mul_add_lt hb hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; exact h _ (List.getElem_mem _), rfl⟩⟩

theorem fwdPost_bound {f : Prime} (hf : PrimeOk f) {L q n first : Nat} {as zs : List Nat} (h : FwdPost f L q n first as zs)
    (la : as.length = n * (4 * q)) (ha : ∀ x ∈ as, x < 4 * f.p) : zs.length = 4 * n * q ∧ ∀ x ∈ zs, x < 4 * f.p := by
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  have := h (Fin f.p) (Fin.ext (Nat.mod_self _)) _ (rep_self la ha)
  exact ⟨this.1, this.bound⟩
theorem invK_bound {f : Prime} (hf : PrimeOk f) {L k n first : Nat} {as zs : List Nat} (h : InvK f L k n first as zs)
    (la : as.length = n * 2 ^ k) (ha : ∀ x ∈ as, x < 2 * f.p) : zs.length = n * 2 ^ k ∧ ∀ x ∈ zs, x < 2 * f.p := by
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  have := h (Fin f.p) (Fin.ext (Nat.mod_self _)) _ (rep_self la ha)
  exact ⟨this.1, this.bound⟩

/-! ## The contracts -/

/-- `(ap, tp, p, s, n, first, h)`: all layers forward on `n` blocks of `s = 2^k` words, `h = k / 2`. -/
def FwdAllSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (ap tp L k n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n →
    (0 < k → (first + n) * 2 ^ (k - 1) ≤ 2 ^ L) → as.length = n * 2 ^ k → (∀ x ∈ as, x < 4 * f.p) → TabIs f L ts →
    WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ k), argWord n, argWord first, argWord (k / 2)] m) m ap as.length
      (FwdK f L k n first as)

/-- `(ap, tp, p, s, b, i, h)`: all layers backward on `n` blocks of `2^(e + 2h)` words, from `s = 2^e`, `b = 4^h n`, `i = 4^h first`. -/
def InvAllSpec (tot : Bool) (f : Prime) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (ap tp L e h n first : Nat) (as ts : List Nat), HeapInv m → NLA m → L ≤ 31 → 0 < n → e < 2 →
    (0 < e + 2 * h → (first + n) * 2 ^ (e + 2 * h - 1) ≤ 2 ^ L) → as.length = n * 2 ^ (e + 2 * h) → (∀ x ∈ as, x < 2 * f.p) →
    TabIs f L ts → WordsAt m ap as → WordsAt m tp ts → Apart ap (8 * as.length) tp (8 * ts.length) →
    Fills tot (g #[argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ e), argWord (4 ^ h * n), argWord (4 ^ h * first), argWord h] m) m ap
      as.length (InvK f L (e + 2 * h) n first as)

theorem layers_le {L k n first : Nat} (hn : 0 < n) (hL : L ≤ 31) (hM : 0 < k → (first + n) * 2 ^ (k - 1) ≤ 2 ^ L) : k ≤ 32 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · decide
  · have h3 : 2 ^ (k - 1) ≤ (first + n) * 2 ^ (k - 1) := Nat.le_mul_of_pos_left _ (by omega)
    have := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp (Nat.le_trans h3 (hM h))
    omega

/-! ## The forward driver -/

def faEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("s0", .i 64), ("b0", .i 64), ("f0", .i 64), ("n", .i 64)],
    ops := #[.const "z" (.i 64) 0], term := .br "head" [("z", .i 64), ("s0", .i 64), ("b0", .i 64), ("f0", .i 64)] }
def faBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c4" (.i 64) 4, .binop "s1" "udiv" (.i 64) "s" "c4",
      .call "r" (.i 64) fwdName [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("s1", .i 64), ("b", .i 64), ("f", .i 64)],
      .binop "b1" "mul" (.i 64) "c4" "b", .binop "f1" "mul" (.i 64) "c4" "f", .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("s1", .i 64), ("b1", .i 64), ("f1", .i 64)] }
/-- The words are in blocks of 2 or of 1. -/
def faDone : MBlock :=
  { label := "done", args := [], ops := #[.const "c2" (.i 64) 2, .icmp "co" 0 (.i 64) "s" "c2"], term := .condBr "co" "odd" [] "end" [] }
def faOdd : MBlock :=
  { label := "odd", args := [], ops := #[.call "r2" (.i 64) fwd2Name [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("b", .i 64), ("f", .i 64)]],
    term := .br "end" [] }
def faEnd : MBlock := { label := "end", args := [], ops := #[], term := .ret ("n", .i 64) }

def fwdAllName : String := "pg_fft_fwdall"
/-- `pg_fft_fwdall(ap, tp, p, s, n, first, h)`. -/
def fwdAllFn : MFunc :=
  { name := fwdAllName, params := [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64], ret := .i 64,
    blocks := [faEntry, headX ["s", "b", "f"], faBody, faDone, faOdd, faEnd] }

theorem fwdAllFn_spec {f : Prime} (hf : PrimeOk f) (h4 : FwdSpec tot f (call (sym fwdName))) (h2 : Fwd2Spec tot f (call (sym fwd2Name)))
    (G : Nat) : FwdAllSpec tot f (runFn tot T call G fwdAllFn) := by
  obtain ⟨W4, h4⟩ := h4
  obtain ⟨W2, h2⟩ := h2
  intro m ap tp L k n first as ts hinv hnla hL hn hM la ha ht wa wt hap
  have hasp : 0 < as.length := by rw [la]; exact Nat.mul_pos hn (Nat.pow_pos (by decide))
  have npos : ∀ {n' k' : Nat} {cs : List Nat}, cs.length = n' * k' → cs.length = as.length → 0 < n' := fun {n' k' cs} h1 h2 =>
    Nat.pos_of_ne_zero fun h => by rw [h, Nat.zero_mul] at h1; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp ts := wt
  have h64 := wa.1.lt
  have hap' := hap
  unfold Apart at hap'
  refine fills_func (b := faEntry) (rest := [headX ["s", "b", "f"], faBody, faDone, faOdd, faEnd]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [faEntry]
  refine op_const (v := 0) (op_nil ?_)
  simp only [Exits]
  have hk0 := layers_le hn hL hM
  have hk : k / 2 < 2 ^ 64 := by omega
  refine forX_enters (bd := faBody) (xs := ["s", "b", "f"]) (ys := ["s1", "b1", "f1"]) (n := k / 2)
    (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("n", argWord (k / 2))])
    (D := fun j vs m' => ∃ k' n' f' cs, vs = [argWord (2 ^ k'), argWord n', argWord f'] ∧ k' + 2 * j = k ∧ cs.length = n' * 2 ^ k' ∧
      cs.length = as.length ∧ (0 < k' → (f' + n') * 2 ^ (k' - 1) ≤ 2 ^ L) ∧ (∀ x ∈ cs, x < 4 * f.p) ∧ WordsAt m' ap cs ∧
      Writes (enter m) m' ap (8 * as.length) ∧ ∀ zs, FwdK f L k' n' f' cs zs → FwdK f L k n first as zs)
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl hk (by simp) ?_ ?_ (zs := ["s0", "b0", "f0"])
    (vs := [argWord (2 ^ k), argWord n, argWord first])
    (by look []) rfl rfl ⟨by look [], by look [], by look [], trivial⟩ ⟨by look [], by look [], by look [], by look [], trivial⟩
    ⟨k, n, first, as, rfl, rfl, la, rfl, hM, ha, wa, .refl _ _ _, fun _ h => h⟩
  · rintro j vs regs m' hj - rj hK hX ⟨k', n', f', cs, rfl, e1, lc, la', hM', hc, wc, H, hz⟩
    obtain ⟨rap, rtp, rp, rn, -⟩ := id hK
    obtain ⟨rs, rb, rf, -⟩ := hX
    dsimp only at rap rtp rp rn rs rb rf
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    obtain ⟨k', rfl⟩ : ∃ i, k' = i + 2 := ⟨k' - 2, by omega⟩
    have hM2 : 2 * (f' + n') ≤ 2 ^ L := by
      have h1 := hM' (by omega)
      have h2 : (f' + n') * 2 ≤ (f' + n') * 2 ^ (k' + 2 - 1) :=
        Nat.mul_le_mul_left _ (by rw [show k' + 2 - 1 = k' + 1 by omega, Nat.pow_succ]; have := Nat.pow_pos (n := k') (show 0 < 2 by decide); omega)
      omega
    rw [pow_two] at lc rs
    have hq : 0 < 2 ^ k' := Nat.pow_pos (by decide)
    have hs : 4 * 2 ^ k' < 2 ^ 64 := by
      have : 2 ^ (k' + 2) ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (by omega)
      rw [pow_two] at this; omega
    have c1 := h4 m' ap tp L k' n' f' cs ts hi hN hL (npos lc la') hM2 lc hc ht wc wt' (by rw [la']; exact hap)
    simp only [faBody]
    refine op_const (v := 4) (op_udiv (x := 4 * 2 ^ k') (y := 4) (by look [rs]) (by look []) hs (by decide) (by decide) ?_)
    rw [Nat.mul_div_cancel_left _ (by decide)]
    refine call_fills [argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ k'), argWord n', argWord f'] (by run_ops [rap, rtp, rp, rb, rf]) c1
      fun m1 v zs W lz w1 ⟨_, hz'⟩ => ?_
    obtain ⟨b1, b2⟩ := fwdPost_bound hf hz' lc hc
    refine op_mul (x := 4) (y := n') (by look []) (by look [rb]) (op_mul (x := 4) (y := f') (by look []) (by look [rf]) ?_)
    refine op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [],
      [argWord (2 ^ k'), argWord (4 * n'), argWord (4 * f')], rfl, ⟨by look [], by look [], by look [], trivial⟩,
      k', 4 * n', 4 * f', zs, rfl, by omega, b1, lz.trans la', node_next hM', b2, w1, H.trans (W.widen (by omega) (by omega)),
      fun zs' h => hz _ (fwdK_step hz' h)⟩))
  · rintro vs regs m' - - hK hX ⟨k', n', f', cs, rfl, e1, lc, la', hM', hc, wc, H, hz⟩
    obtain ⟨rap, rtp, rp, rn, -⟩ := id hK
    obtain ⟨rs, rb, rf, -⟩ := hX
    dsimp only at rap rtp rp rn rs rb rf
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    have hend : ∀ (regs : Regs) (m1 : MemoryState), regs "n" = some (argWord (k / 2)) → FillQ m ap as.length (FwdK f L k n first as)
        (argWord (k / 2), m1) → Enters tot T call fwdAllFn.blocks (FillQ m ap as.length (FwdK f L k n first as)) regs m1 "end" [] := by
      intro regs m1 rn hQ
      simp only [Enters, show blockOf fwdAllFn.blocks "end" = some faEnd from rfl, faEnd, List.mapM_nil, bindInto, Option.pure_def]
      exact Safe.step (.ok ⟨_, rn, hQ⟩)
    simp only [Enters, show blockOf fwdAllFn.blocks "done" = some faDone from rfl, faDone, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step ?_
    have hk2 : k' = 0 ∨ k' = 1 := by omega
    have hs : 2 ^ k' < 2 ^ 64 := by rcases hk2 with rfl | rfl <;> decide
    run_ops [rs, word_eq hs (show 2 < 2 ^ 64 by decide)]
    refine .ok ⟨2 ^ k' = 2, inferInstance, by look [argBit], fun h => ?_, fun h => ?_⟩
    · obtain rfl : k' = 1 := by rcases hk2 with rfl | rfl <;> simp at h ⊢
      simp only [Enters, show blockOf fwdAllFn.blocks "odd" = some faOdd from rfl, faOdd, List.mapM_nil, bindInto, Option.pure_def]
      refine Safe.step ?_
      have hM1 := hM' (by decide)
      simp only [Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hM1
      refine call_fills [argPtr ap, argPtr tp, argWord f.p, argWord n', argWord f'] (by run_ops [rap, rtp, rp, rb, rf])
        (h2 m' ap tp L n' f' cs ts hi hN hL (npos lc la') hM1 lc hc ht wc wt' (by rw [la']; exact hap)) fun m1 v zs W lz w1 ⟨_, hz'⟩ => op_nil ?_
      exact hend _ _ (by look [rn]) (fills_ret hnla (H.trans (W.widen (by omega) (by omega))) w1 (lz.trans la') (hz _ hz'))
    · obtain rfl : k' = 0 := by rcases hk2 with rfl | rfl <;> simp at h ⊢
      exact hend _ _ (by look [rn]) (fills_ret hnla H wc la' (hz _ fwdK_zero))

/-! ## The backward driver -/

def iaEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("s0", .i 64), ("b0", .i 64), ("f0", .i 64), ("n", .i 64)],
    ops := #[.const "z" (.i 64) 0, .const "c2" (.i 64) 2, .icmp "co" 0 (.i 64) "s0" "c2"], term := .condBr "co" "odd" [] "start" [] }
def iaOdd : MBlock :=
  { label := "odd", args := [],
    ops := #[.call "r2" (.i 64) inv2Name [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("b0", .i 64), ("f0", .i 64)]], term := .br "start" [] }
def iaStart : MBlock :=
  { label := "start", args := [], ops := #[], term := .br "head" [("z", .i 64), ("s0", .i 64), ("b0", .i 64), ("f0", .i 64)] }
def iaBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c4" (.i 64) 4, .binop "b1" "udiv" (.i 64) "b" "c4", .binop "f1" "udiv" (.i 64) "f" "c4",
      .call "r" (.i 64) invName [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("s", .i 64), ("b1", .i 64), ("f1", .i 64)],
      .binop "s1" "mul" (.i 64) "c4" "s", .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("s1", .i 64), ("b1", .i 64), ("f1", .i 64)] }

def invAllName : String := "pg_fft_invall"
/-- `pg_fft_invall(ap, tp, p, s, b, i, h)`. -/
def invAllFn : MFunc :=
  { name := invAllName, params := [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64, .i 64], ret := .i 64,
    blocks := [iaEntry, iaOdd, iaStart, headX ["s", "b", "f"], iaBody, nDone] }

theorem four_pow (h : Nat) : 4 ^ h = 2 ^ (2 * h) := by rw [Nat.pow_mul]

/-- The nodes of the blocks after `i` of the layers from below. -/
theorem nodes_le {L e h n first i : Nat} (hM : 0 < e + 2 * h → (first + n) * 2 ^ (e + 2 * h - 1) ≤ 2 ^ L) (hi : i < h) :
    2 * (4 ^ i * first + 4 ^ i * n) ≤ 2 ^ L := by
  have h1 := hM (by omega)
  have h2 : 2 * 4 ^ i ≤ 2 ^ (e + 2 * h - 1) := by
    rw [four_pow, Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by omega)
  calc 2 * (4 ^ i * first + 4 ^ i * n) = (first + n) * (2 * 4 ^ i) := by grind
    _ ≤ _ := Nat.mul_le_mul_left _ h2
    _ ≤ _ := h1

theorem invAllFn_spec {f : Prime} (hf : PrimeOk f) (h4 : InvSpec tot f (call (sym invName))) (h2 : Inv2Spec tot f (call (sym inv2Name)))
    (G : Nat) : InvAllSpec tot f (runFn tot T call G invAllFn) := by
  obtain ⟨W4, h4⟩ := h4
  obtain ⟨W2, h2⟩ := h2
  intro m ap tp L e h n first as ts hinv hnla hL hn he hM la ha ht wa wt hap
  have npos : ∀ i, 0 < 4 ^ i * n := fun i => Nat.mul_pos (Nat.pow_pos (by decide)) hn
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp ts := wt
  have h64 := wa.1.lt
  have hap' := hap
  unfold Apart at hap'
  have hk0 := layers_le hn hL hM
  have hL' : 2 ^ L ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hL
  have hlen : ∀ j, j ≤ h → 4 ^ (h - j) * n * 2 ^ (e + 2 * j) = as.length := fun j hj => by
    rw [la, four_pow, show e + 2 * h = 2 * (h - j) + (e + 2 * j) by omega, Nat.pow_add 2 (2 * (h - j))]; grind
  refine fills_func (b := iaEntry) (rest := [iaOdd, iaStart, headX ["s", "b", "f"], iaBody, nDone]) rfl rfl ?_ G
  -- the loop, after the layer of pairs
  have loop : ∀ (regs : Regs) (m1 : MemoryState) (cs : List Nat), regs "z" = some (argWord 0) →
      Keep [("s0", argWord (2 ^ e)), ("b0", argWord (4 ^ h * n)), ("f0", argWord (4 ^ h * first)), ("ap", argPtr ap), ("tp", argPtr tp),
        ("p", argWord f.p), ("n", argWord h)] regs → InvK f L e (4 ^ h * n) (4 ^ h * first) as cs → WordsAt m1 ap cs →
      Writes (enter m) m1 ap (8 * as.length) →
      Enters tot T call invAllFn.blocks (FillQ m ap as.length (InvK f L (e + 2 * h) n first as)) regs m1 "start" [] := by
    intro regs m1 cs rz hR hcs w1 W1
    obtain ⟨g1, g2, g3, hK⟩ := hR
    simp only [Enters, show blockOf invAllFn.blocks "start" = some iaStart from rfl, iaStart, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step (op_nil ?_)
    simp only [Exits]
    refine forX_enters (bd := iaBody) (xs := ["s", "b", "f"]) (ys := ["s1", "b1", "f1"]) (n := h)
      (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("n", argWord h)])
      (D := fun j vs m' => j ≤ h ∧ ∃ cs, vs = [argWord (2 ^ (e + 2 * j)), argWord (4 ^ (h - j) * n), argWord (4 ^ (h - j) * first)] ∧
        InvK f L (e + 2 * j) (4 ^ (h - j) * n) (4 ^ (h - j) * first) as cs ∧ WordsAt m' ap cs ∧ Writes (enter m) m' ap (8 * as.length))
      rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by omega) (by simp) ?_ ?_ (zs := ["s0", "b0", "f0"])
      (vs := [argWord (2 ^ e), argWord (4 ^ h * n), argWord (4 ^ h * first)])
      rz rfl rfl ⟨g1, g2, g3, trivial⟩ hK ⟨Nat.zero_le _, cs, rfl, hcs, w1, W1⟩
    · rintro j vs regs m' hj - rj hK hX ⟨-, cs, rfl, hcs, wc, H⟩
      obtain ⟨rap, rtp, rp, rn, -⟩ := id hK
      obtain ⟨rs, rb, rf, -⟩ := hX
      dsimp only at rap rtp rp rn rs rb rf
      have hi := H.heapInv hinv'
      have hN := H.nla hnla.depth_succ
      have wt' := H.wordsAt wt (by omega)
      have lj := hlen j (by omega)
      obtain ⟨lc, hc⟩ := invK_bound hf hcs lj.symm ha
      rw [lj] at lc
      have hM2 := nodes_le hM (show h - (j + 1) < h by omega)
      have hp : 4 ^ (h - j) = 4 * 4 ^ (h - (j + 1)) := by
        rw [show h - j = h - (j + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have l1 := hlen (j + 1) hj
      rw [show e + 2 * (j + 1) = e + 2 * j + 2 by omega, pow_two] at l1
      rw [show e + 2 * (j + 1) = e + 2 * j + 2 by omega]
      have hs' : 2 ^ (e + 2 * j + 2) = 4 * 2 ^ (e + 2 * j) := pow_two _
      rw [hs']
      rw [hp, Nat.mul_assoc] at rb rf
      rw [hp, Nat.mul_assoc, Nat.mul_assoc] at hcs
      have np := npos (h - (j + 1))
      generalize 4 ^ (h - (j + 1)) * n = n' at *
      generalize 4 ^ (h - (j + 1)) * first = f' at *
      have c1 := h4 m' ap tp L (e + 2 * j) n' f' cs ts hi hN hL np (by omega) (by rw [lc, l1]) hc ht wc wt' (by rw [lc]; exact hap)
      simp only [iaBody]
      refine op_const (v := 4) (op_udiv (x := 4 * n') (y := 4) (by look [rb]) (by look []) (by omega) (by decide) (by decide) ?_)
      refine op_udiv (x := 4 * f') (y := 4) (by look [rf]) (by look []) (by omega) (by decide) (by decide) ?_
      rw [Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]
      refine call_fills [argPtr ap, argPtr tp, argWord f.p, argWord (2 ^ (e + 2 * j)), argWord n', argWord f'] (by run_ops [rap, rtp, rp, rs]) c1
        fun m1 v zs W lz w1 ⟨_, hz'⟩ => ?_
      refine op_mul (x := 4) (y := 2 ^ (e + 2 * j)) (by look []) (by look [rs]) ?_
      exact op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [],
        [argWord (4 * 2 ^ (e + 2 * j)), argWord n', argWord f'], rfl, ⟨by look [], by look [], by look [], trivial⟩,
        hj, zs, rfl, invK_step hcs hz', w1, H.trans (W.widen (by omega) (by omega))⟩))
    · rintro vs regs m' - - hK - ⟨-, cs, -, hcs, wc, H⟩
      rw [Nat.sub_self, Nat.pow_zero, Nat.one_mul, Nat.one_mul] at hcs
      exact done_enters rfl hK.2.2.2.1 (fills_ret hnla H wc ((invK_bound hf hcs la ha).1.trans la.symm) hcs)
  refine Safe.step ?_
  have hs : 2 ^ e < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [iaEntry]
  refine op_const (v := 0) (op_const (v := 2) (op_cmp (x := 2 ^ e) (y := 2) (by look []) (by look []) hs (by decide) (op_nil ?_)))
  refine ⟨2 ^ e = 2, inferInstance, by look [], fun he' => ?_, fun he' => ?_⟩
  · obtain rfl : e = 1 := by rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp at he' ⊢
    simp only [Enters, show blockOf invAllFn.blocks "odd" = some iaOdd from rfl, iaOdd, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step ?_
    have hM1 : 4 ^ h * first + 4 ^ h * n ≤ 2 ^ L := by
      have := hM (by omega)
      rw [show 1 + 2 * h - 1 = 2 * h by omega, ← four_pow] at this
      calc _ = (first + n) * 4 ^ h := by grind
        _ ≤ _ := this
    refine call_fills [argPtr ap, argPtr tp, argWord f.p, argWord (4 ^ h * n), argWord (4 ^ h * first)] (by run_ops [])
      (h2 (enter m) ap tp L _ _ as ts hinv' hnla.depth_succ hL (npos h) hM1 (hlen 0 (Nat.zero_le _)).symm ha ht wa wt hap)
      fun m1 v zs W lz w1 ⟨_, hz'⟩ => op_nil ?_
    exact loop _ m1 zs (by look []) ⟨by look [], by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩ hz' w1 W
  · obtain rfl : e = 0 := by rcases (show e = 0 ∨ e = 1 by omega) with rfl | rfl <;> simp at he' ⊢
    exact loop _ _ as (by look []) ⟨by look [], by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩ invK_zero wa
      (.refl _ _ _)

end PureVeir.Proof.Mpn.Fft
