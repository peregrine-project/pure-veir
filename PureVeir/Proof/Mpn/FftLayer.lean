module

public import PureVeir.Proof.Mpn.FftQuad
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The forward layers

`pg_fft_fwd` meets `FwdSpec`: a loop over the blocks, which reads the three factors of a node and calls `pg_fft_bf4`. `pg_fft_fwd2`
meets `Fwd2Spec`. A table with `TabIs` is the table of `FftWord.lean` (`TabIs.eq`), so the words are those of `fwd4` and `fwd2`.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Lean.Grind
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## The table -/

/-- There is only one table. -/
theorem TabIs.eq {f : Prime} (hf : PrimeOk f) {L : Nat} {ts : List Nat} (h : TabIs f L ts) : ts = tabWords (table f L) := by
  have h' := table_tabIs hf L
  have h6 := hf.six
  haveI : NeZero f.p := ⟨by omega⟩
  have key : ∀ i, i < 2 ^ L → ts.getD (2 * i) 0 = (tabWords (table f L)).getD (2 * i) 0 := by
    intro i hi
    obtain ⟨a1, -, a3⟩ := h.2 i hi
    obtain ⟨b1, -, b3⟩ := h'.2 i hi
    have e := (a3 (Fin f.p) (Fin.ext (Nat.mod_self _))).trans (b3 (Fin f.p) (Fin.ext (Nat.mod_self _))).symm
    have e := congrArg Fin.val e
    change _ % f.p = _ % f.p at e
    rwa [Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1] at e
  rw [← arr_self ts, ← arr_self (tabWords (table f L)), h.1, h'.1]
  refine arr_congr fun i hi => ?_
  have hk := key (i / 2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with h0 | h0
  · rwa [show 2 * (i / 2) = i by omega] at hk
  · have a2 := (h.2 (i / 2) (by omega)).2.1
    have b2 := (h'.2 (i / 2) (by omega)).2.1
    rw [show 2 * (i / 2) + 1 = i by omega] at a2 b2
    rw [a2, b2, hk]

/-- The factor of a node in memory. -/
theorem tw_words {f : Prime} {L i : Nat} {m : MemoryState} {tp : Nat} (h : WordsAt m tp (tabWords (table f L))) (hi : i < 2 ^ L) :
    (twAt (table f L) i).q < 2 ^ 64 ∧ (twAt (table f L) i).w < 2 ^ 64 ∧ ∀ {sg : IntegerType.Signedness},
      (T (.i 64)).val = .integerType ⟨64, sg⟩ → HeapInv m →
      m.llvmLoad (ptrAt (tp + 16 * i)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (twAt (table f L) i).w))) ∧
      m.llvmLoad (ptrAt (tp + 16 * i + 8)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (twAt (table f L) i).q))) := by
  have hl : (tabWords (table f L)).length = 2 * 2 ^ L := by rw [tabWords_length, table_length]
  obtain ⟨e1, e2⟩ := tabWords_getD (table f L) i
  rw [arr_eq hl] at h
  have g1 := arr_word h (k := 2 * i) (by omega)
  have g2 := arr_word h (k := 2 * i + 1) (by omega)
  rw [e1] at g1; rw [e2] at g2
  refine ⟨g2, g1, fun hT hinv => ?_⟩
  have l1 := load_arr hT hinv h (k := 2 * i) (by omega)
  have l2 := load_arr hT hinv h (k := 2 * i + 1) (by omega)
  rw [e1] at l1; rw [e2] at l2
  exact ⟨by rwa [show tp + 16 * i = tp + 8 * (2 * i) by omega], by rwa [show tp + 16 * i + 8 = tp + 8 * (2 * i + 1) by omega]⟩

/-! ## Blocks in memory -/

theorem blocks_length {M : Nat} {op : Nat → List Nat → List Nat} (ho : ∀ i a, (op i a).length = M) :
    ∀ (n first : Nat) (a : List Nat), (blocks M op n first a).length = n * M
  | 0, _, _ => by simp [blocks]
  | n + 1, first, a => by rw [blocks, List.length_append, ho, blocks_length ho n, Nat.succ_mul, Nat.add_comm]

theorem blocks_snoc {M : Nat} {op : Nat → List Nat → List Nat} : ∀ (n first : Nat) (a : List Nat),
    blocks M op (n + 1) first a = blocks M op n first a ++ op (first + n) ((a.drop (n * M)).take M)
  | 0, first, a => by simp [blocks]
  | n + 1, first, a => by
    rw [blocks, blocks_snoc n (first + 1) (a.drop M), blocks, List.append_assoc, List.drop_drop,
      show first + 1 + n = first + (n + 1) by omega, show M + n * M = (n + 1) * M by rw [Nat.succ_mul, Nat.add_comm]]

/-- `j` of the blocks are done. -/
def Blk (m : MemoryState) (ap M : Nat) (op : Nat → List Nat → List Nat) (first : Nat) (as : List Nat) (j : Nat) : Prop :=
  WordsAt m ap (blocks M op j first as ++ as.drop (j * M))

theorem Blk.zero {m : MemoryState} {ap M first : Nat} {op : Nat → List Nat → List Nat} {as : List Nat} (h : WordsAt m ap as) :
    Blk m ap M op first as 0 := by simpa [Blk, blocks] using h

section
variable {m m' : MemoryState} {ap M n j first : Nat} {op : Nat → List Nat → List Nat} {as : List Nat}

theorem blk_le (hj : j < n) (M : Nat) : j * M + M ≤ n * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hj

/-- The next block, before its step. -/
theorem Blk.next (h : Blk m ap M op first as j) (ho : ∀ i a, (op i a).length = M) (la : as.length = n * M) (hj : j < n) :
    WordsAt m (ap + 8 * (j * M)) ((as.drop (j * M)).take M) ∧ ((as.drop (j * M)).take M).length = M := by
  have := blk_le hj M
  have h2 := (wordsAt_append h).2
  rw [blocks_length ho] at h2
  exact ⟨h2.take M, by rw [List.length_take, List.length_drop, la]; omega⟩

/-- One more block. -/
theorem Blk.step (h : Blk m ap M op first as j) (ho : ∀ i a, (op i a).length = M) (la : as.length = n * M) (hj : j < n)
    (W : Writes m m' (ap + 8 * (j * M)) (8 * M)) (w : WordsAt m' (ap + 8 * (j * M)) (op (first + j) ((as.drop (j * M)).take M))) :
    Blk m' ap M op first as (j + 1) := by
  have hle := blk_le hj M
  obtain ⟨h1, h2⟩ := wordsAt_append h
  have hl : LiveHolds m' ap (8 * (n * M)) := by
    have := W.live h.1
    rw [List.length_append, blocks_length ho, List.length_drop, la] at this
    rwa [show j * M + (n * M - j * M) = n * M by omega] at this
  rw [blocks_length ho] at h2
  have h3 := h2.drop (k := M) (by rw [List.length_drop, la]; omega)
  rw [List.drop_drop, ← Nat.succ_mul] at h3
  have hs : (j + 1) * M = j * M + M := Nat.succ_mul j M
  have e : ap + 8 * (j * M) + 8 * M = ap + 8 * ((j + 1) * M) := by omega
  rw [e] at h3
  unfold Blk
  rw [blocks_snoc]
  refine wordsAt_join (hl.sub (by omega) ?_) (wordsAt_join (hl.sub (by omega) ?_) (W.wordsAt h1 (.inl ?_)) ?_) ?_
  · rw [List.length_append, blocks_length ho, ho, List.length_drop, la]; omega
  · rw [blocks_length ho, ho]; omega
  · rw [blocks_length ho]; exact Nat.le_refl _
  · rwa [blocks_length ho]
  · rw [List.length_append, blocks_length ho, ho, ← hs]
    exact W.wordsAt h3 (.inr (by omega))

theorem Blk.last (h : Blk m ap M op first as n) (la : as.length = n * M) : WordsAt m ap (blocks M op n first as) := by
  unfold Blk at h
  rwa [List.drop_eq_nil_of_le (by omega), List.append_nil] at h
end

theorem quad_length (q : Nat) (F : Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat) (a : List Nat) : (quad q F a).length = 4 * q := by
  simp [quad]; omega

/-! ## Two layers forward -/

def fwEntry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("q", .i 64), ("n", .i 64), ("i0", .i 64)],
    ops := #[.const "e32" (.i 64) 32, .binop "s" "mul" (.i 64) "e32" "q", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }
/-- The factors of the nodes `i`, `2i`, `2i + 1`, where `ti` is `16 i`. -/
def twLoads : List MOp :=
  [.const "c8" (.i 64) 8, .const "c16" (.i 64) 16, .binop "ti" "mul" (.i 64) "c16" "i", .gepDyn "t1" "tp" "ti", .gepDyn "u1" "t1" "c8",
    .gepDyn "t2" "t1" "ti", .gepDyn "u2" "t2" "c8", .gepDyn "t3" "t2" "c16", .gepDyn "u3" "t3" "c8", .load "w1" (.i 64) "t1",
    .load "q1" (.i 64) "u1", .load "w2" (.i 64) "t2", .load "q2" (.i 64) "u2", .load "w3" (.i 64) "t3", .load "q3" (.i 64) "u3"]
def fwBody : MBlock :=
  { label := "body", args := [],
    ops := (.binop "o" "mul" (.i 64) "s" "j" :: .gepDyn "a" "ap" "o" :: .binop "i" "add" (.i 64) "i0" "j" :: (twLoads ++
      [.call "r" (.i 64) bf4Name [("a", .ptr), ("q", .i 64), ("p", .i 64), ("w1", .i 64), ("q1", .i 64), ("w2", .i 64), ("q2", .i 64),
        ("w3", .i 64), ("q3", .i 64)], .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"]) : List MOp).toArray,
    term := .br "head" [("j1", .i 64)] }

def fwdName : String := "pg_fft_fwd"
/-- `pg_fft_fwd(ap, tp, p, q, n, first)`. -/
def fwdFn : MFunc :=
  { name := fwdName, params := [.ptr, .ptr, .i 64, .i 64, .i 64, .i 64], ret := .i 64, blocks := [fwEntry, forHead, fwBody, forDone] }

theorem tw_loads {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {os : List MOp} {regs : Regs}
    {m : MemoryState} {f : Prime} {L i tp : Nat} {R : Regs × MemoryState → Prop} (hinv : HeapInv m)
    (wt : WordsAt m tp (tabWords (table f L))) (hi : 2 * i + 1 < 2 ^ L) (ri : regs "i" = some (argWord i)) (rt : regs "tp" = some (argPtr tp))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["c8", "c16", "ti", "t1", "u1", "t2", "u2", "t3", "u3", "w1", "q1", "w2", "q2", "w3",
          "q3"].contains x.1) = true → Keep K regs → Keep K regs') →
      Keep [("w1", argWord (twAt (table f L) i).w), ("q1", argWord (twAt (table f L) i).q),
        ("w2", argWord (twAt (table f L) (2 * i)).w), ("q2", argWord (twAt (table f L) (2 * i)).q),
        ("w3", argWord (twAt (table f L) (2 * i + 1)).w), ("q3", argWord (twAt (table f L) (2 * i + 1)).q)] regs' →
      Runs tot (execOps T call os (regs', m)) R) : Runs tot (execOps T call (twLoads ++ os) (regs, m)) R := by
  obtain ⟨-, -, l1⟩ := tw_words (T := T) wt (i := i) (by omega)
  obtain ⟨-, -, l2⟩ := tw_words (T := T) wt (i := 2 * i) (by omega)
  obtain ⟨-, -, l3⟩ := tw_words (T := T) wt (i := 2 * i + 1) hi
  obtain ⟨a1, b1⟩ := l1 hT hinv
  obtain ⟨a2, b2⟩ := l2 hT hinv
  obtain ⟨a3, b3⟩ := l3 hT hinv
  rw [show tp + 16 * (2 * i) = tp + 16 * i + 16 * i by omega] at a2 b2
  rw [show tp + 16 * (2 * i + 1) = tp + 16 * i + 16 * i + 16 by omega] at a3 b3
  simp only [twLoads, List.cons_append, List.nil_append]
  refine op_const (v := 8) (op_const (v := 16) (op_mul (x := 16) (y := i) (by look []) (by look [ri]) ?_))
  refine op_gep (p := tp) (x := 16 * i) (by look [rt]) (by look []) (op_gep (x := 8) (by look []) (by look []) ?_)
  refine op_gep (p := tp + 16 * i) (x := 16 * i) (by look []) (by look []) (op_gep (x := 8) (by look []) (by look []) ?_)
  refine op_gep (p := tp + 16 * i + 16 * i) (x := 16) (by look []) (by look []) (op_gep (x := 8) (by look []) (by look []) ?_)
  refine op_load (by look []) a1 (op_load (by look []) b1 (op_load (by look []) a2 (op_load (by look []) b2
    (op_load (by look []) a3 (op_load (by look []) b3 ?_)))))
  exact h _ (fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK)
    ⟨by look [], by look [], by look [], by look [], by look [], by look [], trivial⟩

theorem fwdFn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hB : QuadSpec tot bf4 (call (sym bf4Name))) (G : Nat) : FwdSpec tot f (runFn tot T call G fwdFn) := by
  refine ⟨fwdW f, ?_⟩
  intro m ap tp L e n first as ts hinv hnla hL _ hn la _ ht wa wt hap
  have hlt := hf.lt
  have hpost := And.intro (show _ = fwdW f as ts e n first by unfold fwdW; rw [ht.log]) (fwd_post hf (q := 2 ^ e) (as := as) hn)
  obtain rfl := ht.eq hf
  have he : 0 < 2 ^ e := Nat.pow_pos (by decide)
  generalize 2 ^ e = q at la hpost he ⊢
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp (tabWords (table f L)) := wt
  have h64 := wa.1.lt
  have hnl : n ≤ as.length := by rw [la]; exact Nat.le_mul_of_pos_right n (by omega)
  have ho : ∀ i a, (fwd4 f.p (table f L) q i a).length = 4 * q := fun i a => quad_length _ _ _
  unfold Apart at hap
  refine fills_func (b := fwEntry) (rest := [forHead, fwBody, forDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [fwEntry]
  run_ops []
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := fwBody) (n := n) (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("q", argWord q),
      ("n", argWord n), ("i0", argWord first), ("s", argWord (32 * q))])
    (D := fun j m' => Blk m' ap (4 * q) (fwd4 f.p (table f L) q) first as j ∧ Writes (enter m) m' ap (8 * as.length))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ ⟨.zero wa, .refl _ _ _⟩
  · intro j regs m' hj rj hK ⟨D, H⟩
    obtain ⟨rap, rtp, rp, rq, rn, ri, rs, -⟩ := id hK
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    obtain ⟨wb, lb⟩ := D.next ho la hj
    have hle := blk_le hj (4 * q)
    have e1 : 32 * q * j = 8 * (j * (4 * q)) := by
      rw [show 32 * q = 8 * (4 * q) by omega, Nat.mul_assoc, Nat.mul_comm (4 * q)]
    simp only [fwBody, List.toList_toArray]
    refine op_mul (x := 32 * q) (y := j) (by look [rs]) (by look [rj]) (op_gep (p := ap) (x := 32 * q * j) (by look [rap]) (by look []) ?_)
    rw [e1]
    refine op_add (x := first) (y := j) (by look [ri]) (by look [rj]) ?_
    refine tw_loads hT hi wt' (i := first + j) (by omega) (by look []) (by look [rtp]) fun regs1 keep1 hW => ?_
    have hK1 := keep1 [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("q", argWord q),
      ("n", argWord n), ("i0", argWord first), ("s", argWord (32 * q))] rfl (by keep hK)
    obtain ⟨ra, rj1, -⟩ := keep1 [("a", argPtr (ap + 8 * (j * (4 * q)))), ("j", argWord j)] rfl ⟨by look [], by look [rj], trivial⟩
    obtain ⟨x1, x2, x3, x4, x5, x6, -⟩ := hW
    obtain ⟨-, -, kp, kq, -⟩ := id hK1
    dsimp only at x1 x2 x3 x4 x5 x6 ra rj1 kp kq
    refine call_fills [argPtr (ap + 8 * (j * (4 * q))), argWord q, argWord f.p, argWord (twAt (table f L) (first + j)).w,
      argWord (twAt (table f L) (first + j)).q, argWord (twAt (table f L) (2 * (first + j))).w,
      argWord (twAt (table f L) (2 * (first + j))).q, argWord (twAt (table f L) (2 * (first + j) + 1)).w,
      argWord (twAt (table f L) (2 * (first + j) + 1)).q]
      (by simp only [List.mapM_cons, List.mapM_nil, x1, x2, x3, x4, x5, x6, ra, kp, kq, Option.bind_eq_bind, Option.bind_some, Option.pure_def])
      (hB m' _ q f.p _ _ _ _ hi hN (by omega) (tw_words (T := T) wt' (by omega)).1 (tw_words (T := T) wt' (by omega)).1
        (tw_words (T := T) wt' (by omega)).1 lb wb) fun m1 v zs W _ w1 hz => ?_
    subst hz
    refine op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj1]) (by look []) (op_nil ⟨by keep hK1, by look [],
      D.step ho la hj W w1, H.trans (W.widen (by omega) (by omega))⟩))
  · intro m' ⟨D, H⟩
    exact fills_ret hnla H (D.last la) (by rw [blocks_length ho, la]) hpost
  · run_ops [Keep]

/-! ## One layer of pairs forward -/

/-- Two words, one after the other. -/
theorem store_pair {m : MemoryState} {a u v : Nat} (hinv : HeapInv m) (hl : LiveHolds m a 16) (hu : u < 2 ^ 64) (hv : v < 2 ^ 64) :
    ∃ m1 m2, m.llvmStore (ptrAt a) (.int 64 (.val (BitVec.ofNat 64 u))) = .ok m1 ∧
      m1.llvmStore (ptrAt (a + 8)) (.int 64 (.val (BitVec.ofNat 64 v))) = .ok m2 ∧ Writes m m2 a 16 ∧ WordsAt m2 a [u, v] := by
  obtain ⟨m1, s1, W1, w1⟩ := store_limb hinv (hl.sub (Nat.le_refl _) (by omega)) hu
  obtain ⟨m2, s2, W2, w2⟩ := store_limb (W1.heapInv hinv) ((W1.live hl).sub (a' := a + 8) (by omega) (by omega)) hv
  refine ⟨m1, m2, s1, s2, (W1.widen (by omega) (by omega)).trans (W2.widen (by omega) (by omega)), ?_⟩
  exact wordsAt_join (xs := [u]) (ys := [v]) (W2.live (W1.live hl)) (W2.wordsAt w1 (.inl (by simp))) (by simpa using w2)

def f2Entry : MBlock :=
  { label := "entry", args := [("ap", .ptr), ("tp", .ptr), ("p", .i 64), ("n", .i 64), ("i0", .i 64)],
    ops := #[.binop "p2" "add" (.i 64) "p" "p", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }
def f2Body : MBlock :=
  { label := "body", args := [],
    ops := (.const "c16" (.i 64) 16 :: .const "c8" (.i 64) 8 :: .binop "o" "mul" (.i 64) "c16" "j" :: .gepDyn "a" "ap" "o" ::
      .gepDyn "b" "a" "c8" :: .binop "i" "add" (.i 64) "i0" "j" :: .binop "ti" "mul" (.i 64) "c16" "i" :: .gepDyn "t" "tp" "ti" ::
      .gepDyn "u" "t" "c8" :: .load "x" (.i 64) "a" :: .load "y" (.i 64) "b" :: .load "w" (.i 64) "t" :: .load "q" (.i 64) "u" ::
      redOp "x1" "x" :: mulOp "y1" "y" "w" "q" :: .binop "r0" "add" (.i 64) "x1" "y1" :: (diffOps "r1" "t0" "x1" "y1" ++
      [.store "r0" (.i 64) "a", .store "r1" (.i 64) "b", .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"]) : List MOp).toArray,
    term := .br "head" [("j1", .i 64)] }

def fwd2Name : String := "pg_fft_fwd2"
/-- `pg_fft_fwd2(ap, tp, p, n, first)`. -/
def fwd2Fn : MFunc :=
  { name := fwd2Name, params := [.ptr, .ptr, .i 64, .i 64, .i 64], ret := .i 64, blocks := [f2Entry, forHead, f2Body, forDone] }

/-- Two words of an array. -/
theorem load_pair {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {m : MemoryState} (hinv : HeapInv m)
    {a : Nat} {x : List Nat} (h : WordsAt m a x) (hl : x.length = 2) : x.getD 0 0 < 2 ^ 64 ∧ x.getD 1 0 < 2 ^ 64 ∧
      m.llvmLoad (ptrAt a) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (x.getD 0 0)))) ∧
      m.llvmLoad (ptrAt (a + 8)) (T (.i 64)) = .ok (.int 64 (.val (BitVec.ofNat 64 (x.getD 1 0)))) := by
  rw [arr_eq hl] at h
  exact ⟨arr_word (n := 2) (g := fun j => x.getD j 0) h (k := 0) (by decide),
    arr_word (n := 2) (g := fun j => x.getD j 0) h (k := 1) (by decide),
    load_arr hT hinv (n := 2) (g := fun j => x.getD j 0) h (k := 0) (by decide),
    load_arr hT hinv (n := 2) (g := fun j => x.getD j 0) h (k := 1) (by decide)⟩

theorem fwd2Fn_spec {f : Prime} (hf : PrimeOk f) {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hS : Scal tot call) (G : Nat) : Fwd2Spec tot f (runFn tot T call G fwd2Fn) := by
  refine ⟨fwd2W f, ?_⟩
  intro m ap tp L n first as ts hinv hnla hL _ hn la _ ht wa wt hap
  have hlt := hf.lt
  have hpost := And.intro (show _ = fwd2W f as ts n first by unfold fwd2W; rw [ht.log]) (fwd2_post hf (as := as) hn)
  obtain rfl := ht.eq hf
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have wa : WordsAt (enter m) ap as := wa
  have wt : WordsAt (enter m) tp (tabWords (table f L)) := wt
  have h64 := wa.1.lt
  have ho : ∀ i a, (fwd2 f.p (table f L) i a).length = 2 := fun i a => rfl
  unfold Apart at hap
  refine fills_func (b := f2Entry) (rest := [forHead, f2Body, forDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [f2Entry]
  run_ops [two_p]
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := f2Body) (n := n) (K := [("ap", argPtr ap), ("tp", argPtr tp), ("p", argWord f.p), ("n", argWord n),
      ("i0", argWord first), ("p2", argWord (2 * f.p))])
    (D := fun j m' => Blk m' ap 2 (fwd2 f.p (table f L)) first as j ∧ Writes (enter m) m' ap (8 * as.length))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ ⟨.zero wa, .refl _ _ _⟩
  · intro j regs m' hj rj hK ⟨D, H⟩
    obtain ⟨rap, rtp, rp, rn, ri, rp2, -⟩ := id hK
    dsimp only at rap rtp rp rn ri rp2
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have wt' := H.wordsAt wt (by omega)
    obtain ⟨wb, lb⟩ := D.next ho la hj
    obtain ⟨hx, hy, lx, ly⟩ := load_pair hT hi wb lb
    obtain ⟨hq, -, l1⟩ := tw_words (T := T) wt' (i := first + j) (by omega)
    obtain ⟨lw, lq⟩ := l1 hT hi
    have D' := fun m1 => D.step (m' := m1) ho la hj
    unfold fwd2 bf2 at D'
    dsimp only at D'
    generalize (as.drop (j * 2)).take 2 = z at hx hy lx ly D' wb lb
    generalize z.getD 0 0 = x at hx lx D'
    generalize z.getD 1 0 = y at hy ly D'
    generalize twAt (table f L) (first + j) = t at hq lw lq D'
    have hl : LiveHolds m' (ap + 8 * (j * 2)) 16 := by have := wb.1; rwa [lb] at this
    obtain ⟨m1, m2, s1, s2, W, w2⟩ := store_pair (u := wAdd (red x (2 * f.p)) (mulLazy y t f.p))
      (v := wAdd (wSub (red x (2 * f.p)) (mulLazy y t f.p)) (2 * f.p)) hi hl (wAdd_lt _ _) (wAdd_lt _ _)
    simp only [f2Body, List.toList_toArray, redOp, mulOp, diffOps, List.cons_append, List.nil_append]
    refine op_const (v := 16) (op_const (v := 8) (op_mul (x := 16) (y := j) (by look []) (by look [rj]) ?_))
    refine op_gep (p := ap) (x := 16 * j) (by look [rap]) (by look []) ?_
    rw [show 16 * j = 8 * (j * 2) by omega]
    refine op_gep (p := ap + 8 * (j * 2)) (x := 8) (by look []) (by look []) ?_
    refine op_add (x := first) (y := j) (by look [ri]) (by look [rj]) (op_mul (x := 16) (y := first + j) (by look []) (by look []) ?_)
    refine op_gep (p := tp) (x := 16 * (first + j)) (by look [rtp]) (by look []) ?_
    refine op_gep (p := tp + 16 * (first + j)) (x := 8) (by look []) (by look []) ?_
    refine op_load (by look []) lx (op_load (by look []) ly (op_load (by look []) lw (op_load (by look []) lq ?_)))
    refine call_red (x := x) (y := 2 * f.p) hS hN (by look []) (by look [rp2]) hx (by omega) ?_
    refine call_mul (x := y) (t := t) (p := f.p) hS hN (by look []) (by look []) (by look []) (by look [rp]) hy hq ?_
    refine op_wAdd (x := red x (2 * f.p)) (y := mulLazy y t f.p) (by look []) (by look []) ?_
    refine op_diff (x := red x (2 * f.p)) (y := mulLazy y t f.p) (z := 2 * f.p) (by look []) (by look [rp2]) (by look []) rfl
      (mulLazy_lt64 _ _ _) ?_
    refine op_store (by look []) (by look []) s1 (op_store (by look []) (by look []) s2 ?_)
    refine op_const (v := 1) (op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [], D' m2 W w2,
      H.trans (W.widen (by omega) (by omega))⟩))
  · intro m' ⟨D, H⟩
    exact fills_ret hnla H (D.last la) (by rw [blocks_length ho, la]) hpost
  · run_ops [Keep]

end PureVeir.Proof.Mpn.Fft
