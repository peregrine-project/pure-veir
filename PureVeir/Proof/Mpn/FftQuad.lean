module

public import PureVeir.Proof.Mpn.FftLoop
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# A block of `4q` words: two layers of butterflies

`quadFn name comp` is the loop over `j < q` on the four quarters of a block; `comp` computes four words from four words. `quadFn_spec`:
when `comp` computes `F`, the function writes `quad q F` exactly. `pg_fft_bf4` (forward) and `pg_fft_bi4` (backward) are the two cases.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## Four quarters in memory -/

/-- The quarter `c` has its first `t c` words from `g c`, the others from `a c`. -/
def Qd (m : MemoryState) (ap q : Nat) (t : Nat → Nat) (g a : Nat → Nat → Nat) : Prop :=
  ∀ c, c < 4 → WordsAt m (ap + 8 * (c * q)) (mix q (t c) (g c) (a c))

/-- `k` of the four quarters are one word further. -/
def adv (j k c : Nat) : Nat := if c < k then j + 1 else j

theorem Qd.store {m : MemoryState} {ap q j k w : Nat} {g a : Nat → Nat → Nat} (h : Qd m ap q (adv j k) g a) (hinv : HeapInv m)
    (hk : k < 4) (hj : j < q) (hw : w < 2 ^ 64) (e : w = g k j) :
    ∃ m', m.llvmStore (ptrAt (ap + 8 * (k * q) + 8 * j)) (.int 64 (.val (BitVec.ofNat 64 w))) = .ok m' ∧
      Writes m m' ap (8 * (4 * q)) ∧ Qd m' ap q (adv j (k + 1)) g a := by
  have h0 := h k hk
  rw [show adv j k k = j by simp [adv]] at h0
  obtain ⟨m', h1, h2, h3⟩ := store_mix hinv h0 hj hw e
  have hkq : k * q + q ≤ 4 * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q hk
  refine ⟨m', h1, h2.widen (by omega) (by omega), fun c hc => ?_⟩
  by_cases hck : c = k
  · subst hck
    rw [show adv j (c + 1) c = j + 1 by simp [adv]]; exact h3
  · rw [show adv j (k + 1) c = adv j k c by unfold adv; split <;> split <;> omega]
    refine h2.wordsAt (h c hc) ?_
    rw [mix_length]
    rcases Nat.lt_or_gt_of_ne hck with h' | h'
    · have : c * q + q ≤ k * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q h'
      omega
    · have : k * q + q ≤ c * q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right q h'
      omega

theorem Qd.adv0 {m : MemoryState} {ap q j : Nat} {g a : Nat → Nat → Nat} (h : Qd m ap q (fun _ => j) g a) : Qd m ap q (adv j 0) g a :=
  fun c hc => by simpa [adv] using h c hc
theorem Qd.adv4 {m : MemoryState} {ap q j : Nat} {g a : Nat → Nat → Nat} (h : Qd m ap q (adv j 4) g a) : Qd m ap q (fun _ => j + 1) g a :=
  fun c hc => by have := h c hc; rwa [show adv j 4 c = j + 1 by simp [adv, hc]] at this

/-- The four quarters as one list. -/
def cat4 (q : Nat) (g : Nat → Nat → Nat) : List Nat := arr q (g 0) ++ arr q (g 1) ++ arr q (g 2) ++ arr q (g 3)

theorem cat4_length (q : Nat) (g : Nat → Nat → Nat) : (cat4 q g).length = 4 * q := by simp [cat4]; omega

theorem Qd.of_cat {m : MemoryState} {ap q : Nat} {g a : Nat → Nat → Nat} (h : WordsAt m ap (cat4 q a)) : Qd m ap q (fun _ => 0) g a := by
  obtain ⟨h, h3⟩ := wordsAt_append h
  obtain ⟨h, h2⟩ := wordsAt_append h
  obtain ⟨h0, h1⟩ := wordsAt_append h
  simp only [List.length_append, arr_length] at h1 h2 h3
  intro c hc
  dsimp only
  rw [mix_zero]
  match c, hc with
  | 0, _ => simpa using h0
  | 1, _ => simpa using h1
  | 2, _ => rwa [Nat.two_mul]
  | 3, _ => rwa [show 3 * q = q + q + q by omega]

theorem Qd.to_cat {m : MemoryState} {ap q : Nat} {g a : Nat → Nat → Nat} (hl : LiveHolds m ap (8 * (4 * q)))
    (h : Qd m ap q (fun _ => q) g a) : WordsAt m ap (cat4 q g) := by
  have h0 := h 0 (by decide)
  have h1 := h 1 (by decide)
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  simp only [mix_self] at h0 h1 h2 h3
  unfold cat4
  refine wordsAt_join (hl.sub (by omega) (by simp; omega)) (wordsAt_join (hl.sub (by omega) (by simp; omega))
    (wordsAt_join (hl.sub (by omega) (by simp; omega)) (by simpa using h0) (by simpa using h1)) ?_) ?_
  · simpa [Nat.two_mul] using h2
  · rw [show 3 * q = q + (q + q) by omega] at h3; simpa using h3

theorem cat4_of {q : Nat} {as : List Nat} (h : as.length = 4 * q) : as = cat4 q fun c j => as.getD (c * q + j) 0 := by
  conv => lhs; rw [arr_eq h, show 4 * q = q + q + q + q by omega, arr_add, arr_add, arr_add]
  simp [cat4, Nat.two_mul, show 3 * q = q + q + q by omega]

/-! ## The function -/

/-- The register names that `comp` may write. -/
def quadTmp : List String := ["b0", "b1", "b2", "b3", "s0", "s1", "s2", "s3", "t0", "t1", "t2", "t3", "d0", "d1", "d2", "d3",
  "y0", "y1", "y2", "y3", "r0", "r1", "r2", "r3"]

def quadEntry : MBlock :=
  { label := "entry", args := [("a0", .ptr), ("n", .i 64), ("p", .i 64), ("w1", .i 64), ("q1", .i 64), ("w2", .i 64), ("q2", .i 64),
      ("w3", .i 64), ("q3", .i 64)],
    ops := #[.binop "p2" "add" (.i 64) "p" "p", .const "e8" (.i 64) 8, .binop "s" "mul" (.i 64) "e8" "n", .gepDyn "a1" "a0" "s",
      .gepDyn "a2" "a1" "s", .gepDyn "a3" "a2" "s", .const "z" (.i 64) 0], term := .br "head" [("z", .i 64)] }
def quadLoads : List MOp := [.const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "pa0" "a0" "o", .gepDyn "pa1" "a1" "o",
  .gepDyn "pa2" "a2" "o", .gepDyn "pa3" "a3" "o", .load "x0" (.i 64) "pa0", .load "x1" (.i 64) "pa1", .load "x2" (.i 64) "pa2",
  .load "x3" (.i 64) "pa3"]
def quadStores : List MOp := [.store "r0" (.i 64) "pa0", .store "r1" (.i 64) "pa1", .store "r2" (.i 64) "pa2",
  .store "r3" (.i 64) "pa3", .const "c1" (.i 64) 1, .binop "j1" "add" (.i 64) "j" "c1"]
def quadBody (comp : List MOp) : MBlock :=
  { label := "body", args := [], ops := (quadLoads ++ (comp ++ quadStores)).toArray, term := .br "head" [("j1", .i 64)] }

/-- `name(ap, q, p, w1, q1, w2, q2, w3, q3)`. -/
def quadFn (name : String) (comp : List MOp) : MFunc :=
  { name := name, params := [.ptr, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64, .i 64], ret := .i 64,
    blocks := [quadEntry, forHead, quadBody comp, forDone] }

/-- The registers of the constants. -/
def quadK (p : Nat) (w1 w2 w3 : Tw) : List (String × RuntimeValue) :=
  [("p", argWord p), ("p2", argWord (2 * p)), ("w1", argWord w1.w), ("q1", argWord w1.q), ("w2", argWord w2.w), ("q2", argWord w2.q),
    ("w3", argWord w3.w), ("q3", argWord w3.q)]

abbrev F4 := Nat → Tw → Tw → Tw → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat

/-- The operations `comp` compute `F`: from `x0` to `x3` to `r0` to `r3`. -/
def Comp (tot : Bool) (T : MTy → TypeAttr) (call : CallOracle) (comp : List MOp) (F : F4) : Prop :=
  ∀ (p : Nat) (w1 w2 w3 : Tw) (x0 x1 x2 x3 : Nat) (regs : Regs) (m : MemoryState), NLA m → 2 * p < 2 ^ 64 → w1.q < 2 ^ 64 →
    w2.q < 2 ^ 64 → w3.q < 2 ^ 64 → x0 < 2 ^ 64 → x1 < 2 ^ 64 → x2 < 2 ^ 64 → x3 < 2 ^ 64 → Keep (quadK p w1 w2 w3) regs →
    regs "x0" = some (argWord x0) → regs "x1" = some (argWord x1) → regs "x2" = some (argWord x2) → regs "x3" = some (argWord x3) →
    (F p w1 w2 w3 x0 x1 x2 x3).1 < 2 ^ 64 ∧ (F p w1 w2 w3 x0 x1 x2 x3).2.1 < 2 ^ 64 ∧ (F p w1 w2 w3 x0 x1 x2 x3).2.2.1 < 2 ^ 64 ∧
      (F p w1 w2 w3 x0 x1 x2 x3).2.2.2 < 2 ^ 64 ∧
    ∀ (os : List MOp) (R : Regs × MemoryState → Prop),
      (∀ regs' : Regs, (∀ K, (K.all fun x => !quadTmp.contains x.1) = true → Keep K regs → Keep K regs') →
        regs' "r0" = some (argWord (F p w1 w2 w3 x0 x1 x2 x3).1) → regs' "r1" = some (argWord (F p w1 w2 w3 x0 x1 x2 x3).2.1) →
        regs' "r2" = some (argWord (F p w1 w2 w3 x0 x1 x2 x3).2.2.1) → regs' "r3" = some (argWord (F p w1 w2 w3 x0 x1 x2 x3).2.2.2) →
        Runs tot (execOps T call os (regs', m)) R) →
      Runs tot (execOps T call (comp ++ os) (regs, m)) R

/-- `(ap, q, p, w1, q1, w2, q2, w3, q3)`: the block becomes `quad q (F ..)`. -/
def QuadSpec (tot : Bool) (F : F4) (g : Ext) : Prop :=
  ∀ (m : MemoryState) (ap q p : Nat) (w1 w2 w3 : Tw) (as : List Nat), HeapInv m → NLA m → 2 * p < 2 ^ 64 → w1.q < 2 ^ 64 →
    w2.q < 2 ^ 64 → w3.q < 2 ^ 64 → as.length = 4 * q → WordsAt m ap as →
    Fills tot (g #[argPtr ap, argWord q, argWord p, argWord w1.w, argWord w1.q, argWord w2.w, argWord w2.q, argWord w3.w, argWord w3.q] m)
      m ap (4 * q) (· = quad q (F p w1 w2 w3) as)

/-- The value of a register after a chain of writes. -/
macro "look" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [regs_set_apply, String.reduceEq, ↓reduceIte, $ls,*] <;> with_reducible rfl)

theorem quad_stores {K : List (String × RuntimeValue)} {regs : Regs} {m : MemoryState} {ap q j : Nat} {g a : Nat → Nat → Nat}
    {r : Nat → Nat} (hinv : HeapInv m) (hj : j < q) (D : Qd m ap q (fun _ => j) g a) (hr : ∀ c, c < 4 → r c < 2 ^ 64 ∧ r c = g c j)
    (hK : Keep K regs) (hk : (K.all fun x => x.1 != "c1") = true) (hk' : (K.all fun x => x.1 != "j1") = true)
    (rj : regs "j" = some (argWord j))
    (p0 : regs "pa0" = some (argPtr (ap + 8 * (0 * q) + 8 * j))) (p1 : regs "pa1" = some (argPtr (ap + 8 * (1 * q) + 8 * j)))
    (p2 : regs "pa2" = some (argPtr (ap + 8 * (2 * q) + 8 * j))) (p3 : regs "pa3" = some (argPtr (ap + 8 * (3 * q) + 8 * j)))
    (r0 : regs "r0" = some (argWord (r 0))) (r1 : regs "r1" = some (argWord (r 1))) (r2 : regs "r2" = some (argWord (r 2)))
    (r3 : regs "r3" = some (argWord (r 3))) :
    Runs tot (execOps T call quadStores (regs, m)) fun s => Keep K s.1 ∧ s.1 "j1" = some (argWord (j + 1)) ∧
      Qd s.2 ap q (fun _ => j + 1) g a ∧ Writes m s.2 ap (8 * (4 * q)) := by
  unfold quadStores
  obtain ⟨m1, s1, W1, D1⟩ := D.adv0.store hinv (by decide) hj (hr 0 (by decide)).1 (hr 0 (by decide)).2
  obtain ⟨m2, s2, W2, D2⟩ := D1.store (W1.heapInv hinv) (by decide) hj (hr 1 (by decide)).1 (hr 1 (by decide)).2
  have W2 := W1.trans W2
  obtain ⟨m3, s3, W3, D3⟩ := D2.store (W2.heapInv hinv) (by decide) hj (hr 2 (by decide)).1 (hr 2 (by decide)).2
  have W3 := W2.trans W3
  obtain ⟨m4, s4, W4, D4⟩ := D3.store (W3.heapInv hinv) (by decide) hj (hr 3 (by decide)).1 (hr 3 (by decide)).2
  refine op_store p0 r0 s1 (op_store p1 r1 s2 (op_store p2 r2 s3 (op_store p3 r3 s4 (op_const (v := 1) (op_add (x := j) (y := 1)
    (by look [rj]) (by look []) (op_nil ⟨(hK.set hk).set hk', by look [], D4.adv4, W3.trans W4⟩))))))

theorem quad_loads {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {os : List MOp} {regs : Regs}
    {m : MemoryState} {ap q j : Nat} {g a : Nat → Nat → Nat} {R : Regs × MemoryState → Prop} (hinv : HeapInv m) (hj : j < q)
    (D : Qd m ap q (fun _ => j) g a) (rj : regs "j" = some (argWord j))
    (a0 : regs "a0" = some (argPtr (ap + 8 * (0 * q)))) (a1 : regs "a1" = some (argPtr (ap + 8 * (1 * q))))
    (a2 : regs "a2" = some (argPtr (ap + 8 * (2 * q)))) (a3 : regs "a3" = some (argPtr (ap + 8 * (3 * q))))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["c8", "o", "pa0", "pa1", "pa2", "pa3", "x0", "x1", "x2", "x3"].contains x.1) = true →
        Keep K regs → Keep K regs') →
      Keep [("pa0", argPtr (ap + 8 * (0 * q) + 8 * j)), ("pa1", argPtr (ap + 8 * (1 * q) + 8 * j)),
        ("pa2", argPtr (ap + 8 * (2 * q) + 8 * j)), ("pa3", argPtr (ap + 8 * (3 * q) + 8 * j))] regs' →
      regs' "x0" = some (argWord (a 0 j)) → regs' "x1" = some (argWord (a 1 j)) → regs' "x2" = some (argWord (a 2 j)) →
      regs' "x3" = some (argWord (a 3 j)) → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (quadLoads ++ os) (regs, m)) R := by
  unfold quadLoads
  simp only [List.cons_append, List.nil_append]
  refine op_const (v := 8) (op_mul (x := 8) (y := j) (by look []) (by look [rj]) ?_)
  refine op_gep (by look [a0]) (by look []) (op_gep (by look [a1]) (by look []) (op_gep (by look [a2]) (by look [])
    (op_gep (by look [a3]) (by look []) ?_)))
  refine op_load (by look []) (load_mix hT hinv (D 0 (by decide)) hj) (op_load (by look []) (load_mix hT hinv (D 1 (by decide)) hj)
    (op_load (by look []) (load_mix hT hinv (D 2 (by decide)) hj) (op_load (by look []) (load_mix hT hinv (D 3 (by decide)) hj) ?_)))
  refine h _ (fun K hk hK => hK.congr fun x hx => ?_) ⟨by look [], by look [], by look [], by look [], trivial⟩ (by look [])
    (by look []) (by look []) (by look [])
  have := List.all_eq_true.mp hk x hx
  simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, not_or, Bool.not_eq_true', decide_eq_false_iff_not] at this
  simp only [regs_set_apply, this, ↓reduceIte]

theorem quadFn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {comp : List MOp} {F : F4}
    (hc : Comp tot T call comp F) (name : String) (G : Nat) : QuadSpec tot F (runFn tot T call G (quadFn name comp)) := by
  intro m ap q p w1 w2 w3 as hinv hnla hp h1 h2 h3 la wa
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hl : LiveHolds (enter m) ap (8 * (4 * q)) := by rw [← la]; exact wa.1
  have hq : 8 * (4 * q) < 2 ^ 64 := by have := hl.lt; omega
  obtain ⟨a, ha⟩ : ∃ a : Nat → Nat → Nat, a = fun c j => as.getD (c * q + j) 0 := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : Nat → Nat × Nat × Nat × Nat, ∀ j, r j = F p w1 w2 w3 (a 0 j) (a 1 j) (a 2 j) (a 3 j) := ⟨_, fun _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : Nat → Nat → Nat, g = fun c j => match c with
    | 0 => (r j).1 | 1 => (r j).2.1 | 2 => (r j).2.2.1 | _ => (r j).2.2.2 := ⟨_, rfl⟩
  have hpost : cat4 q g = quad q (F p w1 w2 w3) as := by
    subst hg ha
    unfold cat4 quad arr
    simp only [hr, Nat.zero_mul, Nat.zero_add, Nat.add_zero, Nat.one_mul, Nat.add_comm]
  have wa : WordsAt (enter m) ap (cat4 q a) := by rw [ha, ← cat4_of la]; exact wa
  refine fills_func (b := quadEntry) (rest := [forHead, quadBody comp, forDone]) rfl rfl ?_ G
  refine Safe.step ?_
  simp only [quadEntry]
  run_ops [two_p]
  refine .ok ?_
  simp only [Exits]
  refine for_enters (bd := quadBody comp) (n := q) (K := [("a0", argPtr (ap + 8 * (0 * q))), ("a1", argPtr (ap + 8 * (1 * q))),
      ("a2", argPtr (ap + 8 * (2 * q))), ("a3", argPtr (ap + 8 * (3 * q))), ("n", argWord q)] ++ quadK p w1 w2 w3)
    (D := fun j m' => Qd m' ap q (fun _ => j) g a ∧ Writes (enter m) m' ap (8 * (4 * q)))
    rfl rfl rfl rfl rfl rfl (by omega) (by simp) ?_ ?_ (by run_ops []) ?_ ⟨.of_cat wa, .refl _ _ _⟩
  · intro j regs m' hj rj hK ⟨D, H⟩
    have hi := H.heapInv hinv'
    have hN := H.nla hnla.depth_succ
    have hx : ∀ c, c < 4 → a c j < 2 ^ 64 := fun c hc => mix_word (D c hc) hj
    obtain ⟨k0, k1, k2, k3, -⟩ := id hK
    simp only [quadBody, List.toList_toArray]
    refine quad_loads hT hi hj D rj k0 k1 k2 k3 ?_
    intro regs1 keep1 hP x0 x1 x2 x3
    have hK1 := keep1 _ rfl hK
    have rj1 := keep1 [("j", argWord j)] rfl ⟨rj, trivial⟩
    have hQ : Keep (quadK p w1 w2 w3) regs1 := hK1.2.2.2.2.2
    obtain ⟨b0, b1, b2, b3, run⟩ := hc p w1 w2 w3 _ _ _ _ regs1 m' hN hp h1 h2 h3 (hx 0 (by decide)) (hx 1 (by decide))
      (hx 2 (by decide)) (hx 3 (by decide)) hQ x0 x1 x2 x3
    rw [← hr j] at b0 b1 b2 b3 run
    refine run _ _ fun regs2 keep2 e0 e1 e2 e3 => ?_
    have hK2 := keep2 _ rfl hK1
    have rj2 := keep2 _ rfl rj1
    obtain ⟨p0, p1, p2, p3, -⟩ := keep2 _ rfl hP
    refine (quad_stores (r := fun c => g c j) hi hj D (fun c hc => ⟨?_, rfl⟩) hK2 rfl rfl rj2.1 p0 p1 p2 p3 (by rw [hg]; exact e0)
      (by rw [hg]; exact e1) (by rw [hg]; exact e2) (by rw [hg]; exact e3)).mono fun s ⟨s1, s2, s3, s4⟩ => ⟨s1, s2, s3, H.trans s4⟩
    rw [hg]
    match c, hc with
    | 0, _ => exact b0
    | 1, _ => exact b1
    | 2, _ => exact b2
    | 3, _ => exact b3
  · intro m' ⟨D, H⟩
    exact fills_ret hnla H (D.to_cat (hl.congr H.objects)) (cat4_length _ _) hpost
  · simp only [Keep, quadK, List.cons_append, List.nil_append]
    run_ops []
    simp only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero, Nat.one_mul, true_and, and_true]
    refine ⟨?_, ?_⟩ <;> congr 4 <;> omega

/-! ## The butterflies -/

theorem all_ne {K : List (String × RuntimeValue)} {W : List String} {r : String} (h : (K.all fun x => !W.contains x.1) = true)
    (hr : W.contains r = true) : (K.all fun x => x.1 != r) = true :=
  List.all_eq_true.mpr fun x hx => by
    have := List.all_eq_true.mp h x hx
    simp only [bne_iff_ne, ne_eq]
    rintro rfl
    rw [hr] at this
    exact absurd this (by decide)

def mulOp (r x w q : String) : MOp := .call r (.i 64) mulNameF [(x, .i 64), (w, .i 64), (q, .i 64), ("p", .i 64)]
def redOp (r x : String) : MOp := .call r (.i 64) redName [(x, .i 64), ("p2", .i 64)]
def diffOps (r t x y : String) : List MOp := [.binop t "add" (.i 64) x "p2", .binop r "sub" (.i 64) t y]

def fwdComp : List MOp :=
  redOp "b0" "x0" :: redOp "b1" "x1" :: mulOp "b2" "x2" "w1" "q1" :: mulOp "b3" "x3" "w1" "q1" ::
  .binop "s0" "add" (.i 64) "b0" "b2" :: redOp "y0" "s0" :: (diffOps "d0" "t0" "b0" "b2" ++ redOp "y2" "d0" ::
  .binop "s1" "add" (.i 64) "b1" "b3" :: mulOp "y1" "s1" "w2" "q2" :: (diffOps "d1" "t1" "b1" "b3" ++ mulOp "y3" "d1" "w3" "q3" ::
  .binop "r0" "add" (.i 64) "y0" "y1" :: (diffOps "r1" "t2" "y0" "y1" ++ .binop "r2" "add" (.i 64) "y2" "y3" ::
  diffOps "r3" "t3" "y2" "y3")))

def invComp : List MOp :=
  .binop "s0" "add" (.i 64) "x0" "x1" :: redOp "y0" "s0" :: (diffOps "d0" "t0" "x0" "x1" ++ mulOp "y1" "d0" "w2" "q2" ::
  .binop "s1" "add" (.i 64) "x2" "x3" :: redOp "y2" "s1" :: (diffOps "d1" "t1" "x2" "x3" ++ mulOp "y3" "d1" "w3" "q3" ::
  .binop "s2" "add" (.i 64) "y0" "y2" :: redOp "r0" "s2" :: .binop "s3" "add" (.i 64) "y1" "y3" :: redOp "r1" "s3" ::
  (diffOps "d2" "t2" "y0" "y2" ++ mulOp "r2" "d2" "w1" "q1" :: (diffOps "d3" "t3" "y1" "y3" ++ [mulOp "r3" "d3" "w1" "q1"]))))

/-- `Keep` after `comp`. -/
macro "kept" h:term "," hK:term : tactic =>
  `(tactic| (repeat refine Keep.set ?_ (all_ne $h rfl)) <;> exact $hK)

theorem fwdComp_spec (hS : Scal tot call) : Comp tot T call fwdComp bf4 := by
  intro p w1 w2 w3 x0 x1 x2 x3 regs m hN hp h1 h2 h3 hx0 hx1 hx2 hx3 hK e0 e1 e2 e3
  simp only [quadK, Keep, and_true] at hK
  obtain ⟨rp, rp2, rw1, rq1, rw2, rq2, rw3, rq3⟩ := hK
  refine ⟨wAdd_lt _ _, wAdd_lt _ _, wAdd_lt _ _, wAdd_lt _ _, fun os R h => ?_⟩
  simp only [fwdComp, diffOps, redOp, mulOp, List.cons_append, List.nil_append]
  refine call_red (x := x0) (y := 2 * p) hS hN (by look [e0]) (by look [rp2]) hx0 hp ?_
  refine call_red (x := x1) (y := 2 * p) hS hN (by look [e1]) (by look [rp2]) hx1 hp ?_
  refine call_mul (x := x2) (t := w1) (p := p) hS hN (by look [e2]) (by look [rw1]) (by look [rq1]) (by look [rp]) hx2 h1 ?_
  refine call_mul (x := x3) (t := w1) (p := p) hS hN (by look [e3]) (by look [rw1]) (by look [rq1]) (by look [rp]) hx3 h1 ?_
  refine op_wAdd (x := red x0 (2 * p)) (y := mulLazy x2 w1 p) (by look []) (by look []) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_diff (x := red x0 (2 * p)) (y := mulLazy x2 w1 p) (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl
    (mulLazy_lt64 _ _ _) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_wAdd (x := red x1 (2 * p)) (y := mulLazy x3 w1 p) (by look []) (by look []) ?_
  refine call_mul (t := w2) (p := p) hS hN (by look []) (by look [rw2]) (by look [rq2]) (by look [rp]) (wAdd_lt _ _) h2 ?_
  refine op_diff (x := red x1 (2 * p)) (y := mulLazy x3 w1 p) (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl
    (mulLazy_lt64 _ _ _) ?_
  refine call_mul (t := w3) (p := p) hS hN (by look []) (by look [rw3]) (by look [rq3]) (by look [rp]) (wAdd_lt _ _) h3 ?_
  refine op_wAdd (by look []) (by look []) ?_
  refine op_diff (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl (mulLazy_lt64 _ _ _) ?_
  refine op_wAdd (by look []) (by look []) ?_
  refine op_diff (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl (mulLazy_lt64 _ _ _) ?_
  exact h _ (fun K hk hK => by kept hk, hK) (by look [bf4]) (by look [bf4]) (by look [bf4]) (by look [bf4])

theorem invComp_spec (hS : Scal tot call) : Comp tot T call invComp bi4 := by
  intro p w1 w2 w3 x0 x1 x2 x3 regs m hN hp h1 h2 h3 hx0 hx1 hx2 hx3 hK e0 e1 e2 e3
  simp only [quadK, Keep, and_true] at hK
  obtain ⟨rp, rp2, rw1, rq1, rw2, rq2, rw3, rq3⟩ := hK
  refine ⟨red_lt64 (wAdd_lt _ _), red_lt64 (wAdd_lt _ _), mulLazy_lt64 _ _ _, mulLazy_lt64 _ _ _, fun os R h => ?_⟩
  simp only [invComp, diffOps, redOp, mulOp, List.cons_append, List.nil_append]
  refine op_wAdd (x := x0) (y := x1) (by look [e0]) (by look [e1]) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_diff (x := x0) (y := x1) (z := 2 * p) (by look [e0]) (by look [rp2]) (by look [e1]) rfl hx1 ?_
  refine call_mul (t := w2) (p := p) hS hN (by look []) (by look [rw2]) (by look [rq2]) (by look [rp]) (wAdd_lt _ _) h2 ?_
  refine op_wAdd (x := x2) (y := x3) (by look [e2]) (by look [e3]) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_diff (x := x2) (y := x3) (z := 2 * p) (by look [e2]) (by look [rp2]) (by look [e3]) rfl hx3 ?_
  refine call_mul (t := w3) (p := p) hS hN (by look []) (by look [rw3]) (by look [rq3]) (by look [rp]) (wAdd_lt _ _) h3 ?_
  refine op_wAdd (by look []) (by look []) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_wAdd (by look []) (by look []) ?_
  refine call_red (y := 2 * p) hS hN (by look []) (by look [rp2]) (wAdd_lt _ _) hp ?_
  refine op_diff (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl (red_lt64 (wAdd_lt _ _)) ?_
  refine call_mul (t := w1) (p := p) hS hN (by look []) (by look [rw1]) (by look [rq1]) (by look [rp]) (wAdd_lt _ _) h1 ?_
  refine op_diff (z := 2 * p) (by look []) (by look [rp2]) (by look []) rfl (mulLazy_lt64 _ _ _) ?_
  refine call_mul (t := w1) (p := p) hS hN (by look []) (by look [rw1]) (by look [rq1]) (by look [rp]) (wAdd_lt _ _) h1 ?_
  exact h _ (fun K hk hK => by kept hk, hK) (by look [bi4]) (by look [bi4]) (by look [bi4]) (by look [bi4])

def bf4Name : String := "pg_fft_bf4"
def bi4Name : String := "pg_fft_bi4"
/-- The two layers forward on one block. -/
def bf4Fn : MFunc := quadFn bf4Name fwdComp
/-- The two layers backward on one block. -/
def bi4Fn : MFunc := quadFn bi4Name invComp

theorem bf4Fn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hS : Scal tot call) (G : Nat) :
    QuadSpec tot bf4 (runFn tot T call G bf4Fn) := quadFn_spec hT (fwdComp_spec hS) _ G
theorem bi4Fn_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hS : Scal tot call) (G : Nat) :
    QuadSpec tot bi4 (runFn tot T call G bi4Fn) := quadFn_spec hT (invComp_spec hS) _ G

end PureVeir.Proof.Mpn.Fft
