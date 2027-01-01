module

public import PureVeir.Proof.Mpn.FftLayer
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The backward layers

`pg_fft_inv` meets `InvSpec`, `pg_fft_inv2` meets `Inv2Spec`. The inverse factor of the node `i` is minus the factor of the node
`3 * 2^(log2 i) - 1 - i` (`invAt`), and the factor itself at `i = 0`. The loops carry the power `s = 2^(log2 i)`, which `pg_fft_top`
gives for the first node, and compute the index and the sign without a branch.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Fft

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle} {tot : Bool}

/-! ## More operations -/

section
variable {r a b c z e g : String} {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}

/-- The word 1 when `x < y`, otherwise 0. -/
theorem op_lt {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os ((regs.set c (argBit (x < y))).set z (argWord (if x < y then 1 else 0)), m)) R) :
    Runs tot (execOps T call (.icmp c 6 (.i 64) a b :: .cast z "zext" (.i 1) (.i 64) c :: os) (regs, m)) R := by
  run_ops [h1, h2, word_ult hx hy, Nat.reduceLT]
  simpa only [argBit, argWord] using h

theorem op_eq {x y : Nat} (h1 : regs a = some (argWord x)) (h2 : regs b = some (argWord y)) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : Runs tot (execOps T call os ((regs.set c (argBit (x = y))).set z (argWord (if x = y then 1 else 0)), m)) R) :
    Runs tot (execOps T call (.icmp c 0 (.i 64) a b :: .cast z "zext" (.i 1) (.i 64) c :: os) (regs, m)) R := by
  run_ops [h1, h2, word_eq hx hy, Nat.reduceLT]
  simpa only [argBit, argWord] using h
end

/-- `m - x`, or `x` when `z = 0`. -/
def negIf (z m x : Nat) : Nat := if z = 0 then x else wSub m x

theorem negIf_lt {z m x : Nat} (hx : x < 2 ^ 64) : negIf z m x < 2 ^ 64 := by
  unfold negIf; split
  · exact hx
  · exact wSub_lt _ _

/-- `x + z m - 2 z x`. -/
theorem negIf_eq {z m x : Nat} (hz : z = 0 ∨ z = 1) (hx : x < 2 ^ 64) :
    wSub (wAdd x (z * m)) (wAdd (z * x) (z * x)) = negIf z m x := by
  unfold negIf wSub wAdd
  rcases hz with rfl | rfl <;> simp only [Nat.zero_mul, Nat.one_mul, ↓reduceIte, Nat.one_ne_zero] <;> omega

/-! ## The mirrored node -/

theorem top_step (i : Nat) : 2 ^ (i + 1).log2 = if i + 1 = 2 ^ i.log2 + 2 ^ i.log2 then 2 ^ i.log2 + 2 ^ i.log2 else 2 ^ i.log2 := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · decide
  · have h1 := Nat.log2_self_le (n := i) (by omega)
    have h2 := Nat.lt_log2_self (n := i)
    rw [Nat.pow_succ] at h2
    split
    · rename_i e
      rw [e, ← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ, Nat.log2_two_pow]
    · congr 1
      exact (Nat.log2_eq_iff (by omega)).mpr ⟨by omega, by rw [Nat.pow_succ]; omega⟩

theorem top_lt {i : Nat} : i < 2 * 2 ^ i.log2 := by
  have := Nat.lt_log2_self (n := i)
  rw [Nat.pow_succ] at this; omega

theorem top_le {i L : Nat} (hi : i < 2 ^ L) : 2 ^ i.log2 ≤ 2 ^ L := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · rw [Nat.log2_zero, Nat.pow_zero]; exact Nat.pow_pos (by decide)
  · have := Nat.log2_self_le (n := i) (by omega); omega

theorem log2_two {i : Nat} (h : i ≠ 0) : (2 * i).log2 = i.log2 + 1 ∧ (2 * i + 1).log2 = i.log2 + 1 := by
  have h1 := Nat.log2_self_le (n := i) h
  have h2 := Nat.lt_log2_self (n := i)
  rw [Nat.pow_succ] at h2
  exact ⟨(Nat.log2_eq_iff (by omega)).mpr ⟨by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩,
    (Nat.log2_eq_iff (by omega)).mpr ⟨by rw [Nat.pow_succ]; omega, by rw [Nat.pow_succ, Nat.pow_succ]; omega⟩⟩

/-- 1 for a node after the first, otherwise 0. -/
def sgn (i : Nat) : Nat := if 0 < i then 1 else 0
theorem sgn_or (i : Nat) : sgn i = 0 ∨ sgn i = 1 := by unfold sgn; split <;> simp
/-- The mirrored node of `i`; 0 for `i = 0`. -/
def mir (i : Nat) : Nat := (3 * 2 ^ i.log2 - (i + 1)) * sgn i

/-- The factor of the node `k`, with the sign `z`. -/
def negTw (z p : Nat) (x : Tw) : Tw := ⟨negIf z p x.w, negIf z (2 ^ 64 - 1) x.q⟩

theorem invAt_one (p : Nat) (t : List Tw) (i : Nat) : invAt p t i = negTw (sgn i) p (twAt t (mir i)) := by
  unfold invAt negTw mir sgn negIf
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · rw [ite_eq_right (by omega), ite_eq_left h]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.sub_sub, Nat.add_comm]

theorem invAt_two (p : Nat) (t : List Tw) (i : Nat) :
    invAt p t (2 * i) = negTw (sgn i) p (twAt t (mir i + mir i + sgn i)) ∧
      invAt p t (2 * i + 1) = negTw 1 p (twAt t (mir i + mir i + (1 - sgn i))) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · exact ⟨by simp [invAt, negTw, mir, sgn, negIf], by simp [invAt, negTw, mir, sgn, negIf]⟩
  · obtain ⟨e1, e2⟩ := log2_two (i := i) (by omega)
    have h2 := top_lt (i := i)
    unfold invAt negTw mir sgn negIf
    rw [ite_eq_right (show ¬ 2 * i = 0 by omega), ite_eq_right (show ¬ 2 * i + 1 = 0 by omega), ite_eq_left h, e1, e2, Nat.pow_succ]
    simp only [Nat.one_ne_zero, ↓reduceIte, Nat.mul_one, Nat.sub_self, Nat.add_zero]
    rw [show 3 * (2 ^ i.log2 * 2) - 1 - 2 * i = 3 * 2 ^ i.log2 - (i + 1) + (3 * 2 ^ i.log2 - (i + 1)) + 1 by omega,
      show 3 * (2 ^ i.log2 * 2) - 1 - (2 * i + 1) = 3 * 2 ^ i.log2 - (i + 1) + (3 * 2 ^ i.log2 - (i + 1)) by omega]
    exact ⟨rfl, rfl⟩

theorem mir_lt {i L : Nat} (hi : i < 2 ^ L) : mir i < 2 ^ L := by
  have hL : 0 < 2 ^ L := Nat.pow_pos (by decide)
  unfold mir sgn
  split
  · rename_i h
    obtain ⟨a, b, c⟩ := log2_bounds (by omega) hi
    have hp : 2 ^ (i.log2 + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) c
    rw [Nat.pow_succ] at hp; omega
  · omega

theorem mir_two_lt {i L : Nat} (hi : 2 * i + 1 < 2 ^ L) : mir i + mir i + 1 < 2 ^ L := by
  cases L with
  | zero => simp at hi
  | succ L => rw [Nat.pow_succ] at hi ⊢; have := mir_lt (i := i) (L := L) (by omega); omega

/-! ## The power below the first node -/

def tpEntry : MBlock :=
  { label := "entry", args := [("i", .i 64)], ops := #[.const "n" (.i 64) 32, .const "o" (.i 64) 1, .const "z" (.i 64) 0],
    term := .br "head" [("z", .i 64), ("o", .i 64)] }
def tpBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "c1" (.i 64) 1, .binop "d" "add" (.i 64) "s" "s", .binop "i1" "add" (.i 64) "i" "c1", .icmp "e" 6 (.i 64) "d" "i1",
      .cast "x" "zext" (.i 1) (.i 64) "e", .binop "t" "mul" (.i 64) "x" "s", .binop "s1" "add" (.i 64) "s" "t",
      .binop "j1" "add" (.i 64) "j" "c1"],
    term := .br "head" [("j1", .i 64), ("s1", .i 64)] }
def tpDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("s", .i 64) }

def topName : String := "pg_fft_top"
/-- `pg_fft_top(i) = 2^(log2 i)`, for `i < 2^32`; 1 for `i = 0`. -/
def topFn : MFunc := { name := topName, params := [.i 64], ret := .i 64, blocks := [tpEntry, headX ["s"], tpBody, tpDone] }

theorem topFn_spec (G : Nat) {i : Nat} (hi : i < 2 ^ 32) : Gives tot (runFn tot T call G topFn) #[argWord i] (2 ^ i.log2) := by
  intro M hnla
  refine Safe.func (rest := [headX ["s"], tpBody, tpDone]) rfl rfl (P := fun r => r = (M, #[argWord (2 ^ i.log2)])) ?_ G
  refine Safe.step ?_
  simp only [tpEntry]
  run_ops []
  refine .ok ?_
  simp only [Exits]
  have hl : i.log2 < 32 := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · decide
    · exact (Nat.log2_lt (by omega)).mpr hi
  refine forX_enters (bd := tpBody) (xs := ["s"]) (ys := ["s1"]) (n := 32) (K := [("n", argWord 32), ("i", argWord i)])
    (D := fun j vs m' => vs = [argWord (2 ^ min j i.log2)] ∧ m' = enter M)
    rfl rfl rfl rfl (by decide) (by decide) rfl rfl (by decide) (by simp) ?_ ?_ (zs := ["o"]) (vs := [argWord 1])
    (by run_ops []) rfl rfl ⟨by run_ops [], trivial⟩ ⟨by run_ops [], by run_ops [], trivial⟩ ⟨by simp, rfl⟩
  · rintro j vs regs m' hj - rj hK hX ⟨rfl, rfl⟩
    obtain ⟨rn, ri, -⟩ := id hK
    obtain ⟨rs, -⟩ := hX
    dsimp only at rn ri rs
    have hs : 2 ^ min j i.log2 ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) (by omega)
    have hstep : 2 ^ min (j + 1) i.log2 = 2 ^ min j i.log2 +
        (if 2 ^ min j i.log2 + 2 ^ min j i.log2 < i + 1 then 1 else 0) * 2 ^ min j i.log2 := by
      rcases Nat.lt_or_ge j i.log2 with h | h
      · have h0 : i ≠ 0 := by rintro rfl; exact absurd h (by simp)
        have h1 := Nat.log2_self_le h0
        have h2 : 2 ^ (j + 1) ≤ 2 ^ i.log2 := Nat.pow_le_pow_right (by decide) h
        rw [Nat.min_eq_left (Nat.le_of_lt h), Nat.min_eq_left h]
        rw [Nat.pow_succ] at h2 ⊢
        rw [ite_eq_left (by omega)]; omega
      · have h2 := top_lt (i := i)
        rw [Nat.min_eq_right h, Nat.min_eq_right (by omega), ite_eq_right (by omega), Nat.zero_mul, Nat.add_zero]
    generalize 2 ^ min j i.log2 = s at rs hs hstep
    simp only [tpBody]
    refine op_const (v := 1) (op_add (x := s) (y := s) (by look [rs]) (by look [rs]) (op_add (x := i) (y := 1) (by look [ri]) (by look []) ?_))
    refine op_lt (x := s + s) (y := i + 1) (by look []) (by look []) (by omega) (by omega) ?_
    refine op_mul (y := s) (by look []) (by look [rs]) (op_add (x := s) (by look [rs]) (by look []) ?_)
    refine op_add (x := j) (y := 1) (by look [rj]) (by look []) (op_nil ⟨by keep hK, by look [],
      [argWord (s + (if s + s < i + 1 then 1 else 0) * s)], rfl, ⟨by look [], trivial⟩, by rw [hstep], rfl⟩)
  · rintro vs regs m' - rj hK hX ⟨rfl, rfl⟩
    obtain ⟨rs, -⟩ := hX
    simp only [Enters, show blockOf topFn.blocks "done" = some tpDone from rfl, tpDone, List.mapM_nil, bindInto, Option.pure_def]
    refine Safe.step (.ok ⟨argWord (2 ^ min 32 i.log2), rs, ?_⟩)
    rw [Nat.min_eq_right (by omega)]
    exact return_self hnla _

/-! ## The inverse factors in a block -/

/-- The sign `z` and the mirrored node `k` of the node `i`, from `s = 2^(log2 i)`. -/
def ivIdx : List MOp :=
  [.const "c0" (.i 64) 0, .const "c1" (.i 64) 1, .const "c3" (.i 64) 3, .const "c8" (.i 64) 8, .const "c16" (.i 64) 16,
    .binop "m1" "sub" (.i 64) "c0" "c1", .icmp "cz" 6 (.i 64) "c0" "i", .cast "z" "zext" (.i 1) (.i 64) "cz",
    .binop "s3" "mul" (.i 64) "c3" "s", .binop "i1" "add" (.i 64) "i" "c1", .binop "d" "sub" (.i 64) "s3" "i1",
    .binop "k" "mul" (.i 64) "d" "z"]

/-- `r = negIf z m x`, with the registers `a`, `b`, `c`, `d` for the steps. -/
def negOps (a b c d r z m x : String) : List MOp :=
  [.binop a "mul" (.i 64) z m, .binop b "add" (.i 64) x a, .binop c "mul" (.i 64) z x, .binop d "add" (.i 64) c c,
    .binop r "sub" (.i 64) b d]
/-- The registers of one use of `ivTw`: a register has one definition in a function. -/
structure TwRegs where
  (o t u x y a b c d e f g h : String)
@[reducible] def nm1 : TwRegs := ⟨"go", "gt", "gu", "gx", "gy", "ga", "gb", "gc", "gd", "ge", "gf", "gg", "gh"⟩
@[reducible] def nm2 : TwRegs := ⟨"go2", "gt2", "gu2", "gx2", "gy2", "ga2", "gb2", "gc2", "gd2", "ge2", "gf2", "gg2", "gh2"⟩
@[reducible] def nm3 : TwRegs := ⟨"go3", "gt3", "gu3", "gx3", "gy3", "ga3", "gb3", "gc3", "gd3", "ge3", "gf3", "gg3", "gh3"⟩
/-- The factor of the node `k` with the sign `z` to `w`, `q`. -/
def ivTw (N : TwRegs) (w q k z : String) : List MOp :=
  [.binop N.o "mul" (.i 64) "c16" k, .gepDyn N.t "tp" N.o, .gepDyn N.u N.t "c8", .load N.x (.i 64) N.t,
    .load N.y (.i 64) N.u] ++ (negOps N.a N.b N.c N.d w z "p" N.x ++ negOps N.e N.f N.g N.h q z "m1" N.y)

section
variable {os : List MOp} {regs : Regs} {m : MemoryState} {R : Regs × MemoryState → Prop}

theorem iv_idx {i : Nat} (hi : i < 2 ^ 32) (ri : regs "i" = some (argWord i)) (rs : regs "s" = some (argWord (2 ^ i.log2)))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => !["c0", "c1", "c3", "c8", "c16", "m1", "cz", "z", "s3", "i1", "d", "k"].contains x.1) = true →
          Keep K regs → Keep K regs') →
      Keep [("c1", argWord 1), ("c8", argWord 8), ("c16", argWord 16), ("m1", argWord (2 ^ 64 - 1)), ("z", argWord (sgn i)),
        ("i1", argWord (i + 1)), ("k", argWord (mir i))] regs' → Runs tot (execOps T call os (regs', m)) R) :
    Runs tot (execOps T call (ivIdx ++ os) (regs, m)) R := by
  have h1 := top_lt (i := i)
  have h2 : 2 ^ i.log2 ≤ 2 ^ 32 := top_le hi
  have h3 : 0 < 2 ^ i.log2 := Nat.pow_pos (by decide)
  simp only [ivIdx, List.cons_append, List.nil_append]
  refine op_const (v := 0) (op_const (v := 1) (op_const (v := 3) (op_const (v := 8) (op_const (v := 16) ?_))))
  refine op_wSub (x := 0) (y := 1) (by look []) (by look []) (by decide) ?_
  rw [show wSub 0 1 = 2 ^ 64 - 1 by decide]
  refine op_lt (x := 0) (y := i) (by look []) (by look [ri]) (by decide) (by omega) ?_
  refine op_mul (x := 3) (by look []) (by look [rs]) (op_add (x := i) (y := 1) (by look [ri]) (by look []) ?_)
  refine op_sub (x := 3 * 2 ^ i.log2) (y := i + 1) (by look []) (by look []) (by omega) (by omega) ?_
  refine op_mul (x := 3 * 2 ^ i.log2 - (i + 1)) (y := if 0 < i then 1 else 0) (by look []) (by look []) ?_
  exact h _ (fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk rfl)) <;> exact hK)
    ⟨by look [], by look [], by look [], by look [], by look [sgn], by look [], by look [mir, sgn], trivial⟩

theorem op_neg {a b c d r x' m' z' : String} {z M x : Nat} (hz : z = 0 ∨ z = 1) (hx : x < 2 ^ 64)
    (n1 : (z' != a && z' != b) = true) (n2 : (x' != a && x' != b) = true) (n3 : (b != c && b != d) = true)
    (h1 : regs z' = some (argWord z)) (h2 : regs m' = some (argWord M)) (h3 : regs x' = some (argWord x))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun y => ![a, b, c, d].contains y.1) = true → Keep K regs → Keep K regs') →
      Runs tot (execOps T call os (regs'.set r (argWord (negIf z M x)), m)) R) :
    Runs tot (execOps T call (negOps a b c d r z' m' x' ++ os) (regs, m)) R := by
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at n1 n2 n3
  simp only [negOps, List.cons_append, List.nil_append]
  refine op_mul (x := z) (y := M) h1 h2 (op_wAdd (x := x) (y := z * M) (by look [n2.1, h3]) (by look []) ?_)
  refine op_mul (x := z) (y := x) (by look [n1.1, n1.2, h1]) (by look [n2.1, n2.2, h3]) (op_wAdd (x := z * x) (y := z * x) (by look []) (by look []) ?_)
  refine op_wSub (x := wAdd x (z * M)) (y := wAdd (z * x) (z * x)) (by look [n3.1, n3.2]) (by look []) (wAdd_lt _ _) ?_
  rw [negIf_eq hz hx]
  exact h _ fun K hk hK => by (repeat refine Keep.set ?_ (all_ne hk (by simp))) <;> exact hK

theorem iv_tw {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) {f : Prime} {L k tp z : Nat} {N : TwRegs}
    {w q k' z' : String} (hinv : HeapInv m) (wt : WordsAt m tp (tabWords (table f L))) (hk : k < 2 ^ L) (hz : z = 0 ∨ z = 1)
    (hN : N = nm1 ∨ N = nm2 ∨ N = nm3)
    (hn : (z' != N.a && z' != N.b && z' != N.c && z' != N.d && z' != N.o && z' != N.t && z' != N.u && z' != N.x && z' != N.y &&
      z' != w && z' != N.e && z' != N.f) = true)
    (hw : (w != N.e && w != N.f && w != N.g && w != N.h && w != N.y && w != "m1" && w != q) = true)
    (rk : regs k' = some (argWord k)) (rz : regs z' = some (argWord z)) (rt : regs "tp" = some (argPtr tp)) (rp : regs "p" = some (argWord f.p))
    (r8 : regs "c8" = some (argWord 8)) (r16 : regs "c16" = some (argWord 16)) (rm : regs "m1" = some (argWord (2 ^ 64 - 1)))
    (h : ∀ regs' : Regs, (∀ K, (K.all fun x => ![N.o, N.t, N.u, N.x, N.y, N.a, N.b, N.c, N.d, N.e, N.f, N.g, N.h, w, q].contains x.1) = true →
          Keep K regs → Keep K regs') →
      Keep [(w, argWord (negTw z f.p (twAt (table f L) k)).w), (q, argWord (negTw z f.p (twAt (table f L) k)).q)] regs' →
      Runs tot (execOps T call os (regs', m)) R) : Runs tot (execOps T call (ivTw N w q k' z' ++ os) (regs, m)) R := by
  obtain ⟨hq, hv, l⟩ := tw_words (T := T) wt hk
  obtain ⟨l1, l2⟩ := l hT hinv
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hn hw
  simp only [ivTw, List.append_assoc, List.cons_append, List.nil_append]
  obtain ⟨Y, hY⟩ : ∃ Y, N.y = Y := ⟨_, rfl⟩
  rcases hN with rfl | rfl | rfl
  all_goals
    dsimp only [nm1, nm2, nm3] at hn hw h hY ⊢
    refine op_mul (x := 16) (y := k) r16 rk (op_gep (p := tp) (x := 16 * k) (by look [rt]) (by look []) ?_)
    refine op_gep (p := tp + 16 * k) (x := 8) (by look []) (by look [r8]) (op_load (by look []) l1 (op_load (by look []) l2 ?_))
    refine op_neg hz hv (by simp [hn]) rfl rfl (by look [hn, rz]) (by look [rp]) (by look []) fun regs1 k1 => ?_
    obtain ⟨g1, g2, -⟩ := k1 [(Y, argWord (twAt (table f L) k).q), ("m1", argWord (2 ^ 64 - 1))] (by rw [← hY]; rfl)
      ⟨by rw [← hY]; look [], by look [rm], trivial⟩
    rw [← hY] at g1
    obtain ⟨g3, -⟩ := k1 [(z', argWord z)] (by simp [hn]) ⟨by look [hn, rz], trivial⟩
    dsimp only at g1 g2 g3
    have hw' := And.intro (Ne.symm hw.1.1.2) (Ne.symm hw.1.2)
    simp only [ne_eq] at hw'
    refine op_neg hz hq (by simp [hn]) rfl rfl (by look [hn, g3]) (by look [hw', g2]) (by look [hw', g1]) fun regs2 k2 => ?_
    obtain ⟨g4, -⟩ := k2 [(w, argWord (negIf z f.p (twAt (table f L) k).w))] (by simp [hw]) ⟨by look [], trivial⟩
    dsimp only at g4
    refine h _ (fun K hk hK => ?_) ⟨by look [hw, g4, negTw], by look [negTw], trivial⟩
    have sub : ∀ W : List String, (∀ x ∈ W, x ∈ _) →
        (K.all fun x => !W.contains x.1) = true := fun W hW => List.all_eq_true.mpr fun x hx => by
      have := List.all_eq_true.mp hk x hx
      simp only [List.contains_eq_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this ⊢
      exact fun h => this (hW _ h)
    refine Keep.set (k2 K (sub _ (by simp)) (Keep.set (k1 K (sub _ (by simp)) ?_) ?_)) ?_
    · (repeat refine Keep.set ?_ (all_ne hk (by simp))) <;> exact hK
    · exact all_ne hk (by simp)
    · exact all_ne hk (by simp)
end

end PureVeir.Proof.Mpn.Fft
