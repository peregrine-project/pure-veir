module

public import PureVeir.Proof.Mpn.Fill
public import PureVeir.Proof.Mpn.Div
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Division by one limb, and the normalising shift

* `div2Fn`, `pg_div2(hi, lo, d)`: the quotient of `hi * 2^64 + lo` by `d`, for `hi < d`, computed at
  `i128` (`zext`, `shl`, `add`, `udiv`, `trunc`). With `hi < d` the quotient is below `2^64`, so
  `trunc` loses nothing; `d = 0` is excluded, for which VeIR's `udiv` is undefined behaviour. This is
  the only function with an `i128` operation.
* `divWordFn`, `pg_div_word(qp, ap, n, v)`: `divShort` of `Div.lean`, from the top limb down. The
  remainder of a step is `x - q * v` modulo `2^64`, without a second division.
* `clzFn`, `pg_limb_clz(v)`: the number of leading zeros of a nonzero word, by doubling. The
  emitter's operations have no count of leading zeros.
* `shl1Fn`, `pg_limbs_shl1(rp, sp, n, sh)`: `shl1` of `Div.lean`, a shift by `0 ≤ sh < 64` into one
  more limb.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Words of 128 bits -/

theorem wide_zext {x : Nat} (hx : x < 2 ^ 64) (h : 64 < 128) :
    LLVM.Int.zext (.val (BitVec.ofNat 64 x)) 128 false h = .val (BitVec.ofNat 128 x) := by
  simp [LLVM.Int.zext, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem wide_shl (x : Nat) :
    LLVM.Int.shl (.val (BitVec.ofNat 128 x)) (.val (BitVec.ofNat 128 64)) =
      .val (BitVec.ofNat 128 (2 ^ 64 * x)) := by
  simp [LLVM.Int.shl, Id.run]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem wide_add (x y : Nat) :
    LLVM.Int.add (.val (BitVec.ofNat 128 x)) (.val (BitVec.ofNat 128 y)) =
      .val (BitVec.ofNat 128 (x + y)) := by
  simp [LLVM.Int.add, Id.run, BitVec.ofNat_add]

theorem wide_ne {d : Nat} (h0 : 0 < d) (hd : d < 2 ^ 64) : BitVec.ofNat 128 d ≠ 0#128 := fun e => by
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem wide_ub {d : Nat} (h0 : 0 < d) (hd : d < 2 ^ 64) :
    (LLVM.Int.val (BitVec.ofNat 128 d)).isUnsignedDivisionUB = false := by
  simpa [LLVM.Int.isUnsignedDivisionUB] using wide_ne h0 hd

theorem wide_udiv {n d : Nat} (hn : n < 2 ^ 128) (h0 : 0 < d) (hd : d < 2 ^ 64) :
    LLVM.Int.udiv (.val (BitVec.ofNat 128 n)) (.val (BitVec.ofNat 128 d)) =
      .val (BitVec.ofNat 128 (n / d)) := by
  simp [LLVM.Int.udiv, Id.run, wide_ne h0 hd]
  apply BitVec.eq_of_toNat_eq
  have := Nat.div_le_self n d
  simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (show d < 2 ^ 128 by omega),
    Nat.mod_eq_of_lt (show n / d < 2 ^ 128 by omega)]

theorem wide_trunc (x : Nat) (h : 64 < 128) :
    LLVM.Int.trunc (.val (BitVec.ofNat 128 x)) 64 false false h = .val (BitVec.ofNat 64 x) := by
  simp [LLVM.Int.trunc, Id.run]

/-! ## `pg_div2` -/

def div2Entry : MBlock :=
  { label := "entry", args := [("hi", .i 64), ("lo", .i 64), ("d", .i 64)],
    ops := #[.cast "h1" "zext" (.i 64) (.i 128) "hi", .cast "l1" "zext" (.i 64) (.i 128) "lo",
      .cast "d1" "zext" (.i 64) (.i 128) "d", .const "c" (.i 128) 64,
      .binop "h2" "shl" (.i 128) "h1" "c", .binop "n" "add" (.i 128) "l1" "h2",
      .binop "q" "udiv" (.i 128) "n" "d1", .cast "r" "trunc" (.i 128) (.i 64) "q"],
    term := .ret ("r", .i 64) }

/-- `pg_div2(hi, lo, d)`: the quotient of a number of two limbs by a word above its top limb. -/
def div2Fn : MFunc :=
  { name := "pg_div2", params := [.i 64, .i 64, .i 64], ret := .i 64, blocks := [div2Entry] }

def Div2Spec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (hi lo d : Nat), NLA m → hi < d → lo < 2 ^ 64 → d < 2 ^ 64 →
    OkOrFail (f #[argWord hi, argWord lo, argWord d] m) fun r =>
      r = (m, #[argWord ((lo + 2 ^ 64 * hi) / d)])

theorem div2Fn_spec (F : Nat) : Div2Spec (runFuncCFG T call F div2Fn) := by
  intro m hi lo d hnla hh hl hd
  refine Safe.func (b := div2Entry) (rest := []) rfl rfl
    (P := fun r => r = (m, #[argWord ((lo + 2 ^ 64 * hi) / d)])) ?_ F
  refine Safe.step ?_
  simp only [div2Entry]
  run_ops [Nat.reduceLT, wide_zext (show hi < 2 ^ 64 by omega), wide_zext hl, wide_zext hd, wide_shl,
    wide_add, wide_ub (show 0 < d by omega) hd, Bool.false_eq_true,
    wide_udiv (show lo + 2 ^ 64 * hi < 2 ^ 128 by omega) (show 0 < d by omega) hd, wide_trunc]
  exact .ok ⟨argWord ((lo + 2 ^ 64 * hi) / d), by run_ops [], return_self hnla _⟩

/-! ## `pg_limb_clz` -/

def clzEntry : MBlock :=
  { label := "entry", args := [("v", .i 64)], ops := #[.const "z" (.i 64) 0],
    term := .br "head" [("v", .i 64), ("z", .i 64)] }
def clzHead : MBlock :=
  { label := "head", args := [("x", .i 64), ("s", .i 64)],
    ops := #[.const "l" (.i 64) ((2 ^ 63 : Nat) : Int), .icmp "c" 6 (.i 64) "x" "l"],
    term := .condBr "c" "body" [] "done" [] }
def clzBody : MBlock :=
  { label := "body", args := [],
    ops := #[.binop "x2" "add" (.i 64) "x" "x", .const "o1" (.i 64) 1,
      .binop "s1" "add" (.i 64) "s" "o1"],
    term := .br "head" [("x2", .i 64), ("s1", .i 64)] }
def clzDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("s", .i 64) }

/-- `pg_limb_clz(v)`: the number of leading zeros of a nonzero word. -/
def clzFn : MFunc :=
  { name := "pg_limb_clz", params := [.i 64], ret := .i 64,
    blocks := [clzEntry, clzHead, clzBody, clzDone] }

def ClzSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (v : Nat), NLA m → 0 < v → v < 2 ^ 64 →
    OkOrFail (f #[argWord v] m) fun r => r = (m, #[argWord (63 - v.log2)])

/-- The word after `63 - log2 v - k` doublings: its top bit is set exactly when `k = 0`. -/
theorem clz_value {v k : Nat} (h0 : 0 < v) (h64 : v < 2 ^ 64) (hk : k ≤ 63 - v.log2) :
    v * 2 ^ (63 - v.log2 - k) < 2 ^ (64 - k) ∧
      2 ^ (63 - k) ≤ v * 2 ^ (63 - v.log2 - k) := by
  have h1 : 2 ^ v.log2 ≤ v := Nat.log2_self_le (by omega)
  have h2 : v < 2 ^ (v.log2 + 1) := Nat.lt_log2_self
  have h3 : v.log2 < 64 := (Nat.log2_lt (by omega)).mpr h64
  constructor
  · rw [show 64 - k = v.log2 + 1 + (63 - v.log2 - k) by omega, Nat.pow_add]
    exact Nat.mul_lt_mul_of_pos_right h2 (Nat.pow_pos (by decide))
  · rw [show 63 - k = v.log2 + (63 - v.log2 - k) by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h1

theorem clzFn_spec (F : Nat) : ClzSpec (runFuncCFG T call F clzFn) := by
  intro m v hnla h0 h64
  refine Safe.func (b := clzEntry) (rest := [clzHead, clzBody, clzDone]) rfl rfl
    (P := fun r => r = (m, #[argWord (63 - v.log2)])) ?_ F
  have b1 : blockOf clzFn.blocks "head" = some clzHead := rfl
  have b2 : blockOf clzFn.blocks "body" = some clzBody := rfl
  have b3 : blockOf clzFn.blocks "done" = some clzDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := clzFn.blocks)
    (Q := fun r => (r.2.popFrame m.depth, #[r.1]) = (m, #[argWord (63 - v.log2)]))
    (ops := clzHead.ops.toList) (term := clzHead.term)
    (I := fun k regs m' => m' = enter m ∧ k ≤ 63 - v.log2 ∧
      regs "x" = some (argWord (v * 2 ^ (63 - v.log2 - k))) ∧
      regs "s" = some (argWord (63 - v.log2 - k))) ?_ ?_
  · refine Safe.step ?_
    simp only [clzEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, clzHead]
    run_ops [Option.map_some]
    refine hloop (63 - v.log2) _ _ ⟨rfl, Nat.le_refl _, ?_, ?_⟩
    · rw [Nat.sub_self, Nat.pow_zero, Nat.mul_one]; run_ops []
    · rw [Nat.sub_self]; run_ops []
  · rintro regs m' ⟨rfl, hk, r1, r2⟩
    obtain ⟨h1, h2⟩ := clz_value h0 h64 hk
    simp only [Nat.sub_zero] at h1 h2 r1 r2
    refine Safe.step ?_
    simp only [clzHead]
    run_ops [r1, word_ult h1 (show 2 ^ 63 < 2 ^ 64 by decide)]
    refine .ok ⟨v * 2 ^ (63 - v.log2) < 2 ^ 63, inferInstance, by run_ops [argBit],
      fun h => absurd h (by omega), fun _ => ?_⟩
    simp only [Enters, b3, clzDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord (63 - v.log2), by run_ops [r2], return_self hnla _⟩)
  · rintro k ih regs m' ⟨rfl, hk, r1, r2⟩
    obtain ⟨h1, -⟩ := clz_value h0 h64 hk
    have h3 : v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 63 :=
      Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) (by omega))
    have e : v * 2 ^ (63 - v.log2 - k) =
        v * 2 ^ (63 - v.log2 - (k + 1)) + v * 2 ^ (63 - v.log2 - (k + 1)) := by
      rw [show 63 - v.log2 - k = 63 - v.log2 - (k + 1) + 1 by omega, Nat.pow_succ, ← Nat.mul_assoc]
      omega
    refine Safe.step ?_
    simp only [clzHead]
    run_ops [r1, word_ult (show v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 64 by omega)
      (show 2 ^ 63 < 2 ^ 64 by decide)]
    refine .ok ⟨v * 2 ^ (63 - v.log2 - (k + 1)) < 2 ^ 63, inferInstance, by run_ops [argBit],
      fun _ => ?_, fun h => absurd h3 h⟩
    simp only [Enters, b2, clzBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, r2]
    refine .ok ?_
    simp only [Exits, Enters, b1, clzHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨rfl, by omega, ?_, ?_⟩
    · rw [e]; run_ops []
    · rw [show 63 - v.log2 - k = 63 - v.log2 - (k + 1) + 1 by omega]; run_ops []

/-! ## One word of an array -/

/-- A store of one word into a live array. -/
theorem store_limb {m : MemoryState} (hinv : HeapInv m) {p w : Nat} (h : LiveHolds m p 8)
    (hw : w < 2 ^ 64) :
    ∃ m', m.llvmStore (ptrAt p) (argWord w) = .ok m' ∧ Writes m m' p 8 ∧ WordsAt m' p [w] := by
  obtain ⟨m', h1, h2⟩ := (Filled.start (n := 1) h).snoc hinv (by decide) hw
  simp only [List.length_nil, Nat.mul_zero, Nat.add_zero, List.nil_append] at h1 h2
  exact ⟨m', h1, h2.writes, h2.words⟩

/-- Two adjacent parts of one array. -/
theorem wordsAt_join {m : MemoryState} {a : Nat} {xs ys : List Nat}
    (hr : LiveHolds m a (8 * (xs.length + ys.length))) (h1 : WordsAt m a xs)
    (h2 : WordsAt m (a + 8 * xs.length) ys) : WordsAt m a (xs ++ ys) :=
  ⟨by rw [List.length_append]; exact hr, limbs_append.mpr ⟨h1.2.1, h2.2.1⟩, h1.2.2.append h2.2.2⟩

theorem _root_.PureVeir.Proof.Mpn.Writes.live {m m' : MemoryState} {a len b n : Nat}
    (h : Writes m m' a len) (hl : LiveHolds m b n) : LiveHolds m' b n := hl.congr h.objects

/-! ## `pg_div_word` -/

def dwEntry : MBlock :=
  { label := "entry", args := [("qp", .ptr), ("ap", .ptr), ("n", .i 64), ("v", .i 64)],
    ops := #[.const "z" (.i 64) 0], term := .br "head" [("n", .i 64), ("z", .i 64)] }
def dwHead : MBlock :=
  { label := "head", args := [("k", .i 64), ("r", .i 64)],
    ops := #[.icmp "e" 0 (.i 64) "k" "z"], term := .condBr "e" "done" [] "body" [] }
def dwBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "o1" (.i 64) 1, .binop "j" "sub" (.i 64) "k" "o1", .const "c8" (.i 64) 8,
      .binop "o" "mul" (.i 64) "c8" "j", .gepDyn "p" "ap" "o", .load "x" (.i 64) "p",
      .call "q" (.i 64) "pg_div2" [("r", .i 64), ("x", .i 64), ("v", .i 64)],
      .gepDyn "t" "qp" "o", .store "q" (.i 64) "t", .binop "qv" "mul" (.i 64) "q" "v",
      .binop "r1" "sub" (.i 64) "x" "qv"],
    term := .br "head" [("j", .i 64), ("r1", .i 64)] }
def dwDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("r", .i 64) }

/-- `pg_div_word(qp, ap, n, v)`: `qp[0..n] = ap[0..n] / v`, the remainder returned. -/
def divWordFn : MFunc :=
  { name := "pg_div_word", params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64,
    blocks := [dwEntry, dwHead, dwBody, dwDone] }

theorem divShort_length (v : Nat) : ∀ a : List Nat, (divShort v a).1.length = a.length
  | [] => rfl
  | x :: xs => by simp only [divShort, List.length_cons, divShort_length v xs]

/-- The remainder of a step from its quotient, modulo `2^64`. -/
theorem word_rem {x r v : Nat} (h0 : 0 < v) :
    LLVM.Int.sub (.val (BitVec.ofNat 64 x)) (.val (BitVec.ofNat 64 ((x + 2 ^ 64 * r) / v * v))) =
      .val (BitVec.ofNat 64 ((x + 2 ^ 64 * r) % v)) := by
  have h1 := Nat.div_add_mod (x + 2 ^ 64 * r) v
  have h2 := Nat.mod_lt (x + 2 ^ 64 * r) h0
  rw [Nat.mul_comm v] at h1
  generalize (x + 2 ^ 64 * r) / v * v = q at *
  generalize (x + 2 ^ 64 * r) % v = s at *
  simp only [LLVM.Int.sub, Id.run]
  simp
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

def DivWordSpec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (qp ap v : Nat) (as : List Nat), HeapInv m → NLA m → WordsAt m ap as →
    LiveHolds m qp (8 * as.length) → Apart qp (8 * as.length) ap (8 * as.length) → 0 < v →
    v < 2 ^ 64 →
    OkOrFail (f #[argPtr qp, argPtr ap, argWord as.length, argWord v] m) fun r =>
      r.2 = #[argWord (divShort v as).2] ∧ Writes m r.1 qp (8 * as.length) ∧
        WordsAt r.1 qp (divShort v as).1

/-- The invariant at the head: `k` limbs are left. -/
structure DivWordInv (m₀ : MemoryState) (qp ap v : Nat) (as : List Nat) (k : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  rq : regs "qp" = some (argPtr qp)
  ra : regs "ap" = some (argPtr ap)
  rv : regs "v" = some (argWord v)
  rz : regs "z" = some (argWord 0)
  rk : regs "k" = some (argWord k)
  rr : regs "r" = some (argWord (divShort v (as.drop k)).2)
  le : k ≤ as.length
  writes : Writes m₀ m qp (8 * as.length)
  words : WordsAt m (qp + 8 * k) (divShort v (as.drop k)).1

/-- **Division by one limb, for every number of limbs.** -/
theorem divWordFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hD : Div2Spec (call (sym "pg_div2"))) (F : Nat) :
    DivWordSpec (runFuncCFG T call F divWordFn) := by
  intro m qp ap v as hinv hnla ha hq hap h0 hv
  have hn : as.length < 2 ^ 61 := by have := ha.1.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hq' : LiveHolds (enter m) qp (8 * as.length) := hq
  refine Safe.func (b := dwEntry) (rest := [dwHead, dwBody, dwDone]) rfl rfl
    (P := fun r => r.2 = #[argWord (divShort v as).2] ∧ Writes m r.1 qp (8 * as.length) ∧
        WordsAt r.1 qp (divShort v as).1) ?_ F
  have b1 : blockOf divWordFn.blocks "head" = some dwHead := rfl
  have b2 : blockOf divWordFn.blocks "body" = some dwBody := rfl
  have b3 : blockOf divWordFn.blocks "done" = some dwDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := divWordFn.blocks)
    (Q := fun r => #[r.1] = #[argWord (divShort v as).2] ∧
      Writes m (r.2.popFrame m.depth) qp (8 * as.length) ∧
      WordsAt (r.2.popFrame m.depth) qp (divShort v as).1)
    (ops := dwHead.ops.toList) (term := dwHead.term) (I := DivWordInv (enter m) qp ap v as) ?_ ?_
  · refine Safe.step ?_
    simp only [dwEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, dwHead]
    run_ops [Option.map_some]
    refine hloop as.length _ _ ⟨by run_ops [], by run_ops [], by run_ops [], by run_ops [],
      by run_ops [], ?_, Nat.le_refl _, Writes.refl _ _ _, ?_⟩
    · rw [List.drop_length]; run_ops [divShort]
    · rw [List.drop_length]
      exact ⟨hq'.sub (by omega) (by simp [divShort]), Limbs.nil, fun k hk => absurd hk (by simp [divShort])⟩
  · intro regs m' h
    have h1 := h.rr
    have h2 := h.words
    rw [List.drop_zero] at h1 h2
    refine Safe.step ?_
    simp only [dwHead]
    run_ops [h.rk, h.rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b3, dwDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord (divShort v as).2, by run_ops [h1], rfl,
      writes_return hnla h.writes, h2.popFrame hnla h.writes⟩)
  · intro k ih regs m' h
    have hk : k < as.length := h.le
    have hx := ha.2.1 _ (List.getElem_mem hk)
    have hd : as.drop k = as[k] :: as.drop (k + 1) := List.drop_eq_getElem_cons hk
    have hr := (divShort_spec hv h0 (ha.2.1.drop (k + 1))).2.1
    have hlen : (divShort v (as.drop (k + 1))).1.length = as.length - (k + 1) := by
      rw [divShort_length, List.length_drop]
    have hm : HeapInv m' := h.writes.heapInv hinv'
    have hs : WordsAt m' ap as := h.writes.wordsAt ha.enter (by unfold Apart at hap; omega)
    refine Safe.step ?_
    simp only [dwHead]
    run_ops [h.rk, h.rz, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, dwBody]
    run_ops [bindInto]
    refine Safe.step ?_
    have hld := load_limb hT hm hs hk
    simp only [argWord] at hld
    run_ops [h.rk, h.ra, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld]
    refine okOrFail_call [argWord (divShort v (as.drop (k + 1))).2, argWord as[k], argWord v]
      (by run_ops [h.rr, h.rv]) (hD m' _ _ _ (h.writes.nla hnla.depth_succ) hr hx hv) ?_
    intro m1 rs h1; cases h1
    refine ⟨_, rfl, ?_⟩
    have hstep : divShort v (as.drop k) =
        ((as[k] + 2 ^ 64 * (divShort v (as.drop (k + 1))).2) / v :: (divShort v (as.drop (k + 1))).1,
          (as[k] + 2 ^ 64 * (divShort v (as.drop (k + 1))).2) % v) := by rw [hd, divShort]
    have hwds := h.words
    generalize divShort v (as.drop (k + 1)) = p at *
    have hqw : (as[k] + 2 ^ 64 * p.2) / v < 2 ^ 64 := by
      refine Nat.div_lt_of_lt_mul ?_
      have : 2 ^ 64 * (p.2 + 1) ≤ 2 ^ 64 * v := Nat.mul_le_mul_left _ hr
      rw [Nat.mul_comm v]; omega
    have hroom : LiveHolds m' (qp + 8 * k) (8 * (as.length - k)) :=
      h.writes.live (hq'.sub (by omega) (by omega))
    obtain ⟨m1, hst, hw, hwd⟩ := store_limb hm (hroom.sub (Nat.le_refl _) (by omega)) hqw
    simp only [argWord] at hst
    run_ops [h.rq, h.rv, hst, word_rem h0]
    refine .ok ?_
    simp only [Exits, Enters, b1, dwHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨by run_ops [h.rq], by run_ops [h.ra], by run_ops [h.rv], by run_ops [h.rz],
      by run_ops [], ?_, by omega, h.writes.trans (hw.widen (by omega) (by omega)), ?_⟩
    · rw [hstep]; run_ops []
    · rw [hstep]
      refine wordsAt_join (xs := [_]) ?_ hwd ?_
      · rw [hlen, List.length_singleton]
        exact hw.live (hroom.sub (Nat.le_refl _) (by omega))
      · rw [List.length_singleton, show qp + 8 * k + 8 * 1 = qp + 8 * (k + 1) by omega]
        exact hw.wordsAt hwds (by omega)

/-! ## `pg_limbs_shl1` -/

def s1Entry : MBlock :=
  { label := "entry", args := [("rp", .ptr), ("sp", .ptr), ("n", .i 64), ("sh", .i 64)],
    ops := #[.const "z" (.i 64) 0, .icmp "e" 0 (.i 64) "sh" "z"],
    term := .condBr "e" "copy" [] "bits" [] }
def s1Copy : MBlock :=
  { label := "copy", args := [],
    ops := #[.call "cz" (.i 64) "pg_limbs_incr" [("rp", .ptr), ("sp", .ptr), ("n", .i 64), ("z", .i 64)],
      .const "c8" (.i 64) 8, .binop "o" "mul" (.i 64) "c8" "n", .gepDyn "t" "rp" "o",
      .store "z" (.i 64) "t"],
    term := .ret ("z", .i 64) }
def s1Bits : MBlock :=
  { label := "bits", args := [],
    ops := #[.store "z" (.i 64) "rp",
      .call "kv" (.i 64) shiftName [("rp", .ptr), ("sp", .ptr), ("n", .i 64), ("sh", .i 64)]],
    term := .ret ("z", .i 64) }

/-- `pg_limbs_shl1(rp, sp, n, sh)`: `rp[0..n+1] = sp[0..n] * 2^sh`, for `sh < 64`. It returns 0. -/
def shl1Fn : MFunc :=
  { name := "pg_limbs_shl1", params := [.ptr, .ptr, .i 64, .i 64], ret := .i 64,
    blocks := [s1Entry, s1Copy, s1Bits] }

def Shl1Spec (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp sp sh : Nat) (as : List Nat), HeapInv m → NLA m → WordsAt m sp as →
    LiveHolds m rp (8 * (as.length + 1)) →
    Apart rp (8 * (as.length + 1)) sp (8 * as.length) → sh < 64 →
    OkOrFail (f #[argPtr rp, argPtr sp, argWord as.length, argWord sh] m) fun r =>
      r.2 = #[argWord 0] ∧ Writes m r.1 rp (8 * (as.length + 1)) ∧ WordsAt r.1 rp (shl1 as sh)

theorem shl1Fn_spec (hC : MulCalls call) (F : Nat) :
    Shl1Spec (runFuncCFG T call F shl1Fn) := by
  intro m rp sp sh as hinv hnla hs hr hap hsh
  have hn : as.length < 2 ^ 61 := by have := hs.1.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hr' : LiveHolds (enter m) rp (8 * (as.length + 1)) := hr
  unfold Apart at hap
  refine Safe.func (b := s1Entry) (rest := [s1Copy, s1Bits]) rfl rfl
    (P := fun r => r.2 = #[argWord 0] ∧ Writes m r.1 rp (8 * (as.length + 1)) ∧
      WordsAt r.1 rp (shl1 as sh)) ?_ F
  have b1 : blockOf shl1Fn.blocks "copy" = some s1Copy := rfl
  have b2 : blockOf shl1Fn.blocks "bits" = some s1Bits := rfl
  refine Safe.step ?_
  simp only [s1Entry]
  run_ops [word_eq (show sh < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
  refine .ok ⟨sh = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
  · simp only [Enters, b1, s1Copy]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr rp, argPtr sp, argWord as.length, argWord 0] (by run_ops [])
      (copy_rule hC.limb.incr hinv' hnla.depth_succ rfl hs.enter
        (hr'.sub (Nat.le_refl _) (by omega)) (by unfold BelowOrPast; omega)) ?_
    rintro m1 rs ⟨h1, w1, d1⟩
    refine ⟨_, h1, ?_⟩
    obtain ⟨m2, st, w2, d2⟩ := store_limb (w1.heapInv hinv') (p := rp + 8 * as.length) (w := 0)
      (w1.live (hr'.sub (by omega) (by omega))) (by decide)
    simp only [argWord] at st
    run_ops [st]
    have hw : Writes (enter m) m2 rp (8 * (as.length + 1)) :=
      (w1.widen (Nat.le_refl _) (by omega)).trans (w2.widen (by omega) (by omega))
    refine .ok ⟨argWord 0, by run_ops [], rfl, writes_return hnla hw, WordsAt.popFrame hnla hw ?_⟩
    have e : shl1 as sh = as ++ [0] := by rw [shl1, ite_eq_left h0]
    rw [e]
    exact wordsAt_join (by rw [List.length_singleton]; exact hw.live hr')
      (w2.wordsAt d1 (by omega)) d2
  · simp only [Enters, b2, s1Bits]
    run_ops [bindInto]
    refine Safe.step ?_
    obtain ⟨m1, st, w1, d1⟩ := store_limb hinv' (w := 0) (hr'.sub (Nat.le_refl _) (by omega))
      (by decide)
    simp only [argWord] at st
    run_ops [st]
    refine okOrFail_call [argPtr rp, argPtr sp, argWord as.length, argWord sh] (by run_ops [])
      (hC.shift m1 rp sp as sh 0 ⟨w1.heapInv hinv', w1.wordsAt hs.enter (by omega), w1.live hr', d1,
        by omega, hsh, Nat.pow_pos (by decide), by omega⟩) ?_
    rintro m2 rs ⟨rv, h2, w2, d2⟩
    refine ⟨_, h2, ?_⟩
    have hw : Writes (enter m) m2 rp (8 * (as.length + 1)) :=
      (w1.widen (Nat.le_refl _) (by omega)).trans w2
    rw [execOps_nil]
    refine .ok ⟨argWord 0, by run_ops [], rfl, writes_return hnla hw, WordsAt.popFrame hnla hw ?_⟩
    have e : shl1 as sh = kShl as sh 0 := by rw [shl1, ite_eq_right h0]
    rw [e]
    exact d2

end PureVeir.Proof.Mpn
