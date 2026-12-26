module

public import PureVeir.Proof.Mpn.DivMod
public import PureVeir.Proof.Mpn.Pow
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_gcd` as a VeIR function

Euclid's algorithm, `(x, y) ↦ (y, x % y)` until `y = 0`, in two loops:

* `head`: `x` and `y` are numbers, boxes or objects. While one of them is an object, the remainder is
  a call of `lean_nat_big_mod`, which allocates.
* `whead`: once both are boxes, the loop runs on words with `urem`, without a call and without an
  allocation. A remainder of two boxes is a box, so it does not go back.

`gcd x 0 = x` is returned as the same object. The proof bounds the number of steps by `y`, which
decreases; as for the other functions, a run without enough fuel or memory fails.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The remainder of two words -/

theorem word_ne {d : Nat} (h0 : 0 < d) (hd : d < 2 ^ 64) : BitVec.ofNat 64 d ≠ 0#64 := fun e => by
  have := congrArg BitVec.toNat e
  simp only [BitVec.toNat_ofNat] at this
  omega

theorem word_ub {d : Nat} (h0 : 0 < d) (hd : d < 2 ^ 64) :
    (LLVM.Int.val (BitVec.ofNat 64 d)).isUnsignedDivisionUB = false := by
  simpa [LLVM.Int.isUnsignedDivisionUB] using word_ne h0 hd

theorem word_urem {n d : Nat} (hn : n < 2 ^ 64) (h0 : 0 < d) (hd : d < 2 ^ 64) :
    LLVM.Int.urem (.val (BitVec.ofNat 64 n)) (.val (BitVec.ofNat 64 d)) =
      .val (BitVec.ofNat 64 (n % d)) := by
  simp [LLVM.Int.urem, Id.run, word_ne h0 hd]
  apply BitVec.eq_of_toNat_eq
  have := Nat.mod_lt n h0
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hd, Nat.mod_eq_of_lt (show n % d < 2 ^ 64 by omega)]

/-! ## The function -/

def gcEntry : MBlock :=
  { label := "entry", args := [("a", .ptr), ("b", .ptr)], ops := #[],
    term := .br "head" [("a", .ptr), ("b", .ptr)] }

/-- Is `y` the box of 0? -/
def gcHead : MBlock :=
  { label := "head", args := [("x", .ptr), ("y", .ptr)],
    ops := #[.cast "wy" "ptrtoint" .ptr (.i 64) "y", .const "o1" (.i 64) 1,
      .icmp "e" 0 (.i 64) "wy" "o1"],
    term := .condBr "e" "done" [] "test" [] }
def gcDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("x", .ptr) }
def gcTest : MBlock :=
  { label := "test", args := [],
    ops := #[.cast "wx" "ptrtoint" .ptr (.i 64) "x", .binop "bx" "and" (.i 64) "wx" "o1",
      .const "z" (.i 64) 0, .icmp "ex" 0 (.i 64) "bx" "z"],
    term := .condBr "ex" "big" [] "testy" [] }
def gcTestY : MBlock :=
  { label := "testy", args := [],
    ops := #[.binop "by" "and" (.i 64) "wy" "o1", .icmp "ey" 0 (.i 64) "by" "z"],
    term := .condBr "ey" "big" [] "small" [] }
def gcBig : MBlock :=
  { label := "big", args := [],
    ops := #[.call "r" .ptr "lean_nat_big_mod" [("x", .ptr), ("y", .ptr)]],
    term := .br "head" [("y", .ptr), ("r", .ptr)] }
def gcSmall : MBlock :=
  { label := "small", args := [],
    ops := #[.binop "u0" "lshr" (.i 64) "wx" "o1", .binop "v0" "lshr" (.i 64) "wy" "o1"],
    term := .br "whead" [("u0", .i 64), ("v0", .i 64)] }
def gcWHead : MBlock :=
  { label := "whead", args := [("u", .i 64), ("v", .i 64)], ops := #[.icmp "ew" 0 (.i 64) "v" "z"],
    term := .condBr "ew" "wdone" [] "wbody" [] }
def gcWBody : MBlock :=
  { label := "wbody", args := [], ops := #[.binop "r1" "urem" (.i 64) "u" "v"],
    term := .br "whead" [("v", .i 64), ("r1", .i 64)] }
def gcWDone : MBlock :=
  { label := "wdone", args := [],
    ops := #[.binop "u2" "add" (.i 64) "u" "u", .binop "w" "add" (.i 64) "u2" "o1",
      .cast "p" "inttoptr" (.i 64) .ptr "w"],
    term := .ret ("p", .ptr) }

/-- `lean_nat_gcd(a, b)`. -/
def gcdFn : MFunc :=
  { name := "lean_nat_gcd", params := [.ptr, .ptr], ret := .ptr,
    blocks := [gcEntry, gcHead, gcDone, gcTest, gcTestY, gcBig, gcSmall, gcWHead, gcWBody, gcWDone] }

/-! ## The proof -/

theorem gcd_step (a b : Nat) : Nat.gcd b (a % b) = Nat.gcd a b := by
  rw [Nat.gcd_comm b, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The invariant of the loop on numbers: `b ≤ k`, and the greatest common divisor is `n`. -/
structure GcdInv (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rt : RtAlloc m₀ m
  nla : NLA m
  vals : ∃ p q a b, regs "x" = some (argPtr p) ∧ regs "y" = some (argPtr q) ∧ p < 2 ^ 64 ∧
    q < 2 ^ 64 ∧ NatObj limbRep m p a ∧ NatObj limbRep m q b ∧ b ≤ k ∧ Nat.gcd a b = n

/-- The invariant of the loop on words. -/
structure WGcdInv (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rt : RtAlloc m₀ m
  one : regs "o1" = some (argWord 1)
  zero : regs "z" = some (argWord 0)
  vals : ∃ a b, regs "u" = some (argWord a) ∧ regs "v" = some (argWord b) ∧ a < 2 ^ 63 ∧
    b < 2 ^ 63 ∧ b ≤ k ∧ Nat.gcd a b = n

/-- The address of a number is 1 exactly for 0. -/
theorem natObj_one_iff {m : MemoryState} {q b : Nat} (h : NatObj limbRep m q b) : q = 1 ↔ b = 0 := by
  rcases h with ⟨-, rfl⟩ | ⟨h1, h2⟩
  · simp only [boxWord]; omega
  · have := (limbRep.tag h2).2.1; omega

section Loops
variable {m : MemoryState} {n : Nat}

/-- The result, as the postcondition of a run inside the function. -/
abbrev GcQ (m : MemoryState) (n : Nat) (r : RuntimeValue × MemoryState) : Prop :=
  RetNum m n (r.2.popFrame m.depth, #[r.1])

/-- The end of the loop on words. -/
theorem gcWDone_enters (hnla : NLA m) {m1 : MemoryState} (hr : RtAlloc (enter m) m1) (hn : n < 2 ^ 63)
    {regs : Regs} (r1 : regs "u" = some (argWord n)) (r2 : regs "o1" = some (argWord 1)) :
    Enters T call gcdFn.blocks (GcQ m n) regs m1 "wdone" [] := by
  have b1 : blockOf gcdFn.blocks "wdone" = some gcWDone := rfl
  simp only [Enters, b1, gcWDone]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [r1, r2]
  refine .ok ⟨argPtr (boxWord n), by run_ops [boxWord, Nat.two_mul], ?_⟩
  exact ret_num hnla hr (RtAlloc.refl hr.heap) (boxWord_lt hn) (.inl ⟨hn, rfl⟩)

/-- **The loop on words.** -/
theorem gcWord_safe (hnla : NLA m) : ∀ k regs m1, WGcdInv (enter m) n k regs m1 →
    Safe T call gcdFn.blocks (GcQ m n) gcWHead.ops.toList gcWHead.term regs m1 := by
  have b1 : blockOf gcdFn.blocks "whead" = some gcWHead := rfl
  have b2 : blockOf gcdFn.blocks "wbody" = some gcWBody := rfl
  refine Safe.loop ?_ ?_
  · rintro regs m1 ⟨hr, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
    obtain rfl : b = 0 := by omega
    rw [Nat.gcd_zero_right] at hg; subst hg
    refine Safe.step ?_
    simp only [gcWHead]
    run_ops [r2, rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => gcWDone_enters hnla hr ha (by run_ops [r1]) (by run_ops [ro]),
      fun h => absurd trivial h⟩
  · rintro k ih regs m1 ⟨hr, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
    refine Safe.step ?_
    simp only [gcWHead]
    run_ops [r2, rz, word_eq (show b < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨b = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      rw [Nat.gcd_zero_right] at hg; subst hg
      exact gcWDone_enters hnla hr ha (by run_ops [r1]) (by run_ops [ro])
    · have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
      simp only [Enters, b2, gcWBody]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [r1, r2, word_ub (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega), Bool.false_eq_true,
        word_urem (show a < 2 ^ 64 by omega) (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega)]
      refine .ok ?_
      simp only [Exits, Enters, b1, gcWHead]
      run_ops [bindInto, r2, Option.map_some]
      exact ih _ _ ⟨hr, by run_ops [ro], by run_ops [rz], b, a % b, by run_ops [], by run_ops [], hb,
        by omega, by omega, by rw [gcd_step]; exact hg⟩

/-- **The loop on numbers.** -/
theorem gcHead_safe (hM : NatFnAllN limbRep (call (sym "lean_nat_big_mod")) (· % ·))
    (hMn : ∀ a m r, call (sym "lean_nat_big_mod") a m = .ok r → NLA m → NLA r.1) (hnla : NLA m) :
    ∀ k regs m1, GcdInv (enter m) n k regs m1 →
      Safe T call gcdFn.blocks (GcQ m n) gcHead.ops.toList gcHead.term regs m1 := by
  have b1 : blockOf gcdFn.blocks "head" = some gcHead := rfl
  have b2 : blockOf gcdFn.blocks "done" = some gcDone := rfl
  have b3 : blockOf gcdFn.blocks "test" = some gcTest := rfl
  have b4 : blockOf gcdFn.blocks "testy" = some gcTestY := rfl
  have b5 : blockOf gcdFn.blocks "big" = some gcBig := rfl
  have b6 : blockOf gcdFn.blocks "small" = some gcSmall := rfl
  have b7 : blockOf gcdFn.blocks "whead" = some gcWHead := rfl
  -- the exit
  have hdone : ∀ {regs : Regs} {m1 : MemoryState} {p a : Nat}, RtAlloc (enter m) m1 → p < 2 ^ 64 →
      NatObj limbRep m1 p a → a = n → regs "x" = some (argPtr p) →
      Enters T call gcdFn.blocks (GcQ m n) regs m1 "done" [] := by
    rintro regs m1 p a hr hp hN rfl r1
    simp only [Enters, b2, gcDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr p, r1, ret_num hnla hr (RtAlloc.refl hr.heap) hp hN⟩)
  refine Safe.loop ?_ ?_
  · rintro regs m1 ⟨hr, hn, p, q, a, b, r1, r2, hp, hq, hA, hB, hk, hg⟩
    obtain rfl : b = 0 := by omega
    obtain rfl := (natObj_one_iff hB).mpr rfl
    rw [Nat.gcd_zero_right] at hg
    refine Safe.step ?_
    simp only [gcHead]
    run_ops [r2, word_eq (show 1 < 2 ^ 64 by decide) (show 1 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => hdone hr hp hA hg (by run_ops [r1]), fun h => absurd trivial h⟩
  · rintro k ih regs m1 ⟨hr, hn, p, q, a, b, r1, r2, hp, hq, hA, hB, hk, hg⟩
    have h1 := natObj_one_iff hB
    refine Safe.step ?_
    simp only [gcHead]
    run_ops [r2, word_eq hq (show 1 < 2 ^ 64 by decide)]
    refine .ok ⟨q = 1, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · rw [h1.mp h, Nat.gcd_zero_right] at hg
      exact hdone hr hp hA hg (by run_ops [r1])
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h' => h (h1.mpr h')
    have hlt := Nat.mod_lt a hb0
    -- a step with a call
    have hbig : ∀ (R : Regs), R "x" = some (argPtr p) → R "y" = some (argPtr q) →
        Enters T call gcdFn.blocks (GcQ m n) R m1 "big" [] := by
      intro R q1 q2
      simp only [Enters, b5, gcBig]
      run_ops [bindInto]
      refine Safe.step ?_
      have hc : OkOrFail (call (sym "lean_nat_big_mod") #[argPtr p, argPtr q] m1) fun r =>
          NLA r.1 ∧ RetNum m1 (a % b) r := by
        rcases hM.addr hr.heap hn hp hq hA hB with h | ⟨r, h, h'⟩
        · exact .inl h
        · exact .inr ⟨r, h, hMn _ _ _ h hn, h'⟩
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [q1, q2]) hc ?_
      rintro m2 rs ⟨hn2, hr2, p2, hp2, h2, hN2⟩
      refine ⟨_, h2, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b1, gcHead]
      run_ops [bindInto, q2, Option.map_some]
      exact ih _ _ ⟨hr.trans hr2, hn2, q, p2, b, a % b, by run_ops [], by run_ops [], hq, hp2,
        hB.mono hr2.ext, hN2, by omega, by rw [gcd_step]; exact hg⟩
    simp only [Enters, b3, gcTest]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, even_test]
    refine .ok ⟨p % 2 = 0, inferInstance, by run_ops [argBit],
      fun _ => hbig _ (by run_ops [r1]) (by run_ops [r2]), fun hpo => ?_⟩
    simp only [Enters, b4, gcTestY]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [even_test]
    refine .ok ⟨q % 2 = 0, inferInstance, by run_ops [argBit],
      fun _ => hbig _ (by run_ops [r1]) (by run_ops [r2]), fun hqo => ?_⟩
    -- two boxes
    have ha := (natObj_box_iff hA).mp (by omega)
    have hb := (natObj_box_iff hB).mp (by omega)
    have ep : p / 2 = a := by
      rcases hA with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp only [boxWord]; omega
      · omega
    have eq : q / 2 = b := by
      rcases hB with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp only [boxWord]; omega
      · omega
    simp only [Enters, b6, gcSmall]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_half hp, word_half hq, ep, eq]
    refine .ok ?_
    simp only [Exits, Enters, b7]
    run_ops [bindInto, gcWHead, Option.map_some]
    exact gcWord_safe hnla b _ _ ⟨hr, by run_ops [], by run_ops [], a, b, by run_ops [], by run_ops [],
      ha, hb, Nat.le_refl _, hg⟩

end Loops

/-- **`lean_nat_gcd` meets its model on the memories with `NLA`**, for `limbRep`: all pairs of boxes
    and number objects, zero included, every fuel. -/
theorem gcdFn_spec (hM : NatFnAllN limbRep (call (sym "lean_nat_big_mod")) (· % ·))
    (hMn : ∀ a m r, call (sym "lean_nat_big_mod") a m = .ok r → NLA m → NLA r.1) (F : Nat) :
    NatFnAllN limbRep (runFuncCFG T call F gcdFn) Nat.gcd := by
  refine natFnAll_of_views fun m x y as bs hinv hnla hx hy hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine Safe.func (b := gcEntry) (rest := gcdFn.blocks.tail) rfl rfl
    (P := RetNum m (Nat.gcd (lval as) (lval bs))) ?_ F
  have b1 : blockOf gcdFn.blocks "head" = some gcHead := rfl
  refine Safe.step ?_
  simp only [gcEntry]
  run_ops []
  refine .ok ?_
  simp only [Exits, Enters, b1]
  run_ops [bindInto, gcHead, Option.map_some]
  exact gcHead_safe hM hMn hnla (lval bs) _ _ ⟨RtAlloc.refl hinv', hnla.depth_succ, x, y, lval as,
    lval bs, by run_ops [], by run_ops [], hx, hy,
    hva.natObj.mono (extends_depth m (m.depth + 1)), hvb.natObj.mono (extends_depth m (m.depth + 1)),
    Nat.le_refl _, rfl⟩

end PureVeir.Proof.Mpn
