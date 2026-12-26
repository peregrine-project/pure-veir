module

public import PureVeir.Proof.RcNumRt.Pow
public import PureVeir.Proof.RcNumRt.DivMod
public import PureVeir.Proof.RcNumRt.Shift
public import PureVeir.Proof.Mpn.Gcd
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The greatest common divisor with counts

Two boxes are handled by the loop on words of `Mpn/Gcd.lean`. Otherwise the loop on numbers owns both numbers: it
starts at `x + y` and a copy of `y`, and drops the dividend after each remainder. The dividend is at least the divisor
(`GcdInvC`), so the remainder is a new number and never the dividend with one more in its count.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn.Cnt

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep natObj_cntRep_unique)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Facts on owned numbers -/

/-- An owned number that is a box owns no object. -/
theorem NumO.box {b : Nat} {m : MemoryState} {L : List Nat} {p n : Nat} (h : NumO b m L p n) (hp : p % 2 = 1) :
    L = [] ∧ n < 2 ^ 63 ∧ p = boxWord n := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨i, j, -, -, -, h⟩
  · exact ⟨h3, h1, h2⟩
  · obtain ⟨d, s, ls, -, -, hc, -⟩ := h.dig
    have := hc.even; omega

theorem NumO.hasCount {b : Nat} {m : MemoryState} {L : List Nat} {p n : Nat} (h : NumO b m L p n) :
    HasCount m p := by
  intro hp
  rcases h with ⟨-, h2, -⟩ | ⟨i, j, -, -, -, h⟩
  · simp only [boxWord] at h2; omega
  · exact ⟨0, h.count, by decide⟩

/-- The address of an owned number is 1 exactly for 0. -/
theorem NumO.one_iff {b : Nat} {m : MemoryState} {L : List Nat} {p n : Nat} (h : NumO b m L p n) :
    p = 1 ↔ n = 0 := by
  rcases h with ⟨-, h2, -⟩ | ⟨i, j, -, -, -, h⟩
  · simp only [boxWord] at h2; omega
  · obtain ⟨d, s, ls, -, -, hc, -⟩ := h.dig
    have := hc.even; have := h.big; omega

/-- The remainder of a number by a smaller or equal one is not the number. -/
theorem ArgInc.absurd_mod {m : MemoryState} {p a b : Nat} {r : MemoryState × Array RuntimeValue}
    (h : ArgInc m p (dmOp false a b) r) (ha : NatObj cntRep m p a) (h0 : 0 < b) (hab : b ≤ a) : False := by
  have h1 : dmOp false a b = a := natObj_cntRep_unique h.2.2.1 ha
  have h2 := Nat.mod_lt a h0
  simp only [dmOp, Bool.false_eq_true, ite_false] at h1
  omega

/-! ## The loop on words -/

/-- The invariant of the loop on words; the memory does not change. -/
def WInvC (m₁ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  m = m₁ ∧ regs "o1" = some (argWord 1) ∧ regs "z" = some (argWord 0) ∧
    ∃ a b, regs "u" = some (argWord a) ∧ regs "v" = some (argWord b) ∧ a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ b ≤ k ∧
      Nat.gcd a b = n

theorem gcWordC_safe {m₁ : MemoryState} {n : Nat} {Q : RuntimeValue × MemoryState → Prop}
    (hQ : n < 2 ^ 63 → Q (argPtr (boxWord n), m₁)) :
    ∀ k regs m, WInvC m₁ n k regs m → Safe T call gcdFnC.blocks Q gcWHead.ops.toList gcWHead.term regs m := by
  have b1 : blockOf gcdFnC.blocks "whead" = some gcWHead := rfl
  have b2 : blockOf gcdFnC.blocks "wbody" = some gcWBody := rfl
  have b3 : blockOf gcdFnC.blocks "wdone" = some gcWDone := rfl
  have hdone : ∀ {regs : Regs} {a : Nat}, a < 2 ^ 63 → a = n → regs "u" = some (argWord a) →
      regs "o1" = some (argWord 1) → Enters T call gcdFnC.blocks Q regs m₁ "wdone" [] := by
    rintro regs a ha rfl r1 r2
    simp only [Enters, b3, gcWDone]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, r2]
    exact .ok ⟨argPtr (boxWord a), by run_ops [boxWord, Nat.two_mul], hQ ha⟩
  refine Safe.loop ?_ ?_
  · rintro regs m ⟨rfl, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
    obtain rfl : b = 0 := by omega
    rw [Nat.gcd_zero_right] at hg
    refine Safe.step ?_
    simp only [gcWHead]
    run_ops [r2, rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => hdone ha hg (by run_ops [r1]) (by run_ops [ro]), fun h => absurd trivial h⟩
  · rintro k ih regs m ⟨rfl, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
    refine Safe.step ?_
    simp only [gcWHead]
    run_ops [r2, rz, word_eq (show b < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨b = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · subst h0
      rw [Nat.gcd_zero_right] at hg
      exact hdone ha hg (by run_ops [r1]) (by run_ops [ro])
    · have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
      simp only [Enters, b2, gcWBody]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [r1, r2, word_ub (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega), Bool.false_eq_true,
        word_urem (show a < 2 ^ 64 by omega) (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega)]
      refine .ok ?_
      simp only [Exits, Enters, b1, gcWHead]
      run_ops [bindInto, r2, Option.map_some]
      exact ih _ _ ⟨rfl, by run_ops [ro], by run_ops [rz], b, a % b, by run_ops [], by run_ops [], hb,
        by omega, by omega, by rw [gcd_step]; exact hg⟩

/-! ## The loop on numbers -/

/-- The invariant at the head: both numbers are owned, the second is not larger and at most `k`. -/
def GcdInvC (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ La Lb p q a b, Own m₀ m (La ++ Lb) ∧ regs "x" = some (argPtr p) ∧ regs "y" = some (argPtr q) ∧
    regs "o1" = some (argWord 1) ∧ regs "z" = some (argWord 0) ∧ regs "c1" = some (argPtr 1) ∧
    p < 2 ^ 64 ∧ q < 2 ^ 64 ∧ NumO m₀.objects.size m La p a ∧ NumO m₀.objects.size m Lb q b ∧
    (∀ k ∈ La, k ∉ Lb) ∧ b ≤ a ∧ b ≤ k ∧ Nat.gcd a b = n

/-- **`lean_nat_gcd`.** -/
theorem gcdFnC_spec (hA : FnC2 (call (sym "lean_nat_big_add")) Big2 (· + ·))
    (hS : FnC2 (call (sym "lean_nat_shiftl")) (fun _ _ => True) (· <<< ·))
    (hM : FnA2 (call (sym "lean_nat_big_mod")) (dmOp false))
    (hD : DropSpec (call (sym "pg_num_drop"))) (F : Nat) :
    FnC2 (runFuncCFG T call F gcdFnC) (fun _ _ => True) Nat.gcd := by
  intro m x y a₀ b₀ hinv hnla hx hy hva hvb _
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn0 : NLA (enter m) := hnla.depth_succ
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have ex := natObj_parity hva
  have ey := natObj_parity hvb
  refine Safe.func (b := gcEntryC) (rest := gcdFnC.blocks.tail) rfl rfl (P := RetN m (Nat.gcd a₀ b₀)) ?_ F
  have b1 : blockOf gcdFnC.blocks "entryb" = some gcEntryYC := rfl
  have b2 : blockOf gcdFnC.blocks "words" = some gcWordsC := rfl
  have b3 : blockOf gcdFnC.blocks "init" = some gcInitC := rfl
  have b4 : blockOf gcdFnC.blocks "head" = some gcHeadC := rfl
  have b5 : blockOf gcdFnC.blocks "done" = some gcDone := rfl
  have b6 : blockOf gcdFnC.blocks "test" = some gcTestC := rfl
  have b7 : blockOf gcdFnC.blocks "testy" = some gcTestY := rfl
  have b8 : blockOf gcdFnC.blocks "big" = some gcBigC := rfl
  have b9 : blockOf gcdFnC.blocks "small" = some gcSmall := rfl
  have b10 : blockOf gcdFnC.blocks "whead" = some gcWHead := rfl
  -- the result of the loop on words
  have hword : ∀ {m1 : MemoryState}, Own (enter m) m1 [] → Nat.gcd a₀ b₀ < 2 ^ 63 →
      RetN m (Nat.gcd a₀ b₀) (m1.popFrame m.depth, #[argPtr (boxWord (Nat.gcd a₀ b₀))]) := fun h1 h2 =>
    (retN_box h1 h2 rfl).ret hnla
  -- the block `done`
  have hdone : ∀ (regs : Regs) (m1 : MemoryState) (La : List Nat) (p : Nat), Own (enter m) m1 La →
      regs "x" = some (argPtr p) → p < 2 ^ 64 → NumO (enter m).objects.size m1 La p (Nat.gcd a₀ b₀) →
      Enters T call gcdFnC.blocks (fun r => RetN m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
        regs m1 "done" [] := by
    intro regs m1 La p hr r1 hp hN
    simp only [Enters, b5, gcDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr p, by run_ops [r1],
      RetN.ret hnla (r := (_, #[argPtr _])) ⟨_, _, hp, rfl, hr, hN⟩⟩)
  have hloop := Safe.loop (T := T) (call := call) (bs := gcdFnC.blocks)
    (Q := fun r => RetN m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
    (ops := gcHeadC.ops.toList) (term := gcHeadC.term) (I := GcdInvC (enter m) (Nat.gcd a₀ b₀)) ?_ ?_
  · -- the start of the loop on numbers
    have hinit : ∀ (regs : Regs), regs "x0" = some (argPtr x) → regs "y0" = some (argPtr y) →
        regs "o1" = some (argWord 1) → regs "z" = some (argWord 0) → (2 ^ 63 ≤ a₀ ∨ 2 ^ 63 ≤ b₀) →
        Enters T call gcdFnC.blocks (fun r => RetN m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
          regs (enter m) "init" [] := by
      intro regs r1 r2 ro rz hbig
      simp only [Enters, b3, gcInitC]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [ro]
      refine okOrFail_call [argPtr x, argPtr y] (by run_ops [r1, r2])
        (hA _ _ _ _ _ hinv' hn0 hx hy hva' hvb' hbig) ?_
      rintro m1 rs ⟨L1, p1, hp1, h1, hr1, hN1⟩
      refine ⟨_, h1, ?_⟩
      refine okOrFail_call [argPtr y, argPtr 1] (by run_ops [r2])
        (hS _ _ _ _ 0 hr1.heap (hr1.nla hn0) hy (by decide) (hvb'.mono hr1.ext)
          (.inl ⟨by decide, rfl⟩) trivial) ?_
      rintro m2 rs ⟨L2, p2, hp2, h2, hr2, hN2⟩
      refine ⟨_, h2, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b4, gcHeadC]
      run_ops [bindInto, Option.map_some]
      have hN2' : NumO m1.objects.size m2 L2 p2 b₀ := hN2
      refine hloop b₀ _ _ ⟨L1, L2, p1, p2, a₀ + b₀, b₀, hr1.trans hr2, by run_ops [], by run_ops [],
        by run_ops [ro], by run_ops [rz], by run_ops [], hp1, hp2, hN1.grow hr2, hN2'.weaken hr1.size,
        fun k h h' => ?_, by omega, Nat.le_refl _, by simp⟩
      have h3 : k < m1.objects.size := (hN1.idx k h).2
      have := (hN2'.idx k h').1; omega
    refine Safe.step ?_
    simp only [gcEntryC]
    run_ops [even_test]
    refine .ok ⟨x % 2 = 0, inferInstance, by run_ops [argBit],
      fun h => hinit _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (.inl (ex.mp h)), fun hxo => ?_⟩
    simp only [Enters, b1, gcEntryYC]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [even_test]
    refine .ok ⟨y % 2 = 0, inferInstance, by run_ops [argBit],
      fun h => hinit _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (.inr (ey.mp h)), fun hyo => ?_⟩
    have ha : a₀ < 2 ^ 63 := by omega
    have hb : b₀ < 2 ^ 63 := by omega
    have e1 : x / 2 = a₀ := by
      rcases hva with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp only [boxWord]; omega
      · omega
    have e2 : y / 2 = b₀ := by
      rcases hvb with ⟨-, rfl⟩ | ⟨h, -⟩
      · simp only [boxWord]; omega
      · omega
    simp only [Enters, b2, gcWordsC]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_half hx, word_half hy, e1, e2]
    refine .ok ?_
    simp only [Exits, Enters, b10]
    run_ops [bindInto, gcWHead, Option.map_some]
    exact gcWordC_safe (hword (Own.refl hinv')) b₀ _ _ ⟨rfl, by run_ops [], by run_ops [], a₀, b₀, by run_ops [],
      by run_ops [], ha, hb, Nat.le_refl _, rfl⟩
  · -- the divisor is 0
    rintro regs m1 ⟨La, Lb, p, q, a, b, hr, r1, r2, ro, rz, rc, hp, hq, hA', hB', hd, hab, hk, hg⟩
    obtain rfl : b = 0 := by omega
    obtain rfl := hB'.one_iff.mpr rfl
    obtain ⟨rfl, -, -⟩ := hB'.box rfl
    rw [Nat.gcd_zero_right] at hg; subst hg
    refine Safe.step ?_
    simp only [gcHeadC]
    run_ops [r2, ro, word_eq (show 1 < 2 ^ 64 by decide) (show 1 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => hdone _ m1 La p (by simpa using hr) (by run_ops [r1]) hp hA', fun h => absurd trivial h⟩
  · rintro k ih regs m1 ⟨La, Lb, p, q, a, b, hr, r1, r2, ro, rz, rc, hp, hq, hA', hB', hd, hab, hk, hg⟩
    refine Safe.step ?_
    simp only [gcHeadC]
    run_ops [r2, ro, word_eq hq (show 1 < 2 ^ 64 by decide)]
    refine .ok ⟨q = 1, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · obtain ⟨rfl, -, -⟩ := hB'.box (by omega)
      rw [hB'.one_iff.mp h, Nat.gcd_zero_right] at hg; subst hg
      exact hdone _ m1 La p (by simpa using hr) (by run_ops [r1]) hp hA'
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h' => h (hB'.one_iff.mpr h')
    have hlt := Nat.mod_lt a hb0
    -- a step with a call
    have hbig : ∀ (R : Regs), R "x" = some (argPtr p) → R "y" = some (argPtr q) → R "o1" = some (argWord 1) →
        R "z" = some (argWord 0) → R "c1" = some (argPtr 1) →
        Enters T call gcdFnC.blocks (fun r => RetN m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
          R m1 "big" [] := by
      intro R q1 q2 q3 q4 q5
      simp only [Enters, b8, gcBigC]
      run_ops [bindInto]
      refine Safe.step ?_
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [q1, q2])
        (hM _ _ _ _ _ hr.heap (hr.nla hn0) hp hq hA'.natObj hB'.natObj hA'.hasCount) ?_
      intro m2 rs hres
      obtain ⟨L2, p2, hp2, h2, hr2, hN2⟩ := hres.resolve_right fun h => h.absurd_mod hA'.natObj hb0 hab
      refine ⟨_, h2, ?_⟩
      have hr2' := hr.trans hr2
      have hN2' : NumO m1.objects.size m2 L2 p2 (a % b) := hN2
      have hlt' : ∀ k ∈ L2, k ∉ La ++ Lb := fun k hk hk' => by
        have h1 := (hN2'.idx k hk).1
        rcases List.mem_append.mp hk' with h2 | h2
        · have := (hA'.idx k h2).2; omega
        · have := (hB'.idx k h2).2; omega
      refine okOrFail_call [argPtr p, argPtr 1] (by run_ops [q1, q5])
        (hD (enter m) m2 _ (Lb ++ L2) La p 1 a hn0 (hr2'.nla hn0) hr2' hp (by decide) (hA'.grow hr2)
          (fun h h' => by omega) fun k hk => by
            simp only [List.mem_append] at hk ⊢
            rcases hk with (h | h) | h
            · exact .inl h
            · exact .inr (.inl h)
            · exact .inr (.inr h)) ?_
      intro m3 rs hR
      refine ⟨_, hR.1, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b4, gcHeadC]
      run_ops [bindInto, q2, Option.map_some]
      exact ih _ _ ⟨Lb, L2, q, p2, b, a % b, hR.2.2.1, by run_ops [], by run_ops [], by run_ops [q3],
        by run_ops [q4], by run_ops [q5], hq, hp2, hR.numO (hB'.grow hr2) fun k hk h => hd k h hk,
        hR.numO (hN2'.weaken hr.size) fun k hk h => hlt' k hk (List.mem_append_left _ h),
        fun k hk h => hlt' k h (List.mem_append_right _ hk), by omega, by omega,
        by rw [gcd_step]; exact hg⟩
    simp only [Enters, b6, gcTestC]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r1, ro, rz, even_test]
    refine .ok ⟨p % 2 = 0, inferInstance, by run_ops [argBit],
      fun _ => hbig _ (by run_ops [r1]) (by run_ops [r2]) (by run_ops [ro]) (by run_ops [rz]) (by run_ops [rc]),
      fun hpo => ?_⟩
    simp only [Enters, b7, gcTestY]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [ro, rz, even_test]
    refine .ok ⟨q % 2 = 0, inferInstance, by run_ops [argBit],
      fun _ => hbig _ (by run_ops [r1]) (by run_ops [r2]) (by run_ops [ro]) (by run_ops [rz]) (by run_ops [rc]),
      fun hqo => ?_⟩
    -- two boxes
    obtain ⟨rfl, ha, ep⟩ := hA'.box (by omega)
    obtain ⟨rfl, hb, eq⟩ := hB'.box (by omega)
    have ep : p / 2 = a := by simp only [boxWord] at ep; omega
    have eq : q / 2 = b := by simp only [boxWord] at eq; omega
    simp only [Enters, b9, gcSmall]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [ro, word_half hp, word_half hq, ep, eq]
    refine .ok ?_
    simp only [Exits, Enters, b10]
    run_ops [bindInto, gcWHead, Option.map_some]
    exact gcWordC_safe (hword (by simpa using hr)) b _ _ ⟨rfl, by run_ops [ro], by run_ops [rz], a, b,
      by run_ops [], by run_ops [], ha, hb, Nat.le_refl _, hg⟩

end PureVeir.Proof.Mpn.Cnt
