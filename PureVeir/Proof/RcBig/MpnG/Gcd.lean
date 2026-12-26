module

public import PureVeir.Proof.RcBig.MpnG.Pow
public import PureVeir.Proof.Mpn.Gcd
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The greatest common divisor only adds objects

The proof of `Mpn/Gcd.lean` with the relations of `MpnG/Base.lean`. Both numbers of the loop are boxes, arguments of
the function, or new objects (`From`).
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- A box, an argument, or a new object. -/
def From (A : Nat → Prop) (m₀ m : MemoryState) (p : Nat) : Prop := p % 2 = 1 ∨ A p ∨ NumNew m₀ m p

/-- The invariant of the loop on numbers: `b ≤ k`, and the greatest common divisor is `n`. -/
structure GcdInv (A : Nat → Prop) (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rt : RtAlloc m₀ m
  nla : NLA m
  vals : ∃ p q a b, regs "x" = some (argPtr p) ∧ regs "y" = some (argPtr q) ∧ p < 2 ^ 64 ∧
    q < 2 ^ 64 ∧ NatObj limbRep m p a ∧ NatObj limbRep m q b ∧ b ≤ k ∧ Nat.gcd a b = n ∧ From A m₀ m p ∧
    From A m₀ m q

/-- **`lean_nat_gcd`**, on all numbers. -/
theorem gcdFn_spec (hM : GoodFn2 (call (sym "lean_nat_big_mod")) (fun _ _ => True) (· % ·))
    (hMn : ∀ a m r, call (sym "lean_nat_big_mod") a m = .ok r → NLA m → NLA r.1) (F : Nat) :
    GoodFn2 (runFuncCFG T call F gcdFn) (fun _ _ => True) Nat.gcd := by
  intro m x y a₀ b₀ hinv hnla hx hy hva hvb _
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  refine Safe.func (b := gcEntry) (rest := gcdFn.blocks.tail) rfl rfl
    (P := RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀)) ?_ F
  have b1 : blockOf gcdFn.blocks "head" = some gcHead := rfl
  have b2 : blockOf gcdFn.blocks "done" = some gcDone := rfl
  have b3 : blockOf gcdFn.blocks "test" = some gcTest := rfl
  have b4 : blockOf gcdFn.blocks "testy" = some gcTestY := rfl
  have b5 : blockOf gcdFn.blocks "big" = some gcBig := rfl
  have b6 : blockOf gcdFn.blocks "small" = some gcSmall := rfl
  have b7 : blockOf gcdFn.blocks "whead" = some gcWHead := rfl
  have b8 : blockOf gcdFn.blocks "wbody" = some gcWBody := rfl
  have b9 : blockOf gcdFn.blocks "wdone" = some gcWDone := rfl
  have hret : ∀ {m1 : MemoryState} {p : Nat}, RtAlloc (enter m) m1 → p < 2 ^ 64 →
      NatObj limbRep m1 p (Nat.gcd a₀ b₀) → From (fun p => p = x ∨ p = y) (enter m) m1 p →
      RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (m1.popFrame m.depth, #[argPtr p]) := fun h1 h2 h3 h4 =>
    ⟨rtAlloc_return hnla h1, _, h2, rfl, h3.mono (extends_popFrame _ _),
      h4.imp id fun h => h.imp id fun h => NumNew.popFrame (m := m) h⟩
  -- the loop on words
  have hword : ∀ {m1 : MemoryState}, RtAlloc (enter m) m1 → ∀ k regs m2,
      (m2 = m1 ∧ regs "o1" = some (argWord 1) ∧ regs "z" = some (argWord 0) ∧
        ∃ a b, regs "u" = some (argWord a) ∧ regs "v" = some (argWord b) ∧ a < 2 ^ 63 ∧ b < 2 ^ 63 ∧ b ≤ k ∧
          Nat.gcd a b = Nat.gcd a₀ b₀) →
      Safe T call gcdFn.blocks
        (fun r => RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
        gcWHead.ops.toList gcWHead.term regs m2 := by
    intro m1 hr
    have hwd : ∀ {regs : Regs} {a : Nat}, a < 2 ^ 63 → a = Nat.gcd a₀ b₀ → regs "u" = some (argWord a) →
        regs "o1" = some (argWord 1) → Enters T call gcdFn.blocks
          (fun r => RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
          regs m1 "wdone" [] := by
      intro regs a ha he r1 r2
      simp only [Enters, b9, gcWDone]
      run_ops [bindInto]
      refine Safe.step ?_
      run_ops [r1, r2]
      refine .ok ⟨argPtr (boxWord a), by run_ops [boxWord, Nat.two_mul], ?_⟩
      rw [he] at ha ⊢
      exact hret hr (boxWord_lt ha) (.inl ⟨ha, rfl⟩) (.inl (by simp only [boxWord]; omega))
    refine Safe.loop ?_ ?_
    · rintro regs m2 ⟨rfl, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
      obtain rfl : b = 0 := by omega
      rw [Nat.gcd_zero_right] at hg
      refine Safe.step ?_
      simp only [gcWHead]
      run_ops [r2, rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
      exact .ok ⟨True, inferInstance, by run_ops [argBit],
        fun _ => hwd ha hg (by run_ops [r1]) (by run_ops [ro]), fun h => absurd trivial h⟩
    · rintro k ih regs m2 ⟨rfl, ro, rz, a, b, r1, r2, ha, hb, hk, hg⟩
      refine Safe.step ?_
      simp only [gcWHead]
      run_ops [r2, rz, word_eq (show b < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨b = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
      · subst h0
        rw [Nat.gcd_zero_right] at hg
        exact hwd ha hg (by run_ops [r1]) (by run_ops [ro])
      · have hlt := Nat.mod_lt a (Nat.pos_of_ne_zero h0)
        simp only [Enters, b8, gcWBody]
        run_ops [bindInto]
        refine Safe.step ?_
        run_ops [r1, r2, word_ub (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega), Bool.false_eq_true,
          word_urem (show a < 2 ^ 64 by omega) (Nat.pos_of_ne_zero h0) (show b < 2 ^ 64 by omega)]
        refine .ok ?_
        simp only [Exits, Enters, b7, gcWHead]
        run_ops [bindInto, r2, Option.map_some]
        exact ih _ _ ⟨rfl, by run_ops [ro], by run_ops [rz], b, a % b, by run_ops [], by run_ops [], hb,
          by omega, by omega, by rw [gcd_step]; exact hg⟩
  -- the exit
  have hdone : ∀ {regs : Regs} {m1 : MemoryState} {p a : Nat}, RtAlloc (enter m) m1 → p < 2 ^ 64 →
      NatObj limbRep m1 p a → a = Nat.gcd a₀ b₀ → From (fun p => p = x ∨ p = y) (enter m) m1 p →
      regs "x" = some (argPtr p) → Enters T call gcdFn.blocks
        (fun r => RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
        regs m1 "done" [] := by
    intro regs m1 p a hr hp hN he hf r1
    subst he
    simp only [Enters, b2, gcDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr p, r1, hret hr hp hN hf⟩)
  have hloop := Safe.loop (T := T) (call := call) (bs := gcdFn.blocks)
    (Q := fun r => RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
    (ops := gcHead.ops.toList) (term := gcHead.term)
    (I := GcdInv (fun p => p = x ∨ p = y) (enter m) (Nat.gcd a₀ b₀)) ?_ ?_
  · refine Safe.step ?_
    simp only [gcEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1]
    run_ops [bindInto, gcHead, Option.map_some]
    exact hloop b₀ _ _ ⟨RtAlloc.refl hinv', hnla.depth_succ, x, y, a₀, b₀, by run_ops [], by run_ops [], hx, hy,
      hva.mono (extends_depth m (m.depth + 1)), hvb.mono (extends_depth m (m.depth + 1)), Nat.le_refl _, rfl,
      .inr (.inl (.inl rfl)), .inr (.inl (.inr rfl))⟩
  · rintro regs m1 ⟨hr, hn, p, q, a, b, r1, r2, hp, hq, hA, hB, hk, hg, hfp, hfq⟩
    obtain rfl : b = 0 := by omega
    obtain rfl := (natObj_one_iff hB).mpr rfl
    rw [Nat.gcd_zero_right] at hg
    refine Safe.step ?_
    simp only [gcHead]
    run_ops [r2, word_eq (show 1 < 2 ^ 64 by decide) (show 1 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => hdone hr hp hA hg hfp (by run_ops [r1]), fun h => absurd trivial h⟩
  · rintro k ih regs m1 ⟨hr, hn, p, q, a, b, r1, r2, hp, hq, hA, hB, hk, hg, hfp, hfq⟩
    have h1 := natObj_one_iff hB
    refine Safe.step ?_
    simp only [gcHead]
    run_ops [r2, word_eq hq (show 1 < 2 ^ 64 by decide)]
    refine .ok ⟨q = 1, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · rw [h1.mp h, Nat.gcd_zero_right] at hg
      exact hdone hr hp hA hg hfp (by run_ops [r1])
    have hb0 : 0 < b := Nat.pos_of_ne_zero fun h' => h (h1.mpr h')
    have hlt := Nat.mod_lt a hb0
    -- a step with a call
    have hbig : ∀ (R : Regs), R "x" = some (argPtr p) → R "y" = some (argPtr q) →
        Enters T call gcdFn.blocks
          (fun r => RetNumA (fun p => p = x ∨ p = y) m (Nat.gcd a₀ b₀) (r.2.popFrame m.depth, #[r.1]))
          R m1 "big" [] := by
      intro R q1 q2
      simp only [Enters, b5, gcBig]
      run_ops [bindInto]
      refine Safe.step ?_
      have hc : OkOrFail (call (sym "lean_nat_big_mod") #[argPtr p, argPtr q] m1) fun r =>
          NLA r.1 ∧ RetNumA (fun x => x = p ∨ x = q) m1 (a % b) r := by
        rcases hM m1 p q a b hr.heap hn hp hq hA hB trivial with h | ⟨r, h, h'⟩
        · exact .inl h
        · exact .inr ⟨r, h, hMn _ _ _ h hn, h'⟩
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [q1, q2]) hc ?_
      rintro m2 rs ⟨hn2, hr2, p2, hp2, h2, hN2, hf2⟩
      refine ⟨_, h2, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b1, gcHead]
      run_ops [bindInto, q2, Option.map_some]
      have up : ∀ {s : Nat}, From (fun p => p = x ∨ p = y) (enter m) m1 s →
          From (fun p => p = x ∨ p = y) (enter m) m2 s := fun h =>
        h.imp id fun h => h.imp id fun h => h.right hr2.grow
      refine ih _ _ ⟨hr.trans hr2, hn2, q, p2, b, a % b, by run_ops [], by run_ops [], hq, hp2,
        hB.mono hr2.ext, hN2, by omega, by rw [gcd_step]; exact hg, up hfq, ?_⟩
      rcases hf2 with h | (rfl | rfl) | h
      · exact .inl h
      · exact up hfp
      · exact up hfq
      · exact .inr (.inr (h.left hr.grow))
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
    exact hword hr b _ _ ⟨rfl, by run_ops [], by run_ops [], a, b, by run_ops [], by run_ops [],
      ha, hb, Nat.le_refl _, hg⟩

end PureVeir.Proof.RcBig.MpnG
