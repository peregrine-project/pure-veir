module

public import PureVeir.Proof.RcBig.MpnG.Base
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The power only adds objects

The proof of `Mpn/Pow.lean` with the relations of `MpnG/Base.lean`. The loop invariant also says that
the result so far is a box or a new object.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- A new number object stays one when the memory grows. -/
theorem _root_.PureVeir.Proof.RcBig.NumNew.right {m m₁ m₂ : MemoryState} {p : Nat}
    (h : NumNew m m₁ p) (hg : Grow m₁ m₂) : NumNew m m₂ p := by
  obtain ⟨i, j, b, s, sd, d, l, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨i, j, b, s, sd, d, l, h1, h2, h3, hg.objAt h4, h5, hg.objAt h6,
    hg.byteVal h4 h7 (by omega) (by omega), hg.byteVal h4 h8 (by omega) (by omega), h9⟩

/-- The invariant at the head: the exponent `e` is below `2 ^ k`, and `r * b ^ e` is the result. -/
structure PowInv (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rt : RtAlloc m₀ m
  nla : NLA m
  vals : ∃ p q r b e, regs "r" = some (argPtr p) ∧ regs "b" = some (argPtr q) ∧
    regs "e" = some (argWord e) ∧ p < 2 ^ 64 ∧ q < 2 ^ 64 ∧ NatObj limbRep m p r ∧
    NatObj limbRep m q b ∧ e < 2 ^ k ∧ e < 2 ^ 64 ∧ r * b ^ e = n ∧
    (p % 2 = 1 ∨ NumNew m₀ m p)
/-- **`lean_nat_pow`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem powFn_spec (hC : MulCalls call)
    (hM : NewFn2 (call (sym "lean_nat_big_mul")) (· * ·))
    (hMn : ∀ a m r, call (sym "lean_nat_big_mul") a m = .ok r → NLA m → NLA r.1) (F : Nat) :
    NewFn2 (runFuncCFG T call F powFn) (· ^ ·) := by
  refine newFn2_of_views fun m x y as bs hinv hnla hx hy hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have hbs := hvb.size
  have hvx : NatObj limbRep (enter m) x (lval as) := by
    rcases hva' with ⟨n, h1, h2, rfl⟩ | ⟨d, h1, h2, h3⟩
    · exact .inl ⟨by rw [lval_singleton]; exact h1, by rw [lval_singleton]; exact h2⟩
    · exact .inr ⟨h3, h3, d, as, h1, h2, rfl⟩
  -- a product, with `NLA` of the memory after it
  have hmul : ∀ {m1 : MemoryState} {p q a b : Nat}, RtAlloc (enter m) m1 → NLA m1 → p < 2 ^ 64 →
      q < 2 ^ 64 → NatObj limbRep m1 p a → NatObj limbRep m1 q b →
      OkOrFail (call (sym "lean_nat_big_mul") #[argPtr p, argPtr q] m1) fun r =>
        NLA r.1 ∧ RetNum m1 (a * b) r := by
    intro m1 p q a b hr1 hn1 hp hq ha hb
    rcases hM m1 p q a b hr1.heap hn1 hp hq ha hb with h | ⟨r, h, h'⟩
    · exact .inl h
    · exact .inr ⟨r, h, hMn _ _ _ h hn1, h'⟩
  refine Safe.func (b := powEntry) (rest := [powOne, powHead, powBody, powMul,
    hopBlock "keep" "next" [("r", .ptr)], powNext, powSqr, powFin, powDone, powBig, powBig1, powBase, oomB])
    rfl rfl
    (P := RetNum m (lval as ^ lval bs)) ?_ F
  have b1 : blockOf powFn.blocks "one" = some powOne := rfl
  have b2 : blockOf powFn.blocks "head" = some powHead := rfl
  have b3 : blockOf powFn.blocks "body" = some powBody := rfl
  have b4 : blockOf powFn.blocks "mul" = some powMul := rfl
  have b5 : blockOf powFn.blocks "next" = some powNext := rfl
  have b6 : blockOf powFn.blocks "sqr" = some powSqr := rfl
  have b7 : blockOf powFn.blocks "fin" = some powFin := rfl
  have b8 : blockOf powFn.blocks "done" = some powDone := rfl
  have hret : ∀ {m1 : MemoryState} {p : Nat}, RtAlloc (enter m) m1 → p < 2 ^ 64 →
      NatObj limbRep m1 p (lval as ^ lval bs) → (p % 2 = 1 ∨ NumNew (enter m) m1 p) →
      RetNum m (lval as ^ lval bs) (m1.popFrame m.depth, #[argPtr p]) := fun h1 h2 h3 h4 =>
    ⟨rtAlloc_return hnla h1, _, h2, rfl, h3.mono (extends_popFrame _ _),
      h4.imp id fun h => .inr (NumNew.popFrame (m := m) h)⟩
  have hloop := Safe.loop (T := T) (call := call) (bs := powFn.blocks)
    (Q := fun r => RetNum m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
    (ops := powHead.ops.toList) (term := powHead.term)
    (I := PowInv (enter m) (lval as ^ lval bs)) ?_ ?_
  · refine Safe.step ?_
    simp only [powEntry]
    refine okOrFail_call [argPtr y] (by run_ops [])
      (hC.limb.len _ y bs hinv' hnla.depth_succ hy hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
    refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h => ?_,
      fun h => powBig_enters rfl rfl rfl (by run_ops []) hx (fun hb => ?_)
        fun _ _ _ => oom_enters hC.limb.alloc rfl hinv' hnla.depth_succ⟩
    rotate_left
    · obtain ⟨p1, p2, p3⟩ := pow_base hvx hb (hvb.ne_zero h)
      exact hret (RtAlloc.refl hinv') hx (.inl (by rw [p1]; exact ⟨p2, p3⟩)) (.inl (by omega))
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h
    have hs := (limbs_cons.mp hvb.limbs).1
    simp only [Enters, b1, powOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr y] (by run_ops [])
      (hC.low _ y [s] hinv' hnla.depth_succ hy hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons]
    refine .ok ?_
    simp only [Exits, Enters, b2, powHead]
    run_ops [bindInto, Option.map_some]
    refine hloop 64 _ _ ⟨RtAlloc.refl hinv', hnla.depth_succ, 3, x, 1, lval as, s, by run_ops [],
      by run_ops [], by run_ops [], by decide, hx, .inl ⟨by decide, rfl⟩, hvx, hs, hs, ?_, .inl rfl⟩
    rw [Nat.one_mul, lval_singleton]
  · -- the exponent is 0
    rintro regs m1 ⟨hr, hn, p, q, r, b, e, r1, r2, r3, hp, hq, hr', hb', he, -, hv, hnw⟩
    have he : e = 0 := by simpa using he
    subst he
    rw [Nat.pow_zero, Nat.mul_one] at hv
    subst hv
    refine Safe.step ?_
    simp only [powHead]
    run_ops [r3, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b8, powDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr p, by run_ops [r1], hret hr hp hr' hnw⟩)
  · rintro k ih regs m1 ⟨hr, hn, p, q, r, b, e, r1, r2, r3, hp, hq, hr', hb', he, he64, hv, hnw⟩
    refine Safe.step ?_
    simp only [powHead]
    run_ops [r3, word_eq he64 (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨e = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h0 => ?_⟩
    · subst h
      rw [Nat.pow_zero, Nat.mul_one] at hv
      subst hv
      simp only [Enters, b8, powDone]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argPtr p, by run_ops [r1], hret hr hp hr' hnw⟩)
    -- the rest of a step, from the block `next`
    have hnext : ∀ (R : Regs) (m2 : MemoryState) (p2 r2' : Nat), RtAlloc (enter m) m2 → NLA m2 →
        p2 < 2 ^ 64 → (p2 % 2 = 1 ∨ NumNew (enter m) m2 p2) → NatObj limbRep m2 p2 r2' → NatObj limbRep m2 q b →
        r2' = (if e % 2 = 0 then r else r * b) → R "b" = some (argPtr q) →
        R "e" = some (argWord e) → R "r2" = some (argPtr p2) →
        Safe T call powFn.blocks
          (fun r => RetNum m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
          powNext.ops.toList powNext.term R m2 := by
      intro R m2 p2 r2' hr2 hn2 hp2 hnw2 hN2 hb2 e2 q1 q2 q3
      have hstep := pow_step r b e
      rw [← e2, hv] at hstep
      refine Safe.step ?_
      simp only [powNext]
      run_ops [q2, word_half he64, word_eq (show e / 2 < 2 ^ 64 by omega)
        (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨e / 2 = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
      · rw [h, Nat.pow_zero, Nat.mul_one] at hstep
        subst hstep
        simp only [Enters, b7, powFin]
        run_ops [bindInto]
        exact Safe.step (.ok ⟨argPtr p2, by run_ops [q3], hret hr2 hp2 hN2 hnw2⟩)
      · simp only [Enters, b6, powSqr]
        run_ops [bindInto]
        refine Safe.step ?_
        refine okOrFail_call [argPtr q, argPtr q] (by run_ops [q1]) (hmul hr2 hn2 hq hq hb2 hb2) ?_
        rintro m3 rs ⟨hn3, hr3, p3, hp3, h3, hN3, -⟩
        refine ⟨_, h3, ?_⟩
        rw [execOps_nil]
        refine .ok ?_
        simp only [Exits, Enters, b2, powHead]
        run_ops [bindInto, q3, Option.map_some]
        refine ih _ _ ⟨hr2.trans hr3, hn3, p2, p3, r2', b * b, e / 2, by run_ops [], by run_ops [],
          by run_ops [], hp2, hp3, hN2.mono hr3.ext, hN3, ?_, by omega, hstep,
          hnw2.imp id fun h => h.right hr3.grow⟩
        rw [Nat.pow_succ] at he; omega
    simp only [Enters, b3, powBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r3, even_test]
    refine .ok ⟨e % 2 = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "next") (args := [("r", .ptr)]) rfl ?_
      simp only [Enters, b5]
      run_ops [bindInto, r1, powNext, Option.map_some]
      exact hnext _ m1 p r hr hn hp hnw hr' hb' (by rw [ite_eq_left h]) (by run_ops [r2])
        (by run_ops [r3]) (by run_ops [])
    · simp only [Enters, b4, powMul]
      run_ops [bindInto]
      refine Safe.step ?_
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [r1, r2]) (hmul hr hn hp hq hr' hb') ?_
      rintro m2 rs ⟨hn2, hr2, p2, hp2, h2, hN2, hnw2⟩
      refine ⟨_, h2, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b5]
      run_ops [bindInto, powNext, Option.map_some]
      exact hnext _ m2 p2 (r * b) (hr.trans hr2) hn2 hp2
        (hnw2.imp id fun h => (h.resolve_left id).left hr.grow) hN2 (hb'.mono hr2.ext)
        (by rw [ite_eq_right h]) (by run_ops [r2]) (by run_ops [r3]) (by run_ops [])

end PureVeir.Proof.RcBig.MpnG
