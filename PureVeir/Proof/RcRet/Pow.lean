module

public import PureVeir.Proof.RcRet.Mul
public import PureVeir.Proof.RcNumRt.Pow
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The power returns

Restated from `RcNumRt/Pow.lean` for runs that return, with the bytes `powB`. The invariant at the head of the loop has
the credit for the products that are left (`powStepB`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcBig (Grow)
open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

variable {T : MTy → TypeAttr} {call : CallOracle} {lim cr : Nat}

/-! ## `pg_num_drop` on an owned number or the borrowed one -/

/-- `pg_num_drop(x, x)` frees nothing. -/
def DropSame (f : Ext) : Prop :=
  ∀ (m : MemoryState) (x : Nat), NLA m → x < 2 ^ 64 →
    OkOrFail (f #[argPtr x, argPtr x] m) fun r => r = (m, #[argPtr x])

theorem numDropFn_same (F : Nat) : DropSame (runFuncCFG T call F numDropFn) := by
  intro m x hnla hx
  refine Safe.func (b := dropEntry) (rest := [dropTest, dropFree, dropKeep]) rfl rfl
    (P := fun r => r = (m, #[argPtr x])) ?_ F
  have b3 : blockOf numDropFn.blocks "keep" = some dropKeep := rfl
  refine Safe.step ?_
  simp only [dropEntry]
  run_ops [word_eq hx hx]
  refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
  simp only [Enters, b3, dropKeep]
  run_ops [bindInto]
  exact Safe.step (.ok ⟨argPtr x, by run_ops [], return_self hnla _⟩)

section
variable {m₀ m m' : MemoryState} {L L' Lp : List Nat} {b p q x n c : Nat}

/-- What a release does not touch stays. -/
theorem Released.numO {r : MemoryState × Array RuntimeValue} (h : Released lim cr m₀ m Lp L' p r)
    (hN : NumO b m L q n) (hd : ∀ k ∈ L, k ∉ Lp) : NumO b r.1 L q n :=
  hN.congr (fun k hk a s ho => h.2.2.2.1 k a s (hd k hk) ho) h.2.2.2.2

theorem Released.held {r : MemoryState × Array RuntimeValue} (h : Released lim cr m₀ m Lp L' p r)
    (hN : Held b m x c L q n) (hd : ∀ k ∈ L, k ∉ Lp) : Held b r.1 x c L q n :=
  hN.congr (fun k hk a s ho => h.2.2.2.1 k a s (hd k hk) ho) h.2.2.2.2

theorem drop_held {f : Ext} (hD : DropSpec lim f) (hS : DropSame f) (hn0 : NLA m₀) (hO : Own lim cr m₀ m L)
    (hq : q < 2 ^ 64) (hx : x < 2 ^ 64) (h : Held m₀.objects.size m x c Lp q n)
    (hL : ∀ k ∈ L, k ∈ Lp ∨ k ∈ L') :
    OkOrFail (f #[argPtr q, argPtr x] m) (Released lim cr m₀ m Lp L' q) := by
  have hn := hO.nla hn0
  rcases h with ⟨rfl, -, rfl⟩ | ⟨h1, h2⟩
  · refine (hS m q hn hq).mono fun r h => ?_
    subst h; exact released_nil hn hO hL
  · exact hD cr m₀ m L L' Lp q x n hn0 hn hO hq hx h1 h2 hL

end

/-! ## The function -/

/-- The invariant at the head: the exponent `e` is below `2 ^ k`, and `r * b ^ e` is the result. -/
def PowInvC (lim cr : Nat) (m₀ : MemoryState) (x c n k : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ Lr Lb p q r b e, Own lim (powStepB k r b e + cr) m₀ m (Lr ++ Lb) ∧ regs "x" = some (argPtr x) ∧ regs "r" = some (argPtr p) ∧
    regs "b" = some (argPtr q) ∧ regs "e" = some (argWord e) ∧ p < 2 ^ 64 ∧ q < 2 ^ 64 ∧
    NumO m₀.objects.size m Lr p r ∧ Held m₀.objects.size m x c Lb q b ∧ (∀ k ∈ Lr, k ∉ Lb) ∧
    e < 2 ^ k ∧ e < 2 ^ 64 ∧ r * b ^ e = n ∧ (e = 0 → Lb = [])

/-- The block `big` returns the base when that is the box of 0 or 1 (`Mpn.powBig_enters` for runs that return). -/
theorem powBig_enters {bs : List MBlock} {Q : RuntimeValue × MemoryState → Prop}
    (h1 : blockOf bs "big" = some powBig) (h2 : blockOf bs "big1" = some powBig1)
    (h3 : blockOf bs "base" = some powBase) {regs : Regs} {m : MemoryState} {x : Nat}
    (hr : regs "x" = some (argPtr x)) (hx : x < 2 ^ 64) (hs : x = 1 ∨ x = 3 → Q (argPtr x, m))
    (ho : ∀ regs, x ≠ 1 → x ≠ 3 → Enters T call bs Q regs m "oom" []) : Enters T call bs Q regs m "big" [] := by
  have hret : ∀ R : Regs, R "x" = some (argPtr x) → x = 1 ∨ x = 3 → Enters T call bs Q R m "base" [] := by
    intro R hR h
    simp only [Enters, h3, powBase]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr x, by run_ops [hR], hs h⟩)
  simp only [Enters, h1, powBig]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [hr, word_eq hx (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨x = 1, inferInstance, by run_ops [argBit], fun h => hret _ (by run_ops [hr]) (.inl h), fun h => ?_⟩
  simp only [Enters, h2, powBig1]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [word_eq hx (show 3 < 2 ^ 64 by decide)]
  exact .ok ⟨x = 3, inferInstance, by run_ops [argBit], fun h => hret _ (by run_ops [hr]) (.inr h), fun h' => ho _ h h'⟩

/-- **`lean_nat_pow`.** -/
theorem powFnC_spec (hC : MulCallsC lim call)
    (hM : FnC2 lim (call (sym "lean_nat_big_mul")) (fun _ _ => True) mulB (· * ·))
    (hD : DropSpec lim (call (sym "pg_num_drop"))) (hS : DropSame (call (sym "pg_num_drop"))) (F : Nat) :
    FnC2 lim (runFuncCFG T call F powFnC) (fun _ _ => True) powB (· ^ ·) := by
  refine fnC2_of_views_all fun cr m x y as bs hinv hnla hrm hx hy hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hn0 : NLA (enter m) := hnla.depth_succ
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have hbs := hvb.size
  have hvx : NatObj cntRep (enter m) x (lval as) := hva'.natObj
  -- a product in the function
  have hmul : ∀ {c' : Nat} {m1 : MemoryState} {L : List Nat} {p q a b : Nat}, Own lim (mulB a b + c') (enter m) m1 L → p < 2 ^ 64 →
      q < 2 ^ 64 → NatObj cntRep m1 p a → NatObj cntRep m1 q b →
      OkOrFail (call (sym "lean_nat_big_mul") #[argPtr p, argPtr q] m1) (RetN lim c' m1 (a * b)) :=
    fun hr hp hq ha hb => hM _ _ _ _ _ _ hr.heap (hr.nla hn0) hr.room hp hq ha hb trivial
  refine Safe.func (b := powEntry) (rest := [powOne, powHead, powBody, powMulC,
    hopBlock "keep" "next" [("r", .ptr)], powNext, powSqrC, powFinC, powDone, powBig, powBig1, powBase, oomB])
    rfl rfl
    (P := RetN lim cr m (lval as ^ lval bs)) ?_ F
  have b1 : blockOf powFnC.blocks "one" = some powOne := rfl
  have b2 : blockOf powFnC.blocks "head" = some powHead := rfl
  have b3 : blockOf powFnC.blocks "body" = some powBody := rfl
  have b4 : blockOf powFnC.blocks "mul" = some powMulC := rfl
  have b5 : blockOf powFnC.blocks "next" = some powNext := rfl
  have b6 : blockOf powFnC.blocks "sqr" = some powSqrC := rfl
  have b7 : blockOf powFnC.blocks "fin" = some powFinC := rfl
  have b8 : blockOf powFnC.blocks "done" = some powDone := rfl
  have hret : ∀ {m1 : MemoryState} {L : List Nat} {p : Nat}, Own lim cr (enter m) m1 L → p < 2 ^ 64 →
      NumO (enter m).objects.size m1 L p (lval as ^ lval bs) →
      RetN lim cr m (lval as ^ lval bs) (m1.popFrame m.depth, #[argPtr p]) := fun h1 h2 h3 =>
    RetN.ret hnla (r := (_, #[argPtr _])) ⟨_, _, h2, rfl, h1, h3⟩
  -- the block `done`
  have hdone : ∀ (regs : Regs) (m1 : MemoryState) (Lr Lb : List Nat) (p r b : Nat),
      Own lim cr (enter m) m1 (Lr ++ Lb) → regs "r" = some (argPtr p) → p < 2 ^ 64 →
      NumO (enter m).objects.size m1 Lr p r → r * b ^ 0 = lval as ^ lval bs → Lb = [] →
      Enters T call powFnC.blocks (fun r => RetN lim cr m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
        regs m1 "done" [] := by
    intro regs m1 Lr Lb p r b hr r1 hp hN hv hL
    subst hL
    rw [Nat.pow_zero, Nat.mul_one] at hv
    subst hv
    simp only [Enters, b8, powDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argPtr p, by run_ops [r1], hret (by simpa using hr) hp hN⟩)
  have hloop := Safe.loop (T := T) (call := call) (bs := powFnC.blocks)
    (Q := fun r => RetN lim cr m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
    (ops := powHead.ops.toList) (term := powHead.term)
    (I := PowInvC lim cr (enter m) x (lval as) (lval as ^ lval bs)) ?_ ?_
  · refine Safe.step ?_
    simp only [powEntry]
    refine okOrFail_call [argPtr y] (by run_ops [])
      (hC.limb.len _ y bs hinv' hn0 hy hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
    refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h => ?_,
      fun h => powBig_enters rfl rfl rfl (by run_ops []) hx (fun hb => ?_) fun _ n1 n3 => ?_⟩
    rotate_left
    · obtain ⟨p1, p2, p3⟩ := pow_base hvx hb (hvb.ne_zero h)
      exact hret (Own.refl hinv' (hrm.sub (by omega)).enter) hx (.inl (by rw [p1]; exact ⟨p2, p3, rfl⟩))
    · have hbase : ¬ lval as < 2 := fun h2 => by
        rcases hvx with ⟨-, h3⟩ | ⟨h3, -⟩
        · simp only [boxWord] at h3; omega
        · omega
      exact (hrm.absurd (by rw [powB, ite_eq_right (viewC_big hvb h), ite_eq_right hbase]; omega)).elim
    obtain ⟨s, rfl⟩ := List.length_eq_one_iff.mp h
    have hs := (limbs_cons.mp hvb.limbs).1
    rw [powB, lval_singleton, ite_eq_left hs] at hrm
    simp only [Enters, b1, powOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr y] (by run_ops [])
      (hC.low _ y [s] hinv' hn0 hy hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons]
    refine .ok ?_
    simp only [Exits, Enters, b2, powHead]
    run_ops [bindInto, Option.map_some]
    refine hloop 64 _ _ ⟨[], [], 3, x, 1, lval as, s, Own.refl hinv' hrm.enter, by run_ops [], by run_ops [],
      by run_ops [], by run_ops [], by decide, hx, .inl ⟨by decide, rfl, rfl⟩, .inl ⟨rfl, rfl, rfl⟩,
      by simp, hs, hs, ?_, fun _ => rfl⟩
    rw [Nat.one_mul, lval_singleton]
  · -- the exponent is 0
    rintro regs m1 ⟨Lr, Lb, p, q, r, b, e, hr, rx, r1, r2, r3, hp, hq, hr', hb', hd, he, -, hv, hl⟩
    have he : e = 0 := by simpa using he
    subst he
    refine Safe.step ?_
    simp only [powHead]
    run_ops [r3, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    exact .ok ⟨True, inferInstance, by run_ops [argBit],
      fun _ => hdone _ m1 Lr Lb p r b (hr.less (by omega)) (by run_ops [r1]) hp hr' hv (hl rfl), fun h => absurd trivial h⟩
  · rintro k ih regs m1 ⟨Lr, Lb, p, q, r, b, e, hr, rx, r1, r2, r3, hp, hq, hr', hb', hd, he, he64, hv, hl⟩
    refine Safe.step ?_
    simp only [powHead]
    run_ops [r3, word_eq he64 (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨e = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h0 => ?_⟩
    · subst h
      exact hdone _ m1 Lr Lb p r b (hr.less (by omega)) (by run_ops [r1]) hp hr' hv (hl rfl)
    rw [powStepB, ite_eq_right h0] at hr
    -- the rest of a step, from the block `next`
    have hnext : ∀ (R : Regs) (m2 : MemoryState) (Lr' : List Nat) (p2 r2' : Nat),
        Own lim ((if e / 2 = 0 then 0 else mulB b b + powStepB k r2' (b * b) (e / 2)) + cr) (enter m) m2 (Lr' ++ Lb) → p2 < 2 ^ 64 → NumO (enter m).objects.size m2 Lr' p2 r2' →
        Held (enter m).objects.size m2 x (lval as) Lb q b → (∀ k ∈ Lr', k ∉ Lb) →
        r2' = (if e % 2 = 0 then r else r * b) → R "x" = some (argPtr x) → R "b" = some (argPtr q) →
        R "e" = some (argWord e) → R "r2" = some (argPtr p2) →
        Safe T call powFnC.blocks
          (fun r => RetN lim cr m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
          powNext.ops.toList powNext.term R m2 := by
      intro R m2 Lr' p2 r2' hr2 hp2 hN2 hb2 hd2 e2 qx q1 q2 q3
      have hstep := pow_step r b e
      rw [← e2, hv] at hstep
      refine Safe.step ?_
      simp only [powNext]
      run_ops [q2, word_half he64, word_eq (show e / 2 < 2 ^ 64 by omega)
        (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨e / 2 = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
      · rw [h, Nat.pow_zero, Nat.mul_one] at hstep
        subst hstep
        simp only [Enters, b7, powFinC]
        run_ops [bindInto]
        refine Safe.step ?_
        refine okOrFail_call [argPtr q, argPtr x] (by run_ops [q1, qx])
          (drop_held (L' := Lr') hD hS hn0 hr2 hq hx hb2 fun k hk => (List.mem_append.mp hk).symm) ?_
        intro m3 rs hR
        refine ⟨_, hR.1, ?_⟩
        rw [execOps_nil]
        exact .ok ⟨argPtr p2, by run_ops [q3], hret (hR.2.2.1.less (by omega)) hp2 (hR.numO hN2 hd2)⟩
      · rw [ite_eq_right h, Nat.add_assoc] at hr2
        simp only [Enters, b6, powSqrC]
        run_ops [bindInto]
        refine Safe.step ?_
        have hbN := hb2.natObj (hvx.mono hr2.ext)
        refine okOrFail_call [argPtr q, argPtr q] (by run_ops [q1]) (hmul hr2 hq hq hbN hbN) ?_
        rintro m3 rs ⟨L3, p3, hp3, h3, hr3, hN3⟩
        refine ⟨_, h3, ?_⟩
        have hr3' := hr2.trans hr3
        have hlt : ∀ k ∈ L3, k ∉ Lr' ++ Lb := fun k hk hk' => by
          have h1 := (hN3.idx k hk).1
          rcases List.mem_append.mp hk' with h2 | h2
          · have := (hN2.idx k h2).2; omega
          · have := hb2.idx k h2; omega
        refine okOrFail_call [argPtr q, argPtr x] (by run_ops [q1, qx])
          (drop_held (L' := Lr' ++ L3) hD hS hn0 hr3' hq hx (hb2.grow hr3.base) fun k hk => by
            simp only [List.mem_append] at hk ⊢
            rcases hk with (h | h) | h
            · exact .inr (.inl h)
            · exact .inl h
            · exact .inr (.inr h)) ?_
        intro m4 rs hR
        refine ⟨_, hR.1, ?_⟩
        rw [execOps_nil]
        refine .ok ?_
        simp only [Exits, Enters, b2, powHead]
        run_ops [bindInto, q3, Option.map_some]
        have hN3' : NumO (enter m).objects.size m3 L3 p3 (b * b) := hN3.weaken hr2.size
        refine ih _ _ ⟨Lr', L3, p2, p3, r2', b * b, e / 2, hR.2.2.1, by run_ops [qx], by run_ops [],
          by run_ops [], by run_ops [], hp2, hp3, hR.numO (hN2.grow hr3.base) hd2,
          .inr ⟨hR.numO hN3' fun k hk h => hlt k hk (List.mem_append_right _ h), numO_ne hr3'.base hN3' hvx⟩,
          fun k hk h => hlt k h (List.mem_append_left _ hk), ?_, by omega, hstep, fun h' => absurd h' h⟩
        rw [Nat.pow_succ] at he; omega
    simp only [Enters, b3, powBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r3, even_test]
    refine .ok ⟨e % 2 = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · simp only [ite_eq_left h, Nat.zero_add] at hr
      refine Enters.hop (t := "next") (args := [("r", .ptr)]) rfl ?_
      simp only [Enters, b5]
      run_ops [bindInto, r1, powNext, Option.map_some]
      exact hnext _ m1 Lr p r hr hp hr' hb' hd (by rw [ite_eq_left h]) (by run_ops [rx])
        (by run_ops [r2]) (by run_ops [r3]) (by run_ops [])
    · simp only [ite_eq_right h, Nat.add_assoc (mulB r b)] at hr
      simp only [Enters, b4, powMulC]
      run_ops [bindInto]
      refine Safe.step ?_
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [r1, r2])
        (hmul hr hp hq hr'.natObj (hb'.natObj (hvx.mono hr.ext))) ?_
      rintro m2 rs ⟨L2, p2, hp2, h2, hr2, hN2⟩
      refine ⟨_, h2, ?_⟩
      have hr2' := hr.trans hr2
      have hlt : ∀ k ∈ L2, k ∉ Lr ++ Lb := fun k hk hk' => by
        have h1 := (hN2.idx k hk).1
        rcases List.mem_append.mp hk' with h2 | h2
        · have := (hr'.idx k h2).2; omega
        · have := hb'.idx k h2; omega
      have hpH : Held (enter m).objects.size m2 x (lval as) Lr p r :=
        .inr ⟨hr'.grow hr2.base, numO_ne hr.base hr' hvx⟩
      refine okOrFail_call [argPtr p, argPtr x] (by run_ops [r1, rx])
        (drop_held (L' := L2 ++ Lb) hD hS hn0 hr2' hp hx hpH fun k hk => by
          simp only [List.mem_append] at hk ⊢
          rcases hk with (h | h) | h
          · exact .inl h
          · exact .inr (.inr h)
          · exact .inr (.inl h)) ?_
      intro m3 rs hR
      refine ⟨_, hR.1, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b5]
      run_ops [bindInto, powNext, Option.map_some]
      exact hnext _ m3 L2 p2 (r * b) hR.2.2.1 hp2
        (hR.numO (hN2.weaken hr.size) fun k hk h => hlt k hk (List.mem_append_left _ h))
        (hR.held (hb'.grow hr2.base) fun k hk h => hd k h hk)
        (fun k hk h => hlt k hk (List.mem_append_right _ h)) (by rw [ite_eq_right h]) (by run_ops [rx])
        (by run_ops [r2]) (by run_ops [r3]) (by run_ops [])

end PureVeir.Proof.RcRet
