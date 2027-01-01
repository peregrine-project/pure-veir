module

public import PureVeir.Proof.Mpn.Fill
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# `lean_nat_pow` as a VeIR function

Repeated squaring from the lowest bit of the exponent. The loop carries two number objects, the
result so far `r` and the square `b`, and the rest `e` of the exponent, with `r * b ^ e` constant.
Each step allocates (`lean_nat_big_mul`, on all numbers). The last square is not computed.

For an exponent of two or more limbs the bases 0 and 1 are the result, as in Lean's
runtime. Every other base fails there (`oomB`); Lean's runtime panics.
-/

@[expose] public section

namespace PureVeir.Proof.Mpn

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

def powEntry : MBlock :=
  { label := "entry", args := [("x", .ptr), ("y", .ptr)],
    ops := #[.call "yn" (.i 64) "pg_nat_len" [("y", .ptr)], .const "c1" (.i 64) 1,
      .icmp "c" 0 (.i 64) "yn" "c1"],
    term := .condBr "c" "one" [] "big" [] }
/-- The exponent has two or more limbs. Is the base the box of 0? -/
def powBig : MBlock :=
  { label := "big", args := [],
    ops := #[.cast "bw" "ptrtoint" .ptr (.i 64) "x", .const "bk0" (.i 64) 1, .icmp "bc0" 0 (.i 64) "bw" "bk0"],
    term := .condBr "bc0" "base" [] "big1" [] }
/-- Is the base the box of 1? -/
def powBig1 : MBlock :=
  { label := "big1", args := [],
    ops := #[.const "bk1" (.i 64) 3, .icmp "bc1" 0 (.i 64) "bw" "bk1"],
    term := .condBr "bc1" "base" [] "oom" [] }
def powBase : MBlock := { label := "base", args := [], ops := #[], term := .ret ("x", .ptr) }
def powOne : MBlock :=
  { label := "one", args := [],
    ops := #[.call "e0" (.i 64) "pg_nat_low" [("y", .ptr)], .const "w1" (.i 64) 3,
      .cast "r0" "inttoptr" (.i 64) .ptr "w1"],
    term := .br "head" [("r0", .ptr), ("x", .ptr), ("e0", .i 64)] }
def powHead : MBlock :=
  { label := "head", args := [("r", .ptr), ("b", .ptr), ("e", .i 64)],
    ops := #[.const "z" (.i 64) 0, .icmp "d" 0 (.i 64) "e" "z"],
    term := .condBr "d" "done" [] "body" [] }
def powBody : MBlock :=
  { label := "body", args := [],
    ops := #[.const "o1" (.i 64) 1, .binop "t" "and" (.i 64) "e" "o1", .icmp "t0" 0 (.i 64) "t" "z"],
    term := .condBr "t0" "keep" [] "mul" [] }
def powMul : MBlock :=
  { label := "mul", args := [],
    ops := #[.call "r1" .ptr "lean_nat_big_mul" [("r", .ptr), ("b", .ptr)]],
    term := .br "next" [("r1", .ptr)] }
def powNext : MBlock :=
  { label := "next", args := [("r2", .ptr)],
    ops := #[.const "o2" (.i 64) 1, .binop "e2" "lshr" (.i 64) "e" "o2",
      .const "z2" (.i 64) 0, .icmp "f" 0 (.i 64) "e2" "z2"],
    term := .condBr "f" "fin" [] "sqr" [] }
def powSqr : MBlock :=
  { label := "sqr", args := [],
    ops := #[.call "b2" .ptr "lean_nat_big_mul" [("b", .ptr), ("b", .ptr)]],
    term := .br "head" [("r2", .ptr), ("b2", .ptr), ("e2", .i 64)] }
def powFin : MBlock := { label := "fin", args := [], ops := #[], term := .ret ("r2", .ptr) }
def powDone : MBlock := { label := "done", args := [], ops := #[], term := .ret ("r", .ptr) }

/-- `lean_nat_pow(x, y)`. -/
def powFn : MFunc :=
  { name := "lean_nat_pow", params := [.ptr, .ptr], ret := .ptr,
    blocks := [powEntry, powOne, powHead, powBody, powMul, hopBlock "keep" "next" [("r", .ptr)],
      powNext, powSqr, powFin, powDone, powBig, powBig1, powBase, oomB] }

/-- **The block `big`**: it returns the base when that is the box of 0 or 1, and goes to `oom` otherwise. -/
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

/-- The boxes of 0 and 1 are their own powers for every exponent but 0. -/
theorem pow_base {N : NatRep} {m : MemoryState} {x n e : Nat} (h : NatObj N m x n) (hx : x = 1 ∨ x = 3)
    (he : e ≠ 0) : n ^ e = n ∧ n < 2 ^ 63 ∧ x = boxWord n := by
  rcases h with ⟨h1, h2⟩ | ⟨-, h⟩
  · refine ⟨?_, h1, h2⟩
    have hn : n = 0 ∨ n = 1 := by simp only [boxWord] at h2; omega
    rcases hn with rfl | rfl
    · exact Nat.zero_pow (Nat.pos_of_ne_zero he)
    · exact Nat.one_pow e
  · have := (N.tag h).2.1; omega

/-- A number with two or more limbs is not 0. -/
theorem View.ne_zero {m : MemoryState} {a : Nat} {ls : List Nat} (h : View m a ls) (hl : ls.length ≠ 1) :
    lval ls ≠ 0 := by
  rcases h with ⟨n, -, -, rfl⟩ | ⟨d, -, -, h⟩
  · exact absurd rfl hl
  · omega

/-- `NatFnAllN` on addresses. -/
theorem NatFnAllN.addr {f : Ext} {op : Nat → Nat → Nat} (h : NatFnAllN limbRep f op)
    {m : MemoryState} {p q a b : Nat} (hinv : HeapInv m) (hn : NLA m) (hp : p < 2 ^ 64)
    (hq : q < 2 ^ 64) (ha : NatObj limbRep m p a) (hb : NatObj limbRep m q b) :
    OkOrFail (f #[argPtr p, argPtr q] m) (RetNum m (op a b)) := by
  refine (h m (ptrAt p) (ptrAt q) a b hinv hn (by rw [ptrAt_address hp]; exact ha)
    (by rw [ptrAt_address hq]; exact hb)).mono fun r ⟨h1, p', h2, h3⟩ => ?_
  exact ⟨h1, p'.address.toNat, UInt64.toNat_lt _, by rw [h2, argPtr, ptrAt_self], h3⟩

/-- The invariant at the head: the exponent `e` is below `2 ^ k`, and `r * b ^ e` is the result. -/
structure PowInv (m₀ : MemoryState) (n k : Nat) (regs : Regs) (m : MemoryState) : Prop where
  rt : RtAlloc m₀ m
  nla : NLA m
  vals : ∃ p q r b e, regs "r" = some (argPtr p) ∧ regs "b" = some (argPtr q) ∧
    regs "e" = some (argWord e) ∧ p < 2 ^ 64 ∧ q < 2 ^ 64 ∧ NatObj limbRep m p r ∧
    NatObj limbRep m q b ∧ e < 2 ^ k ∧ e < 2 ^ 64 ∧ r * b ^ e = n

theorem pow_step (r b e : Nat) :
    (if e % 2 = 0 then r else r * b) * (b * b) ^ (e / 2) = r * b ^ e := by
  have h1 : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by rw [Nat.pow_mul, Nat.pow_two]
  rw [h1]
  split
  · rw [show 2 * (e / 2) = e by omega]
  · rw [Nat.mul_assoc, ← Nat.pow_succ', Nat.succ_eq_add_one, show 2 * (e / 2) + 1 = e by omega]

/-- **`lean_nat_pow`** meets its field on the memories with `NLA`, for `limbRep`. -/
theorem powFn_spec (hC : MulCalls call)
    (hM : NatFnAllN limbRep (call (sym "lean_nat_big_mul")) (· * ·))
    (hMn : ∀ a m r, call (sym "lean_nat_big_mul") a m = .ok r → NLA m → NLA r.1) (F : Nat) :
    NatFnAllN limbRep (runFuncCFG T call F powFn) (· ^ ·) := by
  refine natFnAll_of_views fun m x y as bs hinv hnla hx hy hva hvb => ?_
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
    rcases hM.addr hr1.heap hn1 hp hq ha hb with h | ⟨r, h, h'⟩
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
      NatObj limbRep m1 p (lval as ^ lval bs) →
      RetNum m (lval as ^ lval bs) (m1.popFrame m.depth, #[argPtr p]) := fun h1 h2 h3 =>
    ret_num hnla h1 (RtAlloc.refl h1.heap) h2 h3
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
      exact hret (RtAlloc.refl hinv') hx (.inl (by rw [p1]; exact ⟨p2, p3⟩))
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
      by run_ops [], by run_ops [], by decide, hx, .inl ⟨by decide, rfl⟩, hvx, hs, hs, ?_⟩
    rw [Nat.one_mul, lval_singleton]
  · -- the exponent is 0
    rintro regs m1 ⟨hr, hn, p, q, r, b, e, r1, r2, r3, hp, hq, hr', hb', he, -, hv⟩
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
    exact Safe.step (.ok ⟨argPtr p, by run_ops [r1], hret hr hp hr'⟩)
  · rintro k ih regs m1 ⟨hr, hn, p, q, r, b, e, r1, r2, r3, hp, hq, hr', hb', he, he64, hv⟩
    refine Safe.step ?_
    simp only [powHead]
    run_ops [r3, word_eq he64 (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨e = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h0 => ?_⟩
    · subst h
      rw [Nat.pow_zero, Nat.mul_one] at hv
      subst hv
      simp only [Enters, b8, powDone]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argPtr p, by run_ops [r1], hret hr hp hr'⟩)
    -- the rest of a step, from the block `next`
    have hnext : ∀ (R : Regs) (m2 : MemoryState) (p2 r2' : Nat), RtAlloc (enter m) m2 → NLA m2 →
        p2 < 2 ^ 64 → NatObj limbRep m2 p2 r2' → NatObj limbRep m2 q b →
        r2' = (if e % 2 = 0 then r else r * b) → R "b" = some (argPtr q) →
        R "e" = some (argWord e) → R "r2" = some (argPtr p2) →
        Safe T call powFn.blocks
          (fun r => RetNum m (lval as ^ lval bs) (r.2.popFrame m.depth, #[r.1]))
          powNext.ops.toList powNext.term R m2 := by
      intro R m2 p2 r2' hr2 hn2 hp2 hN2 hb2 e2 q1 q2 q3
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
        exact Safe.step (.ok ⟨argPtr p2, by run_ops [q3], hret hr2 hp2 hN2⟩)
      · simp only [Enters, b6, powSqr]
        run_ops [bindInto]
        refine Safe.step ?_
        refine okOrFail_call [argPtr q, argPtr q] (by run_ops [q1]) (hmul hr2 hn2 hq hq hb2 hb2) ?_
        rintro m3 rs ⟨hn3, hr3, p3, hp3, h3, hN3⟩
        refine ⟨_, h3, ?_⟩
        rw [execOps_nil]
        refine .ok ?_
        simp only [Exits, Enters, b2, powHead]
        run_ops [bindInto, q3, Option.map_some]
        refine ih _ _ ⟨hr2.trans hr3, hn3, p2, p3, r2', b * b, e / 2, by run_ops [], by run_ops [],
          by run_ops [], hp2, hp3, hN2.mono hr3.ext, hN3, ?_, by omega, hstep⟩
        rw [Nat.pow_succ] at he; omega
    simp only [Enters, b3, powBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r3, even_test]
    refine .ok ⟨e % 2 = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "next") (args := [("r", .ptr)]) rfl ?_
      simp only [Enters, b5]
      run_ops [bindInto, r1, powNext, Option.map_some]
      exact hnext _ m1 p r hr hn hp hr' hb' (by rw [ite_eq_left h]) (by run_ops [r2])
        (by run_ops [r3]) (by run_ops [])
    · simp only [Enters, b4, powMul]
      run_ops [bindInto]
      refine Safe.step ?_
      refine okOrFail_call [argPtr p, argPtr q] (by run_ops [r1, r2]) (hmul hr hn hp hq hr' hb') ?_
      rintro m2 rs ⟨hn2, hr2, p2, hp2, h2, hN2⟩
      refine ⟨_, h2, ?_⟩
      rw [execOps_nil]
      refine .ok ?_
      simp only [Exits, Enters, b5]
      run_ops [bindInto, powNext, Option.map_some]
      exact hnext _ m2 p2 (r * b) (hr.trans hr2) hn2 hp2 hN2 (hb'.mono hr2.ext)
        (by rw [ite_eq_right h]) (by run_ops [r2]) (by run_ops [r3]) (by run_ops [])

end PureVeir.Proof.Mpn
