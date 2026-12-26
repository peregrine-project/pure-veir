module

public import PureVeir.Proof.RcBig.MpnG.Base
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Division only adds objects

The proofs of `Mpn/DivMod.lean` with the relations of `MpnG/Base.lean`. The remainder of a dividend
below the divisor is the dividend itself, so the result may be the first argument (`RetNumA (· = a)`).
The digits of a quotient lie in the middle of the work array of the function.
-/

@[expose] public section

namespace PureVeir.Proof.RcBig.MpnG

open PureVeir.Proof.Mpn
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- `Mpn.DivCalls` with the stronger `NatSpec`. -/
structure DivCalls (call : CallOracle) : Prop where
  old : Mpn.DivCalls call
  nat : NatSpec (call (sym "pg_limbs_nat"))

theorem DivCalls.mul (h : DivCalls call) : MulCalls call := ⟨h.old.mul, h.nat⟩
theorem DivCalls.word (h : DivCalls call) : DivWordSpec (call (sym "pg_div_word")) := h.old.word
theorem DivCalls.clz (h : DivCalls call) : ClzSpec (call (sym "pg_limb_clz")) := h.old.clz
theorem DivCalls.shl1 (h : DivCalls call) : Shl1Spec (call (sym "pg_limbs_shl1")) := h.old.shl1
theorem DivCalls.loop (h : DivCalls call) : DivLoopSpec (call (sym "pg_div_loop")) := h.old.loop

/-- The return of an argument. -/
theorem ret_arg {A : Nat → Prop} {m m1 : MemoryState} (hnla : NLA m) (h1 : RtAlloc (enter m) m1)
    {p n : Nat} (hA : A p) (hp : p < 2 ^ 64) (h : NatObj limbRep m1 p n) :
    RetNumA A m n (m1.popFrame m.depth, #[argPtr p]) :=
  ⟨rtAlloc_return hnla h1, p, hp, rfl, h.mono (extends_popFrame _ _), .inr (.inl hA)⟩

/-! ## The blocks -/

section Blocks
variable {name : String} {w : Bool} {m : MemoryState} {a b : Nat} {as bs : List Nat}

/-- The result, as the postcondition of a run inside the function. -/
abbrev DmQ (a : Nat) (m : MemoryState) (w : Bool) (as bs : List Nat) (r : RuntimeValue × MemoryState) : Prop :=
  RetNumA (· = a) m (dmOp w (lval as) (lval bs)) (r.2.popFrame m.depth, #[r.1])

/-- Divisor 0, or dividend below the divisor. -/
theorem dmSmall_enters (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64) (hva : View m a as)
    (h : lval bs = 0 ∨ lval as < lval bs) {regs : Regs} (r1 : regs "a" = some (argPtr a)) :
    Enters T call (divModFn name w).blocks (DmQ a m w as bs) regs (enter m) "small" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  cases w with
  | true =>
    have h0 : dmOp true (lval as) (lval bs) = 0 := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.div_eq_of_lt h]
    have b1 : blockOf (divModFn name true).blocks "small" = some (dmSmall true) := rfl
    simp only [Enters, b1, dmSmall]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], ?_⟩
    unfold DmQ
    rw [h0]
    exact ret_box hnla (RtAlloc.refl hinv') (by decide) rfl
  | false =>
    have h0 : dmOp false (lval as) (lval bs) = lval as := by
      rcases h with h | h
      · simp [dmOp, h]
      · simp [dmOp, Nat.mod_eq_of_lt h]
    have b1 : blockOf (divModFn name false).blocks "small" = some (dmSmall false) := rfl
    simp only [Enters, b1, dmSmall]
    run_ops [bindInto]
    refine Safe.step (.ok ⟨argPtr a, r1, ?_⟩)
    unfold DmQ
    rw [h0]
    exact ret_arg hnla (RtAlloc.refl hinv') rfl ha
      (hva.mono (extends_depth m (m.depth + 1))).natObj

/-- Divisor of one limb. -/
theorem dmShort_enters (hC : DivCalls call) (hinv : HeapInv m) (hnla : NLA m) (ha : a < 2 ^ 64)
    (hva : View m a as) {v : Nat} (h0 : 0 < v) (hv : v < 2 ^ 64) {regs : Regs}
    (r1 : regs "a" = some (argPtr a)) (r2 : regs "an" = some (argWord as.length))
    (r3 : regs "o1" = some (argWord 1)) (r4 : regs "v" = some (argWord v)) :
    Enters T call (divModFn name w).blocks (DmQ a m w as [v]) regs (enter m) "short" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have has := hva.size
  have hap := hva.length_pos
  have b1 : blockOf (divModFn name w).blocks "short" = some (dmShort w) := by cases w <;> rfl
  obtain ⟨s1, s2, s3⟩ := divShort_spec hv h0 hva.limbs
  have hq : lval (divShort v as).1 = lval as / v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_div h0, Nat.div_eq_of_lt s2, Nat.add_zero]
  have hr : (divShort v as).2 = lval as % v := by
    rw [← s3, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt s2]
  have hsl := divShort_length v as
  simp only [Enters, b1, dmShort]
  run_ops [bindInto]
  refine Safe.step ?_
  simp only [dmShortPre, List.cons_append, List.nil_append]
  run_ops [r2, r3]
  refine okOrFail_call [argWord (8 * (as.length + 1))] (by run_ops []) (by
    rw [hC.mul.limb.alloc]
    exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ (n := 8 * (as.length + 1)) (by omega)) ?_
  rintro m1 rs ⟨hr1, hn1, -, rp, rfl, -, hrp, hrlt, hh1, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine okOrFail_call [argPtr a, argPtr (rp + 8 * as.length)] (by run_ops [r1])
    (limbs_in hC.mul.limb.limbs hinv' hr1 hn1 (by omega) hh1 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨p, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  refine okOrFail_call [argPtr rp, argPtr p, argWord as.length, argWord v] (by run_ops [r2, r4])
    (hC.word m2 rp p v as hr2.heap hn2 hs2
      (LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by omega)))
      (by unfold Apart at hp2 ⊢; omega) h0 hv) ?_
  rintro m3 rs ⟨h3, w3, d3⟩
  refine ⟨_, h3, ?_⟩
  have hr3 := hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
  have hh3 := w3.heapHolds hh2
  cases w with
  | true =>
    simp only [dmShortFin]
    refine nat_ret hC.mul.limb.nat hnla hr3 (w3.nla hn2) (ls := (divShort v as).1) (n := as.length)
      ⟨by rw [hsl]; exact hh3.sub (Nat.le_refl _) (by omega), d3.2⟩ hsl hrp ?_ (hfr.sub (by omega) (by omega)) (by run_ops [])
      (by run_ops [r2])
    simp only [dmOp, ite_true, lval_singleton, hq]
  | false =>
    obtain ⟨m4, st, w4, d4⟩ := store_limb hr3.heap
      (LiveHolds.of_heapHolds (hh3.sub (Nat.le_refl rp) (by omega : rp + 8 ≤ _)))
      (Nat.lt_trans s2 hv)
    simp only [argWord] at st
    simp only [dmShortFin]
    run_ops [st]
    refine nat_ret hC.mul.limb.nat hnla (hr3.writes w4 (hfr.sub (Nat.le_refl _) (by omega)) hinv')
      (w4.nla (w3.nla hn2)) (ls := [(divShort v as).2]) (n := 1)
      ⟨(w4.heapHolds hh3).sub (Nat.le_refl _) (by simp; omega), d4.2⟩ rfl hrp ?_ (hfr.sub (by omega) (by omega)) (by run_ops [])
      (by run_ops [r3])
    simp only [dmOp, Bool.false_eq_true, ite_false, lval_singleton, hr]

/-- The returning blocks after the digit loop: `p` is the pair of remainder and quotient digits. -/
theorem dmFin_enters (hC : DivCalls call) (hinv : HeapInv m) (hnla : NLA m) {m1 : MemoryState}
    (hr : RtAlloc (enter m) m1) (hn : NLA m1) {tp up qp N k sh : Nat} {p : List Nat × List Nat}
    (hh : HeapHolds m1 tp N) (hfr : FreshIn (enter m) tp N) (htp : 65536 ≤ tp)
    (hup : tp + 8 * (bs.length + 3) ≤ up) (hqp : up + 8 * bs.length ≤ qp)
    (hN : qp + 8 * k ≤ tp + N) (hbs : bs.length < 2 ^ 61) (h1 : WordsAt m1 up p.1)
    (h2 : WordsAt m1 qp p.2)
    (l1 : p.1.length = bs.length) (l2 : p.2.length = k) (hsh : sh < 64)
    (hdiv : lval p.2 = lval as / lval bs)
    (hmod : lval (if sh = 0 then p.1 else (kShl p.1 (64 - sh) 0).drop 1) = lval as % lval bs)
    {regs : Regs} (r1 : regs "up" = some (argPtr up)) (r2 : regs "qp" = some (argPtr qp))
    (r3 : regs "tp" = some (argPtr tp)) (r4 : regs "k" = some (argWord k))
    (r5 : regs "bn" = some (argWord bs.length)) (r6 : regs "sh" = some (argWord sh))
    (r7 : regs "z" = some (argWord 0)) (r8 : regs "d8" = some (argWord 8)) :
    Enters T call (divModFn name w).blocks (DmQ a m w as bs) regs m1 "fin" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  cases w with
  | true =>
    have b1 : blockOf (divModFn name true).blocks "fin" = some (dmFin true) := rfl
    simp only [Enters, b1, dmFin]
    run_ops [bindInto]
    refine Safe.step ?_
    refine nat_ret hC.mul.limb.nat hnla hr hn (ls := p.2) (n := k)
      ⟨by rw [l2]; exact hh.sub (by omega) (by omega), h2.2⟩ l2 (by omega) ?_ (hfr.sub (by omega) (by omega)) r2 r4
    simp only [dmOp, ite_true, hdiv]
  | false =>
    have b1 : blockOf (divModFn name false).blocks "fin" = some (dmFin false) := rfl
    have b2 : blockOf (divModFn name false).blocks "whole" = some dmWhole := rfl
    have b3 : blockOf (divModFn name false).blocks "bits" = some dmBits := rfl
    simp only [Enters, b1, dmFin]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [r6, r7, word_eq (show sh < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨sh = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · rw [ite_eq_left h0] at hmod
      simp only [Enters, b2, dmWhole]
      run_ops [bindInto]
      refine Safe.step ?_
      refine nat_ret hC.mul.limb.nat hnla hr hn (ls := p.1) (n := bs.length)
        ⟨by rw [l1]; exact hh.sub (by omega) (by omega), h1.2⟩ l1 (by omega) ?_ (hfr.sub (by omega) (by omega)) (by run_ops [r1])
        (by run_ops [r5])
      simp only [dmOp, Bool.false_eq_true, ite_false, hmod]
    · rw [ite_eq_right h0] at hmod
      simp only [Enters, b3, dmBits]
      run_ops [bindInto]
      refine Safe.step ?_
      obtain ⟨m2, st, w2, d2⟩ := store_limb hr.heap (w := 0)
        (LiveHolds.of_heapHolds (hh.sub (Nat.le_refl tp) (by omega : tp + 8 ≤ _))) (by decide)
      simp only [argWord] at st
      run_ops [r3, r7, st, r6, word_sub (show sh ≤ 64 by omega)]
      have hr2 := hr.writes w2 (hfr.sub (Nat.le_refl _) (by omega)) hinv'
      have hh2 := w2.heapHolds hh
      refine okOrFail_call [argPtr tp, argPtr up, argWord p.1.length, argWord (64 - sh)]
        (by rw [l1]; run_ops [r3, r1, r5])
        (hC.mul.shift m2 tp up p.1 (64 - sh) 0 ⟨hr2.heap, w2.wordsAt h1 (by omega),
          LiveHolds.of_heapHolds (hh2.sub (Nat.le_refl _) (by rw [l1]; omega)), d2, by omega,
          by omega, Nat.pow_pos (by decide), by omega⟩) ?_
      rintro m3 rs ⟨rv, h3, w3, d3⟩
      refine ⟨_, h3, ?_⟩
      rw [l1] at w3
      have d4 := d3.drop (k := 1) (by simp [kShl])
      have hdl : ((kShl p.1 (64 - sh) 0).drop 1).length = bs.length := by
        simp only [List.length_drop, kShl, toWords_length, l1]; omega
      run_ops [r3, r8]
      refine nat_ret hC.mul.limb.nat hnla
        (hr2.writes w3 (hfr.sub (Nat.le_refl _) (by omega)) hinv') (w3.nla (w2.nla hn))
        (ls := (kShl p.1 (64 - sh) 0).drop 1) (n := bs.length) (d := tp + 8)
        ⟨by rw [hdl]; exact (w3.heapHolds hh2).sub (by omega) (by omega), d4.2⟩ hdl (by omega) ?_ (hfr.sub (by omega) (by omega))
        (by run_ops []) (by run_ops [r5])
      simp only [dmOp, Bool.false_eq_true, ite_false, hmod]

/-- The normalising shift and the digit loop, in the new array of `N` bytes at `vp`. -/
theorem dmRun_enters {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (hinv : HeapInv m)
    (hnla : NLA m) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hva : View m a as) (hvb : View m b bs)
    (h2 : 2 ≤ bs.length) (hl : bs.length ≤ as.length) (hsz : as.length < 2 ^ 58) {m1 : MemoryState}
    (hr1 : RtAlloc (enter m) m1) (hn1 : NLA m1) {vp tp up qp N : Nat}
    (hh1 : HeapHolds m1 vp N) (hfr : FreshIn (enter m) vp N) (hvp : 65536 ≤ vp)
    (etp : tp = vp + 8 * (bs.length + 1)) (eup : up = tp + 8 * (bs.length + 3))
    (eqp : qp = up + 8 * (as.length + 2)) (hN : qp + 8 * (as.length + 2 - bs.length) = vp + N)
    {regs : Regs} (r1 : regs "a" = some (argPtr a)) (r2 : regs "b" = some (argPtr b))
    (r3 : regs "an" = some (argWord as.length)) (r4 : regs "bn" = some (argWord bs.length))
    (r5 : regs "o1" = some (argWord 1)) (r6 : regs "d8" = some (argWord 8))
    (r7 : regs "vp" = some (argPtr vp)) (r8 : regs "tp" = some (argPtr tp))
    (r9 : regs "up" = some (argPtr up)) (r10 : regs "qp" = some (argPtr qp))
    (r11 : regs "k" = some (argWord (as.length + 2 - bs.length))) :
    Enters T call (divModFn name w).blocks (DmQ a m w as bs) regs m1 "run" [] := by
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have b1 : blockOf (divModFn name w).blocks "run" = some dmRun := by cases w <;> rfl
  have hNb := hvb.norm h2
  have hNa := hva.norm (Nat.le_trans h2 hl)
  have ht0 := (knuth_divisor hNb (by omega)).1
  have ht64 := hNb.1 _ (List.getElem_mem (show bs.length - 1 < bs.length by omega))
  obtain ⟨sh, v, xs, r, hsh, hs64, hve, hvl, hvt, hxr, u2, hxl, hrl, k3, k4⟩ :=
    knuth_lists hNa hNb (by omega) hl
  simp only [Enters, b1, dmRun]
  run_ops [bindInto]
  refine Safe.step ?_
  -- the limbs of the operands
  refine okOrFail_call [argPtr b, argPtr tp] (by run_ops [r2, r8]) (by
    rw [etp]
    exact limbs_in hC.mul.limb.limbs hinv' hr1 hn1 (N := N) (by omega) hh1 hfr hb
      (hvb.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m2 rs ⟨q, rfl, hr2, hn2, w2, hs2, hp2⟩
  refine ⟨_, rfl, ?_⟩
  have hh2 := w2.heapHolds hh1
  have hqa : Apart vp N q (8 * bs.length) := hp2.resolve_left fun h => by omega
  refine okOrFail_call [argPtr a, argPtr tp] (by run_ops [r1, r8]) (by
    rw [etp]
    exact limbs_in hC.mul.limb.limbs hinv' hr2 hn2 (N := N) (by omega) hh2 hfr ha
      (hva.mono (extends_depth m (m.depth + 1)))) ?_
  rintro m3 rs ⟨p, rfl, hr3, hn3, w3, hs3, hp3⟩
  refine ⟨_, rfl, ?_⟩
  have hh3 := w3.heapHolds hh2
  have hpa : Apart vp N p (8 * as.length) := hp3.resolve_left fun h => by omega
  unfold Apart at hqa hpa
  have hb3 : WordsAt m3 q bs := w3.wordsAt hs2 (by omega)
  have live : ∀ {m' : MemoryState} {c n : Nat}, HeapHolds m' vp N → vp ≤ c → c + n ≤ vp + N →
      LiveHolds m' c n := fun h h1 h2 => LiveHolds.of_heapHolds (h.sub h1 h2)
  -- the shift
  have hld := load_limb hT hr3.heap hb3 (k := bs.length - 1) (by omega)
  simp only [argWord] at hld
  run_ops [r4, r5, r6, word_sub (show 1 ≤ bs.length by omega), hld]
  refine okOrFail_call [argWord bs[bs.length - 1]] (by run_ops []) (hC.clz m3 _ hn3 ht0 ht64) ?_
  intro m' rs hE; cases hE
  refine ⟨_, rfl, ?_⟩
  rw [← hsh]
  -- the shifted operands
  refine okOrFail_call [argPtr vp, argPtr q, argWord bs.length, argWord sh]
    (by run_ops [r7, r4])
    (hC.shl1 m3 vp q sh bs hr3.heap hn3 hb3 (live hh3 (Nat.le_refl _) (by omega))
      (by unfold Apart; omega) hs64) ?_
  rintro m4 rs ⟨h4, w4, d4⟩
  refine ⟨_, h4, ?_⟩
  have hh4 := w4.heapHolds hh3
  refine okOrFail_call [argPtr up, argPtr p, argWord as.length, argWord sh]
    (by run_ops [r9, r3])
    (hC.shl1 m4 up p sh as (w4.heapInv hr3.heap) (w4.nla hn3)
      (w4.wordsAt hs3 (by omega)) (live hh4 (by omega) (by omega)) (by unfold Apart; omega) hs64) ?_
  rintro m5 rs ⟨h5, w5, d5⟩
  refine ⟨_, h5, ?_⟩
  have hh5 := w5.heapHolds hh4
  obtain ⟨m6, st, w6, d6⟩ := store_limb (w5.heapInv (w4.heapInv hr3.heap)) (w := 0)
    (p := up + 8 * (as.length + 1)) (live hh5 (by omega) (by omega)) (by decide)
  simp only [argWord] at st
  run_ops [r3, r5, r6, r9, st]
  have hh6 := w6.heapHolds hh5
  -- the digits
  rw [hve] at d4
  have hl' : (v ++ [0]).length = bs.length + 1 := by rw [List.length_append, hvl]; rfl
  have hvw : WordsAt m6 vp (v ++ [0]) :=
    w6.wordsAt (w5.wordsAt d4 (by rw [hl']; omega)) (by rw [hl']; omega)
  have huw : WordsAt m6 up (shl1 as sh ++ [0]) :=
    wordsAt_join (live hh6 (by omega) (by rw [u2]; simp; omega))
      (w6.wordsAt d5 (by rw [u2]; omega)) (by rw [u2]; exact d6)
  rw [hxr] at huw
  refine okOrFail_call [argPtr up, argWord xs.length, argPtr vp, argWord v.length, argPtr qp, argPtr tp]
    (by rw [hxl, hvl]; run_ops [r9, r11, r7, r4, r10, r8])
    (hC.loop m6 up vp qp tp v r xs ⟨w6.heapInv (w5.heapInv (w4.heapInv hr3.heap)),
      w6.nla (w5.nla (w4.nla hn3)), huw, hvw, live hh6 (by omega) (by omega),
      live hh6 (by omega) (by omega), hrl, by omega, hvt, by omega, by omega,
      by omega⟩) ?_
  rintro m7 rs ⟨h7, w7, d7, e7⟩
  refine ⟨_, h7, ?_⟩
  have hw : Writes m3 m7 vp N :=
    ((((w4.widen (Nat.le_refl _) (by omega)).trans (w5.widen (by omega) (by omega))).trans
      (w6.widen (by omega) (by omega))).trans (w7.widen (by omega) (by omega)))
  obtain ⟨g1, g2⟩ := divLoop_length hrl xs
  rw [execOps_nil]
  refine .ok ?_
  simp only [Exits]
  exact dmFin_enters hC hinv hnla (hr3.writes hw hfr hinv') (hw.nla hn3) (N := vp + N - tp)
    (tp := tp) (up := up) (qp := qp) (k := as.length + 2 - bs.length) (sh := sh) (p := divLoop v r xs)
    ((hw.heapHolds hh3).sub (by omega) (by omega)) (hfr.sub (by omega) (by omega)) (by omega)
    (by omega) (by omega) (by omega) (by omega) d7 e7 (by rw [g1, hvl]) (by rw [g2, hxl]) hs64 k3 k4
    (by run_ops [r9]) (by run_ops [r10]) (by run_ops [r8]) (by run_ops [r11]) (by run_ops [r4])
    (by run_ops []) (by run_ops []) (by run_ops [r6])

end Blocks

/-! ## The entry points -/

/-- **Quotient and remainder on all numbers.** -/
theorem divModFn_all {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DivCalls call) (name : String) (w : Bool)
    (F : Nat) : GoodFn2 (runFuncCFG T call F (divModFn name w)) (fun _ _ => True) (dmOp w) := by
  refine goodFnAll_of_views fun m a b as bs hinv hnla ha hb hva hvb => ?_
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hva' := hva.mono (extends_depth m (m.depth + 1))
  have hvb' := hvb.mono (extends_depth m (m.depth + 1))
  have has := hva.size
  have hbs := hvb.size
  have hbp := hvb.length_pos
  refine Safe.func (b := dmEntry) (rest := (divModFn name w).blocks.tail) rfl rfl
    (P := RetNumA (· = a) m (dmOp w (lval as) (lval bs))) ?_ F
  have b1 : blockOf (divModFn name w).blocks "one" = some dmOne := by cases w <;> rfl
  have b2 : blockOf (divModFn name w).blocks "many" = some dmMany := by cases w <;> rfl
  have b3 : blockOf (divModFn name w).blocks "size" = some dmSize := by cases w <;> rfl
  have b4 : blockOf (divModFn name w).blocks "long" = some dmLong := by cases w <;> rfl
  have b5 : blockOf (divModFn name w).blocks "oom" = some oomB := by cases w <;> rfl
  refine Safe.step ?_
  simp only [dmEntry]
  refine okOrFail_call [argPtr b] (by run_ops [])
    (hC.mul.limb.len _ b bs hinv' hnla.depth_succ hb hvb') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr a] (by run_ops [])
    (hC.mul.limb.len _ a as hinv' hnla.depth_succ ha hva') ?_
  intro m' rs h; cases h
  refine ⟨_, rfl, ?_⟩
  run_ops [word_eq (show bs.length < 2 ^ 64 by omega) (show 1 < 2 ^ 64 by decide)]
  refine .ok ⟨bs.length = 1, inferInstance, by run_ops [argBit], fun h1 => ?_, fun h1 => ?_⟩
  · -- one limb
    obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    have hv := (limbs_cons.mp hvb.limbs).1
    simp only [Enters, b1, dmOne]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argPtr b] (by run_ops [])
      (hC.mul.low _ b [v] hinv' hnla.depth_succ hb hvb') ?_
    intro m' rs h; cases h
    refine ⟨_, rfl, ?_⟩
    run_ops [List.headD_cons, word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨v = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · exact dmSmall_enters hinv hnla ha hva (.inl (by rw [lval_singleton]; exact h0)) (by run_ops [])
    · exact dmShort_enters hC hinv hnla ha hva (by omega) hv (by run_ops []) (by run_ops [])
        (by run_ops []) (by run_ops [])
  · -- two limbs or more
    simp only [Enters, b2, dmMany]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show bs.length < 2 ^ 64 by omega)]
    refine .ok ⟨as.length < bs.length, inferInstance, by run_ops [argBit], fun h2 => ?_,
      fun h2 => ?_⟩
    · exact dmSmall_enters hinv hnla ha hva
        (.inr (lval_lt_of_length_lt hva.limbs (hvb.norm (by omega)) h2)) (by run_ops [])
    simp only [Enters, b3, dmSize]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_ult (show as.length < 2 ^ 64 by omega) (show 2 ^ 58 < 2 ^ 64 by decide)]
    refine .ok ⟨as.length < 2 ^ 58, inferInstance, by run_ops [argBit], fun h3 => ?_,
      fun _ => oom_enters hC.mul.limb.alloc b5 hinv' hnla.depth_succ⟩
    simp only [Enters, b4, dmLong]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [word_sub (show bs.length ≤ as.length + 2 by omega)]
    refine okOrFail_call [argWord (8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
        (as.length + 2 - bs.length)))] (by run_ops []) (by
      rw [hC.mul.limb.alloc]
      exact alloc_rule (RtAlloc.refl hinv') hnla.depth_succ
        (n := 8 * (bs.length + 1 + (bs.length + 3) + (as.length + 2) +
          (as.length + 2 - bs.length))) (by omega)) ?_
    rintro m1 rs ⟨hr1, hn1, -, vp, rfl, -, hvp, hlt, hh1, -, hfr⟩
    refine ⟨_, rfl, ?_⟩
    run_ops []
    refine .ok ?_
    simp only [Exits]
    exact dmRun_enters hT hC hinv hnla ha hb hva hvb (by omega) (by omega) h3 hr1 hn1 hh1 hfr hvp
      rfl rfl rfl (by omega) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops [])
end PureVeir.Proof.RcBig.MpnG
