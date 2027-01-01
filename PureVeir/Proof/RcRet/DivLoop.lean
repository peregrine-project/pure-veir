module

public import PureVeir.Proof.RcRet.Mul
public import PureVeir.Proof.Mpn.DivLoop
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# The digit loop of long division returns

Restated from `Mpn/DivWord.lean` (the shift by less than one word) and `Mpn/DivLoop.lean` for runs that return. These
functions allocate nothing. They call the kernels, so they need `m.nextBase ≤ lim`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn

variable {T : MTy → TypeAttr} {call : CallOracle} {lim : Nat}

theorem w_next {m m' : MemoryState} {a n : Nat} (h : Writes m m' a n) (hn : m.nextBase ≤ lim) :
    m'.nextBase ≤ lim := by rw [nextBase_congr h.objects]; exact hn

theorem w2_next {m m' : MemoryState} {a n b k : Nat} (h : Writes2 m m' a n b k) (hn : m.nextBase ≤ lim) :
    m'.nextBase ≤ lim := by rw [nextBase_congr h.objects]; exact hn

def Shl1Spec (lim : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (rp sp sh : Nat) (as : List Nat), HeapInv m → m.nextBase ≤ lim → NLA m → WordsAt m sp as →
    LiveHolds m rp (8 * (as.length + 1)) →
    Apart rp (8 * (as.length + 1)) sp (8 * as.length) → sh < 64 →
    OkOrFail (f #[argPtr rp, argPtr sp, argWord as.length, argWord sh] m) fun r =>
      r.2 = #[argWord 0] ∧ Writes m r.1 rp (8 * (as.length + 1)) ∧ WordsAt r.1 rp (shl1 as sh)

theorem shl1Fn_spec (hC : MulCallsC lim call) (F : Nat) :
    Shl1Spec lim (runFuncCFG T call F shl1Fn) := by
  intro m rp sp sh as hinv hnx0 hnla hs hr hap hsh
  have hn : as.length < 2 ^ 61 := by have := hs.1.lt; omega
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  have hnx : (enter m).nextBase ≤ lim := hnx0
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
      (hC.shift m1 rp sp as sh 0 (w_next w1 hnx) ⟨w1.heapInv hinv', w1.wordsAt hs.enter (by omega), w1.live hr', d1,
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

/-- The arrays of `pg_div_digit`. -/
structure DigitPre (lim : Nat) (m : MemoryState) (up vp tp : Nat) (u v : List Nat) : Prop where
  inv : HeapInv m
  next : m.nextBase ≤ lim
  nla : NLA m
  au : WordsAt m up u
  av : WordsAt m vp (v ++ [0])
  room : LiveHolds m tp (8 * (v.length + 3))
  len : u.length = v.length + 1
  ne : 0 < v.length
  top : 0 < lval (v.drop (v.length - 1))
  tu : Apart tp (8 * (v.length + 3)) up (8 * (v.length + 1))
  tv : Apart tp (8 * (v.length + 3)) vp (8 * (v.length + 1))
  uv : Apart up (8 * (v.length + 1)) vp (8 * (v.length + 1))

def DigitSpec (lim : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp tp : Nat) (u v : List Nat), DigitPre lim m up vp tp u v →
    OkOrFail (f #[argPtr up, argPtr vp, argWord v.length, argPtr tp] m) fun r =>
      r.2 = #[argWord (divStep v u).2] ∧
        Writes2 m r.1 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt r.1 up (divStep v u).1

/-- What `pg_div_digit` calls. -/
structure DigitCalls (lim : Nat) (call : CallOracle) : Prop where
  mul : MulCallsC lim call
  div2 : Div2Spec (call (sym "pg_div2"))

/-- The invariant of the add-back loop: `k` is the digit so far, `d` the window. -/
structure BackInv (m₀ : MemoryState) (up vp tp : Nat) (u v : List Nat) (k : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  ru : regs "up" = some (argPtr up)
  rv : regs "vp" = some (argPtr vp)
  rn : regs "n1" = some (argWord (v.length + 1))
  ro : regs "o1" = some (argWord 1)
  rz : regs "z" = some (argWord 0)
  rk : regs "k" = some (argWord k)
  lt : k < 2 ^ 64
  writes : Writes2 m₀ m tp (8 * (v.length + 3)) up (8 * (v.length + 1))
  win : ∃ d, WordsAt m up d ∧ d.length = v.length + 1 ∧ addBack (v ++ [0]) k d = divStep v u

/-- **One digit, for every number of limbs.** -/
theorem digitFn_spec {sg : IntegerType.Signedness}
    (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩) (hC : DigitCalls lim call) (F : Nat) :
    DigitSpec lim (runFuncCFG T call F digitFn) := by
  intro m up vp tp u v hp
  have hn0 := hp.ne
  have hlen := hp.len
  have hnla := hp.nla
  have hnx : (enter m).nextBase ≤ lim := hp.next
  have hinv' : HeapInv (enter m) := heapInv_depth hp.inv _
  have hu : WordsAt (enter m) up u := hp.au
  have hv : WordsAt (enter m) vp (v ++ [0]) := hp.av
  have ht : LiveHolds (enter m) tp (8 * (v.length + 3)) := hp.room
  have hvl : (v ++ [0]).length = v.length + 1 := by simp
  have hn : v.length < 2 ^ 61 := by have := ht.lt; omega
  have htu := hp.tu
  have htv := hp.tv
  have huv := hp.uv
  unfold Apart at htu htv huv
  obtain ⟨ht0, hqe⟩ := qhat_eq hu.2.1 hlen hn0 hp.top
  refine Safe.func (b := dgEntry) (rest := digitFn.blocks.tail) rfl rfl
    (P := fun r => r.2 = #[argWord (divStep v u).2] ∧
        Writes2 m r.1 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt r.1 up (divStep v u).1) ?_ F
  have b1 : blockOf digitFn.blocks "est" = some dgEst := rfl
  have b2 : blockOf digitFn.blocks "max" = some dgMax := rfl
  have b3 : blockOf digitFn.blocks "go" = some dgGo := rfl
  have b4 : blockOf digitFn.blocks "fin" = some dgFin := rfl
  have b5 : blockOf digitFn.blocks "back" = some dgBack := rfl
  have b6 : blockOf digitFn.blocks "none" = some dgNone := rfl
  have b7 : blockOf digitFn.blocks "add" = some dgAdd := rfl
  have b8 : blockOf digitFn.blocks "some" = some dgSome := rfl
  -- the return
  have hret : ∀ {m' : MemoryState} {d : List Nat} {q : Nat},
      Writes2 (enter m) m' tp (8 * (v.length + 3)) up (8 * (v.length + 1)) → WordsAt m' up d →
      (d, q) = divStep v u →
      #[argWord q] = #[argWord (divStep v u).2] ∧
        Writes2 m (m'.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (m'.popFrame m.depth) up (divStep v u).1 := by
    intro m' d q hw hd he
    obtain ⟨h1, h2⟩ := hw.return hnla
    rw [← he]
    exact ⟨rfl, h1, h2 hd⟩
  -- the add-back loop
  have hloop := Safe.loop (T := T) (call := call) (bs := digitFn.blocks)
    (Q := fun r => #[r.1] = #[argWord (divStep v u).2] ∧
        Writes2 m (r.2.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (r.2.popFrame m.depth) up (divStep v u).1)
    (ops := dgBack.ops.toList) (term := dgBack.term) (I := BackInv (enter m) up vp tp u v) ?_ ?_
  rotate_left
  · intro regs m' h
    obtain ⟨d, hd, -, he⟩ := h.win
    refine Safe.step ?_
    simp only [dgBack]
    run_ops [h.rk, h.rz, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b6, dgNone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord 0, by run_ops [h.rk], hret h.writes hd he⟩)
  · intro k ih regs m' h
    obtain ⟨d, hd, hdl, he⟩ := h.win
    have hk := h.lt
    refine Safe.step ?_
    simp only [dgBack]
    run_ops [h.rk, h.rz, word_eq hk (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b7, dgAdd]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [h.rk, h.ro, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel]
    have hv' : WordsAt m' vp (v ++ [0]) := h.writes.wordsAt hv (by rw [hvl]; omega)
      (by rw [hvl]; omega)
    refine okOrFail_call [argPtr up, argPtr up, argPtr vp, argWord (v.length + 1)]
      (by run_ops [h.ru, h.rv, h.rn]) (hC.mul.limb.add m' up up vp d (v ++ [0]) (v.length + 1)
        (w2_next h.writes hnx) ⟨h.writes.heapInv hinv', hdl, hvl, hd, hv', by rw [← hdl]; exact hd.1,
          .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m2 rs ⟨e2, w2, d2⟩
    refine ⟨_, e2, ?_⟩
    have hc := (kAdd_spec hd.2.1 hv.2.1 (hdl.trans hvl.symm)).2.2.1
    have hw2 := h.writes.snoc w2
    run_ops [h.ro, word_eq (show (kAdd d (v ++ [0])).2 < 2 ^ 64 by omega)
      (show 1 < 2 ^ 64 by decide)]
    rw [addBack] at he
    refine .ok ⟨(kAdd d (v ++ [0])).2 = 1, inferInstance, by run_ops [argBit], fun h1 => ?_,
      fun h1 => ?_⟩
    · rw [ite_eq_left h1] at he
      simp only [Enters, b8, dgSome]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argWord k, by run_ops [], hret hw2 d2 he⟩)
    · rw [ite_eq_right h1] at he
      refine Enters.hop (t := "back") (args := [("k1", .i 64)]) rfl ?_
      simp only [Enters, b5, dgBack]
      run_ops [bindInto, Option.map_some]
      refine ih _ _ ⟨by run_ops [h.ru], by run_ops [h.rv], by run_ops [h.rn], by run_ops [h.ro],
        by run_ops [h.rz], by run_ops [], by omega, hw2, _, d2, ?_, he⟩
      simp only [kAdd, toWords_length, hdl]
  -- the block `go`: multiply and subtract
  have hgo : ∀ R : Regs, R "up" = some (argPtr up) → R "vp" = some (argPtr vp) →
      R "n" = some (argWord v.length) → R "tp" = some (argPtr tp) → R "c8" = some (argWord 8) →
      R "o1" = some (argWord 1) → R "q" = some (argWord (qhat u v)) →
      Safe T call digitFn.blocks (fun r => #[r.1] = #[argWord (divStep v u).2] ∧
        Writes2 m (r.2.popFrame m.depth) tp (8 * (v.length + 3)) up (8 * (v.length + 1)) ∧
        WordsAt (r.2.popFrame m.depth) up (divStep v u).1) dgGo.ops.toList dgGo.term R (enter m) := by
    intro R r1 r2 r3 r4 r5 r6 r7
    have hq := qhat_lt u v
    have hstep : divStep v u =
        if (kSub u ((kMul v [qhat u v]).take u.length)).2 = 0 then
          ((kSub u ((kMul v [qhat u v]).take u.length)).1, qhat u v)
        else addBack (v ++ [0]) (qhat u v) (kSub u ((kMul v [qhat u v]).take u.length)).1 := rfl
    rw [hlen] at hstep
    generalize qhat u v = q at *
    refine Safe.step ?_
    simp only [dgGo]
    obtain ⟨m1, st, w1, d1⟩ := store_limb hinv' (ht.sub (Nat.le_refl _) (by omega)) hq
    simp only [argWord] at st
    run_ops [r1, r2, r3, r4, r5, r6, r7, st]
    -- the zero words
    refine okOrFail_call [argPtr (tp + 8), argWord (v.length + 1 + 1)] (by run_ops [])
      (hC.mul.zero m1 (tp + 8) _ (w1.heapInv hinv') (w1.nla hnla.depth_succ)
        (w1.live (ht.sub (by omega) (by omega)))) ?_
    rintro m2 rs ⟨h2, w2, d2⟩
    refine ⟨_, h2, ?_⟩
    have hw2 : Writes (enter m) m2 tp (8 * (v.length + 3)) :=
      (w1.widen (Nat.le_refl _) (by omega)).trans (w2.widen (by omega) (by omega))
    -- the product
    refine okOrFail_call [argPtr (tp + 8), argPtr vp, argPtr tp, argWord v.length, argWord [q].length]
      (by run_ops [r2, r3, r4, r6, List.length_singleton])
      (hC.mul.mul m2 (tp + 8) vp tp v [q] (w_next hw2 hnx) ⟨hw2.heapInv hinv',
        (wordsAt_append (hw2.wordsAt hv (by rw [hvl]; omega))).1,
        w2.wordsAt d1 (by rw [List.length_singleton]; omega), d2,
        by unfold Apart; rw [List.length_singleton]; omega,
        by unfold Apart; rw [List.length_singleton]; omega⟩) ?_
    rintro m3 rs ⟨rv, h3, w3, d3⟩
    refine ⟨_, h3, ?_⟩
    have hw3 : Writes (enter m) m3 tp (8 * (v.length + 3)) :=
      hw2.trans (w3.widen (by omega) (by rw [List.length_singleton]; omega))
    -- the difference
    refine okOrFail_call [argPtr up, argPtr up, argPtr (tp + 8), argWord (v.length + 1)]
      (by run_ops [r1]) (hC.mul.limb.sub m3 up up (tp + 8) u ((kMul v [q]).take (v.length + 1))
        (v.length + 1) (w_next hw3 hnx) ⟨hw3.heapInv hinv', hlen, by
          rw [List.length_take]; simp only [kMul, toWords_length, List.length_singleton]; omega,
          hw3.wordsAt hu (by omega), d3.take _, by rw [← hlen]; exact hw3.live hu.1,
          .inl (Nat.le_refl _), by unfold BelowOrPast; omega⟩) ?_
    rintro m4 rs ⟨e4, w4, d4⟩
    refine ⟨_, e4, ?_⟩
    have hw4 : Writes2 (enter m) m4 tp (8 * (v.length + 3)) up (8 * (v.length + 1)) :=
      ⟨m3, hw3, w4⟩
    have hdl : (kSub u ((kMul v [q]).take (v.length + 1))).1.length = v.length + 1 := by
      simp only [kSub, toWords_length, hlen]
    have hb : (kSub u ((kMul v [q]).take (v.length + 1))).2 ≤ 1 := by
      simp only [kSub]; split <;> omega
    generalize kSub u ((kMul v [q]).take (v.length + 1)) = d at *
    run_ops [word_eq (show d.2 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨d.2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_, fun h0 => ?_⟩
    · rw [ite_eq_left h0] at hstep
      simp only [Enters, b4, dgFin]
      run_ops [bindInto]
      exact Safe.step (.ok ⟨argWord q, by run_ops [r7], hret hw4 d4 hstep.symm⟩)
    · rw [ite_eq_right h0] at hstep
      refine Enters.hop (t := "back") (args := [("q", .i 64)]) rfl ?_
      simp only [Enters, b5, dgBack]
      run_ops [bindInto, r7, Option.map_some]
      exact hloop q _ _ ⟨by run_ops [r1], by run_ops [r2], by run_ops [], by run_ops [r6],
        by run_ops [], by run_ops [], hq, hw4, _, d4, hdl, hstep.symm⟩
  -- the estimate
  refine Safe.step ?_
  simp only [dgEntry]
  have l1 := load_limb hT hinv' hu (k := v.length) (by omega)
  have l2 := load_limb hT hinv' hu (k := v.length - 1) (by omega)
  have l3 := load_limb hT hinv' hv (k := v.length - 1) (by omega)
  rw [List.getElem_append_left (by omega)] at l3
  have g1 := hu.2.1 _ (List.getElem_mem (show v.length < u.length by omega))
  have g2 := hu.2.1 _ (List.getElem_mem (show v.length - 1 < u.length by omega))
  have g3 := (limbs_append.mp hv.2.1).1 _ (List.getElem_mem (show v.length - 1 < v.length by omega))
  simp only [argWord] at l1 l2 l3
  run_ops [word_sub (show 1 ≤ v.length by omega), l1, l2, l3, word_ult g1 g3]
  refine .ok ⟨u[v.length] < v[v.length - 1], inferInstance, by run_ops [argBit], fun h => ?_,
    fun h => ?_⟩
  · rw [ite_eq_left h] at hqe
    simp only [Enters, b1, dgEst]
    run_ops [bindInto]
    refine Safe.step ?_
    refine okOrFail_call [argWord u[v.length], argWord u[v.length - 1], argWord v[v.length - 1]]
      (by run_ops []) (hC.div2 _ _ _ _ hnla.depth_succ h g2 g3) ?_
    intro m' rs hE; cases hE
    refine ⟨_, rfl, ?_⟩
    rw [execOps_nil]
    refine .ok ?_
    simp only [Exits, Enters, b3]
    run_ops [bindInto, Option.map_some]
    exact hgo _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by rw [hqe]; run_ops [])
  · rw [ite_eq_right h] at hqe
    simp only [Enters, b2, dgMax]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b3]
    run_ops [bindInto, Option.map_some]
    exact hgo _ (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops []) (by run_ops [])
      (by run_ops []) (by rw [hqe]; run_ops [])

/-- The arrays of `pg_div_loop`, in the order divisor, scratch, dividend, quotient. -/
structure LoopPre (lim : Nat) (m : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat) : Prop where
  inv : HeapInv m
  next : m.nextBase ≤ lim
  nla : NLA m
  au : WordsAt m up (xs ++ r)
  av : WordsAt m vp (v ++ [0])
  room : LiveHolds m tp (8 * (v.length + 3))
  aq : LiveHolds m qp (8 * xs.length)
  len : r.length = v.length
  ne : 0 < v.length
  top : 0 < lval (v.drop (v.length - 1))
  vt : vp + 8 * (v.length + 1) ≤ tp
  tu : tp + 8 * (v.length + 3) ≤ up
  uq : up + 8 * (xs.length + v.length) ≤ qp

def DivLoopSpec (lim : Nat) (f : Ext) : Prop :=
  ∀ (m : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat), LoopPre lim m up vp qp tp v r xs →
    OkOrFail (f #[argPtr up, argWord xs.length, argPtr vp, argWord v.length, argPtr qp, argPtr tp] m)
      fun s => s.2 = #[argWord 0] ∧ Writes m s.1 tp (qp + 8 * xs.length - tp) ∧
        WordsAt s.1 up (divLoop v r xs).1 ∧ WordsAt s.1 qp (divLoop v r xs).2

/-- The invariant at the head: `j` digits are left. -/
structure LoopInv (m₀ : MemoryState) (up vp qp tp : Nat) (v r xs : List Nat) (j : Nat) (regs : Regs)
    (m : MemoryState) : Prop where
  ru : regs "up" = some (argPtr up)
  rv : regs "vp" = some (argPtr vp)
  rn : regs "n" = some (argWord v.length)
  rq : regs "qp" = some (argPtr qp)
  rt : regs "tp" = some (argPtr tp)
  rj : regs "j" = some (argWord j)
  le : j ≤ xs.length
  writes : Writes m₀ m tp (qp + 8 * xs.length - tp)
  low : WordsAt m up (xs.take j)
  rem : WordsAt m (up + 8 * j) (divLoop v r (xs.drop j)).1
  quo : WordsAt m (qp + 8 * j) (divLoop v r (xs.drop j)).2

/-- **The digit loop, for every number of limbs of the divisor and of digits.** -/
theorem divLoopFn_spec (hD : DigitSpec lim (call (sym "pg_div_digit"))) (F : Nat) :
    DivLoopSpec lim (runFuncCFG T call F divLoopFn) := by
  intro m up vp qp tp v r xs hp
  have hnla := hp.nla
  have hnx : (enter m).nextBase ≤ lim := hp.next
  have hinv' : HeapInv (enter m) := heapInv_depth hp.inv _
  have hu : WordsAt (enter m) up (xs ++ r) := hp.au
  have hv : WordsAt (enter m) vp (v ++ [0]) := hp.av
  have ht : LiveHolds (enter m) tp (8 * (v.length + 3)) := hp.room
  have hq : LiveHolds (enter m) qp (8 * xs.length) := hp.aq
  have hvl : (v ++ [0]).length = v.length + 1 := by simp
  have hrl := hp.len
  have hvt := hp.vt
  have htu := hp.tu
  have huq := hp.uq
  have hn : xs.length < 2 ^ 61 := by have := hq.lt; omega
  have hlens := fun j => divLoop_length hrl (xs.drop j)
  have hroom : LiveHolds (enter m) up (8 * (xs.length + v.length)) := by
    have := hu.1; rwa [List.length_append, hrl] at this
  refine Safe.func (b := dlEntry) (rest := [dlHead, dlBody, dlDone]) rfl rfl
    (P := fun s => s.2 = #[argWord 0] ∧ Writes m s.1 tp (qp + 8 * xs.length - tp) ∧
        WordsAt s.1 up (divLoop v r xs).1 ∧ WordsAt s.1 qp (divLoop v r xs).2) ?_ F
  have b1 : blockOf divLoopFn.blocks "head" = some dlHead := rfl
  have b2 : blockOf divLoopFn.blocks "body" = some dlBody := rfl
  have b3 : blockOf divLoopFn.blocks "done" = some dlDone := rfl
  have hloop := Safe.loop (T := T) (call := call) (bs := divLoopFn.blocks)
    (Q := fun s => #[s.1] = #[argWord 0] ∧
        Writes m (s.2.popFrame m.depth) tp (qp + 8 * xs.length - tp) ∧
        WordsAt (s.2.popFrame m.depth) up (divLoop v r xs).1 ∧
        WordsAt (s.2.popFrame m.depth) qp (divLoop v r xs).2)
    (ops := dlHead.ops.toList) (term := dlHead.term)
    (I := LoopInv (enter m) up vp qp tp v r xs) ?_ ?_
  · refine Safe.step ?_
    simp only [dlEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, dlHead]
    run_ops [Option.map_some]
    obtain ⟨u1, u2⟩ := wordsAt_append hu
    refine hloop xs.length _ _ ⟨by run_ops [], by run_ops [], by run_ops [], by run_ops [],
      by run_ops [], by run_ops [], Nat.le_refl _, Writes.refl _ _ _, ?_, ?_, ?_⟩
    · rw [List.take_length]; exact u1
    · rw [List.drop_length]; exact u2
    · rw [List.drop_length]
      exact ⟨hq.sub (by omega) (by simp [divLoop]), Limbs.nil,
        fun k hk => absurd hk (by simp [divLoop])⟩
  · intro regs m' h
    have h1 := h.rem
    have h2 := h.quo
    simp only [List.drop_zero, Nat.mul_zero, Nat.add_zero] at h1 h2
    refine Safe.step ?_
    simp only [dlHead]
    run_ops [h.rj, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b3, dlDone]
    run_ops [bindInto]
    exact Safe.step (.ok ⟨argWord 0, by run_ops [h.rj], rfl, writes_return hnla h.writes,
      h1.popFrame hnla h.writes, h2.popFrame hnla h.writes⟩)
  · intro j ih regs m' h
    have hj : j < xs.length := h.le
    have hd : xs.drop j = xs[j] :: xs.drop (j + 1) := List.drop_eq_getElem_cons hj
    obtain ⟨l1, l2⟩ := hlens (j + 1)
    rw [List.length_drop] at l2
    have hm : HeapInv m' := h.writes.heapInv hinv'
    refine Safe.step ?_
    simp only [dlHead]
    run_ops [h.rj, word_eq (show j + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨j + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, dlBody]
    run_ops [bindInto]
    refine Safe.step ?_
    run_ops [h.rj, h.ru, word_sub (show 1 ≤ j + 1 by omega), Nat.add_sub_cancel]
    -- the window
    have hstep : divLoop v r (xs.drop j) =
        ((divStep v (xs[j] :: (divLoop v r (xs.drop (j + 1))).1)).1.take v.length,
          (divStep v (xs[j] :: (divLoop v r (xs.drop (j + 1))).1)).2 ::
            (divLoop v r (xs.drop (j + 1))).2) := by rw [hd, divLoop]
    have hrem := h.rem
    have hquo := h.quo
    have hlow := h.low
    generalize divLoop v r (xs.drop (j + 1)) = p at *
    rw [List.take_succ_eq_append_getElem hj] at hlow
    obtain ⟨hlow, hx⟩ := wordsAt_append hlow
    have htl : (xs.take j).length = j := by rw [List.length_take]; omega
    rw [htl] at hx
    have hwin : WordsAt m' (up + 8 * j) (xs[j] :: p.1) :=
      wordsAt_join (xs := [xs[j]]) (by
        rw [List.length_singleton, l1]
        exact h.writes.live (hroom.sub (by omega) (by omega))) hx (by
        rw [List.length_singleton, show up + 8 * j + 8 * 1 = up + 8 * (j + 1) by omega]; exact hrem)
    have hv' : WordsAt m' vp (v ++ [0]) := h.writes.wordsAt hv (by rw [hvl]; omega)
    refine okOrFail_call [argPtr (up + 8 * j), argPtr vp, argWord v.length, argPtr tp]
      (by run_ops [h.rv, h.rn, h.rt])
      (hD m' (up + 8 * j) vp tp (xs[j] :: p.1) v ⟨hm, w_next h.writes hnx, h.writes.nla hnla.depth_succ, hwin, hv',
        h.writes.live ht, by rw [List.length_cons, l1], hp.ne, hp.top, by unfold Apart; omega,
        by unfold Apart; omega, by unfold Apart; omega⟩) ?_
    rintro m1 rs ⟨h1, w1, d1⟩
    refine ⟨_, h1, ?_⟩
    obtain ⟨f1, f2⟩ := divStep_facts v (xs[j] :: p.1)
    generalize divStep v (xs[j] :: p.1) = s at *
    rw [List.length_cons, l1] at f2
    have hqr : LiveHolds m1 (qp + 8 * j) (8 * (xs.length - j)) :=
      w1.live (h.writes.live (hq.sub (by omega) (by omega)))
    obtain ⟨m2, st, w2, d2⟩ := store_limb (w1.heapInv hm) (hqr.sub (Nat.le_refl _) (by omega)) f1
    simp only [argWord] at st
    run_ops [h.rq, st]
    refine .ok ?_
    simp only [Exits, Enters, b1, dlHead]
    run_ops [Option.map_some]
    refine ih _ _ ⟨by run_ops [h.ru], by run_ops [h.rv], by run_ops [h.rn], by run_ops [h.rq],
      by run_ops [h.rt], by run_ops [], by omega, ?_, ?_, ?_, ?_⟩
    · exact (h.writes.trans (w1.cover ⟨Nat.le_refl _, by omega⟩ ⟨by omega, by omega⟩)).trans
        (w2.widen (by omega) (by omega))
    · exact w2.wordsAt (w1.wordsAt hlow (by rw [htl]; omega) (by rw [htl]; omega))
        (by rw [htl]; omega)
    · rw [hstep]
      exact w2.wordsAt (d1.take v.length) (by rw [List.length_take]; omega)
    · rw [hstep]
      refine wordsAt_join (xs := [s.2]) ?_ d2 ?_
      · rw [List.length_singleton, l2]
        exact w2.live (hqr.sub (Nat.le_refl _) (by omega))
      · rw [List.length_singleton, show qp + 8 * j + 8 * 1 = qp + 8 * (j + 1) by omega]
        exact w2.wordsAt (w1.wordsAt hquo (by omega) (by omega)) (by omega)

end PureVeir.Proof.RcRet
