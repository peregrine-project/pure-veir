module

public import PureVeir.Proof.RcFrontT.PrimRun
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The model runtime returns

`mRt_total`: the model runtime of the world without a gap meets the contract `RtCnt` for runs that return, with the bytes
of `RcFrontT/Bytes.lean`. The contents of the results come from the proofs of `Arena.mRt_cnt`. `mFree_total`: its
`pg_free_big` returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open PureVeir.Proof.Arena
open PureVeir.Proof.Mpn (argPtr toLimbs)
open PureVeir.Proof.Mpn.Cnt (kill kill_shape objAt_kill)
open PureVeir.Proof.RcMain.Free (cntRep cntMode StartM NumArg BigArg CntMem CNum numWord idxs idxs_num rd rd_of_bytesVal
  dead_two)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure

attribute [local instance] alStart cntMode

/-- A run that the contract without totality describes, and that exists. -/
theorem OkOrFail.of_weak {x : Interp (MemoryState × Array RuntimeValue)}
    {P Q : MemoryState × Array RuntimeValue → Prop} (h : PureVeir.Proof.OkOrFail x P) (h' : OkOrFail x Q) :
    OkOrFail x fun r => P r ∧ Q r := by
  obtain ⟨r, hr, h1⟩ := h'
  rcases h with ⟨e, he⟩ | ⟨r', hr', h2⟩
  · rw [hr] at he; cases he
  · rw [hr] at hr'; cases hr'
    exact ⟨r, hr, h2, h1⟩

variable [LimB]

theorem after_of {x : Interp (MemoryState × Array RuntimeValue)} {A : Pointer → Prop} {c : Nat} {m : MemoryState}
    {P : MemoryState × Array RuntimeValue → Prop} (h : PureVeir.Proof.OkOrFail x fun r => CntMem A m r ∧ P r)
    (h' : OkOrFail x fun r => Room LimB.lim c r.1 ∧ NoFrame m r.1) :
    OkOrFail x fun r => After A c m r ∧ P r :=
  (OkOrFail.of_weak h h').mono fun _ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨⟨h1, h3, h4⟩, h2⟩

theorem mRun_total {R : ArgN} {args : Array RuntimeValue} {m : MemoryState} {n bd c : Nat} {A : Pointer → Prop}
    (hinv : HeapInv m) (h : R args m n)
    (hu : ∀ n', R args m n' → n' = n) (hB : Enough n bd) (hr : Room LimB.lim (bd + c) m) :
    OkOrFail (mRun none R args m) fun r => After A c m r ∧
      ∃ x : Pointer, r.2 = #[.addr (.val x)] ∧ NatObj cntRep r.1 x.address.toNat n := by
  refine after_of (mRun_cnt hinv h hu) ?_
  have hex : ∃ n, R args m n := ⟨n, h⟩
  have e := hu _ (Classical.choose_spec hex)
  simp only [mRun, hex, dite_true]
  rw [e]; exact mRes_room hB hr

theorem op2_total {P P' : Nat → Nat → Prop} {bd op : Nat → Nat → Nat} (hP : ∀ a b, P a b → P' a b)
    (hB : ∀ a b, Enough (op a b) (bd a b)) : CFn2 cntRep (mRun none (Is2 P' op)) P bd op := by
  intro c m p q a b hinv hnla hrm ha hb hp hab
  exact mRun_total hinv ⟨p, q, a, b, rfl, mArg_of ha hp.1, mArg_of hb hp.2, hP _ _ hab, rfl⟩
    (fun n' h => is2_val ha hb h) (hB a b) hrm

/-- `CFnN` at arity two. -/
theorem cfnN_two {f : RcMain.Free.Entry} {bd op : List Nat → Nat}
    (h : CFn2 cntRep f (fun _ _ => True) (fun a b => bd [a, b]) fun a b => op [a, b]) : CFnN cntRep f 2 bd op := by
  intro c m xs hinv hnla hrm hl hx hp
  match xs, hl with
  | [(p, a), (q, b)], _ =>
    exact (h c m p q a b hinv hnla hrm (hx (p, a) (by simp)) (hx (q, b) (by simp))
      (hp (p, a) (by simp) (q, b) (by simp)) trivial).mono fun r ⟨h1, h2⟩ =>
        ⟨after_mono h1 fun x hx => by simpa using hx, h2⟩

/-- An entry point whose bound no memory has meets the contract at every arity. -/
theorem cfnN_stop {f : RcMain.Free.Entry} {ar : Nat} {bd op : List Nat → Nat} (h : ∀ ns, 2 ^ 64 ≤ bd ns) :
    CFnN cntRep f ar bd op := fun _ _ xs _ _ hrm _ _ _ =>
  (hrm.absurd (Nat.le_trans (h (xs.map (·.2))) (Nat.le_add_right _ _))).elim

theorem op1_total {bd op : List Nat → Nat} (hB : ∀ a, Enough (op [a]) (bd [a])) :
    CFnN cntRep (mRun none (Is1 fun a => op [a])) 1 bd op := by
  intro c m xs hinv hnla hrm hl hx hp
  match xs, hl with
  | [(p, a)], _ =>
    have ha := mArg_of (hx (p, a) (by simp)) (hp (p, a) (by simp) (p, a) (by simp)).1
    refine mRun_total hinv ⟨p, a, rfl, ha, rfl⟩ (fun n' ⟨p', a', h1, h2, h3⟩ => ?_) (hB a) hrm
    obtain rfl : p = p' := by simpa [linkArgs] using h1
    rw [h3, h2.unique ha]; rfl

theorem cmp_total {rel : Nat → Nat → Bool} : CCmp2 cntRep (mCmp (Is2 BigArg (bN rel))) rel := by
  intro c m p q a b hinv hnla hrm ha hb hp hab
  refine after_of (mCmp2_cnt m p q a b hinv ha hb hp.1 hp.2 hp.3 hab) ?_
  have hex : ∃ n, Is2 BigArg (bN rel) #[.addr (.val p), .addr (.val q)] m n :=
    ⟨_, p, q, a, b, rfl, mArg_of ha hp.1, mArg_of hb hp.2, hab, rfl⟩
  simp only [mCmp, hex, dite_true]
  exact .ok ⟨hrm, .congr rfl rfl⟩

theorem mod_total : CFn2 cntRep (mMod none) BigArg (dmB false) (· % ·) := by
  intro c m p q a b hinv hnla hrm ha hb hp hab
  have hw := mMod_cnt (w := none) m p q a b hinv ha hb (hp.1.imp fun h => h.elim) (hp.2.imp fun h => h.elim) hp.3 hab
  refine after_of hw ?_
  by_cases hex : ∃ x, IsMod #[.addr (.val p), .addr (.val q)] m x
  · have hs := Classical.choose_spec hex
    generalize hx : Classical.choose hex = x at hs
    obtain ⟨p', a', b', k⟩ := x
    obtain ⟨q', h1, h2, h3, h4⟩ := hs
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simp only at h2 h3 h4
    obtain rfl := h2.unique (mArg_of ha hp.1)
    obtain rfl := h3.unique (mArg_of hb hp.2)
    simp only [mMod, hex, dite_true, hx]
    by_cases hM : ModArg a' b'
    · -- the premise of the returning run: there is room for one more reference
      have hk : k + 2 < 2 ^ 32 := by
        have h63 : 2 ^ 63 ≤ a' := hM.1
        have hev := (mArg_of ha hp.1).2 h63
        rcases hp.1 with ho | ⟨e, n, c, e1, e2, e4, -, e6⟩
        · omega
        have e4 : c = n := e4
        have := bytesVal_unique (e1 ▸ e2.count) (h4 h63)
        have := e6 trivial
        omega
      rw [ite_eq_left hM, ite_eq_left hk]
      exact .ok ⟨(hrm.sub (by omega)).congr (putB_objects _ _ _ _) (putB_limit _ _ _ _),
        .congr (putB_depth _ _ _ _) (putB_objects _ _ _ _)⟩
    · rw [ite_eq_right hM]
      exact mRes_room (enough_mod hM) hrm
  · rcases hw with ⟨e, he⟩ | ⟨r, hr, -⟩ <;> simp [mMod, hex] at *

/-- **The model runtime meets the contract for runs that return.** -/
theorem mRt_total : RtCnt cntRep (mRt none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun c m x hinv _ hrm => ?_, fun c m x y hinv _ hrm => ?_, ?_, fun o => ?_,
    natCalls_cases (cfnN_two ?_) (cfnN_two ?_) (cfnN_two ?_) ?_
      fun e he => cfnN_stop fun ns => Nat.le_of_eq (callB_kernels e he ns).symm⟩
  · rw [mRt_add]; exact op2_total (fun _ _ h => h) enough_add
  · rw [mRt_sub]; exact op2_total (fun _ _ h => h) enough_sub
  · rw [mRt_mul]; exact op2_total (fun _ _ _ => trivial) enough_mul
  · rw [mRt_div]; exact op2_total (fun _ _ _ => trivial) enough_div
  · rw [mRt_mod]; exact mod_total
  · rw [mRt_eq]; exact cmp_total
  · rw [mRt_lt]; exact cmp_total
  · rw [mRt_le]; exact cmp_total
  · rw [mRt_word]
    exact mRun_total (bd := 96) hinv ⟨x, rfl, rfl⟩ (fun n' ⟨x', h1, h2⟩ => by
      have : x = x' := by simpa using h1
      rw [h2, this]) (enough_word x.isLt) hrm
  · rw [mRt_ovf]
    exact mRun_total hinv ⟨x, y, rfl, rfl⟩ (fun n' ⟨x', y', h1, h2⟩ => by
      have : x = x' ∧ y = y' := by simpa using h1
      rw [h2, this.1, this.2]) (enough_ovf x.isLt y.isLt) hrm
  · rw [mRt_shiftr]; exact op2_total (fun _ _ _ => trivial) enough_shiftr
  · rw [mRt_bit]; exact op2_total (fun _ _ h => h) (enough_bit o)
  · rw [mRt_pow]; exact op2_total (fun _ _ h => h) enough_pow
  · rw [mRt_shiftl]; exact op2_total (fun _ _ h => h) enough_shift
  · rw [mRt_gcd]; exact op2_total (fun _ _ h => h) enough_gcd
  · rw [mRt_log2]
    exact op1_total (bd := callB ``Nat.log2) (op := fun | [a] => Nat.log2 a | _ => 0) enough_log2

/-- **`pg_free_big` of the model runtime returns** on every counted number. -/
theorem mFree_total [RcMain.Free.LiveB] : FreeBigOK mFreeBig := by
  intro m e n hc
  obtain ⟨j, b, s, d, l, hw, hji, hoj, -, h24, hb, hx⟩ := hc.arr
  obtain ⟨j', b', s', hw', hoj', h24', hal⟩ := hc.start trivial
  have h16 := (hal trivial).1
  have hsz := hc.size
  obtain rfl : j = j' := by
    have : numWord j = numWord j' := by rw [hw] at hw'; simpa using hw'
    unfold numWord at this; omega
  obtain ⟨o, h1, -, -, h2, h3, -⟩ := id hoj
  obtain ⟨o', h1', -, -, h2', h3', -⟩ := id hoj'
  rw [h1] at h1'; cases h1'
  obtain rfl : b = b' := h2.symm.trans h2'
  obtain rfl : d = b := bytesVal_unique h24 h24'
  have hea := RcMain.Free.objAt_lt hc.obj
  have had : (ptrAt e.a).address.toNat = e.a := ptrAt_address (by omega)
  have hF : FArg m e.a := ⟨h16, hc.obj.holds (Nat.le_refl _) (by omega), d, h24, hoj.holds (Nat.le_refl _) (by omega)⟩
  have hujb : ObjUniq m j d := fun k o hk hkb _ _ hs => by
    refine Classical.byContradiction fun hne => ?_
    have := hx k o hk hne hs
    omega
  have k1 : pgFreeModel #[.addr (.val (ptrAt d))] m = .ok (kill j m, #[.addr (.val (ptrAt d))]) :=
    pgFree_at hoj (by omega) hujb
  have k2 : pgFreeModel #[.addr (.val (ptrAt e.a))] (kill j m) = .ok (kill e.i (kill j m), #[.addr (.val (ptrAt e.a))]) :=
    pgFree_at (objAt_kill hc.obj hji.symm) (by omega) fun k o hk hb hf hlv hsz => by
      obtain ⟨o₁, h1, h2, h3, h4, h5⟩ := kill_shape hk
      exact hc.uniq k o₁ h1 (h2 ▸ hb) (h4 ▸ hf) (h5 hlv).1 (h3 ▸ hsz)
  have hj : j ∈ idxs e := by rw [idxs_num hw]; simp
  refine ⟨(kill e.i (kill j m), #[.addr (.val (ptrAt e.a))]), ?_, rfl,
    DFrame.trans (DFrame.kill_idx hj) (DFrame.kill_at e) fun _ h => h, fun i hi o ho => ?_⟩
  · show mFreeBig #[.addr (.val (ptrAt e.a))] m = _
    simp only [mFreeBig, had, hF, ite_true]
    rw [rd_of_bytesVal h24, k1]
    exact k2
  · exact dead_two (m := m) (i := j) (j := e.i) (k := i)
      (by rw [idxs_num hw] at hi; simpa [or_comm] using hi) ho

end PureVeir.Proof.RcRet.Bor
