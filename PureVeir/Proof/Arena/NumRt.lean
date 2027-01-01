module

public import PureVeir.Proof.Arena.NumPut
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation

/-!
# The model runtime meets the contract of counted numbers

`mRt w`: the model runtime of the world `w`, by names. `mRt_cnt`: it meets `RtCnt cntRep`, in the mode `alStart`;
`mFreeBig_ok`: its `pg_free_big` meets `FreeBigOK`. So the counted heap of the borrowing chain runs over `mRt w`, in
every world.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure
open PureVeir.Proof.Mpn (argPtr toLimbs toLimbs_spec lval lval_lt_of_length_lt)
open PureVeir.Proof.Mpn.Cnt (kill kill_shape objAt_kill)
open PureVeir.Proof.RcMain.Free (cntRep StartM cntMode CNum CntMem Quiet NumArg NumSep numWord idxs idxs_num ArgsOK SetAt
  CFn2 CFnN cfnN_two cfnN_fail CCmp2 BigArg RtCnt FreeBigOK natObj_cntRep_unique rd rd_of_bytesVal dead_two DFrame)

attribute [local instance] alStart cntMode

open Classical in
/-- **The model runtime** of the world `w`. -/
noncomputable def mRt (w : W) : CallOracle := fun s =>
  if s = sym "lean_nat_big_add" then mRun w (Is2 BigArg (· + ·))
  else if s = sym "lean_nat_big_sub" then mRun w (Is2 BigArg (· - ·))
  else if s = sym "lean_nat_big_mul" then mRun w (Is2 (fun _ _ => True) (· * ·))
  else if s = sym "lean_nat_big_div" then mRun w (Is2 (fun _ _ => True) (· / ·))
  else if s = sym "lean_nat_big_mod" then mMod w
  else if s = sym "lean_nat_big_eq" then mCmp (Is2 BigArg (bN fun a b => decide (a = b)))
  else if s = sym "lean_nat_big_lt" then mCmp (Is2 BigArg (bN fun a b => decide (a < b)))
  else if s = sym "lean_nat_big_le" then mCmp (Is2 BigArg (bN fun a b => decide (a ≤ b)))
  else if s = sym "lean_big_usize_to_nat" then mRun w IsW
  else if s = sym "lean_nat_overflow_mul" then mRun w IsWW
  else if s = sym "lean_nat_pow" then mRun w (Is2 (fun _ _ => True) (· ^ ·))
  else if s = sym "lean_nat_shiftl" then mRun w (Is2 (fun _ _ => True) (· <<< ·))
  else if s = sym "lean_nat_big_shiftr" then mRun w (Is2 (fun _ _ => True) (· >>> ·))
  else if s = sym BitOp.land.big then mRun w (Is2 BigArg BitOp.land.sem)
  else if s = sym BitOp.lor.big then mRun w (Is2 BigArg BitOp.lor.sem)
  else if s = sym BitOp.xor.big then mRun w (Is2 BigArg BitOp.xor.sem)
  else if s = sym "lean_nat_gcd" then mRun w (Is2 (fun _ _ => True) Nat.gcd)
  else if s = sym "lean_nat_log2" then mRun w (Is1 Nat.log2)
  else if s = sym "pg_free_big" then mFreeBig
  else fun _ _ => .fail none

theorem sym_ne {a b : String} (h : a ≠ b) : sym a ≠ sym b := fun e => h (sym_inj e)

section
variable (w : W)

theorem sym_iff {a b : String} : sym a = sym b ↔ a = b := ⟨sym_inj, fun h => h ▸ rfl⟩

theorem mRt_add : mRt w (sym "lean_nat_big_add") = mRun w (Is2 BigArg (· + ·)) := by
  simp [mRt]
theorem mRt_sub : mRt w (sym "lean_nat_big_sub") = mRun w (Is2 BigArg (· - ·)) := by
  simp [mRt, sym_iff]
theorem mRt_mul : mRt w (sym "lean_nat_big_mul") = mRun w (Is2 (fun _ _ => True) (· * ·)) := by
  simp [mRt, sym_iff]
theorem mRt_div : mRt w (sym "lean_nat_big_div") = mRun w (Is2 (fun _ _ => True) (· / ·)) := by
  simp [mRt, sym_iff]
theorem mRt_mod : mRt w (sym "lean_nat_big_mod") = mMod w := by
  simp [mRt, sym_iff]
theorem mRt_eq : mRt w (sym "lean_nat_big_eq") = mCmp (Is2 BigArg (bN fun a b => decide (a = b))) := by
  simp [mRt, sym_iff]
theorem mRt_lt : mRt w (sym "lean_nat_big_lt") = mCmp (Is2 BigArg (bN fun a b => decide (a < b))) := by
  simp [mRt, sym_iff]
theorem mRt_le : mRt w (sym "lean_nat_big_le") = mCmp (Is2 BigArg (bN fun a b => decide (a ≤ b))) := by
  simp [mRt, sym_iff]
theorem mRt_word : mRt w (sym "lean_big_usize_to_nat") = mRun w IsW := by
  simp [mRt, sym_iff]
theorem mRt_ovf : mRt w (sym "lean_nat_overflow_mul") = mRun w IsWW := by
  simp [mRt, sym_iff]
theorem mRt_pow : mRt w (sym "lean_nat_pow") = mRun w (Is2 (fun _ _ => True) (· ^ ·)) := by
  simp [mRt, sym_iff]
theorem mRt_shiftl : mRt w (sym "lean_nat_shiftl") = mRun w (Is2 (fun _ _ => True) (· <<< ·)) := by
  simp [mRt, sym_iff]
theorem mRt_shiftr : mRt w (sym "lean_nat_big_shiftr") = mRun w (Is2 (fun _ _ => True) (· >>> ·)) := by
  simp [mRt, sym_iff]
theorem mRt_bit (o : BitOp) : mRt w (sym o.big) = mRun w (Is2 BigArg o.sem) := by
  cases o <;> simp [mRt, sym_iff, BitOp.big]
theorem mRt_gcd : mRt w (sym "lean_nat_gcd") = mRun w (Is2 (fun _ _ => True) Nat.gcd) := by
  simp [mRt, sym_iff, BitOp.big]
theorem mRt_log2 : mRt w (sym "lean_nat_log2") = mRun w (Is1 Nat.log2) := by
  simp [mRt, sym_iff, BitOp.big]
theorem mRt_free : mRt w (sym "pg_free_big") = mFreeBig := by
  simp [mRt, sym_iff, BitOp.big]
/-- The model runtime has no function for a kernel of `natKernels`. **This includes the primitives on arrays** (`arrCalls`), for which the
runtime of a module has a stub: so the theorems of the arena route, which allow that the model fails, say nothing about a program that calls
one. The theorem without the arena, `rcCnt_module`, does with the premise `ArrRuns`. -/
theorem mRt_kernels : ∀ e ∈ natKernels, mRt w (sym e.sym) = fun _ _ => .fail none := by
  simp only [natKernels, natCalls, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  and_intros <;> simp [mRt, sym_iff, BitOp.big]
end

/-! ## The arguments -/

variable {m : MemoryState} {w : W}

/-- An argument of the contract is one of the model runtime. -/
theorem mArg_of {inc : Prop} {p : Pointer} {a : Nat} (h : NatObj cntRep m p.address.toNat a) (hp : NumArg inc m p) :
    MArg m p.address.toNat a := by
  refine ⟨h, fun ha => ?_⟩
  rcases h with ⟨h1, -⟩ | ⟨-, h1⟩
  · omega
  rcases hp with h2 | ⟨e, n, c, h2, h3, -⟩
  · have := (cntRep.tag h1).2.1; omega
  · obtain ⟨_, _, _, _, _, _, h4⟩ := h3.start trivial
    have := (h4 trivial).1; omega

theorem is2_val {P : Nat → Nat → Prop} {op : Nat → Nat → Nat} {p q : Pointer} {a b n : Nat}
    (ha : NatObj cntRep m p.address.toNat a) (hb : NatObj cntRep m q.address.toNat b)
    (h : Is2 P op #[.addr (.val p), .addr (.val q)] m n) : n = op a b := by
  obtain ⟨p', q', a', b', h1, h2, h3, -, h4⟩ := h
  simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h1
  obtain ⟨rfl, rfl⟩ := h1
  rw [h4, natObj_cntRep_unique h2.1 ha, natObj_cntRep_unique h3.1 hb]

/-- **An entry point of the model runtime** with one possible number. -/
theorem mRun_cnt (hinv : HeapInv m) {R : ArgN} {args : Array RuntimeValue} {n : Nat} (h : R args m n)
    (hu : ∀ n', R args m n' → n' = n) {A : Pointer → Prop} : OkOrFail (mRun w R args m) (CntV m A n) := by
  have hex : ∃ n, R args m n := ⟨n, h⟩
  have e := hu _ (Classical.choose_spec hex)
  simp only [mRun, hex, dite_true]
  rw [e]; exact mRes_cnt hinv w n

theorem mOp2_cnt {P P' : Nat → Nat → Prop} {op : Nat → Nat → Nat} (hP : ∀ a b, P a b → P' a b) :
    CFn2 cntRep (mRun w (Is2 P' op)) P op := by
  intro m p q a b hinv ha hb hp hq _ hab
  exact mRun_cnt hinv ⟨p, q, a, b, rfl, mArg_of ha hp, mArg_of hb hq, hP _ _ hab, rfl⟩ fun n' h => is2_val ha hb h

theorem mOp1_cnt {op : List Nat → Nat} : CFnN cntRep (mRun w (Is1 fun a => op [a])) 1 op := by
  intro m xs hinv hl hx hp _
  match xs, hl with
  | [(p, a)], _ =>
    have ha := hx (p, a) (by simp)
    refine mRun_cnt hinv ⟨p, a, rfl, mArg_of ha (hp (p, a) (by simp)), rfl⟩ fun n' ⟨p', a', h1, h2, h3⟩ => ?_
    obtain rfl : p = p' := by simpa [linkArgs] using h1
    rw [h3, natObj_cntRep_unique h2.1 ha]; rfl

theorem mCmp2_cnt {rel : Nat → Nat → Bool} : CCmp2 cntRep (mCmp (Is2 BigArg (bN rel))) rel := by
  intro m p q a b hinv ha hb hp hq _ hab
  have h : Is2 BigArg (bN rel) #[.addr (.val p), .addr (.val q)] m (bN rel a b) :=
    ⟨p, q, a, b, rfl, mArg_of ha hp, mArg_of hb hq, hab, rfl⟩
  have hex : ∃ n, Is2 BigArg (bN rel) #[.addr (.val p), .addr (.val q)] m n := ⟨_, h⟩
  have e := is2_val ha hb (Classical.choose_spec hex)
  refine .inr ⟨(m, #[.int 8 (.val (BitVec.ofNat 8 (bN rel a b)))]), ?_, ⟨hinv, .inl ⟨quiet_self m, fun p hp => by
    simp at hp⟩⟩, rfl⟩
  simp only [mCmp, hex, dite_true]; rw [e]

/-- **The remainder of the model runtime.** -/
theorem mMod_cnt : CFn2 cntRep (mMod w) BigArg (· % ·) := by
  intro m p q a b hinv ha hb hp hq _ _
  have hma := mArg_of ha hp
  have hmb := mArg_of hb hq
  -- the count of an object
  have hcnt : 2 ^ 63 ≤ a → ∃ (e : CEnt) (k : Nat), e.a = p.address.toNat ∧ CNum m e (k + 1) ∧
      BytesVal m p.address.toNat 4 (k + 1) := fun h63 => by
    have hev : p.address.toNat % 2 = 0 := by have := hma.2 h63; omega
    obtain ⟨e, n, c, h1, h2, h3, h4, -⟩ := hp.resolve_left (by omega)
    have h3 : c = n := h3
    subst h3
    obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
    exact ⟨e, k, h1, h2, h1 ▸ h2.count⟩
  have hex : ∃ x, IsMod #[.addr (.val p), .addr (.val q)] m x := by
    by_cases h63 : 2 ^ 63 ≤ a
    · obtain ⟨-, k, -, -, hk⟩ := hcnt h63
      exact ⟨(p, a, b, k), q, rfl, hma, hmb, fun _ => hk⟩
    · exact ⟨(p, a, b, 0), q, rfl, hma, hmb, fun h => absurd h h63⟩
  have hs := Classical.choose_spec hex
  generalize hx : Classical.choose hex = x at hs
  obtain ⟨p', a', b', k⟩ := x
  obtain ⟨q', h1, h2, h3, h4⟩ := hs
  simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only at h2 h3 h4
  obtain rfl := h2.unique hma
  obtain rfl := h3.unique hmb
  simp only [mMod, hex, dite_true, hx]
  by_cases hM : ModArg a' b'
  · rw [ite_eq_left hM]
    obtain ⟨e, k', h5, h6, h7⟩ := hcnt hM.1
    have h8 : BytesVal m p.address.toNat 4 (k + 1) := h4 hM.1
    obtain rfl : k' = k := by have := bytesVal_unique h7 h8; omega
    by_cases h9 : k' + 2 < 2 ^ 32
    case neg => exact .inl ⟨none, by rw [ite_eq_right h9]⟩
    rw [ite_eq_left h9]
    have hsz := h6.size
    have hlt := RcMain.Free.objAt_lt h6.obj
    have hsm := putB_same m p.address.toNat (cntB (k' + 2)) 4 (by omega)
    have hby : BytesVal (putB m p.address.toNat (cntB (k' + 2)) 4) p.address.toNat 4 (k' + 2) := .mk' (by omega) fun i hi =>
      putB_get _ _ _ _ (by omega) i hi
    have hav : a' % b' = a' := by
      rcases hM.2 with rfl | hl
      · exact Nat.mod_zero _
      · have := lval_lt_of_length_lt (toLimbs_spec a').1.1 (toLimbs_spec b').1 hl
        rw [(toLimbs_spec a').2, (toLimbs_spec b').2] at this
        exact Nat.mod_eq_of_lt this
    have hat : cntRep.At m p.address.toNat a' := (ha.resolve_left fun h => by have := hM.1; omega).2
    have hAK : ArgsOK False m [p.address.toNat] :=
      ⟨fun x hx => ⟨e, k', h5.trans (List.mem_singleton.mp hx).symm, h6, fun h => h.elim⟩,
        fun x hx y hy => .inl ((List.mem_singleton.mp hx).trans (List.mem_singleton.mp hy).symm),
        fun x hx => ⟨a', List.mem_singleton.mp hx ▸ hat⟩⟩
    have hS : SetAt [p.address.toNat] m (putB m p.address.toNat (cntB (k' + 2)) 4) :=
      ⟨hsm.objects, hsm.globals, putB_depth _ _ _ _, fun b hb hd => hsm.bytes b hb (hd _ (List.mem_singleton_self _))⟩
    refine .inr ⟨_, rfl, ⟨hS.heapInv hinv, .inr (.inl ⟨p, rfl, .inl rfl, by have := hma.2 hM.1; omega, m, quiet_self m,
      hsm, fun n c hc hn => ⟨k' + 2, hby, ?_⟩⟩)⟩, p, rfl, ?_⟩
    · have hn : c = n := hn
      have := bytesVal_unique hc h8
      show k' + 2 = n + 1; omega
    · show NatObj cntRep _ _ (a' % b')
      rw [hav]
      exact .inr ⟨hM.1, hAK.move hS (List.mem_singleton_self _) hat⟩
  · rw [ite_eq_right hM]
    exact mRes_cnt hinv w _

/-- **The model runtime meets the contract of counted numbers**, in every world. -/
theorem mRt_cnt (w : W) : RtCnt cntRep (mRt w) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun m x hinv _ => ?_, fun m x y hinv => ?_, ?_, fun o => ?_,
    natCalls_cases (cfnN_two ?_) (cfnN_two ?_) (cfnN_two ?_) ?_ fun e he =>
      cfnN_fail fun _ _ => ⟨none, by rw [mRt_kernels w e he]⟩⟩
  · rw [mRt_add]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_sub]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_mul]; exact mOp2_cnt fun _ _ _ => trivial
  · rw [mRt_div]; exact mOp2_cnt fun _ _ _ => trivial
  · rw [mRt_mod]; exact mMod_cnt
  · rw [mRt_eq]; exact mCmp2_cnt
  · rw [mRt_lt]; exact mCmp2_cnt
  · rw [mRt_le]; exact mCmp2_cnt
  · rw [mRt_word]
    exact mRun_cnt hinv ⟨x, rfl, rfl⟩ fun n' ⟨x', h1, h2⟩ => by
      have : x = x' := by simpa using h1
      rw [h2, this]
  · rw [mRt_ovf]
    exact mRun_cnt hinv ⟨x, y, rfl, rfl⟩ fun n' ⟨x', y', h1, h2⟩ => by
      have : x = x' ∧ y = y' := by simpa using h1
      rw [h2, this.1, this.2]
  · rw [mRt_shiftr]; exact mOp2_cnt fun _ _ _ => trivial
  · rw [mRt_bit]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_pow]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_shiftl]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_gcd]; exact mOp2_cnt fun _ _ h => h
  · rw [mRt_log2]; exact mOp1_cnt (op := fun | [a] => Nat.log2 a | _ => 0)

/-- **`pg_free_big` of the model runtime** frees every counted number. -/
theorem mFreeBig_ok : FreeBigOK mFreeBig := by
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
  refine .inr ⟨(kill e.i (kill j m), #[.addr (.val (ptrAt e.a))]), ?_, rfl,
    RcMain.Free.DFrame.trans (RcMain.Free.DFrame.kill_idx hj) (RcMain.Free.DFrame.kill_at e) fun _ h => h, fun i hi o ho => ?_⟩
  · show mFreeBig #[.addr (.val (ptrAt e.a))] m = _
    simp only [mFreeBig, had, hF, ite_true]
    rw [rd_of_bytesVal h24, k1]
    exact k2
  · exact dead_two (m := m) (i := j) (j := e.i) (k := i)
      (by rw [idxs_num hw] at hi; simpa [or_comm] using hi) ho

end PureVeir.Proof.Arena
