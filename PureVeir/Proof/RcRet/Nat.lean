module

public import PureVeir.Proof.RcRet.View
import all Veir.Interpreter.Memory
import all Veir.Interpreter.Memory.Allocation
import all Veir.Data.LLVM.Int.Basic
import all Veir.Data.LLVM.Ptr.Basic

/-!
# Construction and release of numbers return

Restated from `RcNumRt/Nat.lean` for runs that return. A number object takes 48 bytes for its header (`natFnC_spec`),
and a number from a machine word 64 bytes (`ofWordFnC_spec`). A release takes nothing.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet

open PureVeir.Proof.RcMain.Free (CntObj cntRep)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Mpn PureVeir.Proof.Mpn.Cnt

/-! `PureVeir.Proof` has other definitions with this name. -/
export PureVeir.Proof.Mpn (natEntry)

variable {T : MTy → TypeAttr} {call : CallOracle} {lim : Nat}

/-- `pg_limbs_nat(d, n)` in a function that started at `m₀` and whose only live new object is the one that
    starts at `d`: the object is taken over. -/
def NatSpecC (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m₀ m : MemoryState) (L : List Nat) (d j s : Nat) (ls : List Nat), HeapInv m₀ → NLA m₀ → NLA m →
    Own lim (48 + c) m₀ m L → m₀.objects.size ≤ j → ObjAt m j d s → 0 < s → 8 * ls.length ≤ s → Limbs ls → WordBytes m d ls →
    65536 ≤ d → (∀ k ∈ L, k = j) →
    OkOrFail (f #[argPtr d, argWord ls.length] m) (RetN lim c m₀ (lval ls))

/-- **Normalisation, for every number of limbs.** -/
theorem natFnC_spec {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hfree : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m) (F : Nat) :
    NatSpecC lim (runFuncCFG T call F natFnC) := by
  intro c m₀ m L d j s ls hi0 hn0 hnla hO hj hoj hs hsz hlb hwb hlow hL
  have hl : LimbsAt m d ls := ⟨(objAt_holds hoj).sub (Nat.le_refl _) (by omega), hlb, hwb⟩
  have hdl := hl.1.lt
  have hinv' : HeapInv (enter m) := heapInv_depth hO.heap _
  have hl' : LimbsAt (enter m) d ls := hl
  have hO' := hO.enter
  have hoj' : ObjAt (enter m) j d s := hoj
  have hj' : (enter m₀).objects.size ≤ j := hj
  have hret : ∀ {r : MemoryState × Array RuntimeValue}, RetN lim c (enter m₀) (lval ls) r →
      RetN lim c m₀ (lval ls) (r.1.popFrame m.depth, r.2) := fun h => by rw [hO.depth]; exact h.ret hn0
  refine Safe.func (b := natEntry)
    (rest := [natHead, natTest, hopBlock "next" "head" [("j", .i 64)], natTop, natSmall, natBoxC,
      natZeroC, natObjC]) rfl rfl (P := RetN lim c m₀ (lval ls)) ?_ F
  have b1 : blockOf natFnC.blocks "head" = some natHead := rfl
  have b2 : blockOf natFnC.blocks "test" = some natTest := rfl
  have b3 : blockOf natFnC.blocks "top" = some natTop := rfl
  have b4 : blockOf natFnC.blocks "small" = some natSmall := rfl
  have b5 : blockOf natFnC.blocks "box" = some natBoxC := rfl
  have b6 : blockOf natFnC.blocks "zero" = some natZeroC := rfl
  have b7 : blockOf natFnC.blocks "obj" = some natObjC := rfl
  -- the array is freed
  have hfr : OkOrFail (call (sym "pg_free") #[argPtr d] (enter m)) fun r =>
      r = (kill j (enter m), #[argPtr d]) ∧ Own lim c (enter m₀) (kill j (enter m)) [] ∧ NLA (kill j (enter m)) := by
    rw [hfree]; exact free_rule (hO'.less (by omega)) hnla.depth_succ hoj' hj' hs fun k hk => .inl (hL k hk)
  -- an object as the result
  have hobj : ∀ (regs : Regs) (k : Nat), regs "d" = some (argPtr d) → regs "k" = some (argWord k) →
      k ≤ ls.length → Norm (ls.take k) → lval (ls.take k) = lval ls → 2 ^ 63 ≤ lval ls →
      Enters T call natFnC.blocks (fun r => RetN lim c m₀ (lval ls) (r.2.popFrame m.depth, #[r.1]))
        regs (enter m) "obj" [] := by
    intro regs k r1 r2 hk hN hv h63
    simp only [Enters, b7, natObjC]
    run_ops []
    refine Safe.step ?_
    run_ops []
    refine okOrFail_call [argWord mpzBytes] (by run_ops []) (by
      rw [hal]; exact alloc_ruleC (n := mpzBytes) (c := c) hO' hnla.depth_succ (by decide)) ?_
    rintro m1 rs ⟨hr1, hn1, hr2, P, rfl, hP8, hP64, hPlt, hob, hf1, hf2⟩
    refine ⟨_, rfl, ?_⟩
    simp only [mpzBytes] at hPlt hob hf1 hf2
    have hlk := hl'.take k
    have hlen : (ls.take k).length = k := by rw [List.length_take, Nat.min_eq_left hk]
    have hsep : P + 32 ≤ d ∨ d + 8 * (ls.take k).length ≤ P := by
      obtain ⟨o, ho, hlo, -, g1, g2, -⟩ := hlk.1
      have := hf1 o ho; omega
    obtain ⟨m2, m3, m4, m5, s1, s2, s3, s4, hw5, ho, hc, hmid⟩ := header_ruleC (objAt_holds hob) hP8 hP64
      (hlk.mono hr2.ext) hlow hsep
    rw [hlen] at s3
    simp only [argWord, argPtr] at s1 s2 s3 s4
    have hP' : P < 2 ^ 64 := by omega
    run_ops [r1, r2, s1, s2, s3, s4, gep_ptr P signOff hP', gep_ptr P sizeOff hP',
      gep_ptr P digitsOff hP']
    have hij : (enter m).objects.size ≠ j := by have := objAt_idx hoj'; omega
    have hbase : (enter m₀).objects.size ≤ (enter m).objects.size := hO'.size
    refine .ok ⟨argPtr P, by run_ops [], hret (r := (m5, #[argPtr P]))
      ⟨[(enter m).objects.size, j], P, hP', rfl, (hr1.sub fun x hx => ?_).writes hw5 hf2
        (heapInv_depth hi0 _), .inr ⟨_, j, rfl, hbase, hj', objAt_congr hob hw5.objects, hij, h63, hc, hmid,
        d, s, ls.take k, objAt_congr (hr2.grow.objAt hoj') hw5.objects, by omega, ho, hN, hv⟩⟩⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · rw [hL x hx]; simp
  have hloop := Safe.loop (T := T) (call := call) (bs := natFnC.blocks)
    (Q := fun r => RetN lim c m₀ (lval ls) (r.2.popFrame m.depth, #[r.1]))
    (ops := natHead.ops.toList) (term := natHead.term)
    (I := fun k regs m' => m' = enter m ∧ regs "d" = some (argPtr d) ∧
      regs "k" = some (argWord k) ∧ k ≤ ls.length ∧ norm (ls.take k) = norm ls) ?_ ?_
  · refine Safe.step ?_
    simp only [natEntry]
    run_ops []
    refine .ok ?_
    simp only [Exits, Enters, b1, natHead]
    run_ops [Option.map_some]
    refine hloop ls.length _ _ ⟨rfl, ?_, ?_, Nat.le_refl _, by rw [List.take_length]⟩
    · run_ops []
    · run_ops []
  · -- no limb is left
    rintro regs m' ⟨rfl, r1, r2, -, hN⟩
    have h0 : lval ls = 0 := by
      rw [List.take_zero] at hN; rw [← lval_norm ls, ← hN]; rfl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨True, inferInstance, by run_ops [argBit], fun _ => ?_, fun h => absurd trivial h⟩
    simp only [Enters, b6, natZeroC]
    run_ops []
    refine Safe.step ?_
    refine okOrFail_call [argPtr d] (by run_ops [r1]) hfr ?_
    rintro m1 rs ⟨he, hr1, -⟩
    cases he
    refine ⟨_, rfl, ?_⟩
    run_ops []
    exact .ok ⟨argPtr (boxWord 0), by run_ops [boxWord], hret (retN_box hr1 (by decide) h0)⟩
  · -- the limb `k`
    rintro k ih regs m' ⟨rfl, r1, r2, hk, hN⟩
    have hkl : k < ls.length := by omega
    have hv := hl.2.1 _ (List.getElem_mem hkl)
    have htk : ls.take (k + 1) = ls.take k ++ [ls[k]] := List.take_succ_eq_append_getElem hkl
    refine Safe.step ?_
    simp only [natHead]
    run_ops [r2, word_eq (show k + 1 < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨k + 1 = 0, inferInstance, by run_ops [argBit], fun h => absurd h (by omega),
      fun _ => ?_⟩
    simp only [Enters, b2, natTest]
    run_ops []
    refine Safe.step ?_
    have hld := load_limb hT hinv' hl'.words hkl
    simp only [argWord] at hld
    run_ops [r1, r2, word_sub (show 1 ≤ k + 1 by omega), Nat.add_sub_cancel, hld,
      word_eq hv (show 0 < 2 ^ 64 by decide)]
    refine .ok ⟨ls[k] = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
    · refine Enters.hop (t := "head") (args := [("j", .i 64)]) rfl ?_
      simp only [Enters, b1, natHead]
      run_ops [Option.map_some]
      refine ih _ _ ⟨rfl, by run_ops [r1], by run_ops [], by omega, ?_⟩
      rw [← hN, htk, h, norm_snoc_zero (hl.2.1.take k)]
    · have hNk : Norm (ls.take (k + 1)) := by
        rw [htk]; exact norm_snoc (by rw [← htk]; exact hl.2.1.take _) h
      have hval : lval (ls.take (k + 1)) = lval ls := by
        rw [← lval_norm ls, ← hN, lval_norm]
      have hib := isBox_iff hNk
      rw [hval] at hib
      simp only [Enters, b3, natTop]
      run_ops []
      refine Safe.step ?_
      run_ops [word_eq (show k < 2 ^ 64 by omega) (show 0 < 2 ^ 64 by decide)]
      refine .ok ⟨k = 0, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
      · subst h
        rw [htk, List.take_zero, List.nil_append] at hib hval
        rw [lval_singleton] at hval
        simp only [Enters, b4, natSmall]
        run_ops []
        refine Safe.step ?_
        run_ops [word_ult hv (show 2 ^ 63 < 2 ^ 64 by decide)]
        refine .ok ⟨ls[0] < 2 ^ 63, inferInstance, by run_ops [argBit], fun h => ?_, fun h => ?_⟩
        · simp only [Enters, b5, natBoxC]
          run_ops []
          refine Safe.step ?_
          refine okOrFail_call [argPtr d] (by run_ops [r1]) hfr ?_
          rintro m1 rs ⟨he, hr1, -⟩
          cases he
          refine ⟨_, rfl, ?_⟩
          run_ops []
          refine .ok ⟨argPtr (boxWord ls[0]), ?_, hret (retN_box hr1 h hval.symm)⟩
          run_ops [boxWord, Nat.two_mul]
        · refine hobj _ 1 ?_ ?_ (by omega) hNk ?_ (by omega)
          · run_ops [r1]
          · run_ops [r2]
          · rw [htk]; simp only [List.take_zero, List.nil_append, lval_singleton]; exact hval
      · refine hobj _ (k + 1) ?_ ?_ hk hNk hval ?_
        · run_ops [r1]
        · run_ops [r2]
        · rcases Nat.lt_or_ge (lval ls) (2 ^ 63) with h' | h'
          · have := hib.mpr h'
            rw [htk] at this
            cases k with
            | zero => exact absurd rfl h
            | succ k =>
              have hlen : (ls.take (k + 1) ++ [ls[k + 1]]).length = k + 2 := by
                rw [← htk, List.length_take]; omega
              match hq : ls.take (k + 1) ++ [ls[k + 1]], this, hlen with
              | [], _, h1 => simp at h1
              | [_], _, h1 => simp at h1
              | _ :: _ :: _, h2, _ => simp [isBox] at h2
          · exact h'

/-- `pg_limbs_nat` as the last operation. -/
theorem nat_retC (hN : NatSpecC lim (call (sym "pg_limbs_nat"))) {c : Nat} {m m1 : MemoryState} {L : List Nat}
    (hinv : HeapInv m) (hnla : NLA m) (hr : Own lim (48 + c) (enter m) m1 L) (hn : NLA m1) {d n v j s : Nat} {ls : List Nat}
    (hj : m.objects.size ≤ j) (ho : ObjAt m1 j d s) (hs : 0 < s) (hsz : 8 * n ≤ s) (hlb : Limbs ls)
    (hwb : WordBytes m1 d ls) (hlen : ls.length = n) (hd : 65536 ≤ d) (hv : lval ls = v)
    (hL : ∀ k ∈ L, k = j) {bs : List MBlock} {regs : Regs} {Q : RuntimeValue × MemoryState → Prop}
    (hQ : ∀ r, RetN lim c m v (r.2.popFrame m.depth, #[r.1]) → Q r) {rd rn res : String}
    (r1 : regs rd = some (argPtr d)) (r2 : regs rn = some (argWord n)) :
    OkOrFail (execOps T call [.call res .ptr "pg_limbs_nat" [(rd, .ptr), (rn, .i 64)]] (regs, m1))
      fun s => Exits T call bs Q s.1 s.2 (.ret (res, .ptr)) := by
  subst hlen hv
  refine okOrFail_call [argPtr d, argWord ls.length] (by simp [r1, r2])
    (hN c (enter m) m1 L d j s ls (heapInv_depth hinv _) hnla.depth_succ hn hr hj ho hs hsz hlb hwb hd hL) ?_
  intro m2 rs h
  obtain ⟨L', p, hp, h2, h3⟩ := id h
  simp only at h2
  subst h2
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  exact .ok ⟨argPtr p, by simp [Regs.set], hQ (argPtr p, m2) (h.ret hnla)⟩

/-! ## Release -/

/-- The release of the objects `Lp`: the other objects and all bytes are unchanged. -/
def Released (lim c : Nat) (m₀ m : MemoryState) (Lp L' : List Nat) (p : Nat) (r : MemoryState × Array RuntimeValue) :
    Prop :=
  r.2 = #[argPtr p] ∧ NLA r.1 ∧ Own lim c m₀ r.1 L' ∧
    (∀ k a s, k ∉ Lp → ObjAt m k a s → ObjAt r.1 k a s) ∧ ∀ x, r.1.byte x = m.byte x

/-- `pg_free_big(p)` on an owned number object. -/
def FreeBigSpec (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m₀ m : MemoryState) (L L' : List Nat) (i j p n : Nat), NLA m₀ → NLA m → Own lim c m₀ m L →
    m₀.objects.size ≤ i → m₀.objects.size ≤ j → NumAt m i j p n → (∀ k ∈ L, k ∈ [i, j] ∨ k ∈ L') →
    OkOrFail (f #[argPtr p] m) (Released lim c m₀ m [i, j] L' p)

theorem freeBigFn_spec {pa : LLVM.PointerType} (hP : (T .ptr).val = .llvmPointerType pa)
    (hfree : ∀ a m, call (sym "pg_free") a m = pgFreeModel a m) (F : Nat) :
    FreeBigSpec lim (runFuncCFG T call F freeBigFn) := by
  intro c m₀ m L L' i j p n hn0 hnla hO hi hj hN hL
  obtain ⟨d, s, ls, hoj, hsz, ho, hNo, hv⟩ := hN.dig
  have hp := (objAt_holds hN.hdr).lt
  have h0 := ls_pos (by rw [hv]; exact hN.big)
  refine Safe.func (b := freeBigFn.blocks.head (by simp [freeBigFn])) (rest := []) rfl rfl
    (P := Released lim c m₀ m [i, j] L' p) ?_ F
  refine Safe.step ?_
  simp only [freeBigFn, List.head_cons]
  have hl := cntObj_load_digits hP (cntObj_mono (extends_depth m (m.depth + 1)) ho)
  simp only [argPtr] at hl
  run_ops [gep_ptr p digitsOff (show p < 2 ^ 64 by omega), hl]
  refine okOrFail_call [argPtr d] (by run_ops []) (by
    rw [hfree]
    exact free_rule (L' := i :: L') hO.enter hnla.depth_succ (show ObjAt (enter m) j d s from hoj) hj
      (by omega) fun k hk => by
        have := hL k hk
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
        rcases this with (h | h) | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)) ?_
  rintro m1 rs ⟨he, hr1, hn1⟩
  cases he
  refine ⟨_, rfl, ?_⟩
  refine okOrFail_call [argPtr p] (by run_ops []) (by
    rw [hfree]
    exact free_rule (L' := L') hr1 hn1 (objAt_kill (show ObjAt (enter m) i p 32 from hN.hdr) hN.ne) hi
      (by decide) fun k hk => List.mem_cons.mp hk) ?_
  rintro m2 rs ⟨he, hr2, hn2⟩
  cases he
  refine ⟨_, rfl, ?_⟩
  run_ops []
  refine .ok ⟨argPtr p, by run_ops [], rfl, popFrame_nla hn2 rfl, ?_, fun k a s hk hok => ?_, fun _ => rfl⟩
  · rw [hO.depth]; exact hr2.ret hn0
  · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
    exact PureVeir.Proof.RcBig.MpnG.objAt_popFrame
      (objAt_kill (objAt_kill (show ObjAt (enter m) k a s from hok) hk.2) hk.1)

/-- `pg_num_drop(p, x)` on an owned number `p` that is not the object `x`. -/
def DropSpec (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m₀ m : MemoryState) (L L' Lp : List Nat) (p x n : Nat), NLA m₀ → NLA m → Own lim c m₀ m L → p < 2 ^ 64 →
    x < 2 ^ 64 → NumO m₀.objects.size m Lp p n → (p % 2 = 0 → p ≠ x) → (∀ k ∈ L, k ∈ Lp ∨ k ∈ L') →
    OkOrFail (f #[argPtr p, argPtr x] m) (Released lim c m₀ m Lp L' p)

theorem released_nil {c : Nat} {m₀ m : MemoryState} {L L' : List Nat} {p : Nat} (hn : NLA m) (hO : Own lim c m₀ m L)
    (hL : ∀ k ∈ L, k ∈ ([] : List Nat) ∨ k ∈ L') : Released lim c m₀ m [] L' p (m, #[argPtr p]) :=
  ⟨rfl, hn, hO.sub fun k hk => (hL k hk).resolve_left (by simp), fun _ _ _ _ h => h, fun _ => rfl⟩

theorem numDropFn_spec (hF : FreeBigSpec lim (call (sym "pg_free_big"))) (F : Nat) :
    DropSpec lim (runFuncCFG T call F numDropFn) := by
  intro c m₀ m L L' Lp p x n hn0 hnla hO hp hx hN hne hL
  refine Safe.func (b := dropEntry) (rest := [dropTest, dropFree, dropKeep]) rfl rfl
    (P := Released lim c m₀ m Lp L' p) ?_ F
  have b1 : blockOf numDropFn.blocks "test" = some dropTest := rfl
  have b2 : blockOf numDropFn.blocks "free" = some dropFree := rfl
  have b3 : blockOf numDropFn.blocks "keep" = some dropKeep := rfl
  have hkeep : ∀ regs : Regs, regs "p" = some (argPtr p) → p % 2 = 1 →
      Enters T call numDropFn.blocks (fun r => Released lim c m₀ m Lp L' p (r.2.popFrame m.depth, #[r.1]))
        regs (enter m) "keep" [] := fun regs r1 h1 => by
    simp only [Enters, b3, dropKeep]
    run_ops [bindInto]
    refine Safe.step (.ok ⟨argPtr p, r1, ?_⟩)
    show Released lim c m₀ m Lp L' p ((enter m).popFrame m.depth, #[argPtr p])
    rw [show (enter m).popFrame m.depth = m from popFrame_depth_nla hnla]
    rcases hN with ⟨-, -, rfl⟩ | ⟨i, j, -, -, -, h⟩
    · exact released_nil hnla hO hL
    · obtain ⟨_, _, _, -, -, h, -⟩ := h.dig
      have := h.even; omega
  refine Safe.step ?_
  simp only [dropEntry]
  run_ops [word_eq hp hx]
  refine .ok ⟨p = x, inferInstance, by run_ops [argBit], fun h => hkeep _ (by run_ops []) ?_, fun h => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
    · exact absurd h (hne h0)
    · exact h0
  simp only [Enters, b1, dropTest, isObjOps]
  run_ops [bindInto]
  refine Safe.step ?_
  run_ops [even_test]
  refine .ok ⟨p % 2 = 0, inferInstance, by run_ops [argBit], fun h0 => ?_,
    fun h0 => hkeep _ (by run_ops []) (by omega)⟩
  rcases hN with ⟨-, rfl, -⟩ | ⟨i, j, rfl, h1, h2, h3⟩
  · simp only [boxWord] at h0; omega
  simp only [Enters, b2, dropFree]
  run_ops [bindInto]
  refine Safe.step ?_
  refine okOrFail_call [argPtr p] (by run_ops [])
    (hF c (enter m₀) (enter m) L L' i j p n hn0.depth_succ hnla.depth_succ hO.enter h1 h2
      (h3.congr h3.hdr (fun _ _ h => h) fun _ => rfl) hL) ?_
  rintro m1 rs ⟨he, hn1, hr1, ho1, hb1⟩
  simp only at he hn1 hr1 ho1 hb1
  subst he
  refine ⟨_, rfl, ?_⟩
  rw [execOps_nil]
  have hd : m1.depth = m.depth + 1 := by rw [hr1.depth, hO.depth]
  refine .ok ⟨argPtr p, by run_ops [], rfl, popFrame_nla hn1 hd, ?_, fun k a s hk hok => ?_, fun x => hb1 x⟩
  · rw [hO.depth]; exact hr1.ret hn0
  · exact PureVeir.Proof.RcBig.MpnG.objAt_popFrame (ho1 k a s hk hok)

/-! ## A machine word as a number -/

/-- `lean_big_usize_to_nat`. -/
def WordSpecC (lim : Nat) (f : Ext) : Prop :=
  ∀ (c : Nat) (m : MemoryState) (x : BitVec 64), HeapInv m → NLA m → Room lim (64 + c) m →
    OkOrFail (f #[.int 64 (.val x)] m) (RetN lim c m x.toNat)

theorem ofWordFnC_spec (hal : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    (hN : NatSpecC lim (call (sym "pg_limbs_nat"))) (F : Nat) : WordSpecC lim (runFuncCFG T call F ofWordFnC) := by
  intro c m x hinv hnla hroom
  have hinv' : HeapInv (enter m) := heapInv_depth hinv _
  suffices h : OkOrFail (runFuncCFG T call F ofWordFnC #[argWord x.toNat] m) (RetN lim c m x.toNat) by
    simp only [argWord, BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
    exact h
  have hx := x.isLt
  generalize x.toNat = x at hx ⊢
  refine Safe.func (b := ofWordFnC.blocks.head (by simp [ofWordFnC])) (rest := []) rfl rfl
    (P := RetN lim c m x) ?_ F
  refine Safe.step ?_
  simp only [ofWordFnC, List.head_cons]
  run_ops []
  refine okOrFail_call [argWord 8] (by run_ops []) (by
    rw [hal]; exact alloc_ruleC (c := 48 + c) (Own.refl hinv' (hroom.enter.sub (by unfold cell; omega)))
      hnla.depth_succ (n := 8) (by decide)) ?_
  rintro m1 rs ⟨hr1, hn1, -, d, rfl, -, hd, hlt, ho, -, hfr⟩
  refine ⟨_, rfl, ?_⟩
  obtain ⟨m2, st, w2, d2⟩ := store_limb hr1.heap (LiveHolds.of_heapHolds (objAt_holds ho)) hx
  simp only [argWord] at st
  run_ops [st]
  exact nat_retC hN hinv hnla (hr1.writes w2 hfr hinv') (w2.nla hn1) (j := m.objects.size) (s := 8)
    (n := 1) (ls := [x]) (Nat.le_refl _) (objAt_congr ho w2.objects) (by decide) (by decide) d2.2.1 d2.2.2 rfl
    hd (lval_singleton x) (by simp) (fun _ h => h) (by run_ops []) (by run_ops [])
end PureVeir.Proof.RcRet
