module

public import PureVeir.Proof.Loop.Cnt
public import PureVeir.Proof.Loop.Front
public import PureVeir.Proof.Arena.FrontGen
import all Veir.Interpreter.Memory

/-!
# Loops over the model with number objects

`mRt_resp`: every entry point of the model runtime `mRt w` keeps the relation of two memories that differ in the frame
numbers. `knotWR_loop`: so the worlds' runs over a table with loops refine the runs over the table with calls.
`worldsEnd_loop`: `WorldsEndJ` goes from the table with calls to the table with loops.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.Ren
open PureVeir.Proof.Mpn (toLimbs argPtr)
open PureVeir.Proof.RcMain.Free (cntRep RunFreed CNum cntMode idxs)

variable {T : MTy → TypeAttr} {φ : Nat → Nat} {m₁ m₂ : MemoryState}

/-! ## Facts of the second memory that hold in the first -/

theorem MR.natObj (h : MR φ m₁ m₂) {a n : Nat} (hn : NatObj cntRep m₂ a n) : NatObj cntRep m₁ a n := by
  rcases hn with hn | ⟨h1, hat⟩
  · exact .inl hn
  · obtain ⟨h2, d, ls, hc, hr⟩ := (show Free.CntAt m₂ a n from hat)
    exact .inr ⟨h1, h2, d, ls, h.cntObj hc, hr⟩

theorem MR.mArg (h : MR φ m₁ m₂) {a n : Nat} (hn : MArg m₂ a n) : MArg m₁ a n := ⟨h.natObj hn.1, hn.2⟩

theorem MR.fArg (h : MR φ m₁ m₂) {a : Nat} (hf : FArg m₂ a) : FArg m₁ a :=
  ⟨hf.al, h.heapHolds hf.holds, hf.dig.imp fun _ hb => ⟨h.bytesVal hb.1, h.heapHolds hb.2⟩⟩

/-! ## New objects -/

theorem putB_congr (h : ∀ a, m₂.byte a = m₁.byte a) (a : Nat) (f : Nat → MemoryByte) :
    ∀ n b, (putB m₂ a f n).byte b = (putB m₁ a f n).byte b
  | 0, b => h b
  | n + 1, b => by
    have ih := putB_congr h a f n b
    simp only [putB, MemoryState.byte, Std.ExtHashMap.getD_insert] at ih ⊢
    split
    · rfl
    · exact ih

theorem Res.putB {j : Nat} {m : MemoryState} (h : Res φ j m m₁ m₂) (a : Nat) (f : Nat → MemoryByte) (n : Nat) :
    Res φ j m (putB m₁ a f n) (putB m₂ a f n) := by
  obtain ⟨F, hb, h2⟩ := h.mr.ex
  refine ⟨⟨⟨F, ⟨putB_congr h.mr.byte a f n, ?_, ?_, ?_, ?_⟩, fun i o h3 h4 => h2 i o ?_ h4⟩,
    h.mr.nla.of_objects (putB_objects ..) (putB_depth ..)⟩, (putB_depth ..).trans h.dep, fun i o h1 => h.kl i o ?_⟩
  · rw [putB_objects, hb.objects]; simp only [rf, putB_objects]
  · rw [putB_globals, hb.globals]; exact (putB_globals m₁ a f n).symm
  · rw [putB_limit, hb.heapLimit]; exact (putB_limit m₁ a f n).symm
  · rw [putB_depth, hb.depth, putB_depth]; rfl
  · rw [putB_objects] at h3; exact h3
  · rw [putB_objects] at h1; exact h1

theorem padO_res {j : Nat} (h : MR φ m₁ m₂) (w : W) : Res φ j m₁ (padO w m₁) (padO w m₂) := by
  cases w with
  | none => exact h.res
  | some c => exact padMem_res h c gapQ

/-- An object without frame, the same on both sides. -/
theorem MR.pushN {j : Nat} (h : MR φ m₁ m₂) {o : MemoryObject} (hf : o.frame = none) :
    Res φ j m₁ { m₁ with objects := m₁.objects.push o } { m₂ with objects := m₂.objects.push o } :=
  h.push (by cases o; rfl) fun _ => ⟨by rw [hf]; rfl, fun k hk => by rw [hf] at hk; cases hk⟩

theorem nextObjD_eq (h : MR φ m₁ m₂) (n δ : Nat) : nextObjD m₂ n none δ = nextObjD m₁ n none δ := by
  unfold nextObjD; rw [h.nextBase]

theorem pushO_res {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) :
    Res φ j m₁ { m₁ with objects := pushO w m₁ n } { m₂ with objects := pushO w m₂ n } := by
  cases w with
  | none =>
    simp only [pushO, nextObjD_eq h]
    exact h.pushN rfl
  | some c =>
    have hp := padMem_res (j := j) h c gapQ
    simp only [pushO, nextObjD_eq hp.mr, nAddr, hp.mr.nextBase, h.size, h.nextBase]
    split
    · exact hp.trans (by rw [← hp.dep] at *; exact hp.mr.pushN rfl)
    · have h1 := h.pushN (j := j) (o := nextObjD (padMem c gapQ m₁) n none 8) rfl
      exact h1.trans (h1.mr.pushN rfl)

theorem putObj_res {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) (f : Nat → MemoryByte) :
    Res φ j m₁ (putObj w m₁ n f) (putObj w m₂ n f) := by
  unfold putObj nAddr
  rw [(padO_res (j := j) h w).mr.nextBase]
  exact (pushO_res h w n).putB _ _ _

theorem fits_iff (h : MR φ m₁ m₂) (n : Nat) : Fits m₂ n ↔ Fits m₁ n := by
  unfold Fits nAddr; rw [h.nextBase, h.heapLimit]

theorem mNum_res {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) :
    Ref (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (mNum w n m₁) (mNum w n m₂) := by
  have h1 : Res φ j m₁ (digM w n m₁) (digM w n m₂) := putObj_res h w _ _
  have h2 := padO_res (j := j) h w
  have h3 := padO_res (j := j) h1.mr w
  have h4 : Res φ j (digM w n m₁) (numM w n m₁) (numM w n m₂) := by
    unfold numM nAddr
    rw [h2.mr.nextBase]
    exact putObj_res h1.mr w _ _
  unfold mNum
  by_cases hf : Fits (padO w m₁) (8 * (toLimbs n).length) ∧ Fits (padO w (digM w n m₁)) 32
  · rw [ite_eq_left hf, ite_eq_left (by rw [fits_iff h2.mr, fits_iff h3.mr]; exact hf)]
    exact .ok ⟨by simp only [nAddr, h3.mr.nextBase], h1.trans h4⟩
  · rw [ite_eq_right hf]; exact .fail

theorem mRes_res {j : Nat} (h : MR φ m₁ m₂) (w : W) (n : Nat) :
    Ref (fun a b => a.2 = b.2 ∧ Res φ j m₁ a.1 b.1) (mRes w n m₁) (mRes w n m₂) := by
  unfold mRes
  split
  · exact .ok ⟨rfl, h.res⟩
  · exact mNum_res h w n

/-! ## The entry points -/

/-- The arguments stand for one number, also in the first memory. -/
structure ArgT (R : ArgN) : Prop where
  mr : ∀ {φ m₁ m₂ a n}, MR φ m₁ m₂ → R a m₂ n → R a m₁ n
  uniq : ∀ {a m n n'}, R a m n → R a m n' → n = n'

theorem argT_is2 (P : Nat → Nat → Prop) (op : Nat → Nat → Nat) : ArgT (Is2 P op) := by
  refine ⟨?_, ?_⟩
  · rintro φ m₁ m₂ a n h ⟨p, q, x, y, h1, h2, h3, h4⟩
    exact ⟨p, q, x, y, h1, h.mArg h2, h.mArg h3, h4⟩
  · rintro a m n n' ⟨p, q, x, y, rfl, h2, h3, -, rfl⟩ ⟨p', q', x', y', h1', h2', h3', -, rfl⟩
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h1'
    obtain ⟨rfl, rfl⟩ := h1'
    rw [h2.unique h2', h3.unique h3']

theorem argT_is1 (op : Nat → Nat) : ArgT (Is1 op) := by
  refine ⟨?_, ?_⟩
  · rintro φ m₁ m₂ a n h ⟨p, x, h1, h2, h3⟩
    exact ⟨p, x, h1, h.mArg h2, h3⟩
  · rintro a m n n' ⟨p, x, rfl, h2, rfl⟩ ⟨p', x', h1', h2', rfl⟩
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at h1'
    obtain rfl := h1'
    rw [h2.unique h2']

theorem argT_w : ArgT IsW := by
  refine ⟨fun _ h => h, ?_⟩
  rintro a m n n' ⟨x, rfl, rfl⟩ ⟨x', h1, rfl⟩
  simp at h1; rw [h1]

theorem argT_ww : ArgT IsWW := by
  refine ⟨fun _ h => h, ?_⟩
  rintro a m n n' ⟨x, y, rfl, rfl⟩ ⟨x', y', h1, rfl⟩
  simp at h1; rw [h1.1, h1.2]

theorem mRun_resp {R : ArgN} (hR : ArgT R) (w : W) : Resp (mRun w R) (mRun w R) := by
  intro φ _ a m₁ m₂ h
  unfold mRun
  by_cases hex : ∃ n, R a m₂ n
  · have hex₁ : ∃ n, R a m₁ n := hex.imp fun _ => hR.mr h
    rw [dif_pos hex, dif_pos hex₁,
      hR.uniq (Classical.choose_spec hex₁) (hR.mr h (Classical.choose_spec hex))]
    exact mRes_res h w _
  · rw [dif_neg hex]; exact .ub

theorem mCmp_resp {R : ArgN} (hR : ArgT R) : Resp (mCmp R) (mCmp R) := by
  intro φ _ a m₁ m₂ h
  unfold mCmp
  by_cases hex : ∃ n, R a m₂ n
  · have hex₁ : ∃ n, R a m₁ n := hex.imp fun _ => hR.mr h
    rw [dif_pos hex, dif_pos hex₁,
      hR.uniq (Classical.choose_spec hex₁) (hR.mr h (Classical.choose_spec hex))]
    exact .ok ⟨rfl, h.res⟩
  · rw [dif_neg hex]; exact .ub

theorem mMod_resp (w : W) : Resp (mMod w) (mMod w) := by
  intro φ _ a m₁ m₂ h
  have tr : ∀ x, IsMod a m₂ x → IsMod a m₁ x := by
    rintro x ⟨q, h1, h2, h3, h4⟩
    exact ⟨q, h1, h.mArg h2, h.mArg h3, fun hx => h.bytesVal (h4 hx)⟩
  unfold mMod
  by_cases hex : ∃ x, IsMod a m₂ x
  · have hex₁ : ∃ x, IsMod a m₁ x := hex.imp tr
    rw [dif_pos hex, dif_pos hex₁]
    have h1 := Classical.choose_spec hex₁
    have h2 := tr _ (Classical.choose_spec hex)
    revert h1 h2
    generalize Classical.choose hex₁ = x
    generalize Classical.choose hex = y
    obtain ⟨p, u, v, k⟩ := x
    obtain ⟨p', u', v', k'⟩ := y
    rintro ⟨q, rfl, a2, a3, a4⟩ ⟨q', b1, b2, b3, b4⟩
    simp only [Array.mk.injEq, List.cons.injEq, RuntimeValue.addr.injEq, LLVM.Ptr.val.injEq, and_true] at b1
    obtain ⟨rfl, rfl⟩ := b1
    obtain rfl := a2.unique b2
    obtain rfl := a3.unique b3
    dsimp only
    split
    · rename_i hm
      have := bytesVal_unique (a4 hm.1) (b4 hm.1)
      obtain rfl : k = k' := by dsimp only at this; omega
      split
      · exact .ok ⟨rfl, h.res.putB _ _ _⟩
      · exact .fail
    · exact mRes_res h w _
  · rw [dif_neg hex]; exact .ub

theorem MR.rd (h : MR φ m₁ m₂) : ∀ a k, Free.rd m₂ a k = Free.rd m₁ a k
  | _, 0 => rfl
  | a, k + 1 => by
    have ih := MR.rd h (a + 1) k
    simp only [Free.rd, Mpn.readLE, h.byte] at ih ⊢
    rw [ih]

theorem mFreeBig_resp : Resp mFreeBig mFreeBig := by
  intro φ hφ a m₁ m₂ h
  unfold mFreeBig
  split
  · rename_i p _
    by_cases hf : FArg m₂ p.address.toNat
    · rw [ite_eq_left hf, ite_eq_left (h.fArg hf), h.rd]
      refine Ref.bind (pgFreeModel_resp φ hφ _ _ _ h) fun r₁ r₂ hr => ?_
      refine (pgFreeModel_resp φ hφ _ _ _ hr.2.mr).mono fun s₁ s₂ hs => ⟨hs.1, hr.2.trans ?_⟩
      have h1 := hs.2
      rwa [hr.2.dep] at h1
    · rw [ite_eq_right hf]; exact .ub
  · exact .ub

theorem ite_resp {p : Prop} [Decidable p] {f g : AllocFn} (hf : Resp f f) (hg : Resp g g) :
    Resp (if p then f else g) (if p then f else g) := by
  by_cases h : p
  · rw [ite_eq_left h]; exact hf
  · rw [ite_eq_right h]; exact hg

/-- **Every entry point of the model runtime keeps the relation.** -/
theorem mRt_resp (w : W) (s : ByteArray) : Resp (mRt w s) (mRt w s) := by
  unfold mRt
  refine ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is2 _ _) w) <|
    ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is2 _ _) w) <|
    ite_resp (mMod_resp w) <| ite_resp (mCmp_resp (argT_is2 _ _)) <| ite_resp (mCmp_resp (argT_is2 _ _)) <|
    ite_resp (mCmp_resp (argT_is2 _ _)) <| ite_resp (mRun_resp argT_w w) <| ite_resp (mRun_resp argT_ww w) <|
    ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is2 _ _) w) <|
    ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is2 _ _) w) <|
    ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is2 _ _) w) <|
    ite_resp (mRun_resp (argT_is2 _ _) w) <| ite_resp (mRun_resp (argT_is1 _) w) <|
    ite_resp mFreeBig_resp (resp_fail _)

/-! ## The knot over a runtime -/

section
variable {al fr : AllocFn} {rt : CallOracle} {ent : ByteArray → AllocFn → AllocFn} {fi : Nat} [DecC]

theorem rcGR_resp (hal : Resp al al) (hfr : Resp fr fr) {E₁ E₂ c₁ c₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s))
    (hc : RespO c₁ c₂) : RespO (rcGR al fr T fi E₁ c₁) (rcGR al fr T fi E₂ c₂) := by
  intro s φ hφ a m₁ m₂ h
  unfold rcGR
  split
  · exact runFunc_same hc (Nat.le_refl _) DecC.code φ hφ a m₁ m₂ h
  split
  · exact runFunc_same hc (Nat.le_refl _) incFnLit φ hφ a m₁ m₂ h
  split
  · exact hfr φ hφ a m₁ m₂ h
  split
  · exact hal φ hφ a m₁ m₂ h
  · rename_i h1 h2 h3 h4
    exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h

theorem limR_resp (hal : Resp al al) (hfr : Resp fr fr) {E₁ E₂ : CallOracle}
    (hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" → Resp (E₁ s) (E₂ s)) :
    RespO (limF (rcGR al fr T fi E₁)) (limF (rcGR al fr T fi E₂)) := by
  have hfix : rcGR al fr T fi E₂ (limF (rcGR al fr T fi E₂)) = limF (rcGR al fr T fi E₂) :=
    funext fun s => funext fun a => funext fun m => limF_fix rcGR_mono rcGR_cont s a m
  have hk : ∀ k, RespO (chainF (rcGR al fr T fi E₁) k) (limF (rcGR al fr T fi E₂)) := by
    intro k
    induction k with
    | zero => exact fun s => resp_fail _
    | succ k ih => rw [← hfix]; exact rcGR_resp hal hfr hE ih
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcGR al fr T fi E₁) k s a m₁ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcGR al fr T fi E₁) s a m₁ = .fail none := by unfold limF; rw [dif_neg hex]
    rw [e]; exact .fail

theorem tabRL_some {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} {q : ByteArray × Nat × MFunc} (c : CallOracle)
    (h : fns.find? (fun q => q.1 == s) = some q) :
    tabR T rt ent fns c s = ent s (runFuncCFG T c q.2.1 q.2.2) := by
  funext a m; simp only [tabR, h]

theorem tabRL_none {fns : List (ByteArray × Nat × MFunc)} {s : ByteArray} (c : CallOracle)
    (h : fns.find? (fun q => q.1 == s) = none) : tabR T rt ent fns c s = rt s := by
  funext a m; simp only [tabR, h]

theorem knotRL_ext {fns : List (ByteArray × Nat × MFunc)} (n : Nat) {s : ByteArray} (h1 : s ≠ sym "pg_dec")
    (h2 : s ≠ sym "pg_inc") (h3 : s ≠ sym "pg_free") (h4 : s ≠ sym "pg_alloc") (a : Array RuntimeValue)
    (m : MemoryState) : knotR al fr rt ent T fi fns n s a m = extR al fr rt ent T fi fns n s a m := by
  rw [knotR_fix]
  simp only [rcGR, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]

/-- `knotG_loop` for the knots over two runtimes that are related. -/
theorem knotR_loop₂ {rt' : CallOracle} (hal : Resp al al) (hfr : Resp fr fr) (hrt : RespO rt rt') (hent : EntOK ent)
    {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) {g fu B : Nat}
    (hB : ∀ q ∈ t, q.2.blocks.length + 1 ≤ B) (hfu : g + B ≤ fu) :
    ∀ (n N : Nat), n * (g + 1) ≤ N → RespO (knotR al fr rt ent T fi (fueled g (loopT true t)) n)
      (knotR al fr rt' ent T fi (fueled fu t) N)
  | 0, N, _ => by
    rw [knotR_eq, knotR_eq]
    exact limR_resp hal hfr fun s _ _ _ _ => resp_fail _
  | n + 1, N, hN => by
    have hN' : n * (g + 1) + g + 1 ≤ N := by rw [Nat.add_mul] at hN; omega
    obtain ⟨N, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
    have ih := knotR_loop₂ hal hfr hrt hent hck hB hfu n
    rw [knotR_eq, knotR_eq]
    refine limR_resp hal hfr fun s h1 h2 h3 h4 => ?_
    simp only [extR]
    cases hq : t.find? (fun q => q.1 == s) with
    | none =>
      rw [tabRL_none _ (by rw [find_fueled, find_loopT, hq]; rfl), tabRL_none _ (by rw [find_fueled, hq]; rfl)]
      exact hrt s
    | some q =>
      have hmem := List.mem_of_find?_eq_some hq
      have hqs : q.1 = s := by simpa using List.find?_some hq
      have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
        decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
      have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
      rw [tabRL_some (q := (q.1, g, loopFn q.2)) _ (by rw [find_fueled, find_loopT, hq]; rfl), tabRL_some _ hf]
      dsimp only
      refine hent.resp s _ _ (loop_resp (lev := n * (g + 1)) (O := fun L => knotR al fr rt' ent T fi (fueled fu t) L)
        (fu := fu) hq2.2 (fun L hL => ih L hL) (fun hsk L _ a m => ?_) (by omega) ?_ ?_)
      · have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
        have hap : s ≠ sym "pg_apply_1" := by
          intro he
          rw [← hs] at he
          exact hsk (by rw [sym_inj he]; simp [loopSkip])
        show knotR al fr rt' ent T fi (fueled fu t) (L + 1) (sym q.2.name) a m = _
        rw [hs, knotRL_ext (L + 1) h1 h2 h3 h4]
        show tabR T rt' ent (fueled fu t) (knotR al fr rt' ent T fi (fueled fu t) L) s a m = _
        rw [tabRL_some _ hf, hent.other s _ hap]
      · have := hB q hmem; omega
      · have := hB q hmem; omega

/-- `knotG_loop` for the knot over a runtime. -/
theorem knotR_loop (hal : Resp al al) (hfr : Resp fr fr) (hrt : ∀ s, Resp (rt s) (rt s)) (hent : EntOK ent)
    {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) {g fu B : Nat}
    (hB : ∀ q ∈ t, q.2.blocks.length + 1 ≤ B) (hfu : g + B ≤ fu) (n N : Nat) (hN : n * (g + 1) ≤ N) :
    RespO (knotR al fr rt ent T fi (fueled g (loopT true t)) n) (knotR al fr rt ent T fi (fueled fu t) N) :=
  knotR_loop₂ hal hfr hrt hent hck hB hfu n N hN

/-- The same without loops: the knots over two runtimes that are related. -/
theorem knotR_same₂ {rt' : CallOracle} (hal : Resp al al) (hfr : Resp fr fr) (hrt : RespO rt rt') (hent : EntOK ent)
    (t : List (ByteArray × MFunc)) (g : Nat) :
    ∀ n, RespO (knotR al fr rt ent T fi (fueled g t) n) (knotR al fr rt' ent T fi (fueled g t) n)
  | 0 => by
    rw [knotR_eq, knotR_eq]
    exact limR_resp hal hfr fun s _ _ _ _ => resp_fail _
  | n + 1 => by
    have ih := knotR_same₂ hal hfr hrt hent t g n
    rw [knotR_eq, knotR_eq]
    refine limR_resp hal hfr fun s _ _ _ _ => ?_
    simp only [extR]
    cases hq : (fueled g t).find? (fun q => q.1 == s) with
    | none => rw [tabRL_none _ hq, tabRL_none _ hq]; exact hrt s
    | some q =>
      rw [tabRL_some _ hq, tabRL_some _ hq]
      exact hent.resp s _ _ (runFunc_same ih (Nat.le_refl _) q.2.2)

/-- **The knot over the table with the flag `lp`** refines the knot with calls, for runtimes that are related. -/
theorem knotR_loopIf {rt' : CallOracle} (hal : Resp al al) (hfr : Resp fr fr) (hrt : RespO rt rt') (hent : EntOK ent)
    {lp : Bool} {t : List (ByteArray × MFunc)} (hck : loopOKT lp t = true) (g n : Nat) : ∃ fu N, g ≤ fu ∧
    RespO (knotR al fr rt ent T fi (fueled g (loopT lp t)) n) (knotR al fr rt' ent T fi (fueled fu t) N) := by
  cases lp with
  | false => rw [loopT_false]; exact ⟨g, n, Nat.le_refl _, knotR_same₂ hal hfr hrt hent t g n⟩
  | true =>
    exact ⟨g + maxBlocks t, _, Nat.le_add_right _ _,
      knotR_loop₂ hal hfr hrt hent hck le_maxBlocks (Nat.le_refl _) n _ (Nat.le_refl _)⟩
end

/-! ## The worlds -/

section
variable [NumB]

theorem wFree_resp : Resp wFree wFree := by
  intro φ hφ a m₁ m₂ h
  unfold wFree
  split
  · exact pgFreeModel_resp φ hφ a m₁ m₂ h
  · split
    · exact pgFreeModel_resp φ hφ a m₁ m₂ h
    · exact .ub

theorem gapAppN_resp (c : Nat) {g₁ g₂ : AllocFn} (hg : Resp g₁ g₂) : Resp (gapAppN c g₁) (gapAppN c g₂) := by
  intro φ hφ a m₁ m₂ h
  unfold gapAppN
  split
  · exact gapApp_resp c hg φ hφ a m₁ m₂ h
  · exact .ub

theorem entOK_gapN (c : Nat) : EntOK (wEnt (some c)) := by
  refine ⟨fun s g₁ g₂ h => ?_, fun s g h => by simp only [wEnt, ite_eq_right h]⟩
  unfold wEnt
  dsimp only
  split
  · exact gapAppN_resp c h
  · exact h

/-- **The worlds' runs with loops refine those with calls.** -/
theorem knotWR_loop {fi : Nat} {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) (g n : Nat) (w : W) :
    RespO (knotWR mRt T fi (fueled g (loopT true t)) n w)
      (knotWR mRt T fi (fueled (g + maxBlocks t) t) (n * (g + 1)) w) := by
  cases w with
  | none =>
    exact knotR_loop pgAlloc_resp wFree_resp (mRt_resp none) entOK_id hck le_maxBlocks (Nat.le_refl _) n _
      (Nat.le_refl _)
  | some c =>
    exact knotR_loop (padAlloc_resp c gapQ) wFree_resp (mRt_resp (some c)) (entOK_gapN c) hck le_maxBlocks
      (Nat.le_refl _) n _ (Nat.le_refl _)
end

section
attribute [local instance] alStart cntMode

/-- `MR.cNum` in the mode with aligned number objects. -/
theorem MR.cNumAl (h : MR φ m₁ m₂) {e : CEnt} {n : Nat} (hc : CNum m₂ e n) : CNum m₁ e n := by
  have sep : ∀ {k a s : Nat}, (∀ (j : Nat) (o : MemoryObject), m₂.objects[j]? = some o → j ≠ k → 0 < o.size →
      o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat) →
      ∀ (j : Nat) (o : MemoryObject), m₁.objects[j]? = some o → j ≠ k → 0 < o.size →
        o.base.toNat + o.size ≤ a ∨ a + s ≤ o.base.toNat := by
    intro k a s hs j o ho hj hp
    obtain ⟨o', h1, e1, e2, -⟩ := h.get ho
    have := hs j o' h1 hj (by rw [e2]; exact hp)
    rwa [e1, e2] at this
  refine ⟨hc.even, hc.ne0, hc.size, h.objAt hc.obj, ?_, h.bytesVal hc.count, h.bytesVal hc.tag, h.bytesVal hc.mid,
    sep hc.excl, ?_, fun hs => ?_⟩
  · intro j o ho hb hf hl hp
    obtain ⟨o', h1, e1, e2, e3, e4⟩ := h.get ho
    exact hc.uniq j o' h1 (by rw [e1]; exact hb) (by rw [e4 hl, hf]; rfl) (by rw [e3]; exact hl)
      (by rw [e2]; exact hp)
  · obtain ⟨j, b, s, d, l, h1, h2, h3, h4, h5, h6, h7⟩ := hc.arr
    exact ⟨j, b, s, d, l, h1, h2, h.objAt h3, h.bytesVal h4, h.bytesVal h5, h6, sep h7⟩
  · obtain ⟨j, b, s, h1, h2, h3, h4⟩ := hc.start hs
    exact ⟨j, b, s, h1, h.objAt h2, h.bytesVal h3, h4⟩

/-- A live object without frame in the first memory is one in the second. -/
theorem MR.live₂ (h : MR φ m₁ m₂) {i : Nat} {o : MemoryObject} (hi : m₁.objects[i]? = some o) (hf : o.frame = none)
    (hl : o.live = true) : ∃ o' : MemoryObject, m₂.objects[i]? = some o' ∧ o'.frame = none ∧ o'.live = true := by
  obtain ⟨o', h1, -, -, e3, e4⟩ := h.get hi
  exact ⟨o', h1, by rw [e4 hl, hf]; rfl, by rw [e3]; exact hl⟩

theorem MR.runFreed {b k : Nat} {r₁ r₂ : MemoryState × Array RuntimeValue} (h : MR φ r₁.1 r₂.1) (hv : r₁.2 = r₂.2)
    (hr : RunFreed b k r₂) : RunFreed b k r₁ := by
  obtain ⟨p, h1, h2, h3, h4, h5⟩ := hr
  refine ⟨p, h1, hv.trans h2, h.heapInv h3, h.natObj h4, ?_⟩
  rcases h5 with ⟨h5, h6, h7⟩ | ⟨h5, e, h6, h7, h8⟩
  · refine .inl ⟨h5, h6, fun i o ho hi hf => ?_⟩
    cases hl : o.live with
    | false => rfl
    | true =>
      obtain ⟨o', a1, a2, a3⟩ := h.live₂ ho hf hl
      rw [h7 i o' a1 hi a2] at a3; cases a3
  · refine .inr ⟨h5, e, h6, h.cNumAl h7, fun i o ho hi hf hl => ?_⟩
    obtain ⟨o', a1, a2, a3⟩ := h.live₂ ho hf hl
    exact h8 i o' a1 hi a2 a3
end

/-- **`WorldsEndJ` goes from calls to loops.** -/
theorem worldsEnd_loop {lp : Bool} {j : Nat} {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState} {k : Nat}
    (hck : loopOKT lp t = true) (h : WorldsEndJ T j t f m k) : WorldsEndJ T j (loopT lp t) f m k := by
  cases lp with
  | false => rw [loopT_false]; exact h
  | true =>
    intro fi fuel n w
    have hnl : NLA (startW m w) := by
      cases w <;> exact fun o ho _ _ _ => modelMem_dead ho
    have h0 := h fi (fuel + maxBlocks t) (n * (fuel + j + 1)) w
    rw [show fuel + maxBlocks t + j = fuel + j + maxBlocks t by omega] at h0
    letI : NumB := numB m.objects.size
    rcases knotWR_loop (T := T) (fi := fi) hck (fuel + j) n w f id (fun _ _ h => h) #[] _ _ (MR.start hnl) with
      ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
    · exact .inl ⟨e, he⟩
    · rw [he] at h0; rcases h0 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    · rw [h2] at h0
      rcases h0 with ⟨_, h⟩ | ⟨_, h, h5, h6⟩
      · cases h
      cases h
      refine .inr ⟨r₁, h1, h4.mr.runFreed h3 h5, fun i o ho hi hf => ?_⟩
      cases hl : o.live with
      | false => rfl
      | true =>
        obtain ⟨o', a1, a2, a3⟩ := h4.mr.live₂ ho hf hl
        rw [h6 i o' a1 hi a2] at a3; cases a3

end PureVeir.Proof.Loop
