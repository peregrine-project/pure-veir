module

public import PureVeir.Proof.Arena.FrontBig
public import PureVeir.Proof.Loop.Front
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The end theorem with results of any size for any table

`rcFrontB_big_of` (`Arena/FrontBig.lean`) for a table `t` of functions, whatever emitter made it: borrowing or reuse, with
self tail calls or with loops. `big_end`: the premises on the table are computed checks (`BigChk`), the shapes of the parsed
module, and `WorldsEndJ` (every world of the model fails or ends with the counted result and nothing else).

`big_end_or`: the same without the premise that the model's run returns, with a third alternative: the model's run, which
never uses an address again, fails at every fuel and level.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.RcLink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.Loop (tableLT tableLA)

/-- The table `t` with the inline paths and `natTag`, by the flags. -/
def tableFin (alc on : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  tagT on (t.map fun q => (q.1, alcFn alc (inlineDec q.2)))

/-- **The computed checks of the table** `t` with the companions `C` and the main function `f`: the checks of the arena with
    number objects, of the inline paths, of the types and of the flag. -/
structure BigChk (alc on : Bool) (C : List ByteArray) (t : List (ByteArray × MFunc)) (f : ByteArray) : Prop where
  tab : TabOK C t
  sig : sigOf (rtTabR t) f = some ([], .ptr)
  comp : f ∉ C
  name : f ≠ sym "pg_inc" ∧ f ≠ sym "pg_dec" ∧ f ≠ sym "pg_free" ∧ f ≠ sym "pg_alloc"
  inl : ∀ q ∈ t, inlOK q.2 = true
  alcOK : alc = true → ∀ q ∈ t, allocInlOK (inlineDec q.2) = true
  big : ∀ q ∈ t, q.1 ≠ sym "pg_free_big"
  typed : typedRC (fueled 0 (tableFin alc on t)) = true
  tag : tagOKT on (t.map fun q => (q.1, alcFn alc (inlineDec q.2))) = true

/-- `WorldsEnd` at the fuels from `j` on. -/
def WorldsEndJ (T : MTy → TypeAttr) (j : Nat) (t : List (ByteArray × MFunc)) (f : ByteArray) (m : MemoryState) (k : Nat) : Prop :=
  ∀ fi fuel n w, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled (fuel + j) t) n w f #[] (startW m w)) fun r =>
    @RunFreed alStart m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
      i < m.objects.size → o.frame = none → o.live = false

/-- The run of the model without reuse of addresses returns at some depth and fuel. -/
def ModelReturns (T : MTy → TypeAttr) (j : Nat) (t : List (ByteArray × MFunc)) (f : ByteArray) (m : MemoryState) : Prop :=
  ∃ fi fuel n r, @knotWR (numB m.objects.size) mRt T fi (fueled (fuel + j) t) n none f #[] (startW m none) = .ok r

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {C : List ByteArray}
  {t : List (ByteArray × MFunc)} {f : ByteArray} {j k lo hi : Nat} {m : MemoryState}

/-- `okOrFail_of_modelR` at the fuels from `j` on. -/
theorem okOrFail_of_modelJ [NumB] {rt : CallOracle} {rtW : W → CallOracle} {s : ByteArray} {a : Array RuntimeValue}
    {m₀ : MemoryState} {Q : MemoryState × Array RuntimeValue → Prop} (j : Nat)
    (h : ∀ fi f n, (∀ e, knotWR rtW T fi (fueled (f + j) t) n none s a m₀ ≠ .fail e) →
      OkOrFail (knotAR rt T fi (fueled (f + j) t) n s a m) Q)
    (hm : ∃ fi f n r, knotWR rtW T fi (fueled (f + j) t) n none s a m₀ = .ok r) (fi f n : Nat) :
    OkOrFail (knotAR rt T fi (fueled (f + j) t) n s a m) Q := by
  obtain ⟨fi₁, f₁, n₁, r, hr⟩ := hm
  have h1 : knotWR rtW T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) none s a m₀ = .ok r :=
    (knotR_mono (al := wAl none) (fr := wFree) (rt := rtW none) (T := T) (t := t) (Nat.le_max_right fi fi₁)
      (show f₁ + j ≤ max f f₁ + j by omega) (Nat.le_max_right n n₁) s a m₀).ok_of hr
  have h2 := h (max fi fi₁) (max f f₁) (max n n₁) fun e he => by rw [h1] at he; cases he
  rcases knotR_mono (al := raAlloc T slowFail) (fr := raFree T) (rt := rt) (T := T) (t := t)
    (Nat.le_max_left fi fi₁) (show f + j ≤ max f f₁ + j by omega) (Nat.le_max_left n n₁) s a m with h3 | h3
  · exact .inl ⟨none, h3⟩
  · have h4 : knotAR rt T fi (fueled (f + j) t) n s a m =
      knotAR rt T (max fi fi₁) (fueled (max f f₁ + j) t) (max n n₁) s a m := h3
    rw [h4]; exact h2

/-- **One level**, for any table. -/
theorem big_level (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hc : BigChk alc on C t f)
    (hsh : ∀ fuel, PureVeir.Proof.RcBlink.RcShapedN M T (fueled fuel (tableFin alc on t))) (hlh : lo < hi)
    (hst : ArStart lo hi m) (hw : WorldsEndJ T j t f m k) (hm : ModelReturns T j t f m) (F fi fuel n : Nat) :
    OkOrFail (knotAR (numRt M T F) T fi (fueled (fuel + j) (tableFin alc on t)) n f #[] m)
      fun r => interpretSym M f #[] m = .ok r ∧ RunArenaN lo hi m k r := by
  have hTy : TyOK T := ⟨hT.ptr, fun w _ => hT.int w⟩
  have hnl := PureVeir.Proof.RcMain.Live.Bor.ArStart.nla hst
  have hr : OracleNLA (numRt M T F) := numRt_nla F
  obtain ⟨n1, n2, n3, n4⟩ := hc.name
  have hbig : NoBig (fueled (fuel + j) t) := by
    intro q hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hc.big q' hq'
  have h0 : OkOrFail (knotAR (numRt M T F) T fi (fueled (fuel + j) t) n f #[] m) (RunArenaN lo hi m k) :=
    letI : NumB := numB m.objects.size
    okOrFail_of_modelJ (rtW := mRt) j (fun fi f n hnf => run_arenaN hTy hc.tab hc.sig hc.comp n4 n3
      (moduleCnt_spec hT hK F) (freeRun_cnt (PureVeir.Proof.Mpn.checkedRun_ok T) hT.ptr F _) hlh hst hnf
      (hw fi f n)) hm fi fuel n
  have hD : ∀ q ∈ fueled (fuel + j) t, inlOK q.2.2 = true := fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact hc.inl q' hq'
  have hf : OkOrFail (knotAR (numRt M T F) T fi (fueled (fuel + j) (tableFin alc on t)) n f #[] m)
      (RunArenaN lo hi m k) := by
    refine knotAR_tag_okOrFail hc.tag ?_
    cases alc with
    | true =>
      have e1 : (t.map fun q => (q.1, alcFn true (inlineDec q.2))) = inlAT t := by simp [inlAT, alcFn]
      rw [e1, ← inlFnsA_fueled]
      refine knotAR_okOrFail hr hD (fun q hq => ?_) hbig hnl h0
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact hc.alcOK rfl q' hq'
    | false =>
      have e1 : (t.map fun q => (q.1, alcFn false (inlineDec q.2))) = inlT t := by simp [inlT, alcFn]
      rw [e1, ← inlFnsD_fueled]
      exact knotAR_okOrFailD hr hD hbig hnl h0
  have hty' : typedRC (fueled (fuel + j) (tableFin alc on t)) = true := by
    rw [typedRC_fueled]; exact hc.typed
  have hs : sgRt f = none := by simp [sgRt, n1, n2, n3, n4]
  have hbel := numRt_below hT hN hR F
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · obtain ⟨t', ht⟩ := knotAR_nullary hbel hty' hs hr
    exact .inr ⟨r, hr, (PureVeir.Proof.RcBlink.nlaO_interp (knotAR_below hT hM hbel (numRt_nla F) hty' (hsh _) n).1 ht (a := #[])
      trivial hnl hr).1, hq⟩

/-- **The end theorem for any table.** -/
theorem big_end (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hc : BigChk alc on C t f)
    (hsh : ∀ fuel, PureVeir.Proof.RcBlink.RcShapedN M T (fueled fuel (tableFin alc on t))) (hlh : lo < hi)
    (hst : ArStart lo hi m) (hw : WorldsEndJ T j t f m k) (hm : ModelReturns T j t f m) :
    (∃ r, interpretSym M f #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled (fuel + j) (tableFin alc on t)) n f #[] m = .fail op := by
  have hl := big_level hT hM hN hR hK hc hsh hlh hst hw hm
  by_cases hex : ∃ r, interpretSym M f #[] m = .ok r ∧ RunArenaN lo hi m k r
  · exact .inl hex
  · refine .inr fun F fi fuel n => ?_
    rcases hl F fi fuel n with hf | ⟨a, -, ha⟩
    · exact hf
    · exact absurd ⟨a, ha⟩ hex

/-- **The end theorem without the premise on the model's run**: a third alternative says that this run fails at every depth
    and fuel. -/
theorem big_end_or (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hc : BigChk alc on C t f)
    (hsh : ∀ fuel, PureVeir.Proof.RcBlink.RcShapedN M T (fueled fuel (tableFin alc on t))) (hlh : lo < hi)
    (hst : ArStart lo hi m) (hw : WorldsEndJ T j t f m k) :
    (∃ r, interpretSym M f #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled (fuel + j) (tableFin alc on t)) n f #[] m = .fail op) ∨
    ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi (fueled (fuel + j) t) n none f #[] (startW m none) =
      .fail op := by
  by_cases hm : ModelReturns T j t f m
  · exact (big_end hT hM hN hR hK hc hsh hlh hst hw hm).imp_right .inl
  · refine .inr (.inr fun fi fuel n => ?_)
    rcases hw fi fuel n none with h | ⟨r, h, -⟩
    · exact h
    · exact absurd ⟨fi, fuel, n, r, h⟩ hm

end PureVeir.Proof.Arena
