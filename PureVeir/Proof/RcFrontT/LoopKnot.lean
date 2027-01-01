module

public import PureVeir.Proof.RcFrontT.LoopSim
public import PureVeir.Proof.RcFrontT.Run
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The run with loops returns

`knot_con`: what the knot of the model returns over a table with calls, at some depth and fuel, the limit of the knot over
the table with loops returns, up to the frame numbers. So `modelReturns_loop`: `ModelReturns` goes from the table with
calls to the table with loops, and `modelReturnsB_lp`: the premise `hm` of `rcFrontB_big` for both values of `lp`.
-/

@[expose] public section

namespace PureVeir.Proof.Loop.Conv

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.Ren
open PureVeir.Proof.RcRet.Bor (limK limK_dec limK_inc limK_free limK_alloc limK_rt limK_tab limK_ok chK)

variable {T : MTy → TypeAttr}

theorem Con.left {α β : Type} {R : α → β → Prop} {x x' : Interp α} {y : Interp β} (h : Con R x y)
    (hx : ∀ a, x = .ok a → x' = .ok a) : Con R x' y := fun b hb => by
  obtain ⟨a, h1, h2⟩ := h b hb; exact ⟨a, hx a h1, h2⟩

/-- **The limit over the table with loops returns when the knot over the table with calls returns.** -/
theorem knot_con [NumB] {t : List (ByteArray × MFunc)} (hck : loopOKT true t = true) (fi fu : Nat) :
    ∀ N, RespC (limK (mRt none) T (loopT true t))
      (knotR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  have hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
      RespF (limK (mRt none) T (loopT true t) s)
        (extR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N s) := by
    intro s h1 h2 h3 h4
    cases N with
    | zero => exact fun _ _ _ _ _ _ => .fail
    | succ M =>
      simp only [extR]
      cases hq : t.find? (fun q => q.1 == s) with
      | none =>
        rw [tabRL_none _ (by rw [find_fueled, hq]; rfl),
          limK_rt h2 h1 h3 h4 fun N => by rw [find_fueled, find_loopT, hq]; rfl]
        exact mRt_con none s
      | some q =>
        have hmem := List.mem_of_find?_eq_some hq
        have hqs : q.1 = s := by simpa using List.find?_some hq
        have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
          decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
        have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
        have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
        rw [tabRL_some _ hf]
        dsimp only
        have key := loop_con (T := T) (O := fun L => knotR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) L)
          (fu := fu) hq2.2 (L := M) (fun K hK => ih K (by omega))
          (fun _ L a m => by
            rw [hs, knotRL_ext (L + 1) h1 h2 h3 h4]
            simp only [extR]
            rw [tabRL_some _ hf])
          (fun _ a m => by
            rw [hs, knotRL_ext 0 h1 h2 h3 h4]; rfl) fu
        intro φ hφ a m₁ m₂ h
        refine (key φ hφ a m₁ m₂ h).left fun r hr => ?_
        exact limK_tab h2 h1 h3 h4 (fun N => by rw [find_fueled, find_loopT, hq, ← hqs]; rfl) hr
  rw [knotR_eq]
  have hk : ∀ k, RespC (limK (mRt none) T (loopT true t))
      (chainF (rcGR pgAlloc wFree T fi (extR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N)) k) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ _ _ _ => .fail
    | succ k ihk =>
      intro s φ hφ a m₁ m₂ h
      show Con _ _ (rcGR pgAlloc wFree T fi (extR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N)
        (chainF _ k) s a m₂)
      unfold rcGR
      split
      · rename_i e; subst e
        exact (runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r hr => limK_dec hr
      split
      · rename_i e; subst e
        exact (runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r hr => limK_inc hr
      split
      · rename_i e; subst e
        rw [limK_free]; exact wFree_con φ hφ a m₁ m₂ h
      split
      · rename_i e; subst e
        rw [limK_alloc]; exact pgAlloc_con φ hφ a m₁ m₂ h
      · rename_i h1 h2 h3 h4
        exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcGR pgAlloc wFree T fi
      (extR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N)) k s a m₂ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcGR pgAlloc wFree T fi
        (extR pgAlloc wFree (mRt none) (fun _ g => g) T fi (fueled fu t) N)) s a m₂ = .fail none := by
      unfold limF; rw [dite_eq_right hex]
    rw [e]; exact .fail

/-- **`ModelReturns` goes from calls to loops.** -/
theorem modelReturns_loop {lp : Bool} {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState}
    (hck : loopOKT lp t = true) (h : ModelReturns T 0 t f m) : ModelReturns T 0 (loopT lp t) f m := by
  cases lp with
  | false => rw [loopT_false]; exact h
  | true =>
    obtain ⟨fi, fuel, n, r, hr⟩ := h
    have hnl : NLA (startW m none) := fun o ho _ _ _ => modelMem_dead ho
    letI : NumB := numB m.objects.size
    obtain ⟨r', h1, -⟩ := knot_con (T := T) hck fi fuel n f id (fun _ _ h => h) #[] _ _ (MR.start hnl) r hr
    obtain ⟨N, hN⟩ := limK_ok h1
    exact ⟨N, N, N, r', hN⟩

end PureVeir.Proof.Loop.Conv

namespace PureVeir.Proof.RcRet.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.Arena (ArStart ModelReturns)
open PureVeir.Proof.RcFront (runCost)
open PureVeir.Proof.RcBlink PureVeir.Proof.Loop

variable {T : MTy → TypeAttr} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- **The premise `hm` of `rcFrontB_big`**, for a module with calls (`lp = false`) or with loops (`lp = true`). -/
theorem modelReturnsB_lp {lp : Bool} (hT : TOK T) (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    (hL : loopChk lp (tableGB e root ds projB) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) {A : Nat} (hneed : runNeed e root ds = some A)
    (hroom : m.nextBase + A ≤ 2 ^ 62) :
    ModelReturns T 0 (loopT lp (tableGB e root ds projB)) (sym (mangle (nameStr root))) m :=
  Loop.Conv.modelReturns_loop (loopChk_sound hL).1 (modelReturnsB hT h hC hG hrun hcost hst hneed hroom)

end PureVeir.Proof.RcRet.Bor
