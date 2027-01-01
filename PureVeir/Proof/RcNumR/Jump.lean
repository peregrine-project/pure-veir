module

public import PureVeir.Proof.RcNumR.Limit
public import PureVeir.Proof.RcNumR.Inline
public import PureVeir.Proof.RcFrontT.LoopKnot
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# From the ideal runtime and calls to the module's functions

`final_con`: what the plain knot over the ideal runtime below `B` returns with the emitter's functions, the limit of the plain
knot over the module's runtime returns with the functions of the module: self tail calls as jumps, the inline path of
`pg_dec`, and the `Nat` functions on tagged words. The results are equal up to the frame numbers. One induction over the depth
of the knot serves the four changes.

`final_returns`: so some level of the module's knot returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Lean Lean.Compiler.LCNF
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof
open PureVeir.Proof.Arena (rcGR rcGR_mono extR tabR knotR knotR_fix knotR_mono knotR_eq rtN IsRt numRt numRt_nla find_fueled)
open PureVeir.Proof.Ren (limF limF_eq chainF)
open PureVeir.Proof.RcMain (fueled)
open PureVeir.Proof.RcMain.Free (decFnNLit)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.RcEval (EvalKernels)
open PureVeir.Proof.Loop
open PureVeir.Proof.Loop.Conv
open PureVeir.Proof.RcTag (tagT tagOKT tagOK inlT)
open PureVeir.Proof.RcRet.Bor (sne)

variable {T : MTy → TypeAttr}

section
variable {rt : Nat → CallOracle} {t : List (ByteArray × MFunc)}

theorem chP_dec (N : Nat) : chP rt T t N (sym "pg_dec") = runFuncCFG T (chP rt T t N) (N + 6) decFnNLit := by
  funext a m
  rw [chP_fix]
  simp only [rcGR, ite_true]; rfl

theorem limP_decFast (hr : MonoC rt) : DecFast T (limP rt T t (sym "pg_dec")) := by
  have h : ∀ N, DecFast T (chP rt T t N (sym "pg_dec")) := fun N => by rw [chP_dec]; exact decFast_N N
  have hc : MonoC (chP rt T t) := chP_mono hr
  exact ⟨fun m => limC_const hc fun N => (h (N + 1)).ptr m, fun a m h1 => limC_const hc fun N => (h (N + 1)).box a m h1,
    fun a m o h1 h2 => limC_const hc fun N => (h (N + 1)).ub a m o h1 h2,
    fun a m h1 h2 => limC_const hc fun N => (h (N + 1)).poison a m h1 h2,
    fun a m h1 h2 => limC_const hc fun N => (h (N + 1)).zero a m h1 h2,
    fun a m bv h1 h2 h3 h4 => limC_const hc fun N => (h (N + 1)).decr a m bv h1 h2 h3 h4⟩

theorem limP_ok (hr : MonoC rt) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : limP rt T t s a m = .ok r) (k : Nat) : ∃ N, chP rt T t (N + k) s a m = .ok r := by
  obtain ⟨N, hN⟩ := limC_ok (chP_mono hr) h
  exact ⟨N, (chP_mono hr (Nat.le_add_right N k) s a m).ok_of hN⟩

theorem limP_decBad (hr : MonoC rt) : DecBad T (limP rt T t (sym "pg_dec")) := by
  have h : ∀ N, DecBad T (chP rt T t N (sym "pg_dec")) := fun N => by rw [chP_dec]; exact decBad_N N
  refine ⟨fun v m r h1 h2 => ?_, fun a m r h1 h3 h2 => ?_⟩
  · obtain ⟨N, hN⟩ := limP_ok hr h2 0; exact (h _).nonptr v m r h1 hN
  · obtain ⟨N, hN⟩ := limP_ok hr h2 0; exact (h _).load a m r h1 h3 hN

theorem limP_nla (hr : MonoC rt) (hn : ∀ N, OracleNLA (rt N)) : OracleNLA (limP rt T t) := fun s a m r h hm => by
  obtain ⟨N, hN⟩ := limP_ok hr h 0; exact knotP_nla (hn _) _ _ s a m r hN hm
end

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx}

theorem numRt_mono : MonoC (numRt M T) := fun h s a m => by
  unfold numRt rtN
  split
  · exact cntRuntime_fle _ h s a m
  · exact .inr rfl

/-- **The oracle of the module's run**: the limit of the plain knot over the module's number runtime. -/
noncomputable def limM (M : ModuleEnv vctx) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) : CallOracle :=
  limP (numRt M T) T t

theorem find_tableLT (on lp : Bool) (t : List (ByteArray × MFunc)) (s : ByteArray) :
    (tableLT false on lp t).find? (fun q => q.1 == s) =
      (t.find? fun q => q.1 == s).map fun q => (q.1, RcTag.tagFn on (inlineDec (loopFnIf lp q.2))) := by
  unfold tableLT tableLA tagT loopT
  rw [List.find?_map, List.find?_map, List.find?_map]
  simp only [Function.comp_def, Option.map_map]
  rfl

/-- **The module's knot returns when the knot over the ideal runtime and calls returns.** -/
theorem final_con (hT : TOK T) {B : Nat} (hK : EvalKernels M B) {on lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true) (hO : rcOutL false on lp t = true) (F fi fu : Nat) :
    ∀ N, RespC (limM M T (tableLT false on lp t)) (knotP (idealB T B F) T fi (fueled fu t) N) := by
  have hr : MonoC (numRt M T) := numRt_mono
  have hnl : OracleNLA (limM M T (tableLT false on lp t)) := limP_nla hr numRt_nla
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, -⟩, -⟩, -⟩, htag⟩ := hO
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
  have hE : ∀ s, s ≠ sym "pg_dec" → s ≠ sym "pg_inc" → s ≠ sym "pg_free" → s ≠ sym "pg_alloc" →
      RespF (limM M T (tableLT false on lp t) s)
        (extR pgAlloc pgFreeModel (idealB T B F) (fun _ g => g) T fi (fueled fu t) N s) := by
    intro s h1 h2 h3 h4
    cases N with
    | zero => exact fun _ _ _ _ _ _ => .fail
    | succ L =>
      simp only [extR]
      cases hq : t.find? (fun q => q.1 == s) with
      | none =>
        rw [tabRL_none _ (by rw [find_fueled, hq]; rfl)]
        intro φ hφ a m₁ m₂ h
        refine (numRt_con hT hK F s φ hφ a m₁ m₂ h).left fun r hr1 => ?_
        unfold limM
        rw [limP_rt hr h2 h1 h3 h4 fun N => by rw [find_fueled, find_tableLT, hq]; rfl]
        exact limC_of_ok hr hr1
      | some q =>
        have hmem := List.mem_of_find?_eq_some hq
        have hqs : q.1 = s := by simpa using List.find?_some hq
        have hf : (fueled fu t).find? (fun q => q.1 == s) = some (q.1, fu, q.2) := by rw [find_fueled, hq]; rfl
        rw [tabRL_some _ hf]
        dsimp only
        have key : RespF (RcRet.runFuncCFG T (limM M T (tableLT false on lp t)) 0 (loopFnIf lp q.2))
            (runFuncCFG T (knotP (idealB T B F) T fi (fueled fu t) L) fu q.2) := by
          cases lp with
          | false => exact Conv.runFunc_same (ih L (by omega)) fu q.2
          | true =>
            have hq2 := List.all_eq_true.1 (by simpa [loopOKT] using hck : (t.all fun q =>
              decide (q.1 = sym q.2.name) && loopOK q.2) = true) q hmem
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hq2
            have hs : sym q.2.name = s := by rw [← hq2.1, hqs]
            exact loop_con (T := T) (O := fun L => knotP (idealB T B F) T fi (fueled fu t) L)
              (fu := fu) hq2.2 (L := L) (fun K hK => ih K (by omega))
              (fun _ L a m => by
                show knotR _ _ _ _ _ _ _ _ _ _ _ = _
                rw [hs, knotRL_ext (L + 1) h1 h2 h3 h4]
                simp only [extR]
                rw [tabRL_some _ hf]; rfl)
              (fun _ a m => by
                show knotR _ _ _ _ _ _ _ _ _ _ _ = _
                rw [hs, knotRL_ext 0 h1 h2 h3 h4]; rfl) fu
        intro φ hφ a m₁ m₂ h
        refine (key φ hφ a m₁ m₂ h).left fun r hr1 => ?_
        have hml : (q.1, loopFnIf lp q.2) ∈ loopT lp t := List.mem_map.2 ⟨q, hmem, rfl⟩
        obtain ⟨F1, e1⟩ := RcRet.runFuncCFG_lim hr1
        obtain ⟨F2, e2⟩ := inlineDec_ret (List.all_eq_true.1 hinl _ hml) (limP_decFast hr) (limP_decBad hr) hnl h.nla e1
        have e3 := RcTag.tagFn_ret (on := on) (fun ho => by
          subst ho
          exact List.all_eq_true.1 (show ((tableLA false lp t).all fun q => tagOK q.2) = true from htag) _
            (List.mem_map.2 ⟨_, hml, rfl⟩)) e2
        exact limP_tab hr h2 h1 h3 h4 (fun N => by rw [find_fueled, find_tableLT, hq, ← hqs]; rfl)
          (RcRet.runFuncCFG_of _ e3)
  show RespC _ (knotR _ _ _ _ _ _ _ _)
  rw [knotR_eq]
  have hk : ∀ k, RespC (limM M T (tableLT false on lp t))
      (chainF (rcGR pgAlloc pgFreeModel T fi
        (extR pgAlloc pgFreeModel (idealB T B F) (fun _ g => g) T fi (fueled fu t) N)) k) := by
    intro k
    induction k with
    | zero => exact fun _ _ _ _ _ _ _ => .fail
    | succ k ihk =>
      intro s φ hφ a m₁ m₂ h
      show Con _ _ (rcGR pgAlloc pgFreeModel T fi
        (extR pgAlloc pgFreeModel (idealB T B F) (fun _ g => g) T fi (fueled fu t) N) (chainF _ k) s a m₂)
      unfold rcGR
      split
      · rename_i e; subst e
        exact (Conv.runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r h1 => limP_dec hr h1
      split
      · rename_i e; subst e
        exact (Conv.runFunc_same ihk _ _ φ hφ a m₁ m₂ h).left fun r h1 => limP_inc hr h1
      split
      · rename_i e; subst e
        exact (pgFree_con φ hφ a m₁ m₂ h).left fun r h1 => by unfold limM; rw [limP_free hr]; exact h1
      split
      · rename_i e; subst e
        exact (pgAlloc_con φ hφ a m₁ m₂ h).left fun r h1 => by unfold limM; rw [limP_alloc hr]; exact h1
      · rename_i h1 h2 h3 h4
        exact hE s h1 h2 h3 h4 φ hφ a m₁ m₂ h
  intro s φ hφ a m₁ m₂ h
  by_cases hex : ∃ k, chainF (rcGR pgAlloc pgFreeModel T fi
      (extR pgAlloc pgFreeModel (idealB T B F) (fun _ g => g) T fi (fueled fu t) N)) k s a m₂ ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcGR_mono hn]; exact hk k s φ hφ a m₁ m₂ h
  · have e : limF (rcGR pgAlloc pgFreeModel T fi
        (extR pgAlloc pgFreeModel (idealB T B F) (fun _ g => g) T fi (fueled fu t) N)) s a m₂ = .fail none := by
      unfold limF; rw [dite_eq_right hex]
    rw [e]; exact .fail

/-- **(S2, S3, S4) If the emitter's functions return over the ideal runtime below `B`, the module's functions return** at some
    fuel and depth. -/
theorem final_returns (hT : TOK T) {B : Nat} (hK : EvalKernels M B) {on lp : Bool} {t : List (ByteArray × MFunc)}
    (hck : loopOKT lp t = true) (hO : rcOutL false on lp t = true) {f : ByteArray} {m : MemoryState} (hnla : NLA m)
    {r : MemoryState × Array RuntimeValue} (h : limI T B t f #[] m = .ok r) :
    ∃ F fi fuel n r, knotP (numRt M T F) T fi (fueled (fuel + 4) (tableLT false on lp t)) n f #[] m = .ok r := by
  obtain ⟨N, hN⟩ := limC_ok (chP_mono (idealB_mono B)) h
  obtain ⟨r', h1, -⟩ := final_con hT hK hck hO N N N N f id (fun _ _ h => h) #[] m m (MR.start hnla) r hN
  obtain ⟨n, hn⟩ := limP_ok numRt_mono h1 4
  exact ⟨n + 4, n + 4, n, n + 4, r', hn⟩

end PureVeir.Proof.RcNumR
