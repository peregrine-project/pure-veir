module

public import PureVeir.Proof.RcNumR.Plain
public import PureVeir.Proof.Loop.Cnt
public import PureVeir.Proof.Loop.FrontBigR
import all Veir.Interpreter.Memory

/-!
# The number functions that are linked with a module

`LinkedRt M T lp rt`: the number functions `rt` of the module `M` do what the program theorem of `RcNumR/Front.lean`
needs. The contract is `RtCnt` and `FreeBigOK`; it does not name the functions.

* `linked_numRt`: the VeIR functions of `RcNumRt` over the module's own allocator `pg_num_alloc`, `pg_num_free`, from
  `KernelRuns`.
* `linked_of_cnt`: any functions that meet the contract, for a module without jumps.
* `linked_of_resp`: any functions that meet the contract and do not see the frame numbers, with jumps.
* `modRt M T`: the functions of the module itself, whatever they are; `modRt_below`: their results are the module's.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.Arena
open PureVeir.Proof.RcMain PureVeir.Proof.RcLink PureVeir.Proof.Ren PureVeir.Proof.Loop
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.RcMain.Free (cntMode cntRep RtCnt FreeBigOK CFn2 CFnN CCmp2 cntNames natCalls_cntNames)
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt cntRuntime_nla cntKernels_runs cntKernels_arr rcLim_eqNLAF)
open PureVeir.Proof.Mpn (KernelRuns guardOracle guardExt_eq okOrFail_guard checkedRun checkedRun_ok checkRes
  checkRes_iff moduleKernels EqNLA runFuncCFG_eqNLA)
open PureVeir.Proof.Mpn.Cnt (cntStart cntRuntime rtCnt_cntRuntime cntRuntime_freeOK)

attribute [local instance] cntStart cntMode

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {rt rt' : CallOracle} {lp : Bool}

/-- **The number functions `rt` that are linked with the module `M`.**
    - `below`: their results are typed results of the module;
    - `nla`: they leave no stack object;
    - `model`: they meet the contract `RtCnt` of counted numbers and `FreeBigOK`. With jumps (`lp`) the contract is asked of
      functions `rt'` that `rt` refines up to frame numbers, because a jump leaves other frame numbers than a call.
      Without jumps `rt'` agrees with `rt` on the memories of a run. -/
structure LinkedRt (M : ModuleEnv vctx) (T : MTy → TypeAttr) (lp : Bool) (rt : CallOracle) : Prop where
  below : BelowRt M T rt
  nla : OracleNLA rt
  model : ∃ rt' : CallOracle, (RespO rt rt' ∨ lp = false ∧ EqNLA rt rt') ∧ RtCnt cntRep rt' ∧
    FreeBigOK (rt' (sym "pg_free_big"))

/-! ## The contract depends on the entry points only -/

theorem rtCnt_congr (h : ∀ n ∈ cntNames, rt' (sym n) = rt (sym n)) (hC : RtCnt cntRep rt) : RtCnt cntRep rt' := by
  have e := h
  simp only [cntNames, List.cons_append, List.forall_mem_cons] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, -⟩ := e
  refine ⟨by rw [e1]; exact hC.add, by rw [e2]; exact hC.sub, by rw [e3]; exact hC.mul, by rw [e4]; exact hC.div,
    by rw [e5]; exact hC.mod, by rw [e6]; exact hC.eq, by rw [e7]; exact hC.lt, by rw [e8]; exact hC.le,
    by rw [e9]; exact hC.word, by rw [e10]; exact hC.ovf, by rw [e11]; exact hC.shiftr, fun o => ?_,
    fun e he => by rw [h _ (natCalls_cntNames he)]; exact hC.calls e he⟩
  have ho : o.big ∈ cntNames := by cases o <;> decide
  rw [h _ ho]; exact hC.bit o

/-- The contract on the memories without live stack objects. -/
theorem rtCnt_guard (h : RtCnt cntRep rt) : RtCnt cntRep (guardOracle rt) := by
  have g : ∀ {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
      {Q : MemoryState × Array RuntimeValue → Prop}, OkOrFail (rt s a m) Q → OkOrFail (guardOracle rt s a m) Q :=
    fun h => okOrFail_guard.mpr fun _ => h
  have h2 : ∀ {s : ByteArray} {P : Nat → Nat → Prop} {op : Nat → Nat → Nat}, CFn2 cntRep (rt s) P op →
      CFn2 cntRep (guardOracle rt s) P op := fun hf m p q a b h1 h2 h3 h4 h5 h6 h7 => g (hf m p q a b h1 h2 h3 h4 h5 h6 h7)
  have hc : ∀ {s : ByteArray} {rel : Nat → Nat → Bool}, CCmp2 cntRep (rt s) rel → CCmp2 cntRep (guardOracle rt s) rel :=
    fun hf m p q a b h1 h2 h3 h4 h5 h6 h7 => g (hf m p q a b h1 h2 h3 h4 h5 h6 h7)
  exact ⟨h2 h.add, h2 h.sub, h2 h.mul, h2 h.div, h2 h.mod, hc h.eq, hc h.lt, hc h.le,
    fun m x h1 h2 => g (h.word m x h1 h2), fun m x y h1 => g (h.ovf m x y h1),
    h2 h.shiftr, fun o => h2 (h.bit o), fun e he m xs h1 h2 h3 h4 h5 => g (h.calls e he m xs h1 h2 h3 h4 h5)⟩

/-- The names of the contract are entry points of the runtime, but for the kernels, which have no function in it. -/
theorem cntNames_rt : ∀ n ∈ cntNames, n ∉ natKernels.map (·.sym) → ∃ q ∈ rtDecls, q.1 = sym n := by decide +kernel

theorem rtN_eq {s : ByteArray} (h : IsRt s) : rtN rt s = rt s := by
  funext a m; unfold rtN; rw [ite_eq_left h]

theorem isRt_big : IsRt (sym "pg_free_big") := by unfold IsRt; decide +kernel

/-- A name that is no entry point fails, which the contract allows. -/
theorem rtCnt_rtN (h : RtCnt cntRep rt) : RtCnt cntRep (rtN rt) :=
  h.of_failOr fun s _ a m => by
    unfold rtN
    split
    · exact .inr rfl
    · exact .inl ⟨none, rfl⟩

/-! ## Functions with an assumed contract -/

theorem eqNLA_guard : EqNLA rt (guardOracle rt) := fun _ _ _ hm => (guardExt_eq hm).symm

/-- **Any functions that meet the contract**, on the memories without live stack objects, for a module without jumps. -/
theorem linked_of_cnt (hb : BelowRt M T rt) (hn : OracleNLA rt) (hC : RtCnt cntRep (guardOracle rt))
    (hF : FreeBigOK (guardOracle rt (sym "pg_free_big"))) : LinkedRt M T false rt :=
  ⟨hb, hn, _, .inr ⟨rfl, eqNLA_guard⟩, hC, hF⟩

/-- **Any functions that meet the contract and do not see the frame numbers**, with calls or jumps. -/
theorem linked_of_resp (hb : BelowRt M T rt) (hn : OracleNLA rt) (hR : RespO rt rt) (hC : RtCnt cntRep rt)
    (hF : FreeBigOK (rt (sym "pg_free_big"))) : LinkedRt M T lp rt :=
  ⟨hb, hn, rt, .inl hR, hC, hF⟩

/-- **The number functions of the module itself**, with a failure where a result has not the type or the number of
    arguments of the declaration. -/
noncomputable def modRt (M : ModuleEnv vctx) (T : MTy → TypeAttr) : CallOracle := fun s a m =>
  match rtDecls.find? (fun q => q.1 == s) with
  | some q => if a.size = q.2.params.length then checkRes T q.2.ret (interpretSym M s) a m else .fail none
  | none => .fail none

theorem rtDecls_ext : ∀ q ∈ rtDecls, ∀ ps t, sgExt q.1 = some (ps, t) → q.2.ret = t := by
  have h : ∀ q ∈ rtDecls, (match sgExt q.1 with | some x => decide (q.2.ret = x.2) | none => true) = true := by
    decide +kernel
  intro q hq ps t hs
  have := h q hq
  rw [hs] at this
  simpa using this

theorem rtDecls_ret1 : ∀ q ∈ rtDecls, q.2.params.length = 1 → q.2.ret = .ptr := by decide +kernel

theorem modRt_below : BelowRt M T (modRt M T) := by
  have hget : ∀ {s a m r}, modRt M T s a m = .ok r → ∃ q ∈ rtDecls, q.1 = s ∧ a.size = q.2.params.length ∧
      interpretSym M s a m = .ok r ∧ RsConform T q.2.ret r.2 := by
    intro s a m r h
    unfold modRt at h
    split at h
    · rename_i q hq
      split at h
      · rename_i hs
        obtain ⟨h1, h2⟩ := checkRes_iff.mp h
        exact ⟨q, List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq, hs, h1, h2⟩
      · cases h
    · cases h
  refine ⟨fun s ps t a m r hs h => ?_, fun s v m r h => ?_, fun s m r h => ?_, fun s a m r h3 h => ?_⟩
  · obtain ⟨q, hq, rfl, -, h1, h2⟩ := hget h
    exact ⟨h1, rtDecls_ext q hq _ _ hs ▸ h2⟩
  · obtain ⟨q, hq, rfl, h0, h1, h2⟩ := hget h
    exact ⟨h1, rtDecls_ret1 q hq (by simpa using h0.symm) ▸ h2⟩
  · obtain ⟨q, hq, rfl, h0, -⟩ := hget h
    exact rtDecls_pos q hq (by simpa using h0.symm)
  · obtain ⟨q, hq, rfl, h0, -⟩ := hget h
    have := rtDecls_two q hq
    omega

/-! ## The VeIR functions over the kernels -/

theorem rtDecls_weak : ∀ q ∈ rtDecls, q.1 ∉ weakNames.map sym := by decide +kernel

theorem rtN_resp {c₁ c₂ : CallOracle} (h : RespW c₁ c₂) : RespO (rtN c₁) (rtN (guardOracle c₂)) := by
  intro s φ hφ a m₁ m₂ hm
  unfold rtN
  split
  · rename_i hs
    obtain ⟨q, hq, rfl⟩ := id hs
    show Ref _ (c₁ q.1 a m₁) (Mpn.guardExt (c₂ q.1) a m₂)
    rw [guardExt_eq (hm.nla₂ hφ)]
    exact (h q.1).2 (rtDecls_weak q hq) φ hφ a m₁ m₂ hm
  · exact .fail

/-- **The number functions of a module with its own allocator for numbers**, from the contracts of the kernels. -/
theorem linked_numRt (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (F : Nat) : LinkedRt M T lp (numRt M T F) := by
  refine ⟨numRt_below hT hN hR F, numRt_nla F, rtN (guardOracle (cntRuntime (checkedRun T) T F idealK)),
    .inl (rtN_resp (cntRuntime_resp (cntKernels_runs hK) (cntKernels_arr M T) F)),
    rtCnt_rtN (rtCnt_cntRuntime (checkedRun_ok T) hT.int hT.ptr F idealK_runs idealK_arrRuns), ?_⟩
  rw [rtN_eq isRt_big]
  exact fun m e n hc => okOrFail_guard.mpr fun _ => cntRuntime_freeOK (checkedRun_ok T) hT.ptr F idealK m e n hc

/-! ## From the functions of the contract to the linked ones -/

variable {fi : Nat}

theorem knotP_eqNLA (hn : OracleNLA rt) (h : EqNLA rt rt') (fns : List (ByteArray × Nat × MFunc)) :
    ∀ n, EqNLA (knotP rt T fi fns n) (knotP rt' T fi fns n)
  | 0 => fun _ _ _ _ => rfl
  | n + 1 => by
    show EqNLA (limF (rcGR pgAlloc pgFreeModel T fi (tabR T rt _ fns (knotP rt T fi fns n))))
      (limF (rcGR pgAlloc pgFreeModel T fi (tabR T rt' _ fns (knotP rt' T fi fns n))))
    rw [limF_plain, limF_plain]
    refine rcLim_eqNLAF fi (fun s a m hm => ?_) fun s a m r h hm => ?_
    · unfold tabR
      split
      · exact runFuncCFG_eqNLA (knotP_eqNLA hn h fns n) (knotP_nla hn fns n) _ _ _ hm
      · exact h s a m hm
    · unfold tabR at h
      split at h
      · exact runFuncCFG_nla (knotP_nla hn fns n) h hm
      · exact hn s a m r h hm

end PureVeir.Proof.RcNumR
