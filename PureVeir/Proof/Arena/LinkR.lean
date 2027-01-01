module

public import PureVeir.Proof.Arena.KnotRM
public import PureVeir.Proof.Arena.LinkA
public import PureVeir.Proof.RcNumAlloc.Link
import all Veir.Interpreter.Memory

/-!
# The arena's knot over the module's number runtime is below VeIR's interpreter

`knotM_below` (`RcNumAlloc/Front.lean`) for `knotAR`: `pg_dec` calls `pg_free_big`, and every entry point of the runtime is
answered by the module.

* `BelowRt M T rt` (`RcBlink/DecLink.lean`): the answers of `rt` are typed results of the module `M`, and have arguments.
* `numRt M T F`: the number runtime of `M` at the fuel `F`, at its entry points. `numRt_below`: it has `BelowRt`.
* `knotAR_below`: every level of the knot is below the interpreter.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren PureVeir.Proof.RcMain
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB ownTy ownSym ownName ownSym_sym moduleCnt_own_mask)
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt cntRuntime_nla)
open PureVeir.Proof.Mpn (layer checkedRun checkedRun_iff kernelNames baseOracle)
open PureVeir.Proof.Mpn.Cnt

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)} {rt : CallOracle}

/-! ## The knot -/

section
variable {fi : Nat}

/-- The runtime part of `knotR` runs what `DecStep` asks, for an allocator that is the one of the module. -/
theorem rcGR_step [DecC] {al fr : AllocFn}
    (hfr : ∀ a m r, fr a m = .ok r →
      (interpretSym M (sym "pg_free") a m = .ok r ∧ RsConform T .ptr r.2) ∧ (NLA m → NLA r.1 ∧ r.1.depth = m.depth))
    (hal : ∀ a m r, al a m = .ok r →
      (interpretSym M (sym "pg_alloc") a m = .ok r ∧ RsConform T .ptr r.2) ∧ (NLA m → NLA r.1 ∧ r.1.depth = m.depth))
    (E : CallOracle) : RcBlink.DecStep M T E (rcGR al fr T fi E) fi := by
  refine ⟨rcGR_mono, rcGR_dec, rcGR_inc, fun c a m r h => ?_, fun c a m r h => ?_, fun c s a m hs => ?_⟩
  · rw [rcGR_free] at h; exact hfr a m r h
  · rw [rcGR_alloc] at h; exact hal a m r h
  · obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    exact rcGR_ext c h2 h1 h3 h4 a m

/-- **The knot over the runtime is below VeIR's interpreter**, at every level, for any allocator `al`, `fr` that is the one
    of the module, on the memories with `NLA`, and it keeps `NLA`. -/
theorem knotR_below [DecC] [RcBlink.DecI] {al fr : AllocFn} (hT : TOK T)
    (S : ∀ E, RcBlink.DecStep M T E (rcGR al fr T fi E) fi)
    (hb : BelowRt M T rt) (hr : OracleNLA rt) (hty : typedRC fns = true)
    (hsh : RcBlink.RcShapedN M T fns) (n : Nat) :
    Below M T fns (RcBlink.nlaO (knotR al fr rt (fun _ g => g) T fi fns n)) ∧
      OracleNLA (knotR al fr rt (fun _ g => g) T fi fns n) :=
  RcBlink.knot_belowN S hT hb hr hty hsh rfl (fun n => ⟨_, rfl, fun s a m => rfl⟩) n

/-- **The arena's knot over the runtime is below VeIR's interpreter**, at every level. -/
theorem knotAR_below (hT : TOK T) (hM : ArHandlers M T) (hb : BelowRt M T rt) (hr : OracleNLA rt)
    (hty : typedRC fns = true) (hsh : RcBlink.RcShapedN M T fns) (n : Nat) :
    Below M T fns (RcBlink.nlaO (knotAR rt T fi fns n)) ∧ OracleNLA (knotAR rt T fi fns n) :=
  knotR_below hT (rcGR_step (fun a m r h => ⟨⟨by rw [hM.free]; exact h, raFree_conf hT h⟩, raFree_nla h⟩)
    fun a m r h => ⟨⟨by rw [hM.alloc]; exact h, raAlloc_conf hT h⟩, raAlloc_nla h⟩) hb hr hty hsh n

/-- A symbol of the table at which the knot returns without arguments has no parameters. -/
theorem knotR_nullary [DecC] {al fr : AllocFn} (hb : BelowRt M T rt) (hty : typedRC fns = true) {n : Nat} {s : ByteArray}
    (hs : sgRt s = none) {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : knotR al fr rt (fun _ g => g) T fi fns n s #[] m = .ok r) : ∃ t, sgRC fns s = some ([], t) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  rw [knotR_fix, rcGR_ext _ h2 h1 h3 h4] at h
  cases n with
  | zero => cases h
  | succ n =>
    have h : tabR T rt (fun _ g => g) fns (knotR al fr rt (fun _ g => g) T fi fns n) s #[] m = .ok r := h
    unfold tabR at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · exact absurd h (hb.args s m r)

theorem knotAR_nullary (hb : BelowRt M T rt) (hty : typedRC fns = true) {n : Nat} {s : ByteArray}
    (hs : sgRt s = none) {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : knotAR rt T fi fns n s #[] m = .ok r) : ∃ t, sgRC fns s = some ([], t) := knotR_nullary hb hty hs h
end

/-! ## The number runtime of the module -/

/-- **The number runtime of the module `M` at the fuel `F`**: its nineteen entry points, with `pg_free_big`. -/
noncomputable def numRt (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle := rtN (moduleCnt M T F)

/-- A result of `c` at a function of the runtime has as many arguments as the function has parameters. -/
def FitO (c : CallOracle) : Prop :=
  ∀ fn ∈ cntFns, ∀ a m r, c (sym fn.name) a m = .ok r → a.size = fn.params.length

theorem cntFns_params : ∀ f ∈ cntFns, ∀ g ∈ cntFns, f.name = g.name → f.params.length = g.params.length := by
  decide +kernel

theorem layer_fit {F : Nat} {c : CallOracle} (hc : FitO c) :
    ∀ fs : List MFunc, (∀ f ∈ fs, f ∈ cntFns) → FitO (layer (checkedRun T) T F c fs)
  | [], _ => hc
  | f :: fs, hf => fun fn hfn a m r h => by
    simp only [layer] at h
    split at h
    · rename_i hs
      rw [cntFns_params fn hfn f (hf f (List.mem_cons_self ..)) (sym_inj hs)]
      exact (checkedRun_iff.mp h).1.1
    · exact layer_fit hc fs (fun f h => hf f (List.mem_cons_of_mem _ h)) fn hfn a m r h

theorem cntFns_ne : ∀ fn ∈ cntFns, fn.name ≠ "pg_alloc" ∧ fn.name ≠ "pg_free" ∧ fn.name ∉ kernelNames ∧
    fn.name ∉ arrKernels := by
  decide +kernel

theorem moduleCnt_fit (F : Nat) : FitO (moduleCnt M T F) := by
  have hb : FitO (baseOracleC (Free.CntLink.objK (Free.CntLink.cntKernels M T))) := by
    intro fn hfn a m r h
    obtain ⟨h1, h2, h3, h4⟩ := cntFns_ne fn hfn
    unfold baseOracleC at h
    rw [ite_eq_right (sym_ne h2), ite_eq_right (not_arr h4)] at h
    unfold baseOracle at h
    rw [ite_eq_right (sym_ne h1), ite_eq_right (fun hk => by
      obtain ⟨n, hn, he⟩ := List.mem_map.1 hk
      exact h3 (sym_inj he ▸ hn))] at h
    cases h
  exact layer_fit (layer_fit (layer_fit (layer_fit (recRuntimeC_ind (P := fun c => FitO c)
    (layer_fit hb limbFnsC fun fn h => by simp [cntFns, h])
    (fun _ hc => layer_fit hc recFnsC fun fn h => by simp [cntFns, h]) F) midFnsC
    fun fn h => by simp [cntFns, h]) mulFnsC fun fn h => by simp [cntFns, h]) bigFnsC fun fn h => by simp [cntFns, h])
    glFnsC fun fn h => by simp [cntFns, h]

theorem rtDecls_fns : ∀ q ∈ rtDecls, ∃ fn ∈ cntFns, sym fn.name = q.1 ∧ fn.params.length = q.2.params.length := by
  decide +kernel

theorem rtDecls_own : ∀ q ∈ rtDecls, ∃ n, q.1 = sym n ∧ ownName n = n := by
  have h : ∀ q ∈ rtDecls, q.1 = sym q.2.name ∧ ownName q.2.name = q.2.name := by decide +kernel
  exact fun q hq => ⟨q.2.name, h q hq⟩

theorem rtDecls_ty1 : ∀ q ∈ rtDecls, q.2.params.length = 1 → ownTy q.1 = some .ptr := by decide +kernel
theorem rtDecls_pos : ∀ q ∈ rtDecls, q.2.params.length ≠ 0 := by decide +kernel
theorem rtDecls_two : ∀ q ∈ rtDecls, q.2.params.length < 3 := by decide +kernel
theorem rtDecls_uns : ∀ q ∈ rtDecls, q.1 ≠ sym "pg_unsupported" := by decide +kernel
theorem ownTy_ext : ∀ e ∈ rtExterns, ownTy (sym e.name) = some e.ret := by decide +kernel

/-- **The number runtime of the module gives typed results of the module.** -/
theorem numRt_below (hT : TOK T) (hN : NumHandlers M) (hR : ownShapesB M T = true) (F : Nat) :
    BelowRt M T (numRt M T F) := by
  have hget : ∀ {s a m r}, numRt M T F s a m = .ok r → ∃ q ∈ rtDecls, q.1 = s ∧ a.size = q.2.params.length ∧
      maskOracle M T ownTy s a m = .ok r := by
    intro s a m r h
    unfold numRt rtN at h
    split at h
    · rename_i hs
      obtain ⟨q, hq, rfl⟩ := hs
      refine ⟨q, hq, rfl, ?_, ?_⟩
      · obtain ⟨fn, hfn, h1, h2⟩ := rtDecls_fns q hq
        rw [← h2]
        exact moduleCnt_fit F fn hfn a m r (by rw [h1]; exact h)
      · have h1 : maskOracle M T ownTy (ownSym q.1) a m = .ok r := moduleCnt_own_mask hT hN hR F _ _ _ _ h
        obtain ⟨n, hn, ho⟩ := rtDecls_own q hq
        rwa [hn, ownSym_sym, ho, ← hn] at h1
    · cases h
  refine ⟨fun s ps t a m r hs h => ?_, fun s v m r h => ?_, fun s m r h => ?_, fun s a m r h3 h => ?_⟩
  · obtain ⟨q, hq, rfl, -, h1⟩ := hget h
    refine ⟨mask_oracleLe M T ownTy _ _ _ _ h1, mask_conforms M T ownTy _ _ _ _ _ _ ?_ h1⟩
    unfold sgExt at hs
    rw [ite_eq_right (rtDecls_uns q hq)] at hs
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at hs
    obtain ⟨e, he, -, rfl⟩ := hs
    obtain ⟨hem, hes⟩ := find?_some_mem he
    simp only [beq_iff_eq] at hes
    rw [← hes]; exact ownTy_ext e hem
  · obtain ⟨q, hq, rfl, h2, h1⟩ := hget h
    exact ⟨mask_oracleLe M T ownTy _ _ _ _ h1,
      mask_conforms M T ownTy _ _ _ _ _ _ (rtDecls_ty1 q hq (by simpa using h2.symm)) h1⟩
  · obtain ⟨q, hq, rfl, h2, -⟩ := hget h
    exact rtDecls_pos q hq (by simpa using h2.symm)
  · obtain ⟨q, hq, rfl, h2, -⟩ := hget h
    have := rtDecls_two q hq
    omega

theorem numRt_nla (F : Nat) : OracleNLA (numRt M T F) :=
  rtN_nla (cntRuntime_nla (Mpn.checkedRun_ok T) F (Free.CntLink.cntKernels M T))

end PureVeir.Proof.Arena
