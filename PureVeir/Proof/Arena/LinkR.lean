module

public import PureVeir.Proof.Arena.KnotRM
public import PureVeir.Proof.Arena.LinkA
public import PureVeir.Proof.RcNumAlloc.Link
import all Veir.Interpreter.Memory

/-!
# The arena's knot over the module's number runtime is below VeIR's interpreter

`knotM_below` (`RcNumAlloc/Front.lean`) for `knotAR`: `pg_dec` calls `pg_free_big`, and every entry point of the runtime is
answered by the module.

* `BelowRt M T rt`: the answers of `rt` are typed results of the module `M`, and have arguments.
* `numRt M T F`: the number runtime of `M` at the fuel `F`, at its entry points. `numRt_below`: it has `BelowRt`.
* `knotAR_below`: every level of the knot is below the interpreter.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof PureVeir.Proof.RcLink
open PureVeir.Proof.Ren PureVeir.Proof.RcMain
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB ownTy ownSym ownName ownSym_sym moduleCnt_own_mask)
open PureVeir.Proof.RcMain.Free.CntLink (moduleCnt cntRuntime_nla run_dec)
open PureVeir.Proof.Mpn (layer checkedRun checkedRun_iff kernelNames baseOracle)
open PureVeir.Proof.Mpn.Cnt

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)} {rt : CallOracle}

/-- The signatures of the symbols that the table lacks. -/
def sgExt (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_unsupported" then some ([], .ptr)
  else (rtExterns.find? (fun e => sym e.name == s)).map fun e => (e.params, e.ret)

/-- **The answers of the runtime `rt` are typed results of the module `M`.** -/
structure BelowRt (M : ModuleEnv vctx) (T : MTy → TypeAttr) (rt : CallOracle) : Prop where
  dir : ∀ s ps t a m r, sgExt s = some (ps, t) → rt s a m = .ok r →
    interpretSym M s a m = .ok r ∧ RsConform T t r.2
  ind : ∀ s v m r, rt s #[v] m = .ok r → interpretSym M s #[v] m = .ok r ∧ RsConform T .ptr r.2
  args : ∀ s m r, rt s #[] m ≠ .ok r
  args3 : ∀ s a m r, 3 ≤ a.size → rt s a m ≠ .ok r

/-! ## The iterates and the limit -/

section
variable {fi : Nat}

theorem rcGR_below (hT : TOK T) (hM : ArHandlers M T)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns Free.decFnNLit) Free.decFnNLit) {E c : CallOracle}
    (hE : BelowE M T fns E) (hc : Below M T fns c) :
    Below M T fns (rcGR (raAlloc T slowFail) (raFree T) T fi E c) := by
  have hdec' : FuncShapedC M T tyPtrAll Free.decFnNLit := by
    unfold tyFor at hdec
    rwa [ite_eq_left (by decide)] at hdec
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a →
      rcGR (raAlloc T slowFail) (raFree T) T fi E c s a m = .ok r →
      interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha h
    unfold sgRt at hs
    split at hs
    · rename_i h1; cases hs
      subst h1
      rw [rcGR_inc] at h
      exact run_below hT hc (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h)) h
    split at hs
    · rename_i h2; cases hs
      subst h2
      rw [rcGR_dec] at h
      exact run_dec hT hc hdec' (ha.one (runFuncCFG_size (RcMain.Free.CntLink.decN_typed fun _ => false) h)) h
    split at hs
    · rename_i h3; cases hs
      subst h3
      rw [rcGR_free] at h
      rw [hM.free]
      exact ⟨h, raFree_conf hT h⟩
    split at hs
    · rename_i h4; cases hs
      subst h4
      rw [rcGR_alloc] at h
      rw [hM.alloc]
      exact ⟨h, raAlloc_conf hT h⟩
    · cases hs
  have other : ∀ s a m, sgRt s = none → rcGR (raAlloc T slowFail) (raFree T) T fi E c s a m = E s a m := by
    intro s a m hs
    obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    exact rcGR_ext c h2 h1 h3 h4 a m
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩
  · cases hrt : sgRt s with
    | some x =>
      have hs' : sgRC fns s = some (ps, rt) := hs
      rw [sgRC_of_rt hrt] at hs'
      cases hs'
      have := key s _ a m r hrt (.inl ha) h
      rwa [sgRt_ret hrt]
    | none => rw [other s a m hrt] at h; exact hE.dir s ps rt a m r hrt hs ha h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inl ⟨v, hv, rfl⟩)) h
    | none => rw [other s _ m hrt] at h; exact hE.ind s v m r hrt hv h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inr (ptrN_three h3))) h
    | none => rw [other s _ m hrt] at h; exact hE.ind3 s a m r hrt h3 ha h

theorem limR_below (hT : TOK T) (hM : ArHandlers M T)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T (tyFor fns Free.decFnNLit) Free.decFnNLit) {E : CallOracle}
    (hE : BelowE M T fns E) : Below M T fns (limF (rcGR (raAlloc T slowFail) (raFree T) T fi E)) := by
  have hch : ∀ n, Below M T fns (chainF (rcGR (raAlloc T slowFail) (raFree T) T fi E) n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ _ _ _ _ _ h => by simp [chainF] at h, fun _ _ _ _ _ _ h => by simp [chainF] at h,
        fun _ _ _ _ _ _ _ h => by simp [chainF] at h⟩
    | succ n ih => exact rcGR_below hT hM hinc hdec hE ih
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩
  · obtain ⟨n, hn⟩ := RcBlink.limF_ok h; exact (hch n).dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := RcBlink.limF_ok h; exact (hch n).ind hci s v m r hv hn
  · obtain ⟨n, hk⟩ := RcBlink.limF_ok h; exact (hch n).ind3 hci s a m r h3 ha hk

/-- **The arena's knot over the runtime is below VeIR's interpreter**, at every level. -/
theorem knotAR_below (hT : TOK T) (hM : ArHandlers M T) (hb : BelowRt M T rt) (hty : typedRC fns = true)
    (hsh : RcBlink.RcShapedN M T fns) : ∀ n, Below M T fns (knotAR rt T fi fns n) := by
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  intro n
  induction n with
  | zero =>
    exact limR_below hT hM hinc hdec
      ⟨fun _ _ _ _ _ _ _ _ _ h => by simp at h, fun _ _ _ _ _ _ h => by simp at h,
        fun _ _ _ _ _ _ _ h => by simp at h⟩
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotAR rt T fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine limR_below hT hM hinc hdec ⟨fun s ps t a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
      fun s a m r hrt h3 ha h => ?_⟩
    · unfold tabR at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        refine hb.dir s ps t a m r ?_ h
        simpa only [sgRC, hrt, hq, sgExt] using hs
    · unfold tabR at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
        have hsz : 1 = q.2.2.params.length := by simpa using runFuncCFG_size h1.1.1 h
        rcases h1.2 with h2 | ⟨h2, h3⟩
        · exact absurd hsz.symm h2
        · rw [← hk, ← h3]
          exact step q hmem _ m r (by rw [h2]; exact ⟨hv, trivial⟩) h
      · exact hb.ind s v m r h
    · unfold tabR at h
      split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · exact absurd h (hb.args3 s a m r (ptrN_three h3))

/-- A symbol of the table at which the knot returns without arguments has no parameters. -/
theorem knotAR_nullary (hb : BelowRt M T rt) (hty : typedRC fns = true) {n : Nat} {s : ByteArray}
    (hs : sgRt s = none) {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (h : knotAR rt T fi fns n s #[] m = .ok r) : ∃ t, sgRC fns s = some ([], t) := by
  obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
  rw [knotAR_ext fns n h1 h2 h3 h4] at h
  cases n with
  | zero => cases h
  | succ n =>
    have h : tabR T rt (fun _ g => g) fns (knotAR rt T fi fns n) s #[] m = .ok r := h
    unfold tabR at h
    split at h
    · rename_i q hq
      have ht := List.all_eq_true.1 hty q (find?_some_mem hq).1
      simp only [Bool.and_eq_true] at ht
      have hsz := runFuncCFG_size ht.1.1 h
      have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
      exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    · exact absurd h (hb.args s m r)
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

theorem cntFns_ne : ∀ fn ∈ cntFns, fn.name ≠ "pg_alloc" ∧ fn.name ≠ "pg_free" ∧ fn.name ∉ kernelNames := by
  decide +kernel

theorem moduleCnt_fit (F : Nat) : FitO (moduleCnt M T F) := by
  have hb : FitO (baseOracleC (Free.CntLink.objK (Mpn.moduleKernels M T))) := by
    intro fn hfn a m r h
    obtain ⟨h1, h2, h3⟩ := cntFns_ne fn hfn
    unfold baseOracleC at h
    rw [ite_eq_right (sym_ne h2)] at h
    unfold baseOracle at h
    rw [ite_eq_right (sym_ne h1), ite_eq_right (fun hk => by
      obtain ⟨n, hn, he⟩ := List.mem_map.1 hk
      exact h3 (sym_inj he ▸ hn))] at h
    cases h
  exact layer_fit (layer_fit (layer_fit (layer_fit (layer_fit hb limbFnsC fun fn h => by simp [cntFns, h]) midFnsC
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
  rtN_nla (cntRuntime_nla (Mpn.checkedRun_ok T) F (Mpn.moduleKernels M T))

end PureVeir.Proof.Arena
