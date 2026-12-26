module

public import PureVeir.Proof.DirApply.KnotR
public import PureVeir.Proof.DirApply.FrontB
public import PureVeir.Proof.Loop.FrontBigS
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem of the emitter with reset and reuse with calls of closures on registers

`rcFrontS_big_dir` is `rcFrontS_big` for the module `arMod alc on (loopMod lp (dirMod d ap inlineDec C))`. The conclusion is
the same. The premises are the same, with the table `tableSD d C root X` in the computed checks and in `hm`.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Reu (namesR tableR_fst rcFragR_sound arR skName)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB tableRD tableRD_fst rcMainR_num_freedD)
open PureVeir.Proof.Dir (padC padC_le cloD dirMod_keep dirMod_clo dirMod_app dirMod_off inlineDec_cloLitN inlineDec_cloD)

/-- The table of the module `dirMod d ap inlineDec C` for the emitter with reset and reuse. -/
def tableSD (d : Bool) (C : Compiled) (root : Name) (X : Cnt) : List (ByteArray × MFunc) :=
  if d && dirOK C then tableRD (padC C) X.dr X.ss (X.Cs root) (X.Bs root) else tableGR root X

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp d : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

theorem tableSD_fst (C : Compiled) : (tableSD d C root X).map (·.1) = (tableGR root X).map (·.1) := by
  unfold tableSD
  split
  · rw [tableRD_fst, tableGR, tableR_fst]
  · rfl

/-- **The functions of the module with calls on registers are those of its table.** -/
theorem dir_linkS (hX : cntOf e root ds K = X) (h : cntGate root X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap) :
    (∀ q ∈ tableSD d C root X, inlineDec q.2 ∈ (dirMod d ap inlineDec C).module.funcs) ∧
      incFnLit ∈ (dirMod d ap inlineDec C).module.funcs ∧ decFnNLit ∈ (dirMod d ap inlineDec C).module.funcs := by
  rw [applyFnRC_eq] at hap
  cases hap
  obtain ⟨⟨-, hl, hinc, hdec⟩, hcl⟩ := emit_linkRC hX h hC
  have hl' : ∀ q ∈ tableGR root X, inlineDec q.2 ∈ C.module.funcs ∧ sym (inlineDec q.2).name = q.1 :=
    fun q hq => ⟨List.mem_of_find?_eq_some (hl q hq), by simpa using List.find?_some (hl q hq)⟩
  cases hd : d && dirOK C with
  | false =>
    rw [dirMod_off hd]
    unfold tableSD
    rw [hd]
    exact ⟨fun q hq => (hl' q (by simpa using hq)).1, hinc, hdec⟩
  | true =>
    have hfr := rcFragR_sound (cntGate_sound h).frag
    have hnd := hfr.nodup
    unfold namesR at hnd
    obtain ⟨-, hnd2, hdis1⟩ := List.nodup_append.1 hnd
    obtain ⟨-, hnd3, hdis2⟩ := List.nodup_append.1 hnd2
    obtain ⟨hdis3, -⟩ := List.nodup_cons.1 hnd3
    have nc : ∀ s, (∀ g ∈ X.Cs root, s ≠ mangle (nameStr g) ++ "._clo") → isClo C s = false := by
      intro s hs
      cases hi : isClo C s with
      | false => rfl
      | true =>
        obtain ⟨g, hg, he⟩ := (hcl s).1 (isClo_iff.1 hi)
        exact absurd he (hs g hg)
    have hcn : ∀ g ∈ X.Cs root, mangle (nameStr g) ++ "._clo" ∈ namesR X.dr X.ss (X.Cs root) (X.Bs root) := fun g hg =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    have aux : ∀ s ∈ rcNames, isClo C s = false := fun s hs => nc s fun g hg he => (hfr.names _ (hcn g hg)).1 (he ▸ hs)
    refine ⟨fun q hq => ?_, dirMod_keep hinc (by decide) (aux _ (by decide)), dirMod_keep hdec (by decide) (aux _ (by decide))⟩
    unfold tableSD at hq
    rw [hd] at hq
    simp only [ite_true] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2⟩ := hl' q (List.mem_append_left _ hq)
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hq
      have h2 := sym_inj h2
      have hm : mangle (nameStr d'.name) ∈ X.dr.map fun d => mangle (nameStr d.name) := List.mem_map.2 ⟨d', hd', rfl⟩
      refine dirMod_keep h1 (by rw [h2]; exact hdis1 _ hm _ (List.mem_append_right _ List.mem_cons_self)) (nc _ fun g hg => ?_)
      rw [h2]; exact hdis1 _ hm _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        obtain ⟨h1, -⟩ := hl' (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arR X.dr X.ss g))
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
        -- the name of a declaration of the program is not `pg_dec`
        have hs : mangle (nameStr g) ≠ "pg_dec" := by
          obtain ⟨d', hd', he⟩ := List.mem_map.1 (hfr.clo g hg).1
          intro h0
          refine (hfr.names (mangle (nameStr g)) (List.mem_append_left _ (List.mem_map.2 ⟨d', hd', by rw [he]⟩))).1 ?_
          rw [h0]; decide
        rw [inlineDec_cloLitN hs] at h1
        rw [inlineDec_cloD hs]
        exact dirMod_clo hd (hfr.clo g hg).2.1 h1
          (hdis2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self) (isClo_iff.2 ((hcl _).2 ⟨g, hg, rfl⟩))
      · rcases List.mem_cons.1 hq with rfl | hq
        · obtain ⟨h1, h2⟩ := hl' (sym "pg_apply_1", applyRCLit)
            (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
          exact dirMod_app hd h1 (sym_inj h2)
        · -- the builtins and the reset and reuse functions
          obtain ⟨h1, h2⟩ := hl' q (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
          have hm : (inlineDec q.2).name ∈ (X.Bs root).map (fun f => mangle (nameStr f)) ++
              X.ss.map fun s => mangle (nameStr (skName s)) := by
            rcases List.mem_append.1 hq with hq | hq
            · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
              exact List.mem_append_left _ (List.mem_map.2 ⟨f, hf, (sym_inj h2).symm⟩)
            · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hq
              exact List.mem_append_right _ (List.mem_map.2 ⟨s, hs, (sym_inj h2).symm⟩)
          exact dirMod_keep h1 (fun h0 => hdis3 (h0 ▸ hm)) (nc _ fun g hg =>
            Ne.symm (hdis2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ (List.mem_cons_of_mem _ hm)))

/-- **The worlds of the functions with reset, reuse and calls on registers end**: `worldsEndS`. -/
theorem worldsEndSD (hT : TOK T) (hX : cntOf e root ds K = X) (h : rcCheckT fc fs A e root ds X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) :
    WorldsEndJ T 4 (tableSD d C root X) (sym (mangle (nameStr root))) m k := by
  unfold tableSD
  split
  case isFalse => exact worldsEndS hT hX h hC hG hrun hcost hst
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, hrun'⟩, h4⟩ := counted_run h.1 hrun hb
  have hcost' := Nat.lt_of_le_of_lt h4 (hcost _ _ hb)
  have G := cntGate_sound h1.1.2
  have hcomp := (emit_linkR hX h1.1.2 hC).1
  have hbig : "pg_free_big" ∉ namesR X.dr X.ss (X.Cs root) (X.Bs root) := fun hm => G.aux _ hm List.mem_cons_self
  obtain ⟨pa, hTp⟩ := id hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  intro fi fuel n w
  have hd : ∀ l, ∀ o ∈ (modelMem l m).objects, o.live = false ∧ o.frame = none := fun l o ho =>
    ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩
  have hsz : ∀ l, (modelMem l m).objects.size = m.objects.size := fun l => by simp [modelMem]
  have key : ∀ l, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled (fuel + 4)
      (tableRD (padC C) X.dr X.ss (X.Cs root) (X.Bs root))) n w
      (sym (mangle (nameStr root))) #[] (modelMem l m)) fun r => @Free.RunFreed alStart m.objects.size k r ∧
        ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → i < m.objects.size → o.frame = none →
          o.live = false := fun l => by
    have := letI : NumB := numB m.objects.size
      rcMainR_num_freedD (w := w) (padC_le C) (mRt_cnt w) (by rw [mRt_free]; exact mFreeBig_ok) hT8 hT32 hT16 hTp fi
        fuel G.frag hcomp hG hbig G.root_decl G.root_ar hrun' hcost' (modelMem_inv (l := l) hst.inv)
        (modelMem_glob hst.glob) (hd l) n
    rw [hsz] at this
    exact this
  cases w with
  | none => exact key (2 ^ 62)
  | some c => exact key (2 ^ 64)

theorem noBigSD (h : cntGate root X = true) (C : Compiled) :
    ((tableSD d C root X).all fun q => q.1 != sym "pg_free_big") = true := by
  have h1 : ((tableGR root X).map (·.1)).all (fun s => s != sym "pg_free_big") = true := by
    rw [List.all_map]; exact noBigR_of_gate h
  rw [← tableSD_fst (d := d) C, List.all_map] at h1
  exact h1

/-- **The program theorem of the emitter with reset and reuse, with calls of closures on registers.** `rcFrontS_big` for
    the module `arMod alc on (loopMod lp (dirMod d ap inlineDec C))`. The premises on the module are the computed checks of
    `rcFrontS_big` on the table `tableSD` of this module. None is added but `hap`, which names the emitted `pg_apply_1`.
    With `d = false` the statement is that of `rcFrontS_big`. -/
theorem rcFrontS_big_dir (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hL : loopChk lp (tableSD d C root X) = true) (hO : rcOutL alc on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T alc on lp (tableSD d C root X) (arMod alc on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hA : arCheckLN lp (tableSD d C root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 4 (loopT lp (tableSD d C root X)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[] m = .fail op := by
  have h0 := h
  simp only [rcCheckT, rcCheckR, Bool.and_eq_true] at h0
  obtain ⟨hfC, hn⟩ := rootR h0.1.1.2
  obtain ⟨hl, hinc, hdec⟩ := dir_linkS (d := d) hX h0.1.1.2 hC hap
  exact big_end (j := 4) hT hM hN hR hK (bigChk_loop hO hA (noBigSD h0.1.1.2 C) hfC hn)
    (shapedL hl hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndSD hT hX h hC hG hrun hcost hst)) hm

/-- **`rcFrontS_big_dir` without a premise on the model's run**: `rcFrontS_big_or`. -/
theorem rcFrontS_big_dir_or (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hL : loopChk lp (tableSD d C root X) = true) (hO : rcOutL alc on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T alc on lp (tableSD d C root X) (arMod alc on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hA : arCheckLN lp (tableSD d C root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[] m = .fail op) ∨
    ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi (fueled (fuel + 4) (loopT lp (tableSD d C root X))) n none
      (sym (mangle (nameStr root))) #[] (startW m none) = .fail op := by
  have h0 := h
  simp only [rcCheckT, rcCheckR, Bool.and_eq_true] at h0
  obtain ⟨hfC, hn⟩ := rootR h0.1.1.2
  obtain ⟨hl, hinc, hdec⟩ := dir_linkS (d := d) hX h0.1.1.2 hC hap
  exact big_end_or (j := 4) hT hM hN hR hK (bigChk_loop hO hA (noBigSD h0.1.1.2 C) hfC hn)
    (shapedL hl hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndSD hT hX h hC hG hrun hcost hst))

end PureVeir.Proof.Loop
