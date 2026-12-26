module

public import PureVeir.Proof.DirApply.KnotB
public import PureVeir.Proof.Loop.FrontBig
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem of the borrowing emitter with calls of closures on registers

`rcFrontB_big_dir` is `rcFrontB_big` for the module `arMod alc on (loopMod lp (dirMod d ap inlineDec C))`. The conclusion is the
same. The premises are the same, with the table `tableGD d C e root ds projB` in the computed checks and in `hm`: the table of
`rcFrontB_big` with the companions on registers and the new `pg_apply_1` if the pass applies, and the table itself if the flag
`d` is off or `dirOK C` does not hold.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Bor (compSyms tableB)
open PureVeir.Proof.RcMain.Free.Bor (tableD tableD_fst rcMainB_num_freedD)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.Dir (padC padC_le cloD dirMod_keep dirMod_clo dirMod_app dirMod_off inlineDec_cloLitN inlineDec_cloD)

/-- The table of the module `dirMod d ap inlineDec C`. -/
def tableGD (d : Bool) (C : Compiled) (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) :
    List (ByteArray × MFunc) :=
  if d && dirOK C then
    let R := reachD root ds
    tableD (padC C) (dsOf e R ds) (RcBlink.sigB root projB (dsOf e R ds)) projB (csOf R ds) (bsOf R ds)
  else tableGB e root ds projB

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp d : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {projB : Bool}

theorem tableGD_fst (C : Compiled) :
    (tableGD d C e root ds projB).map (·.1) = (tableGB e root ds projB).map (·.1) := by
  unfold tableGD
  split
  · rw [tableD_fst, tableGB, PureVeir.Proof.RcMain.Live.Bor.tableB_fst]
  · rfl

theorem isClo_iff {C : Compiled} {s : String} : isClo C s = true ↔ s ∈ C.clos.map (·.1) := by
  simp [isClo]

/-- **The functions of the module with calls on registers are those of its table.** -/
theorem dir_linkB (h : rcCheckBB e root ds projB = true) {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap) :
    (∀ q ∈ tableGD d C e root ds projB, inlineDec q.2 ∈ (dirMod d ap inlineDec C).module.funcs) ∧
      incFnLit ∈ (dirMod d ap inlineDec C).module.funcs ∧ decFnNLit ∈ (dirMod d ap inlineDec C).module.funcs := by
  rw [applyFnRC_eq] at hap
  cases hap
  obtain ⟨⟨-, hl, hinc, hdec⟩, hcl⟩ := emit_linkBC h hC
  have hl' : ∀ q ∈ tableGB e root ds projB, inlineDec q.2 ∈ C.module.funcs ∧ sym (inlineDec q.2).name = q.1 :=
    fun q hq => ⟨List.mem_of_find?_eq_some (hl q hq), by simpa using List.find?_some (hl q hq)⟩
  cases hd : d && dirOK C with
  | false =>
    rw [dirMod_off hd]
    unfold tableGD
    rw [hd]
    exact ⟨fun q hq => (hl' q (by simpa using hq)).1, hinc, hdec⟩
  | true =>
    have G := gateR_sound (rcCheckBB_sound h).1
    have hfr := G.frag
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
    obtain ⟨⟨⟨⟨-, hCs⟩, -⟩, hnd⟩, hnm⟩ := hfr
    have hnd := nodupS_sound hnd
    unfold namesC at hnd
    obtain ⟨-, hnd2, hdis1⟩ := List.nodup_append.1 hnd
    obtain ⟨-, hnd3, hdis2⟩ := List.nodup_append.1 hnd2
    obtain ⟨hdis3, -⟩ := List.nodup_cons.1 hnd3
    have nc : ∀ s, (∀ g ∈ csOf (reachD root ds) ds, s ≠ mangle (nameStr g) ++ "._clo") → isClo C s = false := by
      intro s hs
      cases hi : isClo C s with
      | false => rfl
      | true =>
        obtain ⟨g, hg, he⟩ := (hcl s).1 (isClo_iff.1 hi)
        exact absurd he (hs g hg)
    have hcn : ∀ g ∈ csOf (reachD root ds) ds, mangle (nameStr g) ++ "._clo" ∈
        namesC (dsOf e (reachD root ds) ds) (csOf (reachD root ds) ds) (bsOf (reachD root ds) ds) := fun g hg =>
      List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    have aux : ∀ s ∈ rcNames, isClo C s = false := fun s hs => nc s fun g hg he => (hnm _ (hcn g hg)).1 (he ▸ hs)
    refine ⟨fun q hq => ?_, dirMod_keep hinc (by decide) (aux _ (by decide)), dirMod_keep hdec (by decide) (aux _ (by decide))⟩
    unfold tableGD at hq
    rw [hd] at hq
    simp only [ite_true] at hq
    rcases List.mem_append.1 hq with hq | hq
    · obtain ⟨h1, h2⟩ := hl' q (List.mem_append_left _ hq)
      obtain ⟨d', hd', rfl⟩ := List.mem_map.1 hq
      have h2 := sym_inj h2
      have hm : mangle (nameStr d'.name) ∈ (dsOf e (reachD root ds) ds).map fun d => mangle (nameStr d.name) :=
        List.mem_map.2 ⟨d', hd', rfl⟩
      refine dirMod_keep h1 (by rw [h2]; exact hdis1 _ hm _ (List.mem_append_right _ List.mem_cons_self)) (nc _ fun g hg => ?_)
      rw [h2]; exact hdis1 _ hm _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
    · rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hq
        obtain ⟨h1, -⟩ := hl' (sym (mangle (nameStr g) ++ "._clo"),
          cloLitN (mangle (nameStr g)) (arC (dsOf e (reachD root ds) ds) g))
          (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
        -- the name of a declaration of the program is not `pg_dec`
        have hs : mangle (nameStr g) ≠ "pg_dec" := by
          obtain ⟨d', hd', he⟩ := List.mem_map.1 (hCs g hg).1.1
          intro h0
          refine (hnm (mangle (nameStr g)) (List.mem_append_left _ (List.mem_map.2 ⟨d', hd', by rw [he]⟩))).1 ?_
          rw [h0]; decide
        rw [inlineDec_cloLitN hs] at h1
        rw [inlineDec_cloD hs]
        exact dirMod_clo hd (hCs g hg).1.2 h1
          (hdis2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ List.mem_cons_self) (isClo_iff.2 ((hcl _).2 ⟨g, hg, rfl⟩))
      · rcases List.mem_cons.1 hq with rfl | hq
        · obtain ⟨h1, h2⟩ := hl' (sym "pg_apply_1", applyRCLit)
            (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))
          exact dirMod_app hd h1 (sym_inj h2)
        · obtain ⟨h1, h2⟩ := hl' q (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ hq)))
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
          have h2 := sym_inj h2
          have hm : mangle (nameStr f) ∈ (bsOf (reachD root ds) ds).map fun f => mangle (nameStr f) :=
            List.mem_map.2 ⟨f, hf, rfl⟩
          refine dirMod_keep h1 (by rw [h2]; rintro h0; exact hdis3 (h0 ▸ hm)) (nc _ fun g hg => ?_)
          rw [h2]
          exact Ne.symm (hdis2 _ (List.mem_map.2 ⟨g, hg, rfl⟩) _ (List.mem_cons_of_mem _ hm))

/-- **The worlds of the functions with calls on registers end**: `worldsEndB`. -/
theorem worldsEndD (hT : TOK T) (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hG : tagsNB (dsOf e (reachD root ds) ds) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) :
    WorldsEndJ T 0 (tableGD d C e root ds projB) (sym (mangle (nameStr root))) m k := by
  unfold tableGD
  split
  case isFalse => exact worldsEndB hT h hC hG hrun hcost hst
  obtain ⟨h1, hown, hbig⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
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
  have key : ∀ l, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled fuel (tableD (padC C)
      (dsOf e (reachD root ds) ds) (RcBlink.sigB root projB (dsOf e (reachD root ds) ds)) projB (csOf (reachD root ds) ds)
      (bsOf (reachD root ds) ds))) n w (sym (mangle (nameStr root))) #[] (modelMem l m)) fun r =>
        @Free.RunFreed alStart m.objects.size k r ∧
        ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → i < m.objects.size → o.frame = none →
          o.live = false := fun l => by
    have := letI : NumB := numB m.objects.size
      rcMainB_num_freedD (w := w) (padC_le C) (mRt_cnt w) (by rw [mRt_free]; exact mFreeBig_ok) hT8 hT32 hT16 hTp fi fuel
        G.frag hown hcomp hG (fun hm => hbig _ hm rfl) G.root_decl G.root_ar
        (callDecl_subD G.ok (callDecl_gate h1 hrun)) hcost (modelMem_inv (l := l) hst.inv) (modelMem_glob hst.glob)
        (hd l) n
    rw [hsz] at this
    exact this
  cases w with
  | none => exact key (2 ^ 62)
  | some c => exact key (2 ^ 64)

theorem noBigD (h : rcCheckBB e root ds projB = true) (C : Compiled) :
    ((tableGD d C e root ds projB).all fun q => q.1 != sym "pg_free_big") = true := by
  have h1 : ((tableGB e root ds projB).map (·.1)).all (fun s => s != sym "pg_free_big") = true := by
    rw [List.all_map]; exact noBigB_of_gate h
  rw [← tableGD_fst (d := d) C, List.all_map] at h1
  exact h1

/-- **The program theorem of the borrowing emitter with calls of closures on registers.** `rcFrontB_big` for the module
    `arMod alc on (loopMod lp (dirMod d ap inlineDec C))`, where `C` is the output of the emitter and `ap` the emitted
    `pg_apply_1`: VeIR's interpreter runs the module to the number `k` of the λpure program, of any size, and all other
    memory is freed; or the run of the functions fails at every call depth and fuel. The premises on the module are the
    computed checks of `rcFrontB_big` on the table `tableGD` of this module. None is added. With `d = false` the statement
    is that of `rcFrontB_big`. -/
theorem rcFrontB_big_dir (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hL : loopChk lp (tableGD d C e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGD d C e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGD d C e root ds projB) (arMod alc on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hA : arCheckLN lp (tableGD d C e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 0 (loopT lp (tableGD d C e root ds projB)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableLT alc on lp (tableGD d C e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨hfC, hn⟩ := rootB h
  obtain ⟨hl, hinc, hdec⟩ := dir_linkB (d := d) h hC hap
  exact big_end (j := 0) hT hM hN hR hK (bigChk_loop hO hA (noBigD h C) hfC hn)
    (shapedL hl hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndD hT h hC hG hrun hcost hst)) hm

/-- **`rcFrontB_big_dir` without a premise on the model's run**: `rcFrontB_big_or`. -/
theorem rcFrontB_big_dir_or (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hL : loopChk lp (tableGD d C e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGD d C e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGD d C e root ds projB) (arMod alc on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hA : arCheckLN lp (tableGD d C e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableLT alc on lp (tableGD d C e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op) ∨
    ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi (fueled fuel (loopT lp (tableGD d C e root ds projB))) n none
      (sym (mangle (nameStr root))) #[] (startW m none) = .fail op := by
  obtain ⟨hfC, hn⟩ := rootB h
  obtain ⟨hl, hinc, hdec⟩ := dir_linkB (d := d) h hC hap
  exact big_end_or (j := 0) hT hM hN hR hK (bigChk_loop hO hA (noBigD h C) hfC hn)
    (shapedL hl hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndD hT h hC hG hrun hcost hst))

end PureVeir.Proof.Loop
