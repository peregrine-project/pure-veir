module

public import PureVeir.Proof.RcFrontT.Knot
public import PureVeir.Proof.RcFrontT.OwnDeriv
public import PureVeir.Proof.RcFront.ProgB
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Every declaration of a checked program with borrowed parameters returns in the model

`callSpecCB_total`: every declaration of a program that the checks accept, called on arguments on which it returns in
λpure with a fuel below `N`, returns in the limit of the model's knot. The induction is on `N`, as in `callSpecC_evalP`
(`RcRet/Knot.lean`); the facts of the declarations are those of `callSpecCB_of_check` (`RcFront/ProgB.lean`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcBig (tagsNB tagsNB_sound)
open PureVeir.Proof.RcMain.Free.Bor (tableB_none osynN_decl)
open PureVeir.Proof.RcMain.Live.Bor (Dom flagsB compCB compBB tableB tableB_fst ownDeclB ownProgB rcDeclB_params
  sigT_of_B callDecl_rcProgB_link applyVal_rcProgB_link declC_of_check progP_of_check)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.Arena (NumB)

variable {Cs Bs : List Name} {S : RCB.Sig} {projB : Bool}

/-- Some syntactic lemmas of `RcBorrow` have this parameter, which they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable [NumM] [LiveB] [LimB] [NumB] {rt : CallOracle}

/-- **Every declaration of a checked program returns in the limit of the model's knot**, on arguments on which it returns
    in λpure, within the references and bytes of its evaluation. -/
theorem callSpecCB_total [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : RcRet.FreeBigOK (rt (sym "pg_free_big"))) {T : MTy → Veir.TypeAttr} (hT : TOK T)
    {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs) :
    ∀ N, ∀ g ∈ ds.map (·.name), CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB)
      (limK rt T (tableB ds S projB Cs Bs)) g (flagsB (progC ds) S g)
      (budF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) N g) := by
  have hno := noRC_progC h
  have hPE := primErase_progC ds
  have hprog := progP_of_check h
  have hval := cval_evalP hprog
  have h0 := h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  simp only [ownProgB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hown
  obtain ⟨hod, hoC⟩ := hown
  have hndt : ((tableB ds S projB Cs Bs).map (·.1)).Nodup := by
    rw [tableB_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound hnd)
  have hlook : ∀ s fn, (s, fn) ∈ tableB ds S projB Cs Bs → ∀ fuel,
      (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm fuel => fueled_find fuel (find_of_mem hndt hm)
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  have hrt : ∀ s ∈ cntNames, ∀ fuel, (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == sym s) = none :=
    fun s hs => tableB_none (fun hs' => (hnm _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs))
  have hCL : RtCnt cntRep (limK rt T (tableB ds S projB Cs Bs)) := limK_cnt hC hrt
  have hgs : ∀ f fd ps, SigT (RCB.rcProgB (progC ds) S true projB) f fd ps .obj → f ∈ ds.map (·.name) := by
    intro f fd ps hs
    obtain ⟨d, b, hd, -⟩ := sigT_of_B hs
    obtain ⟨hm, hn, -⟩ := declC_of_check h0 hd
    exact List.mem_map.2 ⟨d, hm, hn⟩
  intro N
  induction N with
  | zero =>
    intro g _
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ hpre => by
      obtain ⟨⟨n, w, hn, -⟩, -⟩ := hpre; omega⟩
  | succ N ih =>
    intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    have h1 := hds d hd
    have h2 := hod d hd
    split at h1
    · rename_i d' hd'
      obtain ⟨hm', hn⟩ := IProg.ofDecls_decl hd'
      rw [hd'] at h2
      rw [← hn] at hd' ⊢
      simp only [declC] at h1
      split at h1
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
        obtain ⟨⟨⟨⟨h1, hndp⟩, hio⟩, -⟩, hdsy⟩ := h1
        have hndp := nodupB_sound hndp
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm _ (mD d' hm')).1
        obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
        have hc : ∃ ms', Compiler.compileDecl (RCB.rcProgB (progC ds) S true projB) {}
            (RCB.rcDeclB (progC ds) S d' true projB) false = .ok (fn, ms') := by
          unfold compCB at hfn
          split at hfn
          · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
          · cases hfn
        obtain ⟨ms', hc⟩ := hc
        have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableB ds S projB Cs Bs :=
          List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
        obtain ⟨e1, e2, e3⟩ := rcDeclB_params (S := S) (projB := projB) (progC ds) d' true
        have ep : declParams (RCB.rcDeclB (progC ds) S d' true projB) = declParams d' := by
          simp only [declParams, e1]
        simp only [ownDeclB, hv] at h2
        split at h2
        · rename_i b₀ b' hb₀ hb'
          cases hb₀
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h2
          obtain ⟨⟨⟨hfl, hself⟩, hY⟩, hob⟩ := h2
          have hsyn := osynN_decl hd' hv htys h1 hio (dsynB_sound _ _ hdsy) (tagsNB_sound htag hm' hv) hb' hob
          have hdr : (RCB.rcProgB (progC ds) S true projB).decl? d'.name =
              some (RCB.rcDeclB (progC ds) S d' true projB) := by
            show ((progC ds).decl? d'.name).map _ = _
            rw [hd']; rfl
          have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ htys
          refine callSpecCB_of_declJ (Y := RCB.borVars true S d'.name d' b) (tys := tys) hT ho limK_runsInc
            (limK_runsDec ho) (limK_freeOK hal hFB (tableB_none hbig)) limK_alloc hdr hb' (by rw [e1]; exact htys) h1
            (by rw [e2]; exact hr) (by rw [e3]; exact hself) (by rw [ep]; exact hndp) hc
            (fun a m r hr => limK_tab n1 n2 n3 n4 (hlook _ _ ht) hr) (by rw [e1]; exact hfl) ?_ ?_
          · rw [ep]
            intro y hy hyp
            have := hY y hy
            simpa [hyp] using this
          · intro vs hlen hpre k
            rw [ep, e1]
            rw [e1] at hlen
            obtain ⟨⟨n, w, hnN, hcall⟩, hvs, hbl⟩ := hpre
            cases n with
            | zero => simp [callDecl] at hcall
            | succ n =>
              have hcall' := hcall
              simp only [callDecl, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true] at hcall'
              have hcost : budF (RCB.rcProgB (progC ds) S true projB) d'.name vs =
                  budC (RCB.rcProgB (progC ds) S true projB) n (bindParams [] (declParams d') vs) b' := by
                unfold budF budC
                rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp),
                  ← needCall_eq_needN _ (n := n + 1) (by rw [hcall]; simp)]
                simp only [costCall, needCall, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true]
              have hS : SpecB (rtF ds) (RCB.rcProgB (progC ds) S true projB) (flagsB (progC ds) S)
                  (limK rt T (tableB ds S projB Cs Bs)) Cs Bs (arC ds) N := by
                refine ⟨fun f fd ps hs => ih f (hgs f fd ps hs), ?_, ?_, ?_, ?_, ?_⟩
                · intro f hf ps ty hs
                  have h3 := hBs f hf
                  obtain ⟨b1, b2, b3, b4⟩ := rcNames_sound (hnm _ (mB f hf)).1
                  refine primSpecC_of (Pg := RCB.rcProgB (progC ds) S true projB) rfl hT hCL h3
                    (by show (progC ds).prim? f = _; simp [progC, h3]) (fun fn hfn => ?_) hs
                  rintro a m Q - - ⟨r, hr1, hr2⟩
                  exact ⟨r, limK_tab b1 b2 b3 b4 (hlook _ _ (List.mem_append_right _ (List.mem_append_right _
                    (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))) hr1, hr2⟩
                · intro n f fd ps vs w hs hv hw
                  obtain ⟨d₂, b₂, -, -, -, hs₂⟩ := sigT_of_B hs
                  have hr := fun n w h => (hval n).2.1 f _ ps vs w hs₂ hv h
                  exact hr n w (callDecl_rcProgB_link hPE hno hv hr hw)
                · intro n v x w hv hx hw
                  have hr := fun n w h => (hval n).2.2 v x w hv hx h
                  exact hr n w (applyVal_rcProgB_link hPE hno hv hx hr hw)
                · intro f hf ps rt hs n vs w hw
                  have hd0 : (progC ds).decl? f = none := by
                    have : ((progC ds).decl? f).map _ = none := hs.1
                    simpa using this
                  refine (hprog.prim f hf ps rt ⟨?_, hs.2⟩ n vs w ?_).2
                  · show ((progC ds).decl? f).map _ = none
                    rw [hd0]; rfl
                  · cases n with
                    | zero => simp [callDecl] at hw
                    | succ n =>
                      have hp' : (RCB.rcProgB (progC ds) S true projB).prim? f = (progC ds).prim? f := rfl
                      simp only [callDecl, hd0, hs.1, hp'] at hw ⊢
                      exact hw
                · intro g hg
                  obtain ⟨-, har, hsg⟩ := hprog.clos g hg
                  refine ⟨?_, fun fd ps hs => ?_⟩
                  · have ha : (RCB.rcProgB (progC ds) S true projB).arity? g = (progC ds).arity? g := by
                      have hp' : (RCB.rcProgB (progC ds) S true projB).prim? g = (progC ds).prim? g := rfl
                      have hd' : (RCB.rcProgB (progC ds) S true projB).decl? g =
                        ((progC ds).decl? g).map (RCB.rcDeclB (progC ds) S · true projB) := rfl
                      simp only [IProg.arity?, hd', hp']
                      cases (progC ds).decl? g with
                      | none => rfl
                      | some d => simp [(rcDeclB_params (S := S) (projB := projB) (progC ds) d true).1]
                    rw [ha]; exact har
                  · obtain ⟨d₂, b₂, -, -, -, hs₂⟩ := sigT_of_B hs
                    exact (hsg _ _ hs₂).2
              have hbl' : (budC (RCB.rcProgB (progC ds) S true projB) n (bindParams [] (declParams d') vs) b').b
                  < 2 ^ 64 := by rw [← hcost]; exact hbl
              refine frag_of_own hS hsyn n w [] _ _ _ [] (by omega) (fun _ h => h) (fun _ h => by cases h)
                (invP_decl rfl htl h1 hndp hlen hvs) (Dom.params (fun x h => by simp [TEnv.find] at h)
                  (by simpa [declParams] using hlen.symm)) hcall' hbl' (by rw [hcost]; bomega)
        · cases h2
      · cases h1
    · cases h1

end PureVeir.Proof.RcRet.Bor
