module

public import PureVeir.Proof.RcFront.OwnDecl
public import PureVeir.Proof.RcFront.OwnDeriv
public import PureVeir.Proof.RcFree.ProgKnot
public import PureVeir.Proof.RcBorrow.ProgB
public import PureVeir.Proof.Arena.Gap.BorRun
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration with borrowed parameters, with number objects

The text of `callSpecCB_of_check` (`RcBorrow/ProgB.lean`, `Arena/Gap/BorRun.lean`) for the knot `knotB rt w` of a world
over a runtime `rt` with counted numbers. New hypotheses: the contracts of `rt`, the check `tagsNB` on tags, and that
the table has no `pg_free_big`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcBig (tagsNB tagsNB_sound)
open PureVeir.Proof.RcMain.Live.Bor (Dom flagsB compCB compBB tableB tableB_fst ownDeclB ownProgB rcDeclB_params
  sigT_of_B callDecl_rcProgB_link applyVal_rcProgB_link declC_of_check progP_of_check)
open PureVeir.Proof.RcMain.Live.Bor.Gap (app_free)
open PureVeir.Proof.Arena (W NumB)

variable {Cs Bs : List Name} {S : RCB.Sig} {projB : Bool}

/-- A name that is no name of the program is not in the table. -/
theorem tableB_none {ds : List (Decl .impure)} {s : String} (hs : s ∉ namesC ds Cs Bs)
    (fuel : Nat) : (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ (tableB ds S projB Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [tableB_fst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

/-- Some syntactic lemmas of `RcBorrow` have this parameter, which they do not use. -/
local instance : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable [NumM] [LiveB] [NumB] {rt : CallOracle} {w : W}

/-- What the gate says about the closures of the program. -/
theorem closB_of_check {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    {g : Name} (hg : g ∈ Cs) :
    (RCB.rcProgB (progC ds) S true projB).arity? g = some (arC ds g) ∧ g ∈ ds.map (·.name) ∧
    flagsB (progC ds) S g = List.replicate (arC ds g) true ∧ 0 < arC ds g ∧ arC ds g < 8190 ∧
    (rtF ds).cloSym g ≠ sym "pg_apply_1" ∧ ((rtF ds).cloSym g ≠ sym "pg_inc" ∧ (rtF ds).cloSym g ≠ sym "pg_dec" ∧
      (rtF ds).cloSym g ≠ sym "pg_free" ∧ (rtF ds).cloSym g ≠ sym "pg_alloc") := by
  obtain ⟨-, aC, -⟩ : _ ∧ _ ∧ _ := app_free (Cs := Cs) (Bs := Bs) (ds := ds)
    (by simp only [rcFragB, Bool.and_eq_true] at h; exact h.1.2)
  have hprog := progP_of_check h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨-, hCs⟩, -⟩, -⟩, hnm⟩ := h
  simp only [ownProgB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hown
  refine ⟨?_, (hCs g hg).1.1, hown.2 g hg, (hCs g hg).1.2, (hCs g hg).2, aC g hg, rcNames_sound (hnm _
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))).1⟩
  have ha : (RCB.rcProgB (progC ds) S true projB).arity? g = (progC ds).arity? g := by
    have hp' : (RCB.rcProgB (progC ds) S true projB).prim? g = (progC ds).prim? g := rfl
    have hd' : (RCB.rcProgB (progC ds) S true projB).decl? g =
      ((progC ds).decl? g).map (RCB.rcDeclB (progC ds) S · true projB) := rfl
    simp only [IProg.arity?, hd', hp']
    cases (progC ds).decl? g with
    | none => rfl
    | some d => simp [(rcDeclB_params (S := S) (projB := projB) (progC ds) d true).1]
  rw [ha]; exact (hprog.clos g hg).2.1

/-- A name that is no name of the program is not in a table with the names of the program. -/
theorem tab_none {ds : List (Decl .impure)} {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    {s : String} (hs : s ∉ namesC ds Cs Bs) (fuel : Nat) : (fueled fuel t).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ t.map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [hfst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

/-- The functions of a table with the names of the program. -/
theorem tab_look {ds : List (Decl .impure)} {t : List (ByteArray × MFunc)} (h : rcFragB ds Cs Bs = true)
    (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym) (fuel : Nat) {s : ByteArray} {fn : MFunc} (hm : (s, fn) ∈ t) :
    (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) := by
  simp only [rcFragB, Bool.and_eq_true] at h
  refine fueled_find fuel (find_of_mem ?_ hm)
  rw [hfst]
  exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound h.1.2)

/-- **`CallSpecCB` for every declaration of a checked program, at every level of the knot of a world**, over a table
    `t` with the names of the program, its declarations and its builtins. What the application of closures does over the
    table is the hypothesis `hap`. -/
theorem callSpecCB_of_tab [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    (htD : ∀ d ∈ ds, (sym (mangle (nameStr d.name)), (compCB (progC ds) S projB d).getD default) ∈ t)
    (htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t)
    (hap : ∀ n, (∀ m < n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB)
        (knotB rt w T fi (fueled fuel t) m) g (flagsB (progC ds) S g) (costF (RCB.rcProgB (progC ds) S true projB) g)
        (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g)) →
      ApplySpecC (rtF ds) (RCB.rcProgB (progC ds) S true projB) (knotB rt w T fi (fueled fuel t) n)
        (PapBudget (arC ds) (costF (RCB.rcProgB (progC ds) S true projB)))
        (PapPre Cs (arC ds) (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds)))) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB)
      (knotB rt w T fi (fueled fuel t) n) g (flagsB (progC ds) S g)
      (costF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g) := by
  have hno := noRC_progC h
  obtain ⟨aD, -, aB⟩ : _ ∧ _ ∧ _ := app_free (Cs := Cs) (Bs := Bs) (ds := ds)
    (by simp only [rcFragB, Bool.and_eq_true] at h; exact h.1.2)
  have hPE := primErase_progC ds
  have hprog := progP_of_check h
  have hval := cval_evalP hprog
  have h0 := h
  have hclos : ∀ g ∈ Cs, _ := fun g hg => closB_of_check h hown hg
  have hlook : ∀ s fn, (s, fn) ∈ t → (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm => tab_look h hfst fuel hm
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, -⟩, hnm⟩ := h
  simp only [ownProgB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hown
  obtain ⟨hod, -⟩ := hown
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  have hrt : ∀ s ∈ cntNames, (fueled fuel t).find? (fun q => q.1 == sym s) = none :=
    fun s hs => tab_none hfst (fun hs' => (hnm _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs)) fuel
  -- the declarations with an object signature are those of `ds`
  have hgs : ∀ f fd ps, SigT (RCB.rcProgB (progC ds) S true projB) f fd ps .obj → f ∈ ds.map (·.name) := by
    intro f fd ps hs
    obtain ⟨d, b, hd, -⟩ := sigT_of_B hs
    obtain ⟨hm, hn, -⟩ := declC_of_check h0 hd
    exact List.mem_map.2 ⟨d, hm, hn⟩
  refine callSpecCB_knot_groupJA ho hal hFB hT8 hT hT16 hTp fi (N := false) (R := rtF ds)
    (fueled fuel t) (ds.map (·.name)) (arC ds) (flagsB (progC ds) S)
    (costF (RCB.rcProgB (progC ds) S true projB)) (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds))
    (ProgAx (rtF ds) (RCB.rcProgB (progC ds) S true projB) Cs Bs (arC ds)
      (costF (RCB.rcProgB (progC ds) S true projB)) (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds)))
    rfl (tab_none hfst hbig fuel) aD ?_ fun n hP => ⟨hap n hP, ?_⟩
  · intro g hg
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
        have ht : (sym (mangle (nameStr d'.name)), fn) ∈ t := by have := htD d' hm'; rwa [hfn] at this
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
          refine ⟨_, fn, b', tys, {}, ms', fuel, RCB.borVars true S d'.name d' b, hdr, hb', by rw [e1]; exact htys, h1,
            by rw [e2]; exact hr, by rw [e3]; exact hself, by rw [ep]; exact hndp, hc, hlook _ _ ht,
            n1, n2, n3, n4, by rw [e1]; simp [arC, IProg.arity?, hd'], by rw [e1]; exact hfl, ?_, ?_⟩
          · rw [ep]
            intro y hy hyp
            have := hY y hy
            simpa [hyp] using this
          · intro c hspecs hax vs hlen _ hpre k
            rw [ep, e1]
            rw [e1] at hlen
            obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
            cases n with
            | zero => simp [callDecl] at hcall
            | succ n =>
              have hcall' := hcall
              simp only [callDecl, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true] at hcall'
              have hcost : costF (RCB.rcProgB (progC ds) S true projB) d'.name vs =
                  costCode (RCB.rcProgB (progC ds) S true projB) n (bindParams [] (declParams d') vs) b' := by
                rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp)]
                simp only [costCall, hdr, hb', e1, ep, hlen, beq_self_eq_true, ite_true]
              have hS : SpecB (rtF ds) (RCB.rcProgB (progC ds) S true projB) (flagsB (progC ds) S) c
                  Cs Bs (arC ds) := by
                refine ⟨fun f fd ps hs => hspecs f (hgs f fd ps hs), hax.1, hax.2, ?_, ?_, ?_, ?_, ?_⟩
                · intro g hg; exact ⟨rfl, rfl, by have := (hCs g hg).2; omega⟩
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
                  refine ⟨(hclos g hg).1, fun fd ps hs => ?_⟩
                  obtain ⟨d₂, b₂, -, -, -, hs₂⟩ := sigT_of_B hs
                  exact ((hprog.clos g hg).2.2 _ _ hs₂).2
              refine frag_of_own hS hsyn n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
                (invP_decl rfl htl h1 hndp hlen hvs) (Dom.params (fun x h => by simp [TEnv.find] at h)
                  (by simpa [declParams] using hlen.symm)) hcall' (Nat.le_of_eq hcost.symm)
        · cases h2
      · cases h1
    · cases h1
  · intro f hf ps ty hs
    have h1 := hBs f hf
    exact primSpecC_knotB (Pg := RCB.rcProgB (progC ds) S true projB) rfl hC hrt h1
      (by show (progC ds).prim? f = _; simp [progC, h1])
      (fun fn hfn => hlook _ _ (by have := htB f hf; rwa [hfn] at this)) (hnm _ (mB f hf)).1 (aB f hf) hs n

/-- **`CallSpecCB` for every declaration of a checked program, at every level of the knot of a world.** -/
theorem callSpecCB_of_check [NoArr] (ho : NumM.old = false) (hal : NumM.al) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtF ds) (RCB.rcProgB (progC ds) S true projB)
      (knotB rt w T fi (fueled fuel (tableB ds S projB Cs Bs)) n) g (flagsB (progC ds) S g)
      (costF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g) := by
  have hfst := tableB_fst ds S projB Cs Bs
  have hc : ∀ g ∈ Cs, _ := fun g hg => closB_of_check h hown hg
  refine callSpecCB_of_tab ho hal hC hFB hT8 hT hT16 hTp fi fuel h hown hcomp htag hbig hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨f, hf, rfl⟩)))) fun n hP => ?_
  exact applySpecC_knotB ho hal hFB hT8 hT hT16 hTp fi _ Cs (arC ds) (flagsB (progC ds) S) _ _
    (tableB_none hbig fuel) (fun g hg => (hc g hg).1) (fun g hg => (hc g hg).2.1) (fun g hg => (hc g hg).2.2.1)
    (fun _ => ⟨_, _, tab_look h hfst fuel (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (fun g hg => ⟨_, _, tab_look h hfst fuel
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hc g hg).2.2.2.1) (fun g hg => (hc g hg).2.2.2.2.2.1) (fun g hg => (hc g hg).2.2.2.2.2.2)
    (fun _ _ => rfl) (fun g hg => (hc g hg).2.2.2.2.1) n hP

end PureVeir.Proof.RcMain.Free.Bor
