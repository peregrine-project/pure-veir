module

public import PureVeir.Proof.RcReuse.ProgR
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration of a counted program with reuse: the theorem

`callSpecCB_of_checkR`: the checks of `ProgR.lean` give `CallSpecCB` for every declaration at every level
of the counted knot. The specifications of the reset and reuse functions hold at every level on their own
(`exR_knot`); they do not use the declarations of the program.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Reu

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name} [LiveB]

/-- **What the derivations use of the reset and reuse functions.** -/
structure ExR (R : RtCtx) (Pg : IProg) (F : Name → List Bool) (Cs : List Name) (ss : List Sk)
    (ar : Name → Nat) (c : Veir.CallOracle) : Prop where
  reset : ∀ f n M, spR ss f = some (.reset n M) → ResetSpecC c f n M
  reuse : ∀ f t n, spR ss f = some (.reuse t n) → ReuseSpecC R c f t n
  reuseD : ∀ t n, Sk.reuseD t n ∈ ss → CallSpecCB R Pg c (RCB.reuseName t n) (F (RCB.reuseName t n))
    (costF Pg (RCB.reuseName t n)) (PreE Pg Cs ar (RCB.reuseName t n))

omit [LiveB] in
theorem svals_rcvals {R : RtCtx} [NoKinds R] (hnat : R.nat = NatRep.none) {m : Veir.MemoryState} :
    ∀ (vs : List IVal) (as : List Nat), (∀ v ∈ vs, SVal v) → vs.length = as.length →
      (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m vs[j] as[j]) → RCVals vs
  | [], _, _, _, _ => trivial
  | v :: vs, [], _, h, _ => by simp at h
  | v :: vs, a :: as, hs, hl, hr => by
    refine ⟨RCVal.of_rel hnat v a (hs v List.mem_cons_self) (hr 0 (by simp) (by simp)), ?_⟩
    refine svals_rcvals (m := m) hnat vs as (fun u hu => hs u (List.mem_cons_of_mem _ hu)) (by simpa using hl)
      fun j h1 h2 => ?_
    have := hr (j + 1) (by simpa using h1) (by simpa using h2)
    simpa using this

open Veir Veir.Data in
/-- The reset and reuse functions meet their specifications at every level of the knot. -/
theorem exR_knot [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (hfr : FragR dr ss F Yv Cs Bs) {fns : List (ByteArray × Nat × MFunc)}
    (hlook : ∀ s ∈ ss, fns.find? (fun q => q.1 == sym (mangle (nameStr (skName s)))) =
      some (sym (mangle (nameStr (skName s))), fuel + 4, skFn s))
    (hnm : ∀ s ∈ ss, mangle (nameStr (skName s)) ∉ rcNames) (n : Nat) :
    ExR (rtR dr ss) (progR dr ss) F Cs ss (arR dr ss) (knotRC T fi fns n) := by
  cases n with
  | zero =>
    have h0 : ∀ s ∈ ss, ∀ a m, knotRC T fi fns 0 (sym (mangle (nameStr (skName s)))) a m = .fail none :=
      fun s hs a m => by
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
        exact knotRC_zero_fn n1 n2 n3 n4 a m
    refine ⟨fun f n M hsp => ⟨?_⟩, fun f t n hsp => ⟨?_⟩, fun t n hm => ⟨?_⟩⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reset hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      obtain ⟨hm, rfl⟩ := spR_reuse hsp
      rw [h0 _ hm]; exact .inl ⟨none, rfl⟩
    · intros
      have := h0 _ hm
      simp only [skName] at this
      rw [this]; exact .inl ⟨none, rfl⟩
  | succ n =>
    obtain ⟨hi, hde, hfree, hal⟩ := knotRC_rt T fi fns n
    have hs : ∀ s ∈ ss, ∀ a m, knotRC T fi fns (n + 1) (sym (mangle (nameStr (skName s)))) a m =
        runFuncCFG T (knotRC T fi fns n) (fuel + 4) (skFn s) a m := fun s hs a m => by
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
      exact knotRC_succ_fn n1 n2 n3 n4 (hlook s hs) a m
    refine ⟨fun f n M hsp => ?_, fun f t n hsp => ?_, fun t n hm => ?_⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      exact resetSpecC hT8 hT hT16 hTp fi fi (fuel + 2) hi hde hfree (fun a m => hs _ hm a m)
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact reuseSpecC hal (fuel + 2) hok.1.1 hok.1.2 hok.2 (fun a m => hs _ hm a m)
    · have hok := (hfr.sem _ hm).2
      have hsem := (hfr.sem _ hm).1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
      have hsp := reuseLitD_callSpecCB (R := rtR dr ss) (Pg := progR dr ss) (ci := RCB.reuseCI t n) (n := n)
        (Bf := costF (progR dr ss) (RCB.reuseName t n)) hT8 hT hT16 hTp fi hde hfree hal (fr := fuel)
        (fun a m => hs _ hm a m) (fun ci0 os vs h1 h2 => ?_) h0 hn ht rfl rfl rfl
      · rw [hF]
        refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud hpre => ?_⟩
        refine hsp.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud ?_
        obtain ⟨⟨kn, w, hc⟩, hvs⟩ := hpre
        obtain ⟨-, hw⟩ := callDecl_sem_inv hsem hc
        cases vs with
        | nil => cases hw
        | cons v us =>
          cases as with
          | nil => simp at hvl
          | cons a as =>
            have hus : RCVals us := by
              refine svals_rcvals (R := rtR dr ss) (m := m₀) rfl us as
                (fun u hu => (hvs u (List.mem_cons_of_mem _ hu)).sval) (by simpa using hvl) fun j h1 h2 => ?_
              have := hrel (j + 1) (by simpa using h1) (by simpa using h2)
              simpa using this
            cases hvs v List.mem_cons_self with
            | ctor ci os hlt _ _ _ =>
              simp only [semF] at hw
              split at hw
              · rename_i hcn; exact ⟨ci, os, us, rfl, hcn, hlt, hus⟩
              · cases hw
            | num => cases hw
            | pap => cases hw
            | erased => cases hw
      · refine ⟨0 + 4, ?_⟩
        rw [show RCB.reuseName (RCB.reuseCI t n).cidx n = skName (.reuseD t n) from rfl,
          callDecl_sem hsem (by simp [skArity, h2])]
        simp [semF, h1, Res.ofOption]

open Veir Veir.Data in
/-- **The computed checks give `CallSpecCB` for every declaration of a counted program with reuse, at every
    level of the counted knot**: the budget is that of the evaluation of the counted program, and the
    precondition is that the call returns. -/
theorem callSpecCB_of_checkR [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtR dr ss) (progR dr ss)
      (knotRC T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have htyp := typR_of_check hfr
  have hndt : ((tableR dr ss Cs Bs).map (·.1)).Nodup := by
    rw [tableR_fst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hfr.nodup
  have hlook : ∀ s fn, (s, fn) ∈ tableR dr ss Cs Bs →
      (fueled (fuel + 4) (tableR dr ss Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => fueled_find (fuel + 4) (find_of_mem hndt hm)
  have mD : ∀ d ∈ dr, mangle (nameStr d.name) ∈ namesR dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesR dr ss Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesR dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, mangle (nameStr (skName s)) ∈ namesR dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have hrt : ∀ s ∈ rtNames, (fueled (fuel + 4) (tableR dr ss Cs Bs)).find? (fun q => q.1 == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableR dr ss Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableR_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hfr.names _ hs').2 hs
  refine callSpecCB_knot_progS hT8 hT hT16 hT64 hTp fi (N := false) (R := rtR dr ss) rfl
    (fueled (fuel + 4) (tableR dr ss Cs Bs)) (dr.map (·.name)) Cs Bs (arR dr ss) F
    (costF (progR dr ss)) (PreE (progR dr ss) Cs (arR dr ss))
    (Ex := ExR (rtR dr ss) (progR dr ss) F Cs ss (arR dr ss)) rfl ?_
    (fun n => exR_knot hT8 hT hT16 hTp fi fuel hfr (fun s hs => hlook _ _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_right _
        (List.mem_map.2 ⟨s, hs, rfl⟩)))))) (fun s hs => (hfr.names _ (mS s hs)).1) n)
    (fun g hg => (hfr.clo g hg).1) (fun g hg => (hfr.clo g hg).2.2.2) ?_
    (fun _ => ⟨_, _, hlook (sym "pg_apply_1") applyRCLit ?_⟩)
    ?_ (fun g hg => rcNames_sound (hfr.names _ (mC g hg)).1) (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1)
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    obtain ⟨d', hm', hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    rw [← hn] at hd' ⊢
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ (mD d' hm')).1
    obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 (List.all_eq_true.1 hcomp d' hm')
    have hc : ∃ ms', Compiler.compileDecl (progR dr ss) {} d' false = .ok (fn, ms') := by
      unfold compCR at hfn
      split at hfn
      · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
      · cases hfn
    obtain ⟨ms', hc⟩ := hc
    have ht : (sym (mangle (nameStr d'.name)), fn) ∈ tableR dr ss Cs Bs :=
      List.mem_append_left _ (List.mem_map.2 ⟨d', hm', by rw [hfn]; rfl⟩)
    have htl : tys.length = d'.params.size := by simpa using mapM_rtyOf_length _ _ hdr.htys
    refine ⟨d', fn, b, tys, {}, ms', fuel + 4, Yv d'.name, hd', hdr.val, hdr.htys, hdr.obj, hdr.res, hdr.self,
      hdr.nodup, hc, hlook _ _ ht, n1, n2, n3, n4, by simp [arR, IProg.arity?, hd'], hdr.fl, hdr.bor, ?_⟩
    intro c hspecs hax vs hlen _ hpre k
    obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hd', hdr.val, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : costF (progR dr ss) d'.name vs =
          costCode (progR dr ss) n (bindParams [] (declParams d') vs) b := by
        rw [← costCall_eq_costF _ (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, hd', hdr.val, hlen, beq_self_eq_true, ite_true]
      have hS : SpecR (rtR dr ss) (progR dr ss) F c Cs Bs (spR ss) (arR dr ss) := by
        refine ⟨fun f fd ps hs hsp => ?_, hax.2.2.reset, hax.2.2.reuse, hax.1, hax.2.1, ?_, htyp⟩
        · rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
          · exact hspecs _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
          · obtain ⟨t, n, rfl⟩ := spR_none (hfr.sem s hsm).1 hsp
            exact hax.2.2.reuseD t n hsm
        · intro g hg; exact ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩
      refine frag_of_own hS hdr.own n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
        (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find]) (invP_decl rfl htl hdr.obj hdr.nodup hlen hvs)
        (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall'
        (Nat.le_of_eq hcost.symm)
  · intro n f hf ps rt hs
    have h1 := hfr.prim f hf
    exact primSpecC_knot (Pg := progR dr ss) rfl hrt h1 (by simp [progR, h1])
      (fun fn hfn => hlook _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))))
      (hfr.names _ (mB f hf)).1 hs n
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  · exact cloStep_lit hTp (fun g hg => ⟨_, _, hlook _ _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
      (fun g hg => rcNames_sound (hfr.names _ (mC g hg)).1) (fun g hg => (hfr.clo g hg).2.1)

end PureVeir.Proof.RcMain.Live.Reu
