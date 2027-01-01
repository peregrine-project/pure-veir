module

public import PureVeir.Proof.RcFrontR.Knot
public import PureVeir.Proof.RcFrontR.OwnDeriv
public import PureVeir.Proof.RcFrontR.Reuse
public import PureVeir.Proof.RcReuse.CheckR
public import PureVeir.Proof.Arena.Gap.ReuRun
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration with reset and reuse, with number objects

The text of `callSpecCB_of_checkR` (`RcReuse/CheckR.lean`, `Arena/Gap/ReuRun.lean`) for the knot `knotB rt w` of a
world over a runtime `rt` with counted numbers. New hypotheses: the contracts of `rt`, the check `tagsRB` on the tags
of the program after the pass, and that the table has no `pg_free_big`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.Reu

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Live.Bor (Dom.params)
open PureVeir.Proof.RcMain.Live.Reu (Sk skName skArity skFn semF progR callDecl_sem callDecl_sem_inv spR spR_reset
  spR_reuse spR_none progR_decl arR rtR compCR compBR tableR namesR tableR_fst skOK rcFragR FragR rcFragR_sound
  typR_of_check)
open PureVeir.Proof.RcMain.Live.Reu.Gap (app_free)
open PureVeir.Proof.Arena (W padO NumB)
open PureVeir.Proof.RcMain.Free.Bor (decMode_new knotB knotB_zero_fn knotB_succ_fn knotB_rt AlW)

attribute [local instance] rankAny

/-- Some syntactic lemmas of `RcReuse` have this parameter, which they do not use. -/
local instance liveProg : PureVeir.Proof.RcMain.Live.LiveB := ⟨False, 0⟩

variable {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
  {Cs Bs : List Name}

/-- `rtR`, with the counted numbers. -/
def rtRN (dr : List (Decl .impure)) (ss : List Sk) : RtCtx := { rtR dr ss with nat := cntRep }

instance (dr : List (Decl .impure)) (ss : List Sk) : NoKinds (rtRN dr ss) := ⟨rfl, rfl⟩

instance (dr : List (Decl .impure)) (ss : List Sk) : CntR (rtRN dr ss) := ⟨rfl⟩

/-- A name that is no name of the program is not in the table. -/
theorem tableR_none {s : String} (hs : s ∉ namesR dr ss Cs Bs) (fuel : Nat) :
    (fueled fuel (tableR dr ss Cs Bs)).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ (tableR dr ss Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [tableR_fst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

variable [NumM] [LiveB] [CntBound]

/-- The specifications of the emitted reset and reuse functions, for an oracle. -/
structure ExR (R : RtCtx) (Pg : IProg) (F : Name → List Bool) (Cs : List Name) (ss : List Sk)
    (ar : Name → Nat) (c : CallOracle) : Prop where
  reset : ∀ f n M, spR ss f = some (.reset n M) → ResetSpecC c f n M
  reuse : ∀ f t n, spR ss f = some (.reuse t n) → ReuseSpecC R c f t n
  reuseD : ∀ t n, Sk.reuseD t n ∈ ss → CallSpecCB R Pg c (RCB.reuseName t n) (F (RCB.reuseName t n))
    (costF Pg (RCB.reuseName t n)) (PreE Pg Cs ar (RCB.reuseName t n))

variable [NumB] {rt : CallOracle} {w : W}

/-- The reset and reuse functions meet their specifications at every level of the knot. -/
theorem exR_knot [NoArr] (ho : NumM.old = false) (hal : AlW w) (hFB : FreeBigOK (rt (sym "pg_free_big")))
    {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (hfr : FragR dr ss F Yv Cs Bs) {fns : List (ByteArray × Nat × MFunc)}
    (hnb : fns.find? (fun q => q.1 == sym "pg_free_big") = none)
    (hlook : ∀ s ∈ ss, fns.find? (fun q => q.1 == sym (mangle (nameStr (skName s)))) =
      some (sym (mangle (nameStr (skName s))), fuel + 4, skFn s))
    (hnm : ∀ s ∈ ss, mangle (nameStr (skName s)) ∉ rcNames)
    (hap : ∀ s ∈ ss, sym (mangle (nameStr (skName s))) ≠ sym "pg_apply_1") (n : Nat) :
    ExR (rtRN dr ss) (progR dr ss) F Cs ss (arR dr ss) (knotB rt w T fi fns n) := by
  cases n with
  | zero =>
    have h0 : ∀ s ∈ ss, ∀ a m, knotB rt w T fi fns 0 (sym (mangle (nameStr (skName s)))) a m = .fail none :=
      fun s hs a m => by
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
        exact knotB_zero_fn n1 n2 n3 n4 a m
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
    obtain ⟨hi, hde, hfree, hall⟩ := knotB_rt (T := T) (fi := fi) (w := w) (decMode_new ho) hal hFB hnb n
    have hs : ∀ s ∈ ss, ∀ a m, knotB rt w T fi fns (n + 1) (sym (mangle (nameStr (skName s)))) a m =
        runFuncCFG T (knotB rt w T fi fns n) (fuel + 4) (skFn s) a m := fun s hs a m => by
      obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm s hs)
      exact knotB_succ_fn n1 n2 n3 n4 (hap s hs) (hlook s hs) a m
    refine ⟨fun f n M hsp => ?_, fun f t n hsp => ?_, fun t n hm => ?_⟩
    · obtain ⟨hm, rfl⟩ := spR_reset hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, decide_eq_true_eq] at hok
      exact resetSpecC hT8 hT hT16 hTp (fun m => by rw [hall]; exact pgAlloc_max_fail _ rfl) fi fi (fuel + 1)
        hi hde hfree hok (fun a m => hs _ hm a m)
    · obtain ⟨hm, rfl⟩ := spR_reuse hsp
      have hok := (hfr.sem _ hm).2
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      exact reuseSpecC hall (fuel + 2) hok.1.1 hok.1.2 hok.2 (fun a m => hs _ hm a m)
    · have hok := (hfr.sem _ hm).2
      have hsem := (hfr.sem _ hm).1
      simp only [skOK, Bool.and_eq_true, decide_eq_true_eq] at hok
      obtain ⟨⟨⟨ht, hn⟩, h0⟩, hF⟩ := hok
      have hsp := reuseLitD_callSpecCB (R := rtRN dr ss) (Pg := progR dr ss) (ci := RCB.reuseCI t n) (n := n)
        (Bf := costF (progR dr ss) (RCB.reuseName t n)) hT8 hT hT16 hTp fi hde hfree hall (fr := fuel)
        (fun a m => hs _ hm a m) (fun v vs h1 h2 => ?_) h0 hn ht rfl rfl rfl
      · rw [hF]
        refine ⟨fun K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud hpre => ?_⟩
        refine hsp.spec K U G as Tx vs k m m₀ D hv hinv hgl hvl hln hrel has hbor hch hcl hbud ?_
        obtain ⟨⟨kn, w, hc⟩, hvs⟩ := hpre
        obtain ⟨-, hw⟩ := callDecl_sem_inv hsem hc
        cases vs with
        | nil => cases hw
        | cons v us =>
          have hus : SVals us := (SVals_iff us).mpr fun u hu => (hvs u (List.mem_cons_of_mem _ hu)).sval
          obtain ⟨_, _, he, hv0, -⟩ := RcMain.Live.Reu.semF_reuseD hw
          cases he
          exact ⟨v, us, rfl, RcMain.Live.Reu.CValP.rarg (hvs v List.mem_cons_self) hv0, hus, fun _ _ _ => NoKinds.plain _⟩
      · refine ⟨0 + 4, ?_⟩
        rw [show RCB.reuseName (RCB.reuseCI t n).cidx n = skName (.reuseD t n) from rfl,
          callDecl_sem hsem (by simp [skArity, h2])]
        simp [semF, h1.skArg, Res.ofOption]

omit [NumM] [LiveB] [NumB] [CntBound] in
/-- A name that is no name of the program is not in a table with the names of the program. -/
theorem tabR_none {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesR dr ss Cs Bs).map sym) {s : String}
    (hs : s ∉ namesR dr ss Cs Bs) (fuel : Nat) : (fueled fuel t).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ t.map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [hfst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

omit [NumM] [LiveB] [NumB] [CntBound] in
/-- What a table of a checked program gives for the name of an entry. -/
theorem tabR_look {t : List (ByteArray × MFunc)} (hfr : FragR dr ss F Yv Cs Bs)
    (hfst : t.map (·.1) = (namesR dr ss Cs Bs).map sym) (fuel : Nat) {s : ByteArray} {fn : MFunc} (hm : (s, fn) ∈ t) :
    (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) := by
  have hndt : (t.map (·.1)).Nodup := by
    rw [hfst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) hfr.nodup
  exact fueled_find fuel (find_of_mem hndt hm)

omit [NumM] [LiveB] [NumB] [CntBound] in
/-- What the check gives for a declaration whose closure the program builds. -/
theorem cloR_of_check (hfr : FragR dr ss F Yv Cs Bs) {g : Name} (hg : g ∈ Cs) :
    (progR dr ss).arity? g = some (arR dr ss g) ∧ mangle (nameStr g) ++ "._clo" ∉ rcNames := by
  refine ⟨?_, (hfr.names _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))).1⟩
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 (hfr.clo g hg).1
  obtain ⟨d', -, hd', -⟩ := hfr.decl d hd
  simp [arR, IProg.arity?, hd']

/-- **`CallSpecCB` for every declaration of a checked counted program with reuse over any table `t`** with the names of
    the program, its declarations, its builtins and its reset and reuse functions, given the specification of the
    `pg_apply_1` of `t` at each level (`hA`). -/
theorem callSpecCB_of_tabR [NoArr] (ho : NumM.old = false) (hal : AlW w) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) {t : List (ByteArray × MFunc)}
    (hfst : t.map (·.1) = (namesR dr ss Cs Bs).map sym)
    (htD : ∀ d ∈ dr, (sym (mangle (nameStr d.name)), (compCR dr ss d).getD default) ∈ t)
    (htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t)
    (htS : ∀ s ∈ ss, (sym (mangle (nameStr (skName s))), skFn s) ∈ t)
    (hA : ∀ n, (∀ m < n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtRN dr ss) (progR dr ss)
        (knotB rt w T fi (fueled (fuel + 4) t) m) g (F g) (costF (progR dr ss) g)
        (PreE (progR dr ss) Cs (arR dr ss) g)) →
      ApplySpecC (rtRN dr ss) (progR dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n)
        (PapBudget (arR dr ss) (costF (progR dr ss)))
        (PapPre Cs (arR dr ss) (PreE (progR dr ss) Cs (arR dr ss)))) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtRN dr ss) (progR dr ss)
      (knotB rt w T fi (fueled (fuel + 4) t) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have htyp := typR_of_check hfr
  obtain ⟨aD, -, aB, aS⟩ := app_free hfr.nodup
  have hlook : ∀ s fn, (s, fn) ∈ t → (fueled (fuel + 4) t).find? (fun q => q.1 == s) = some (s, fuel + 4, fn) :=
    fun s fn hm => tabR_look hfr hfst (fuel + 4) hm
  have mD : ∀ d ∈ dr, mangle (nameStr d.name) ∈ namesR dr ss Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesR dr ss Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩))))
  have mS : ∀ s ∈ ss, mangle (nameStr (skName s)) ∈ namesR dr ss Cs Bs := fun s hs =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))
  have hrt : ∀ s ∈ cntNames, (fueled (fuel + 4) t).find? (fun q => q.1 == sym s) = none :=
    fun s hs => tabR_none hfst (fun hs' => (hfr.names _ hs').2 ((by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs)) _
  have hprim : ∀ n, ∀ f ∈ Bs, ∀ ps ty, PrimSig (progR dr ss) f ps ty →
      PrimSpecC (rtRN dr ss) (progR dr ss) (knotB rt w T fi (fueled (fuel + 4) t) n) f ps ty := by
    intro n f hf ps ty hs
    have h1 := hfr.prim f hf
    exact primSpecC_knotB (Pg := progR dr ss) rfl hC hrt h1 (by simp [progR, h1])
      (fun fn hfn => hlook _ _ (by have := htB f hf; rwa [hfn] at this))
      (hfr.names _ (mB f hf)).1 (aB f hf) hs n
  refine callSpecCB_knot_groupJA (decMode_new ho) hal hFB hT8 hT hT16 hTp fi (N := false) (R := rtRN dr ss)
    (fueled (fuel + 4) t) (dr.map (·.name)) (arR dr ss) F
    (costF (progR dr ss)) (PreE (progR dr ss) Cs (arR dr ss))
    (ProgAx (rtRN dr ss) (progR dr ss) Cs Bs (arR dr ss) (costF (progR dr ss))
      (PreE (progR dr ss) Cs (arR dr ss)) (ExR (rtRN dr ss) (progR dr ss) F Cs ss (arR dr ss)))
    rfl (tabR_none hfst hbig _) aD ?_
    (fun n hP => ⟨hA n hP, hprim n, exR_knot ho hal hFB hT8 hT hT16 hTp fi fuel hfr (tabR_none hfst hbig _)
      (fun s hs => hlook _ _ (htS s hs)) (fun s hs => (hfr.names _ (mS s hs)).1) aS n⟩)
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
    have ht : (sym (mangle (nameStr d'.name)), fn) ∈ t := by
      have := htD d' hm'
      rwa [hfn] at this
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
      have hS : SpecR (rtRN dr ss) (progR dr ss) F c Cs Bs (spR ss) (arR dr ss) := by
        refine ⟨fun f fd ps hs hsp => ?_, hax.2.2.reset, hax.2.2.reuse, hax.1, hax.2.1, ?_, htyp⟩
        · rcases progR_decl hs.1 with ⟨hm, rfl⟩ | ⟨s, hsm, rfl, rfl⟩
          · exact hspecs _ (List.mem_map.2 ⟨fd, hm, rfl⟩)
          · obtain ⟨t, n, rfl⟩ := spR_none (hfr.sem s hsm).1 hsp
            exact hax.2.2.reuseD t n hsm
        · intro g hg; exact ⟨rfl, rfl, by have := (hfr.clo g hg).2.2.1; omega⟩
      refine frag_of_own hS hdr.own (tagsRB_sound htag hm' hdr.val) n w [] _ _ _ [] (fun _ h => h)
        (fun _ h => by cases h)
        (fun y _ t ht => by rw [tParams_find] at ht; split at ht <;> simp_all [TEnv.find])
        (PureVeir.Proof.RcMain.Live.Reu.invP_decl htl hdr.obj hdr.nodup hlen hvs)
        (Dom.params (fun x h => by simp [TEnv.find] at h) (by simpa [declParams] using hlen.symm)) hcall'
        (Nat.le_of_eq hcost.symm)

/-- **`CallSpecCB` for every declaration of a checked counted program with reuse, at every level of the knot of a
    world**: the budget is that of the evaluation of the counted program, and the precondition is that the call
    returns. -/
theorem callSpecCB_of_checkR [NoArr] (ho : NumM.old = false) (hal : AlW w) (hC : RtCnt cntRep rt)
    (hFB : FreeBigOK (rt (sym "pg_free_big"))) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true) (htag : tagsRB dr = true)
    (hbig : "pg_free_big" ∉ namesR dr ss Cs Bs) :
    ∀ n, ∀ g ∈ dr.map (·.name), CallSpecCB (rtRN dr ss) (progR dr ss)
      (knotB rt w T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n) g (F g) (costF (progR dr ss) g)
      (PreE (progR dr ss) Cs (arR dr ss) g) := by
  have hfr := rcFragR_sound h
  have hfst := tableR_fst dr ss Cs Bs
  refine callSpecCB_of_tabR ho hal hC hFB hT8 hT hT16 hTp fi fuel h hcomp htag hbig hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_map.2 ⟨f, hf, rfl⟩)))))
    (fun s hs => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map.2 ⟨s, hs, rfl⟩))))) ?_
  exact applySpecC_knotB (decMode_new ho) hal hFB hT8 hT hT16 hTp fi _ Cs (arR dr ss) F _ _ (tabR_none hfst hbig _)
    (fun g hg => (cloR_of_check hfr hg).1) (fun g hg => (hfr.clo g hg).1) (fun g hg => (hfr.clo g hg).2.2.2)
    (fun _ => ⟨_, _, tabR_look hfr hfst _ (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (fun g hg => ⟨_, _, tabR_look hfr hfst _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
    (fun g hg => (hfr.clo g hg).2.1) (app_free hfr.nodup).2.1 (fun g hg => rcNames_sound (cloR_of_check hfr hg).2)
    (fun _ _ => rfl) (fun g hg => (hfr.clo g hg).2.2.1)

end PureVeir.Proof.RcMain.Free.Reu
