module

public import PureVeir.Proof.RcMain.ProgCheckP
public import PureVeir.Proof.RcFree.Src
public import PureVeir.Proof.RcFree.PrimKnot
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration of a checked program, without leaks

The text of the last parts of `RcMain/ProgKnotP` and `RcMain/ProgCheckP`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free

open PureVeir.Proof.RcBig (altNB tagsNB tagsNB_sound)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

variable {Cs Bs : List Name} {ar : Name → Nat} {Pg : IProg} {io : FVarId → Bool} [NumM] [LiveB] [NumRt]

/-- The runtime context of a program with counted number objects. -/
def rtF (ds : List (Decl .impure)) : RtCtx := { rtC ds with nat := cntRep }

instance (ds : List (Decl .impure)) : NoKinds (rtF ds) := ⟨rfl, rfl⟩

/-- The entry points of the contract are names of the runtime. -/
theorem cntNames_rt {s : String} (hs : s ∈ cntNames) : s ∈ rtNames :=
  (by decide : ∀ s ∈ cntNames, s ∈ rtNames) s hs

open Veir Veir.Data in
/-- **The counted knot of a program with builtins, join points and closures, from its
    evaluation, for any `pg_apply_1` and any companions.** `P` is the program before the pass, `gs` its declarations
    (every one with an object signature), each with the facts `EvalDeclP`; `Cs` the declarations whose closures it
    builds; `Bs` its builtins, among `natPrimsC`, with their emitted functions in the table; `hA` the specification
    of `pg_apply_1` at a level from the declarations at the levels below. A number
    of `2^63` or more is a counted number object (`cntRep`). The table has no runtime entry point: the
    knot answers one with `NumRt.rt`, whose contract is `RtCnt`. `hnb` is the check on tags. -/
theorem callSpecC_knot_evalA {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} (hN : N = false) {R : RtCtx} [NoKinds R] (hR : R.nat = cntRep) (hC : RtCnt cntRep NumRt.rt) {P : IProg}
    (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    (hnb : NumM.cnt ≠ .none → ∀ g d b, P.decl? g = some d → d.value = .code b → altNB b = true)
    (fns : List (ByteArray × Nat × MFunc)) (hfb : NoBig fns) (gs Cs Bs : List Name) (ar : Name → Nat)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs)
    (hK : ∀ g ∈ gs, EvalDeclP P Cs Bs N fns ar g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hclo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧ ar g < 8190)
    (hA : ∀ n, (∀ m < n, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) (knotRC T fi fns m) g (ar g) (costF P g)
        (PreE P Cs ar g)) →
      ApplySpecC R (RC.rcProg P true) (knotRC T fi fns n) (PapBudget ar (costF P)) (PapPre Cs ar (PreE P Cs ar)))
    (hBs : ∀ f ∈ Bs, f ∈ natPrimsC ∧ P.prim? f = impurePrims false f ∧
      mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"] ∧
      ∃ fuel, ∀ fn, primLit f = some fn → fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) :
    ∀ n, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) (knotRC T fi fns n) g (ar g) (costF P g)
      (PreE P Cs ar g) := by
  have hprog : ProgP P (RC.rcProg P true) (RC.paramFlags P) Cs Bs ar := by
    refine ⟨?_, ?_, ?_⟩
    · intro f fd ps hs
      obtain ⟨d, b, tys, -, -, -, -, hd, hb, -, -, -, -, -, -, hds, -⟩ := hK f (hgs f fd ps hs)
      exact ⟨d, b, _, hd, hb, dsynB_sound _ _ hds⟩
    · intro g hg
      have hKg := hK g (hCs g hg)
      obtain ⟨fd, ps, hs, hps, hl⟩ := hKg.sig
      refine ⟨⟨fd, ps, hs⟩, ?_, fun fd' ps' hs' => ?_⟩
      · obtain ⟨d, b, tys, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, har⟩ := hKg
        simp [IProg.arity?, hd, har]
      · obtain rfl := sigT_unique hs hs'; exact ⟨hps, hl.symm⟩
    · intro f hf ps rt hs n vs w h
      obtain ⟨hfn, hpp, -⟩ := hBs f hf
      have hd0 : P.decl? f = none := by
        have : (P.decl? f).map _ = none := hs.1
        simpa using this
      have hpr := callDecl_prim hd0 hpp h
      refine ⟨⟨n, ?_⟩, primRes_num hfn hpr⟩
      cases n with
      | zero => simp [callDecl] at h
      | succ n =>
        have hp' : (RC.rcProg P true).prim? f = P.prim? f := rfl
        simp only [callDecl, hd0, hs.1, hp'] at h ⊢
        exact h
  have hval := cval_evalP hprog
  have hprim : ∀ n, ∀ f ∈ Bs, ∀ ps rt, PrimSig (RC.rcProg P true) f ps rt →
      PrimSpecC R (RC.rcProg P true) (knotRC T fi fns n) f ps rt := by
    intro n f hf ps rt hs
    obtain ⟨hfn, hpp, hsy, fuel, hff⟩ := hBs f hf
    exact primSpecC_knot (Pg := RC.rcProg P true) hR hC hfb (fun s hs => hrt s (cntNames_rt hs)) hfn hpp hff hsy hs n
  refine callSpecC_knot_groupJA hT8 hT hT16 hT64 hTp fi fns gs ar (costF P) (PreE P Cs ar)
    (ProgAx R (RC.rcProg P true) Cs Bs ar (costF P) (PreE P Cs ar)) hN hfb ?_ fun n h => ⟨hA n h, hprim n⟩
  · intro g hg
    have hKg := hK g hg
    obtain ⟨d, b, tys, fn, ms, ms', fuel, hdP, hb, htys, hobj, hr, hnd, hC, hself, hds, hc, hf, hn1, hn2,
      hn3, hn4, har⟩ := hKg
    have hdr : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
      show (P.decl? g).map _ = _
      rw [hdP]; rfl
    have hdsyn := dsynB_sound _ _ hds
    have hfv : ∀ z ∈ RC.live (RC.declCtx P d true) b, z ∈ declParams d := by
      intro z hz
      have := fv_sub hdsyn (RC.declCtx P d true).jpFV
        (fun j u hu => by simp [RC.Ctx.jpFV, RC.declCtx] at hu) z hz
      rw [tParams_find] at this
      by_cases hzp : z ∈ declParams d
      · exact hzp
      · simp [hzp, TEnv.find] at this
    refine knotDeclJA_of_src hdr hb htys hobj hr hnd hC hfv hself hc hf hn1 hn2 hn3 hn4 har ?_
    intro c hspecs hax vs hlen _ hpre k
    obtain ⟨⟨n, w, hcall⟩, hvs⟩ := hpre
    have htl : tys.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
    cases n with
    | zero => simp [callDecl] at hcall
    | succ n =>
      have hcall' := hcall
      simp only [callDecl, hdP, hb, hlen, beq_self_eq_true, ite_true] at hcall'
      have hcost : costF P g vs = costCode P n (bindParams [] (declParams d) vs) b := by
        rw [← costCall_eq_costF P (n := n + 1) (by rw [hcall]; simp)]
        simp only [costCall, hdP, hb, hlen, beq_self_eq_true, ite_true]
      have hS : SpecP R P (RC.rcProg P true) c Cs Bs ar := by
        refine ⟨?_, ?_, ?_, hax.1, hax.2, ?_⟩
        · intro n f fd ps vs w hs hv h
          exact ⟨n, callDecl_rcProg_linkP hP hno hv (fun n w h => (hval n).2.1 f fd ps vs w hs hv h) h⟩
        · intro n v x w hv hx h
          exact ⟨n, applyVal_rcProg_linkP hP hno hv hx (fun n w h => (hval n).2.2 v x w hv hx h) h⟩
        · intro f fd ps hs
          obtain ⟨fd', ps', hs', -, hl⟩ := (hK f (hgs f fd ps hs)).sig
          obtain rfl := sigT_unique hs hs'
          rw [hl]; exact hspecs f (hgs f fd ps hs)
        · intro g hg
          obtain ⟨h1, h2, h4⟩ := hclo g hg
          exact ⟨h1, h2, by omega⟩
      exact srcLJ_of_evalP hprog hS hdsyn (fun hc => hnb hc g d b hdP hb) n w _ _ _ _ _ _ rfl rfl
        (invP_decl rfl htl hobj hnd hlen hvs) hcall' (Nat.le_of_eq hcost.symm)

omit [NumM] [LiveB] [NumRt] in
/-- The passes keep the arity of a declaration. -/
theorem arity_rcProg {P : IProg} {g : Name} {d : Decl .impure} (hd : P.decl? g = some d) :
    (RC.rcProg P true).arity? g = some d.params.size := by
  have hd' : (RC.rcProg P true).decl? g = some (RC.rcDecl P d true) := by
    show (P.decl? g).map _ = _
    rw [hd]; rfl
  simp only [IProg.arity?, hd', RC.rcDecl]
  split <;> rfl

open Veir Veir.Data in
/-- **The counted knot of a program from its evaluation**: `callSpecC_knot_evalA` when the companions `cloLitN` and
    `applyRCLit` are in the table. -/
theorem callSpecC_knot_evalP {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} (hN : N = false) {R : RtCtx} [NoKinds R] (hR : R.nat = cntRep) (hC : RtCnt cntRep NumRt.rt) {P : IProg}
    (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    (hnb : NumM.cnt ≠ .none → ∀ g d b, P.decl? g = some d → d.value = .code b → altNB b = true)
    (fns : List (ByteArray × Nat × MFunc)) (hfb : NoBig fns) (gs Cs Bs : List Name) (ar : Name → Nat)
    (hgs : ∀ f fd ps, SigT (RC.rcProg P true) f fd ps .obj → f ∈ gs)
    (hK : ∀ g ∈ gs, EvalDeclP P Cs Bs N fns ar g)
    (hCs : ∀ g ∈ Cs, g ∈ gs)
    (hclo : ∀ g ∈ Cs, R.cloSym g = sym (mangle (nameStr g) ++ "._clo") ∧ R.arity g = ar g ∧
      0 < ar g ∧ ar g < 8190 ∧
      (R.cloSym g ≠ sym "pg_inc" ∧ R.cloSym g ≠ sym "pg_dec" ∧ R.cloSym g ≠ sym "pg_free" ∧
        R.cloSym g ≠ sym "pg_alloc") ∧
      ∃ s' Fw, fns.find? (fun q => q.1 == R.cloSym g) = some (s', Fw, cloLitN (mangle (nameStr g)) (ar g)))
    (hfa : Cs ≠ [] → ∃ s F, fns.find? (fun q => q.1 == sym "pg_apply_1") = some (s, F, applyRCLit))
    (hBs : ∀ f ∈ Bs, f ∈ natPrimsC ∧ P.prim? f = impurePrims false f ∧
      mangle (nameStr f) ∉ ["pg_inc", "pg_dec", "pg_free", "pg_alloc"] ∧
      ∃ fuel, ∀ fn, primLit f = some fn → fns.find? (fun q => q.1 == sym (mangle (nameStr f))) =
        some (sym (mangle (nameStr f)), fuel, fn))
    (hrt : ∀ s ∈ rtNames, fns.find? (fun q => q.1 == sym s) = none) :
    ∀ n, ∀ g ∈ gs, CallSpecC R (RC.rcProg P true) (knotRC T fi fns n) g (ar g) (costF P g)
      (PreE P Cs ar g) :=
  callSpecC_knot_evalA hT8 hT hT16 hT64 hTp fi hN hR hC hP hno hnb fns hfb gs Cs Bs ar hgs hK hCs
    (fun g hg => ⟨(hclo g hg).1, (hclo g hg).2.1, (hclo g hg).2.2.2.1⟩)
    (applySpecC_knotS hT8 hT hT16 hTp fi fns gs Cs ar _ _ hfb (fun g hg => by
        obtain ⟨d, b, tys, -, -, -, -, hd, -, -, -, -, -, -, -, -, -, -, -, -, -, -, har⟩ := hK g (hCs g hg)
        rw [arity_rcProg hd, har]) hCs hfa
      (cloStep_lit hTp (fun g hg => (hclo g hg).2.2.2.2.2) (fun g hg => (hclo g hg).2.2.2.2.1)
        (fun g hg => (hclo g hg).2.2.1))
      (fun g hg => by
        obtain ⟨-, -, -, -, ⟨a, b, c, d⟩, _, _, hf⟩ := hclo g hg
        exact ⟨a, b, c, d, hfb.ne hf⟩) (fun g hg => (hclo g hg).2.1) (fun g hg => (hclo g hg).2.2.2.1))
    hBs hrt

omit [NumM] [LiveB] [NumRt] in
/-- A name that is no name of the program is not in a table with the names of the program. -/
theorem tabC_none {ds : List (Decl .impure)} {Cs Bs : List Name} {t : List (ByteArray × MFunc)}
    (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym) {s : String} (hs : s ∉ namesC ds Cs Bs)
    (fuel : Nat) : (fueled fuel t).find? (fun q => q.1 == sym s) = none := by
  rw [List.find?_eq_none]
  intro q hq
  simp only [beq_iff_eq]
  intro e
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have : q'.1 ∈ t.map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [hfst] at this
  obtain ⟨s', hs', he⟩ := List.mem_map.1 this
  exact hs (sym_inj (he.trans e) ▸ hs')

omit [NumM] [LiveB] [NumRt] in
/-- What a table of a checked program gives for the name of an entry. -/
theorem tabC_look {ds : List (Decl .impure)} {Cs Bs : List Name} {t : List (ByteArray × MFunc)}
    (h : rcFragB ds Cs Bs = true) (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym) (fuel : Nat) {s : ByteArray}
    {fn : MFunc} (hm : (s, fn) ∈ t) : (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) := by
  simp only [rcFragB, Bool.and_eq_true] at h
  have hndt : (t.map (·.1)).Nodup := by
    rw [hfst]
    exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound h.1.2)
  exact fueled_find fuel (find_of_mem hndt hm)

omit [NumM] [LiveB] [NumRt] in
/-- What the check gives for a declaration whose closure the program builds. -/
theorem cloC_of_check {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true) {g : Name}
    (hg : g ∈ Cs) : g ∈ ds.map (·.name) ∧ (RC.rcProg (progC ds) true).arity? g = some (arC ds g) ∧ 0 < arC ds g ∧
      arC ds g < 8190 ∧ mangle (nameStr g) ++ "._clo" ∉ rcNames := by
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, -⟩, -⟩, hnm⟩ := h
  obtain ⟨⟨h1, h2⟩, h3⟩ := hCs g hg
  refine ⟨h1, ?_, h2, h3, (hnm _ (List.mem_append_right _ (List.mem_append_left _
    (List.mem_map.2 ⟨g, hg, rfl⟩)))).1⟩
  cases hd : (progC ds).decl? g with
  | none =>
    obtain ⟨d, hm, rfl⟩ := List.mem_map.1 h1
    have := hds d hm
    rw [hd] at this; cases this
  | some d =>
    rw [arity_rcProg hd]
    simp [arC, IProg.arity?, hd]

/-- A name that is no name of the program is not in the table. -/
theorem table_none {ds : List (Decl .impure)} {Cs Bs : List Name} {s : String} (hs : s ∉ namesC ds Cs Bs)
    (fuel : Nat) : (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == sym s) = none :=
  tabC_none (tableC_fst ds Cs Bs) hs fuel

theorem noBig_table {ds : List (Decl .impure)} {Cs Bs : List Name}
    (h : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs)
    (fuel : Nat) : NoBig (fueled fuel (tableC ds Cs Bs)) := fun ho => table_none (h ho) fuel

open Veir Veir.Data in
/-- **`CallSpecC` for every declaration of a checked program over any table `t`** with the names of the program, its
    declarations and its builtins, given the specification of the `pg_apply_1` of `t` at each level (`hA`). -/
theorem callSpecC_of_tabC {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : NumM.cnt ≠ .none → tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) {t : List (ByteArray × MFunc)} (hfst : t.map (·.1) = (namesC ds Cs Bs).map sym)
    (htD : ∀ d ∈ ds, (sym (mangle (nameStr d.name)), (compC (progC ds) d).getD default) ∈ t)
    (htB : ∀ f ∈ Bs, (sym (mangle (nameStr f)), (primLit f).getD default) ∈ t)
    (hA : ∀ n, (∀ m < n, ∀ g ∈ ds.map (·.name), CallSpecC (rtF ds) (RC.rcProg (progC ds) true)
        (knotRC T fi (fueled fuel t) m) g (arC ds g) (costF (progC ds) g) (PreE (progC ds) Cs (arC ds) g)) →
      ApplySpecC (rtF ds) (RC.rcProg (progC ds) true) (knotRC T fi (fueled fuel t) n)
        (PapBudget (arC ds) (costF (progC ds))) (PapPre Cs (arC ds) (PreE (progC ds) Cs (arC ds)))) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecC (rtF ds) (RC.rcProg (progC ds) true)
      (knotRC T fi (fueled fuel t) n) g (arC ds g) (costF (progC ds) g)
      (PreE (progC ds) Cs (arC ds) g) := by
  have hno := noRC_progC h
  have hlook : ∀ s fn, (s, fn) ∈ t → (fueled fuel t).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm => tabC_look h hfst fuel hm
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mB :∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  refine callSpecC_knot_evalA hT8 hT hT16 hT64 hTp fi (N := false) rfl (R := rtF ds) rfl hC
    (primErase_progC ds) hno (fun hc g d b hd hb => tagsNB_sound (htag hc) (IProg.ofDecls_decl hd).1 hb)
    (fueled fuel t) (fun ho => tabC_none hfst (hbig ho) fuel) (ds.map (·.name)) Cs Bs (arC ds) ?_ ?_
    (fun g hg => (hCs g hg).1.1) (fun g hg => ⟨rfl, rfl, (hCs g hg).2⟩) hA ?_ ?_
  · intro f fd ps hs
    have hd := hs.1
    cases h' : (progC ds).decl? f with
    | none =>
      have : (RC.rcProg (progC ds) true).decl? f = none := by
        show ((progC ds).decl? f).map _ = none; rw [h']; rfl
      rw [this] at hd; cases hd
    | some d' =>
      obtain ⟨hm, hn⟩ := IProg.ofDecls_decl h'
      exact List.mem_map.2 ⟨d', hm, hn⟩
  · intro g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hg
    have h1 := hds d hd
    split at h1
    · rename_i d' hd'
      obtain ⟨hm', hn⟩ := IProg.ofDecls_decl hd'
      simp only [declC] at h1
      split at h1
      · rename_i b tys hv htys hr
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.all_eq_true] at h1
        obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h1
        obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hnm _ (mD d' hm')).1
        have hs := List.all_eq_true.1 hcomp d' hm'
        obtain ⟨fn, hfn⟩ := Option.isSome_iff_exists.1 hs
        have hc : ∃ ms', Compiler.compileDecl (RC.rcProg (progC ds) true) {} (RC.rcDecl (progC ds) d' true)
            false = .ok (fn, ms') := by
          unfold compC at hfn
          split at hfn
          · rename_i fn' ms' hc; cases hfn; exact ⟨ms', hc⟩
          · cases hfn
        obtain ⟨ms', hc⟩ := hc
        have ht : (sym (mangle (nameStr d'.name)), fn) ∈ t := by
          have := htD d' hm'
          rwa [hfn] at this
        rw [← hn]
        refine ⟨d', b, tys, fn, {}, ms', fuel, by rw [hn]; exact hd', hv, htys, h1, hr, nodupB_sound h2, h3,
          h4, h5, hc, hlook _ _ ht, n1, n2, n3, n4, ?_⟩
        have : (progC ds).decl? d'.name = some d' := by rw [hn]; exact hd'
        simp [arC, IProg.arity?, this]
      · cases h1
    · cases h1
  · intro f hf
    have h1 := hBs f hf
    refine ⟨h1, by simp [progC, h1], (hnm _ (mB f hf)).1, fuel, fun fn hfn => hlook _ _ ?_⟩
    have := htB f hf
    rwa [hfn] at this
  · exact fun s hs => tabC_none hfst (fun hs' => (hnm _ hs').2 hs) fuel

open Veir Veir.Data in
/-- **The computed check gives `CallSpecC` for every declaration of the program, at every level of
    the counted knot**, with the budget of its evaluation (`costF`) and the precondition that the
    call returns (`PreE`). -/
theorem callSpecC_of_rcCheck {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcFragB ds Cs Bs = true)
    (hcomp : compB ds = true) (htag : NumM.cnt ≠ .none → tagsNB ds = true)
    (hbig : NumM.old = false → "pg_free_big" ∉ namesC ds Cs Bs)
    (hC : RtCnt cntRep NumRt.rt) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecC (rtF ds) (RC.rcProg (progC ds) true)
      (knotRC T fi (fueled fuel (tableC ds Cs Bs)) n) g (arC ds g) (costF (progC ds) g)
      (PreE (progC ds) Cs (arC ds) g) := by
  have hfst := tableC_fst ds Cs Bs
  have hf : ∀ g (hg : g ∈ Cs), _ := fun g hg => tabC_look h hfst fuel
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))
  have hr : ∀ g ∈ Cs, _ := fun g hg => rcNames_sound (cloC_of_check h hg).2.2.2.2
  refine callSpecC_of_tabC hT8 hT hT16 hT64 hTp fi fuel h hcomp htag hbig hC hfst
    (fun d hd => List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))
    (fun f hf => List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
      (List.mem_map.2 ⟨f, hf, rfl⟩)))) ?_
  exact applySpecC_knotS hT8 hT hT16 hTp fi _ _ Cs (arC ds) _ _ (noBig_table hbig fuel)
    (fun g hg => (cloC_of_check h hg).2.1) (fun g hg => (cloC_of_check h hg).1)
    (fun _ => ⟨_, _, tabC_look h hfst fuel (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self))⟩)
    (cloStep_lit hTp (fun g hg => ⟨_, _, hf g hg⟩) hr (fun g hg => (cloC_of_check h hg).2.2.1))
    (fun g hg => ⟨(hr g hg).1, (hr g hg).2.1, (hr g hg).2.2.1, (hr g hg).2.2.2, (noBig_table hbig fuel).ne (hf g hg)⟩)
    (fun _ _ => rfl) (fun g hg => (cloC_of_check h hg).2.2.2.1)

end PureVeir.Proof.RcMain.Free
