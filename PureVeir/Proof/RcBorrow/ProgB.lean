module

public import PureVeir.Proof.RcBorrow.OwnDeriv
public import PureVeir.Proof.RcMain.ProgCheckP
public import PureVeir.Proof.RCBorrowPass
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCBorrow
import all Lean.Compiler.LCNF.Basic

/-!
# The specification of every declaration of a program with borrowed parameters

`P = progC ds` is the program before the pass, `S` any borrow signature, and the counted program is
`RCB.rcProgB P S true projB`. The computed checks are

* `rcFragB ds Cs Bs` of the main counting development, on the source;
* `ownProgB ds S projB Cs Bs`: the ownership check `ownB` on the output of the pass;
* `compBB ds S projB`: the emitter's `compileDecl` succeeds on the output of the pass (tested by
  `#guard`, as `compB`).

`callSpecCB_of_check`: they give `CallSpecCB` for every declaration at every level of the knot.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler

/-- The ownership flags of the parameters of `f` under `S` (`true`: owned). -/
def flagsB (P : IProg) (S : RCB.Sig) (f : Name) : List Bool := (RCB.paramFlagsB P S f).getD []

/-- The emitted function of a declaration, after the pass with borrowed parameters. -/
def compCB (P : IProg) (S : RCB.Sig) (projB : Bool) (d : Decl .impure) : Option MFunc :=
  match Compiler.compileDecl (RCB.rcProgB P S true projB) {} (RCB.rcDeclB P S d true projB) false with
  | .ok (fn, _) => some fn
  | .error _ => none

/-- The emitter succeeds on every declaration after the pass with borrowed parameters. -/
def compBB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) : Bool :=
  ds.all fun d => (compCB (progC ds) S projB d).isSome

/-- The knot's table: `tableC` for the pass with borrowed parameters. -/
def tableB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) :
    List (ByteArray × MFunc) :=
  ds.map (fun d => (sym (mangle (nameStr d.name)), (compCB (progC ds) S projB d).getD default)) ++
  (Cs.map (fun g => (sym (mangle (nameStr g) ++ "._clo"), cloLitN (mangle (nameStr g)) (arC ds g))) ++
  ((sym "pg_apply_1", applyRCLit) ::
  Bs.map (fun f => (sym (mangle (nameStr f)), (primLit f).getD default))))

theorem tableB_fst (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) :
    (tableB ds S projB Cs Bs).map (·.1) = (namesC ds Cs Bs).map sym := by
  simp [tableB, namesC, Function.comp_def]

/-- The ownership check of a declaration of the output of the pass. -/
def ownDeclB (P : IProg) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) (d : Decl .impure) : Bool :=
  match d.value, (RCB.rcDeclB P S d true projB).value with
  | .code b, .code b' =>
    let fl := flagsB P S d.name
    let Y := RCB.borVars true S d.name d b
    decide (fl.length = d.params.size) && !hasSelfTail d.name b' &&
    Y.all (fun y => !(declParams d).contains y || (selF fl (declParams d)).contains y) &&
    ownB (RCB.rcProgB P S true projB) (flagsB P S) Cs Bs Y [] (tParams [] (declParams d))
      (selT fl (declParams d)) [] 0 0 b'
  | _, _ => false

/-- **The ownership check of a program** (a kernel computation): every declaration of the output of
    the pass, and that the declarations with closures have all parameters owned. -/
def ownProgB (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) : Bool :=
  ds.all (fun d => match (progC ds).decl? d.name with
    | some d' => ownDeclB (progC ds) S projB Cs Bs d'
    | none => false) &&
  Cs.all fun g => decide (flagsB (progC ds) S g = List.replicate (arC ds g) true)

/-! ## The pass keeps signatures and values -/

variable {Cs Bs : List Name} {ar : Name → Nat} {S : RCB.Sig} {projB : Bool}

theorem rcDeclB_params (P : IProg) (d : Decl .impure) (init : Bool) :
    (RCB.rcDeclB P S d init projB).params = d.params ∧ (RCB.rcDeclB P S d init projB).type = d.type ∧
      (RCB.rcDeclB P S d init projB).name = d.name := by
  unfold RCB.rcDeclB; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The signature of a declaration of the output, from its source. -/
theorem sigT_of_B {P : IProg} {f : Name} {fd : Decl .impure} {ps : List RTy} {rt : RTy}
    (h : SigT (RCB.rcProgB P S true projB) f fd ps rt) :
    ∃ d b, P.decl? f = some d ∧ fd = RCB.rcDeclB P S d true projB ∧ d.value = .code b ∧
      SigT (RC.rcProg P true) f (RC.rcDecl P d true) ps rt := by
  obtain ⟨h1, ⟨b', h2⟩, h3, h4⟩ := h
  have h1' : (P.decl? f).map (RCB.rcDeclB P S · true projB) = some fd := h1
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h1'
  obtain ⟨e1, e2, -⟩ := rcDeclB_params (S := S) (projB := projB) P d true
  rw [e1] at h3; rw [e2] at h4
  have hc : ∃ b, d.value = .code b := by
    unfold RCB.rcDeclB at h2
    cases hv : d.value with
    | code b => exact ⟨b, rfl⟩
    | extern e => simp [hv] at h2
  obtain ⟨b, hb⟩ := hc
  have p1 : (RC.rcDecl P d true).params = d.params := by unfold RC.rcDecl; rw [hb]
  have p2 : (RC.rcDecl P d true).type = d.type := by unfold RC.rcDecl; rw [hb]
  refine ⟨d, b, hd, rfl, hb, ?_, ?_, by rw [p1]; exact h3, by rw [p2]; exact h4⟩
  · show (P.decl? f).map _ = _
    rw [hd]; rfl
  · unfold RC.rcDecl; rw [hb]; exact ⟨_, rfl⟩

theorem callDecl_rcProgB_link {P : IProg} (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    {n : Nat} {f : Name} {vs : List IVal} {w : IVal} (hvs : ∀ v ∈ vs, CValP Cs ar v)
    (hres : ∀ n w, callDecl P n f vs = .ok w → CValP Cs ar w)
    (h : callDecl (RCB.rcProgB P S true projB) n f vs = .ok w) : callDecl P n f vs = .ok w := by
  have hE := (RCPass.erase_aux (RCB.rcProgB P S true projB)
    (RCBorrowPass.primErase_rcProgB hP S true projB) n).2.2.1 f vs w h
  rw [RCBorrowPass.eraseProg_rcProgB, RCPass.eraseProg_of_noRC hno,
    eraseVals_id fun v hv => eraseVal_cvalP (hvs v hv)] at hE
  have e : w = RCPass.eraseVal w := eq_of_eraseVal_cvalP (hres _ _ hE) rfl
  rw [← e] at hE
  exact hE

theorem applyVal_rcProgB_link {P : IProg} (hP : RCPass.PrimErase P) (hno : RCPass.NoRC P)
    {n : Nat} {v x w : IVal} (hv : CValP Cs ar v) (hx : CValP Cs ar x)
    (hres : ∀ n w, applyVal P n v [x] = .ok w → CValP Cs ar w)
    (h : applyVal (RCB.rcProgB P S true projB) n v [x] = .ok w) : applyVal P n v [x] = .ok w := by
  have hE := (RCPass.erase_aux (RCB.rcProgB P S true projB)
    (RCBorrowPass.primErase_rcProgB hP S true projB) n).2.2.2 v [x] w h
  rw [RCBorrowPass.eraseProg_rcProgB, RCPass.eraseProg_of_noRC hno, eraseVal_cvalP hv,
    eraseVals_id fun u hu => by simp only [List.mem_singleton] at hu; subst hu; exact eraseVal_cvalP hx]
    at hE
  have e : w = RCPass.eraseVal w := eq_of_eraseVal_cvalP (hres _ _ hE) rfl
  rw [← e] at hE
  exact hE

/-! ## What the source check gives -/

/-- A declaration of a checked program, with the facts of its check. -/
theorem declC_of_check {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) {f : Name}
    {d : Decl .impure} (hd : (progC ds).decl? f = some d) :
    d ∈ ds ∧ d.name = f ∧ declC (progC ds) Cs Bs d = true := by
  obtain ⟨hm, hn⟩ := IProg.ofDecls_decl hd
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true] at h
  have h1 := h.1.1.1.1 d hm
  rw [hn, hd] at h1
  exact ⟨hm, hn, h1⟩

/-- The source program of a check, for the values (`cval_evalP`). -/
theorem progP_of_check {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) :
    ProgP (progC ds) (RC.rcProg (progC ds) true) (RC.paramFlags (progC ds)) Cs Bs (arC ds) := by
  have hbody : ∀ f fd ps, SigT (RC.rcProg (progC ds) true) f fd ps .obj → ∃ d b tys,
      (progC ds).decl? f = some d ∧ d.value = .code b ∧ fd = RC.rcDecl (progC ds) d true ∧
      d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧ (∀ t ∈ tys, t = .obj) ∧
      DSynP (RC.rcProg (progC ds) true) (RC.declCtx (progC ds) d true).isObj (RC.paramFlags (progC ds))
        Cs Bs (tParams [] (declParams d)) b := by
    intro f fd ps hs
    have h1 : ((progC ds).decl? f).map (RC.rcDecl (progC ds) · true) = some fd := hs.1
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h1
    obtain ⟨-, -, hc⟩ := declC_of_check h hd
    simp only [declC] at hc
    split at hc
    · rename_i b tys hv htys _
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      exact ⟨d, b, tys, hd, hv, rfl, htys, hc.1.1.1.1, dsynB_sound _ _ hc.2⟩
    · cases hc
  have h0 := h
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hds, hCs⟩, hBs⟩, hnd⟩, hnm⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · intro f fd ps hs
    obtain ⟨d, b, tys, hd, hb, -, -, -, hsyn⟩ := hbody f fd ps hs
    exact ⟨d, b, _, hd, hb, hsyn⟩
  · intro g hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := hCs g hg
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h1
    have hx := hds d hd
    split at hx
    · rename_i d' hd'
      obtain ⟨-, -, hc⟩ := declC_of_check h0 hd'
      have hcv : ∃ b tys, d'.value = .code b ∧ d'.params.toList.mapM (fun p => rtyOf p.type) = .ok tys ∧
          rtyOf d'.type = .ok .obj := by
        simp only [declC] at hc
        split at hc
        · rename_i b tys hv htys hr; exact ⟨b, tys, hv, htys, hr⟩
        · cases hc
      obtain ⟨b, tys, hb, htys, hr⟩ := hcv
      have e1 : (RC.rcDecl (progC ds) d' true).params = d'.params := by unfold RC.rcDecl; rw [hb]
      have e2 : (RC.rcDecl (progC ds) d' true).type = d'.type := by unfold RC.rcDecl; rw [hb]
      have hs : SigT (RC.rcProg (progC ds) true) d.name (RC.rcDecl (progC ds) d' true) tys .obj := by
        refine ⟨?_, ?_, by rw [e1]; exact htys, by rw [e2]; exact hr⟩
        · show ((progC ds).decl? d.name).map _ = _
          rw [hd']; rfl
        · unfold RC.rcDecl; rw [hb]; exact ⟨_, rfl⟩
      have har : (progC ds).arity? d.name = some (arC ds d.name) := by
        simp [arC, IProg.arity?, hd']
      refine ⟨⟨_, _, hs⟩, har, fun fd' ps' hs' => ?_⟩
      obtain rfl := sigT_unique hs hs'
      obtain ⟨d₂, b₂, tys₂, hd₂, -, -, ht₂, ho₂, -⟩ := hbody _ _ _ hs
      rw [hd'] at hd₂; cases hd₂
      rw [htys] at ht₂; cases ht₂
      refine ⟨ho₂, ?_⟩
      have := mapM_rtyOf_length _ _ htys
      simp only [Array.length_toList] at this
      simp [arC, IProg.arity?, hd', this]
    · cases hx
  · intro f hf ps rt hs n vs w hw
    have hfn := hBs f hf
    have hd0 : (progC ds).decl? f = none := by
      have : ((progC ds).decl? f).map _ = none := hs.1
      simpa using this
    have hpr := callDecl_prim hd0 (by simp [progC, hfn]) hw
    refine ⟨⟨n, ?_⟩, primRes_num hfn hpr⟩
    cases n with
    | zero => simp [callDecl] at hw
    | succ n =>
      have hp' : (RC.rcProg (progC ds) true).prim? f = (progC ds).prim? f := rfl
      simp only [callDecl, hd0, hs.1, hp'] at hw ⊢
      exact hw

variable [LiveB]

open Veir Veir.Data in
/-- **The computed checks give `CallSpecCB` for every declaration of the program with borrowed
    parameters, at every level of the counted knot**, for any borrow signature `S` and both choices
    of `projB`: the budget is that of the evaluation of the counted program, and the precondition is
    that the call returns. -/
theorem callSpecCB_of_check [OvfRt] {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {ds : List (Decl .impure)} (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) :
    ∀ n, ∀ g ∈ ds.map (·.name), CallSpecCB (rtC ds) (RCB.rcProgB (progC ds) S true projB)
      (knotRC T fi (fueled fuel (tableB ds S projB Cs Bs)) n) g (flagsB (progC ds) S g)
      (costF (RCB.rcProgB (progC ds) S true projB) g)
      (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds) g) := by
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
  have hlook : ∀ s fn, (s, fn) ∈ tableB ds S projB Cs Bs →
      (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == s) = some (s, fuel, fn) :=
    fun s fn hm => fueled_find fuel (find_of_mem hndt hm)
  have mD : ∀ d ∈ ds, mangle (nameStr d.name) ∈ namesC ds Cs Bs := fun d hd =>
    List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)
  have mC : ∀ g ∈ Cs, mangle (nameStr g) ++ "._clo" ∈ namesC ds Cs Bs := fun g hg =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩))
  have mB : ∀ f ∈ Bs, mangle (nameStr f) ∈ namesC ds Cs Bs := fun f hf =>
    List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨f, hf, rfl⟩)))
  have hrt : ∀ s ∈ rtNames, (fueled fuel (tableB ds S projB Cs Bs)).find? (fun q => q.1 == sym s) = none := by
    intro s hs
    rw [List.find?_eq_none]
    intro q hq
    simp only [beq_iff_eq]
    intro e
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    have : q'.1 ∈ (tableB ds S projB Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
    rw [tableB_fst] at this
    obtain ⟨s', hs', he⟩ := List.mem_map.1 this
    have hss : s' = s := sym_inj (he.trans e)
    subst hss
    exact (hnm _ hs').2 hs
  -- the declarations with an object signature are those of `ds`
  have hgs : ∀ f fd ps, SigT (RCB.rcProgB (progC ds) S true projB) f fd ps .obj → f ∈ ds.map (·.name) := by
    intro f fd ps hs
    obtain ⟨d, b, hd, -⟩ := sigT_of_B hs
    obtain ⟨hm, hn, -⟩ := declC_of_check h0 hd
    exact List.mem_map.2 ⟨d, hm, hn⟩
  refine callSpecCB_knot_progS hT8 hT hT16 hT64 hTp fi (N := false) (R := rtC ds) rfl
    (fueled fuel (tableB ds S projB Cs Bs)) (ds.map (·.name)) Cs Bs (arC ds) (flagsB (progC ds) S)
    (costF (RCB.rcProgB (progC ds) S true projB)) (PreE (RCB.rcProgB (progC ds) S true projB) Cs (arC ds))
    rfl ?_ (fun g hg => (hCs g hg).1.1) hoC ?_ (fun _ => ⟨_, _, hlook (sym "pg_apply_1") applyRCLit ?_⟩)
    ?_ (fun g hg => rcNames_sound (hnm _ (mC g hg)).1) (fun _ _ => rfl) (fun g hg => (hCs g hg).2)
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
        obtain ⟨⟨⟨⟨h1, hndp⟩, -⟩, -⟩, -⟩ := h1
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
          have hsyn := ownB_sound _ _ _ _ _ _ _ hob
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
              have hS : SpecB (rtC ds) (RCB.rcProgB (progC ds) S true projB) (flagsB (progC ds) S) c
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
              refine frag_of_own hS hsyn n w [] _ _ _ [] (fun _ h => h) (fun _ h => by cases h)
                (invP_decl rfl htl h1 hndp hlen hvs) (Dom.params (fun x h => by simp [TEnv.find] at h)
                  (by simpa [declParams] using hlen.symm)) hcall' (Nat.le_of_eq hcost.symm)
        · cases h2
      · cases h1
    · cases h1
  · intro n f hf ps rt hs
    have h1 := hBs f hf
    exact primSpecC_knot (Pg := RCB.rcProgB (progC ds) S true projB) rfl hrt h1
      (by show (progC ds).prim? f = _; simp [progC, h1])
      (fun fn hfn => hlook _ _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_map.2 ⟨f, hf, by rw [hfn]; rfl⟩))))) (hnm _ (mB f hf)).1 hs n
  · exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  · exact cloStep_lit hTp (fun g hg => ⟨_, _, hlook _ _
      (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)))⟩)
      (fun g hg => rcNames_sound (hnm _ (mC g hg)).1) (fun g hg => (hCs g hg).1.2)

end PureVeir.Proof.RcMain.Live.Bor
