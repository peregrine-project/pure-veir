module

public import PureVeir.Proof.ArrFront.PartA
public import PureVeir.Proof.ArrFront.TotalA
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem from a run over opaque arrays

`rcFrontA_src` starts from a run of the λpure program in which an array is the constructor `Array.mk` on a list. A `match` on
an array has a value there and none in the compiled program, so that theorem needs the analysis `flowA`, which shows that no
array is taken for a constructor. The analysis can refuse a correct program.

Here the run is over opaque arrays: `progV ds` is the λpure program in which an array is a value of its own, that only the
array functions `arrMem` read. A `match` on an array or a projection from one has no result in it. So the premise that the
program returns a number has the condition in it, and the gate `srcGateO` has no analysis: it is `srcA`, the comparison `fwdBA`
and a condition on names.

**`rcFrontO_src`**, `rcFrontO_src_start`, `used_rcFrontO_src`, `used_rcFrontO_src_start`.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR
open PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)
open PureVeir.Proof.RcRlink (srcD)
open PureVeir.Proof.Used
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.ArrFront.Fl (progS isA isA_mem opqOf?_arr)

attribute [local instance] cntStart

/-! ## The program over opaque arrays -/

/-- **The λpure program over opaque arrays**: the declarations `ds` with the full table of builtins, where the array functions
    have their meaning on opaque arrays. -/
def progV (ds : List (Decl .impure)) : IProg :=
  { decl? := (IProg.ofDecls ds).decl?,
    prim? := fun f => if isA f then (impurePrims false f).map fun p => (p.1, arrO f) else impurePrims false f }

/-! ## Two relations -/

theorem relO_VR (e : FVarId) : RelO (VR e) where
  num h := by cases h; rfl
  numI n := .num n
  arr h hx := by
    obtain rfl := opqOf?_some hx
    cases h with | pap _ _ us' h => exact ⟨us', opqOf?_arr us', h⟩
  arrI h := .pap _ _ _ h
  byt h hx := by
    obtain rfl := opqB?_some hx
    cases h with | pap _ _ us' h => rw [nums_VR h, ← hx]
  bytI bs := .pap _ _ _ (nums_VR_refl bs)

theorem relO_in {S : Name → Prop} (h1 : S arrN) (h2 : S bytN) : RelO (fun v v' => v = v' ∧ VIn S v) where
  num h := h.1.symm
  numI n := ⟨rfl, .num n⟩
  arr {v v' xs} h hx := by
    obtain ⟨rfl, hv⟩ := h
    refine ⟨xs, hx, relL_diag ?_⟩
    obtain rfl := opqOf?_some hx
    cases hv with | pap _ _ _ h => exact h
  arrI h := by
    obtain ⟨rfl, hin⟩ := relL_diag_in h
    exact ⟨rfl, .pap _ _ h1 hin⟩
  byt h hx := h.1 ▸ hx
  bytI bs := ⟨rfl, .pap _ _ h2 fun u hu => by obtain ⟨n, -, rfl⟩ := List.mem_map.1 hu; exact .num n⟩

/-! ## The source of the passes -/

variable {ds dr : List (Decl .impure)} {ss : List Sk} {e : FVarId} {root : Name}

/-- The builtins of `progS`. -/
theorem progS_cases {f : Name} {ar : Nat} {g : List IVal → Option IVal} (h : (progS ds).prim? f = some (ar, g)) :
    (isA f = true ∧ g = arrO f) ∨ (isA f = false ∧ f ∈ natPrimsC ∧ impurePrims false f = some (ar, g)) := by
  simp only [progS] at h
  split at h
  · rename_i hA
    obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 h
    cases hp; exact .inl ⟨hA, rfl⟩
  · rename_i hA
    split at h
    · exact .inr ⟨by simpa using hA, ‹_›, h⟩
    · cases h

theorem primVR_progS (e : FVarId) (ds : List (Decl .impure)) : PrimVR e (progS ds) := by
  intro f ar g h vs vs' w hv hw
  rcases progS_cases h with ⟨-, rfl⟩ | ⟨-, hf, hp⟩
  · exact arrO_rel (relO_VR e) hv hw
  · exact (primNum_progC ds).rel f ar g (by simp only [progC, hf, ite_true]; exact hp) vs vs' w hv hw

/-- The pass for erased arguments changes no numeric result over opaque arrays. -/
theorem callDecl_subO (hok : ds.all (okD e) = true) {n : Nat} {f : Name} {k : Nat}
    (h : callDecl (progS ds) n f [] = .ok (.num k)) :
    callDecl (progS (ds.map (subD e))) (2 * n) f [] = .ok (.num k) := by
  have hd : ∀ f, (progS (ds.map (subD e))).decl? f = ((progS ds).decl? f).map (subD e) := by
    intro f
    show (ds.map (subD e)).find? _ = (ds.find? _).map _
    rw [List.find?_map]
    congr 2
    funext d
    simp [subD_name]
  obtain ⟨v', h1, h2⟩ := (sub_aux hd rfl (primVR_progS e ds)
    (fun f d hf => List.all_eq_true.1 hok d (IProg.ofDecls_decl hf).1) n).2.2.1 f [] [] _ .nil h
  cases h2
  exact h1

/-- No builtin has the name of an opaque value. -/
theorem prim_opN : ∀ g, ArrF.opN g = true → (progV ds).prim? g = none ∧ (progS ds).prim? g = none := by
  have h1 : isA arrN = false ∧ isA bytN = false := by decide +kernel
  have h2 : arrN ∉ natPrimsC ∧ bytN ∉ natPrimsC := by decide +kernel
  have h3 : impurePrims false arrN = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  have h4 : impurePrims false bytN = none := Option.isNone_iff_eq_none.1 (by decide +kernel)
  refine opN_both ?_ ?_
  · simp [progV, progS, h1.1, h2.1, h3]
  · simp [progV, progS, h1.2, h2.2, h4]

/-- **The condition on names**: no declaration is called `pg_inc` or `pg_dec`; these are the names of the opaque values. -/
def namesO (ds : List (Decl .impure)) : Bool := ds.all fun d => !opN d.name

theorem decl_opN (h : namesO ds = true) {g : Name} (hg : opN g = true) : (progC ds).decl? g = none :=
  List.find?_eq_none.2 fun d hd hn => by
    have := List.all_eq_true.1 h d hd
    rw [beq_iff_eq.1 hn, hg] at this; cases this

/-- **A run over opaque arrays** with all builtins is a run of the source of the passes. -/
theorem callDecl_srcO (h : srcA e root ds = true) (hN : namesO ds = true) {n k : Nat}
    (hr : callDecl (progV ds) n root [] = .ok (.num k)) :
    callDecl (progS (srcD e root ds)) (2 * n) root [] = .ok (.num k) := by
  simp only [srcA, closedB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, -⟩ := h
  have hK : namesO (keep (reachD root ds) ds) = true :=
    List.all_eq_true.2 fun d hd => List.all_eq_true.1 hN d (List.mem_filter.1 hd).1
  have hb : ∀ f, f ∈ reachD root ds → (progC ds).decl? f = none → f ∈ arrPrims := fun f hf hn =>
    h4 f (List.mem_filter.2 ⟨hf, by rw [hn]; rfl⟩)
  have hp : ∀ f, f ∈ arrPrims → (progV ds).prim? f = (progS (keep (reachD root ds) ds)).prim? f := fun f hf => by
    cases hA : isA f with
    | true => simp [progV, progS, hA]
    | false =>
      have hf : f ∈ natPrimsC := by
        rcases List.mem_append.1 hf with hf | hf
        · exact hf
        · rw [show isA f = true from decide_eq_true hf] at hA; cases hA
      simp [progV, progS, hA, hf]
  refine callDecl_subO (List.all_eq_true.2 h3) (callDecl_agree (S := fun f => f ∈ reachD root ds ∨ opN f = true)
    (P := progV ds) ⟨fun f hf => ?_, fun f hf hn => ?_, fun f d b hf hd hv g hg => ?_, fun f hf hn ar g hg vs w hvs hw => ?_⟩
    (.inl (by simpa using h1)) hr)
  · rcases hf with hf | hf
    · exact (keep_decl hf).symm
    · exact (decl_opN hN hf).trans (decl_opN hK hf).symm
  · rcases hf with hf | hf
    · exact hp f (hb f hf hn)
    · rw [(prim_opN f hf).1, (prim_opN f hf).2]
  · rcases hf with hf | hf
    · have := h2 f hf g (by unfold refsN; rw [show (progC ds).decl? f = some d from hd]; exact (mem_refsD hv).2 hg)
      exact .inl (by simpa using this)
    · rw [show (progV ds).decl? f = none from decl_opN hN hf] at hd; cases hd
  · rcases hf with hf | hf
    · rw [hp f (hb f hf hn)] at hg
      rcases progS_cases hg with ⟨-, rfl⟩ | ⟨-, hm, hq⟩
      · obtain ⟨w', -, h5⟩ := arrO_rel (relO_in (.inr opN_arr) (.inr opN_byt)) (relL_diag hvs) hw
        exact h5.2
      · obtain ⟨-, m, rfl⟩ := primNum_progC ds f ar g (by simp only [progC, hm, ite_true]; exact hq) vs w hw
        exact .num m
    · rw [(prim_opN f hf).1] at hg; cases hg

/-! ## The gate -/

/-- **The check that the counted program follows the λpure program over opaque arrays**: the reached names and the pass for
    erased arguments, the names, the comparison of each declaration. There is no analysis of the values. -/
def srcGateO (fc : Nat) (e : FVarId) (root : Name) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  srcA e root ds && namesO ds && ((srcD e root ds).all fun d => !isA d.name) && fwdBA fc (srcD e root ds) dr ss

variable {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name} {fc : Nat}

/-- What the simulation asks of the two programs. -/
theorem fsimO (hF : FragA dr ss F Yv Cs Bs) (hA : (ds.all fun d => !isA d.name) = true) (hN : namesO ds = true)
    (h2 : fwdBA fc ds dr ss = true) : FSimA ds dr ss := by
  refine ⟨fwdBA_sound h2, fun s hs => ?_, fun e he => (hF.mem e he).1 arrO, fun f hf => ?_, fun g hg => ?_,
    fun f hf ha hn => ?_⟩
  · simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact (hF.sk s (List.mem_of_find?_eq_some hs.1.1.2)).1 arrO
  · refine List.find?_eq_none.2 fun d hd hn => ?_
    have := List.all_eq_true.1 hA d hd
    rw [beq_iff_eq.1 hn, hf] at this; cases this
  · unfold IProg.arity?
    rw [show (progS ds).decl? g = none from decl_opN hN hg, (prim_opN g hg).2]; rfl
  · have hn := List.find?_eq_none.1 hn
    refine List.find?_eq_none.2 fun d hd hdn => ?_
    rcases List.mem_append.1 hd with hd | hd
    · exact hn d (List.mem_append_left _ hd) hdn
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hd
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
        exact hn (semDecl s) (List.mem_append_right _ (List.mem_map_of_mem hs)) hdn
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        have hdn : c.name = f := beq_iff_eq.1 hdn
        have : isA f = true := decide_eq_true (List.mem_map.2 ⟨c, hc, hdn⟩)
        rw [ha] at this; cases this

theorem namesO_srcD (h : namesO ds = true) : namesO (srcD e root ds) = true := by
  refine List.all_eq_true.2 fun d' hd' => ?_
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
  rw [subD_name]
  exact List.all_eq_true.1 h d (List.mem_filter.1 hd).1

/-- **The counted program returns the number that the λpure program returns over opaque arrays.** -/
theorem counted_runO (hF : FragA dr ss F Yv Cs Bs) (h : srcGateO fc e root ds dr ss = true) {n k : Nat}
    (hrun : callDecl (progV ds) n root [] = .ok (.num k)) : ∃ m, callDecl (progO dr ss) m root [] = .ok (.num k) := by
  simp only [srcGateO, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hroot : root ∈ (srcD e root ds).map (·.name) := by
    simp only [srcA, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2
  exact ret_of_opq (fsimO hF h3 (namesO_srcD h2) h4) hroot (callDecl_srcO h1 h2 hrun)

/-! ## The program theorems -/

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {on lp : Bool}

/-- **The program theorem for arrays, closures and numbers of any size, from a run over opaque arrays**: `rcFrontA_src` with
    the gate `srcGateO`, which has no analysis of the values. -/
theorem rcFrontO_src (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateO fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨m', h'⟩ := counted_runO (rcFragA_sound h) hS hrun
  exact rcFrontA_big hT hM hN hR hK h hO hP hroot har h' hinv hgl hnla

/-- **`rcFrontO_src` from the memory of the module.** -/
theorem rcFrontO_src_start (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateO fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op := by
  obtain ⟨m', h'⟩ := counted_runO (rcFragA_sound h) hS hrun
  exact rcFrontA_big_start hT hM hN hR hK h hO hP hroot har h' l hb

end

variable {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray} {kb : Nat}
  {T : MTy → TypeAttr} {on lp : Bool}

/-- **`rcFrontO_src` for the part of the module that a run can reach.** -/
theorem used_rcFrontO_src (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateO fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[] m = .fail op :=
  have hW := partB_sound hU
  (rcFrontO_src (M := wholeP K M M') hT (whole_rc hW.2.1 hM.alloc hM.free) (whole_num hW.2.1 hN.alloc hN.free) hR
    (whole_runs hW.1 hW.2.1 hK) h hO hP hroot har hS hrun hinv hgl hnla).imp_left (part_run hU hm)

/-- **`used_rcFrontO_src` from the memory of the part.** -/
theorem used_rcFrontO_src_start (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateO fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op :=
  used_rcFrontO_src hT hM hN hR hK h hO hP hU hroot har hS hrun (ofModule_ok M' l hb).1 (ofModule_ok M' l hb).2
    (nla_ofModule M' l) (gin_ofModule (partB_sound hU).2.2.1 l)

end PureVeir.Proof.ArrFront
