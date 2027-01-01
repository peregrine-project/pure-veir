module

public import PureVeir.Proof.StrFront.Main
public import PureVeir.Proof.ArrFront.USzO
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all PureVeir.Compiler.StrSrc
import all PureVeir.Compiler.ArrUSize
import all PureVeir.Semantics.Builtins
import all Lean.Compiler.LCNF.Basic

/-!
# Programs with strings, over opaque arrays

`callDecl_str` is about the λpure program in which an array and a byte array are constructors. Here is the same for the source
`progStrO ds`, in which only the array functions and the operations on byte arrays read them. **`callDecl_strO`**: a run of it
with a number as result is a run of `progSrcO (strDs ds)`; with `callDecl_uszO` it is one of `progV (uszDs (strDs ds))`, the source
of `rcFrontO_src`. So the gate of the program theorem `lib_rcFrontSO_src_start` is `srcGateO`, without an analysis of the values.
-/

@[expose] public section

namespace PureVeir.Proof.StrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront PureVeir.Proof.ArrFront.USz
open PureVeir.Proof.ArrFront.Fl (isA opqOf?_arr)

/-! ## The source -/

/-- **The builtins of the source with strings over opaque arrays.** The operations on strings are Lean's. -/
def srcPrimsSO (f : Name) : Option (Nat × (List IVal → Option IVal)) := (strPrimsG opqB? bytO f).orElse fun _ => srcPrimsO f

/-- **The source program with strings over opaque arrays.** -/
def progStrO (ds : List (Decl .impure)) : IProg where
  decl? := (progStr ds).decl?
  prim? := srcPrimsSO

/-! ## The values -/

/-- An opaque byte array. -/
@[reducible] def bOpq : BRep := ⟨opqB?, bytO, opqB?_bytO⟩

theorem ren_opq : strRen true arrN = arrN ∧ strRen true bytN = bytN := by decide +kernel

section
variable [BRep] {π : LitMap}

theorem sV_arrO (us : List IVal) : sV π (.pap arrN us) = .pap arrN (us.map (sV π)) := by rw [sV_pap, ren_opq.1]
theorem sV_bytO (bs : List Nat) : sV π (bytO bs) = bytO bs := by
  unfold bytO
  rw [sV_pap, ren_opq.2]
  simp [Function.comp_def]

theorem relL_sV : ∀ vs : List IVal, ListRel (fun v v' => v' = sV π v) vs (vs.map (sV π))
  | [] => .nil
  | _ :: vs => .cons rfl (relL_sV vs)
theorem relL_sV_eq {vs vs' : List IVal} (h : ListRel (fun v v' => v' = sV π v) vs vs') : vs' = vs.map (sV π) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [h, ih]; rfl

/-- The pass on values respects the array functions. -/
theorem relO_sV : RelO fun v v' => v' = sV π v where
  num h := by rw [h, sV_num]
  numI n := (sV_num n).symm
  arr {v v' xs} h hx := by
    obtain rfl := opqOf?_some hx
    rw [h, sV_arrO]
    exact ⟨_, opqOf?_arr _, relL_sV xs⟩
  arrI h := by rw [relL_sV_eq h, sV_arrO]
  byt h hx := by
    obtain rfl := opqB?_some hx
    rw [h, sV_bytO]; exact hx
  bytI bs := (sV_bytO bs).symm

theorem arrO_sV {f : Name} {vs : List IVal} {w : IVal} (h : arrO f vs = some w) : arrO f (vs.map (sV π)) = some (sV π w) := by
  obtain ⟨w', h1, rfl⟩ := arrO_rel relO_sV (relL_sV vs) h
  exact h1
end

theorem kOpq : @BKeep bOpq :=
  letI := bOpq
  { sV_mkB := fun _ bs => sV_bytO bs
    rd_sV := fun {π v bs} (h : opqB? v = some bs) => show opqB? (sV π v) = some bs by
      obtain rfl := opqB?_some h
      rw [sV_bytO]; exact h }

/-! ## The simulation -/

variable {ds : List (Decl .impure)}

theorem isA_tab : ∀ f ∈ tabNs, isA (uszRen f) = false ∧ f ≠ ``Array.usize := by decide +kernel

theorem srcO_some {f : Name} (h : (srcPrimsO f).isSome) : (srcPrims f).isSome := by
  rw [srcPrimsO] at h; rw [srcPrims]
  split at h
  · rw [ite_eq_left ‹_›]; rfl
  · rw [ite_eq_right ‹_›]
    split at h
    · rw [Option.isSome_map] at h; exact h
    · exact h

theorem baseP_opq : ∀ f ∈ baseNs, srcPrimsO f = @baseP bOpq f := by
  have h1 : ∀ f ∈ baseNs, f ≠ ``Array.usize ∧ isA (uszRen f) = decide (f ∈ bytNames) := by decide +kernel
  intro f hf
  obtain ⟨h2, h3⟩ := h1 f hf
  rw [srcPrimsO, ite_eq_right h2, h3]
  revert f
  simp only [baseNs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  and_intros <;> intros <;> rfl

theorem sim_strO (hok : strOK ds = true) : @SimS bOpq (progStrO ds) (progSrcO (strDs ds)) (litsD (strKeep ds)) := by
  letI := bOpq; letI := kOpq
  refine sim_strG hok (Q := progSrcO (strDs ds)) (S := srcPrimsSO) rfl baseP_opq (fun f hf => ?_) fun f hn ar g hg => ?_
  · obtain ⟨h1, h2⟩ := isA_tab f hf
    have : srcPrimsO f = srcPrims f := by rw [srcPrimsO, srcPrims, ite_eq_right h2, ite_eq_right h2, h1]; rfl
    rw [srcPrimsSO, this]; rfl
  · have h1 : strPrimsG opqB? bytO f = none := by
      cases h1 : strPrimsG opqB? bytO f with
      | none => rfl
      | some p => exact absurd (List.mem_append.2 (.inr (strT_mem (f := f) h1))) hn
    have h2 : srcPrimsO f = some (ar, g) := by rw [srcPrimsSO, h1] at hg; exact hg
    refine ⟨srcO_some (by rw [h2]; rfl), g, h2, fun π vs w hw => ?_⟩
    rw [srcPrimsO] at h2
    split at h2
    · cases h2
      simp only at hw
      split at hw
      · obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
        obtain rfl := opqOf?_some hx
        simp only [List.map_cons, List.map_nil, sV_arrO, opqOf?_arr, Option.map_some, List.length_map, sV_num]
      · cases hw
    · split at h2
      · obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 h2
        cases hp; exact arrO_sV hw
      · exact prim_sV (not_tab hn).1 (not_tab hn).2 h2 hw

/-- **A run of the source with strings over opaque arrays** is a run of the program with byte arrays, with the same number as
    result. -/
theorem callDecl_strO (hok : strOK ds = true) {n k : Nat} {root : Name} (hroot : srcPrimsS root = none)
    (h : callDecl (progStrO ds) n root [] = .ok (.num k)) : ∃ m, callDecl (progSrcO (strDs ds)) m root [] = .ok (.num k) :=
  letI := bOpq
  letI := kOpq
  run_strG (sim_strO hok) hroot h

/-! ## The program theorem -/

open Veir Veir.Data
open PureVeir.Proof.Arena PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR PureVeir.Proof.RcMain.Live.Reu
open PureVeir.Proof.RcMain.Free.Reu.ArrS PureVeir.Proof.RcLink PureVeir.Proof.RcFront
open PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)
open PureVeir.Proof.RcRlink (srcD Kd)
open PureVeir.Proof.Used
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart

/-- **The theorem for programs with strings**, byte arrays, arrays, closures and numbers, **from a run over opaque arrays**. The
    premise `hrun` is on the source `progStrO ds`, where the operations on strings are Lean's; the emitted program is that of
    `uszDs (strDs ds)`. The gate has no analysis of the values. -/
theorem lib_rcFrontSO_src_start {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {kb : Nat} {T : MTy → TypeAttr} {on lp : Bool} {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool}
    {Yv : Name → List FVarId} {Cs Bs : List Name} {root : Name} {e : FVarId} {fc : Nat}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hstr : strOK ds = true) (hok : uszOK (strDs ds) = true) (hr : srcPrimsS root = none)
    (hS : srcGateO fc e root (uszDs (strDs ds)) dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progStrO ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op := by
  obtain ⟨m, hm⟩ := callDecl_strO hstr hr hrun
  exact lib_rcFrontO_src_start hT hM hN hR hK h hO hP hU hroot har hok (srcS_none hr).2 hS hm l hb

end PureVeir.Proof.StrFront
