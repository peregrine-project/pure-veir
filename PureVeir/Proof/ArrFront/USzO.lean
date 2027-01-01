module

public import PureVeir.Proof.ArrFront.USz
public import PureVeir.Proof.ArrFront.Opq
import all Init.Prelude
import all Init.Core
import all Init.Meta.Defs
import all PureVeir.Semantics.Builtins
import all PureVeir.Compiler.RC
import all Lean.Compiler.LCNF.Basic

/-!
# Indices of the type `USize`, over opaque arrays

`callDecl_usz` is about the λpure program in which an array is a constructor on a list. Here is the same for the program over
opaque arrays: `progSrcO ds` is the source with `USize` indices in which only the array functions read an array.
**`callDecl_uszO`**: a run of it with a number as result is a run of `progV (uszDs ds)`, the source of `rcFrontO_src`.
So the gate of the program theorem `lib_rcFrontO_src_start` is `srcGateO`, without an analysis of the values.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront.USz

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Proof PureVeir.Proof.RcMain PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.ArrFront.Fl (isA opqOf?_arr)

/-! ## The source -/

/-- **The builtins of the source over opaque arrays.** An operation with an index of type `USize` is that with a number. -/
def srcPrimsO (f : Name) : Option (Nat × (List IVal → Option IVal)) :=
  if f = ``Array.usize then
    some (2, fun | [_, a] => (opqOf? a).map (.num <| ·.length % 2 ^ System.Platform.numBits) | _ => none)
  else if isA (uszRen f) then (impurePrims false f).map fun p => (p.1, arrO (uszRen f)) else impurePrims false f

/-- **The source program over opaque arrays.** -/
def progSrcO (ds : List (Decl .impure)) : IProg where
  decl? := (progSrc ds).decl?
  prim? := srcPrimsO

/-! ## The values -/

theorem relL_uV : ∀ vs : List IVal, ListRel (fun v v' => v' = uV v) vs (vs.map uV)
  | [] => .nil
  | _ :: vs => .cons rfl (relL_uV vs)

theorem relL_uV_eq {vs vs' : List IVal} (h : ListRel (fun v v' => v' = uV v) vs vs') : vs' = vs.map uV := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [h, ih]; rfl

theorem uV_arrO (us : List IVal) : uV (.pap arrN us) = .pap arrN (us.map uV) := by
  rw [uV_pap, show uszRen arrN = arrN from rfl]
theorem uV_bytO (bs : List Nat) : uV (bytO bs) = bytO bs := by
  unfold bytO
  rw [uV_pap, show uszRen bytN = bytN from rfl]
  simp [Function.comp_def]

/-- The pass on values respects the array functions. -/
theorem relO_uV : RelO fun v v' => v' = uV v where
  num h := by rw [h, uV_num]
  numI n := (uV_num n).symm
  arr {v v' xs} h hx := by
    obtain rfl := opqOf?_some hx
    rw [h, uV_arrO]
    exact ⟨_, opqOf?_arr _, relL_uV xs⟩
  arrI h := by rw [relL_uV_eq h, uV_arrO]
  byt h hx := by
    obtain rfl := opqB?_some hx
    rw [h, uV_bytO]; exact hx
  bytI bs := (uV_bytO bs).symm

theorem arrO_uV {f : Name} {vs : List IVal} {w : IVal} (h : arrO f vs = some w) : arrO f (vs.map uV) = some (uV w) := by
  obtain ⟨w', h1, rfl⟩ := arrO_rel relO_uV (relL_uV vs) h
  exact h1

/-! ## The simulation -/

variable {ds : List (Decl .impure)}

theorem isA_usz : ∀ f ∈ uszNs, isA (uszRen f) = false := by decide +kernel
theorem isA_nat : ∀ f ∈ [``Nat.decLt, ``Nat.decLe, ``Nat.decEq, ``Nat.add, ``Nat.sub, ``Nat.mul, ``Nat.mod], isA f = false := by
  decide +kernel
theorem isA_get : isA ``Array.getInternal = true ∧ isA ``Array.set = true ∧ isA ``Array.size = true := by decide +kernel

theorem sim_uszO (hok : uszOK ds = true) : Sim (progSrcO ds) (progV (uszDs ds)) := by
  refine sim_uszG hok (S := srcPrimsO) rfl (fun f hf => by simp only [progV, isA_nat f hf]; rfl) (fun f hf => ?_)
    fun f hf ar g hp => ?_
  · have hu : f ≠ ``Array.usize := by rintro rfl; simp [uszNs] at hf
    rw [srcPrimsO, srcPrims, ite_eq_right hu, ite_eq_right hu, isA_usz f hf]; rfl
  rcases ren_cases hf with rfl | rfl | rfl | ⟨hu, hf⟩
  · rw [srcPrimsO, ite_eq_left rfl] at hp; cases hp
    have hp : (progV (uszDs ds)).prim? ``Array.size = some (2, arrO ``Array.size) := by
      simp only [progV, isA_get.2.2, ite_true]; rfl
    obtain ⟨h1, h2⟩ := size_uszG hok (Q := progV (uszDs ds)) rfl
      (fns_uszG hok rfl fun f hf => by simp only [progV, isA_nat f hf]; rfl) hp
    refine ⟨h1, fun vs w _ hw => ?_⟩
    simp only at hw
    split at hw
    · rename_i u v _
      obtain ⟨xs, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain rfl := opqOf?_some hx
      rw [uV_num, ← List.length_map (as := xs) uV]
      exact h2 (uV u) (uV (.pap arrN xs)) _ (by simp only [arrO, uV_arrO, opqOf?_arr, Option.map_some])
    · cases hw
  · have hq : (progV (uszDs ds)).prim? ``Array.getInternal = some (ar, g) := by
      rw [← hp, srcPrimsO, ite_eq_right (by simp)]; simp only [progV, uszRen, isA_get.1, ite_true]; rfl
    have hg : g = arrO ``Array.getInternal := by
      simp only [progV, isA_get.1, ite_true] at hq
      obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 hq
      cases hp; rfl
    have := prim_uszG hok (Q := progV (uszDs ds)) rfl (f := ``Array.getInternal)
      (by rw [srcPrims, ite_eq_right (by simp)]; rfl) hq
    exact ⟨this.1, fun vs w hl hw => this.2 vs w hl (by subst hg; exact arrO_uV hw)⟩
  · have hq : (progV (uszDs ds)).prim? ``Array.set = some (ar, g) := by
      rw [← hp, srcPrimsO, ite_eq_right (by simp)]; simp only [progV, uszRen, isA_get.2.1, ite_true]; rfl
    have hg : g = arrO ``Array.set := by
      simp only [progV, isA_get.2.1, ite_true] at hq
      obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 hq
      cases hp; rfl
    have := prim_uszG hok (Q := progV (uszDs ds)) rfl (f := ``Array.set)
      (by rw [srcPrims, ite_eq_right (by simp)]; rfl) hq
    exact ⟨this.1, fun vs w hl hw => this.2 vs w hl (by subst hg; exact arrO_uV hw)⟩
  · rw [srcPrimsO, ite_eq_right hu, hf] at hp
    have h1 : (srcPrims f).isSome := by
      rw [srcPrims, ite_eq_right hu]
      split at hp
      · obtain ⟨p, h, -⟩ := Option.map_eq_some_iff.1 hp; rw [h]; rfl
      · rw [hp]; rfl
    have := prim_uszG hok (Q := progV (uszDs ds)) rfl h1 hp
    rw [hf]
    refine ⟨this.1, fun vs w hl hw => this.2 vs w hl ?_⟩
    split at hp
    · obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 hp
      cases hp; exact arrO_uV hw
    · exact prim_uV hp hw

/-- **A run of the source with `USize` indices over opaque arrays** is a run of the program without them, with the same number
    as result. -/
theorem callDecl_uszO (hok : uszOK ds = true) {n k : Nat} {root : Name} (hroot : srcPrims root = none)
    (h : callDecl (progSrcO ds) n root [] = .ok (.num k)) :
    callDecl (progV (uszDs ds)) (cU + n) root [] = .ok (.num k) := by
  have := (sim_aux (sim_uszO hok) n).2.2.1 root [] _ h
  rwa [ren_self hroot, uV_num] at this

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

/-- **The theorem for programs with Lean's own loops over arrays, from a run over opaque arrays**: `used_rcFrontO_src_start` for
    the declarations `ds` with `USize` indices. The gate has no analysis of the values. -/
theorem lib_rcFrontO_src_start {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {kb : Nat} {T : MTy → TypeAttr} {on lp : Bool} {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool}
    {Yv : Name → List FVarId} {Cs Bs : List Name} {root : Name} {e : FVarId} {fc : Nat}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hok : uszOK ds = true) (hr : srcPrims root = none)
    (hS : srcGateO fc e root (uszDs ds) dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progSrcO ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op :=
  used_rcFrontO_src_start hT hM hN hR hK h hO hP hU hroot har hS (callDecl_uszO hok hr hrun) l hb

end PureVeir.Proof.ArrFront.USz
