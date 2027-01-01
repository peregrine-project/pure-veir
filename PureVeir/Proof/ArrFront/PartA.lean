module

public import PureVeir.Proof.ArrFront.Src
public import PureVeir.Proof.ArrFront.EmitA
public import PureVeir.Proof.Used.End
public import PureVeir.Compiler.Used
import all PureVeir.Compiler.ArrMain

/-!
# The program theorem with arrays for the part of the module that a run can reach

The module of `EmitA.lean` has every array function. `emitUA` keeps the functions that the main function reaches (`pruneMod`),
so a program that calls no array function has none in its module, and a program that calls `Array.push` has `Array.push` and
what it calls. `M` is the parsed text of the whole module, `M'` that of its part, `K` the names of the part; `partB` is the
check on the two, as in `Used/End.lean`.

**`used_rcFrontA_src`**, `used_rcFrontA_src_start`: `rcFrontA_src` with the conclusion on `M'`.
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
open PureVeir.Proof.RcRlink (srcD Kd)
open PureVeir.Proof.Used
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart

/-- **The emitter that keeps the functions that the program reaches.** -/
def emitUA (e : FVarId) (root : Name) (ds : List (Decl .impure)) (K : Kd) (on lp : Bool) : Option MModule :=
  (emitA e root ds K on lp).map (pruneMod [mangle (nameStr root)])

variable {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray} {kb : Nat}
  {T : MTy → TypeAttr} {on lp : Bool}
  {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}
  {root : Name} {e : FVarId} {A : Fl.Tab} {fa fc : Nat}

/-- **`rcFrontA_src` for the part of the module.** -/
theorem used_rcFrontA_src (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateA A fa fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[] m = .fail op :=
  have hW := partB_sound hU
  (rcFrontA_src (M := wholeP K M M') hT (whole_rc hW.2.1 hM.alloc hM.free) (whole_num hW.2.1 hN.alloc hN.free) hR
    (whole_runs hW.1 hW.2.1 hK) h hO hP hroot har hS hrun hinv hgl hnla).imp_left (part_run hU hm)

/-- **`used_rcFrontA_src` from the memory of the part.** -/
theorem used_rcFrontA_src_start (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (h : rcFragA dr ss F Yv Cs Bs = true)
    (hO : outA on lp dr ss Cs Bs = true) (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true)
    (hU : partB K kb M M' (sym (mangle (nameStr root))) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateA A fa fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op :=
  used_rcFrontA_src hT hM hN hR hK h hO hP hU hroot har hS hrun (ofModule_ok M' l hb).1 (ofModule_ok M' l hb).2
    (nla_ofModule M' l) (gin_ofModule (partB_sound hU).2.2.1 l)

end PureVeir.Proof.ArrFront
