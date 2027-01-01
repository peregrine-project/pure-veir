module

public import PureVeir.Proof.Gate.End
public import PureVeir.Proof.StrFront.Opq
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The end theorem for programs with strings and `USize` indices, for a program of the class

`class_str_start_text`: `class_arr_start_text` for the declarations `ds` of a program with strings, byte arrays, arrays, machine words
and closures. The run is one of `progStrO ds`, where the operations on strings are Lean's and only the array functions read an
array. The conditions of the class are on `uszDs (strDs ds)`, the program after the two passes that turn strings into byte arrays
and words into numbers.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Gate

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler PureVeir.Compiler.Uniq Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcNumR
open PureVeir.Proof.Used
open PureVeir.Proof.ArrFront (cntOfA csA bsA namesO shapesA finA)
open PureVeir.Proof.StrFront (progStrO callDecl_strO srcS_none)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (arA tableA)

attribute [local instance] Mpn.Cnt.cntStart RcMain.Free.cntMode

/-- **The program theorem for a program with strings whose passes give a program of the class**: no check of the counted program
    and none of the emitted text is left. -/
theorem class_str_start_text {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {k : Nat} {T : MTy → TypeAttr} {on lp : Bool} {e : FVarId} {root : Name} {ds es : List (Decl .impure)} {Kd' : Kd}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (he : es = uszDs (strDs ds)) (hstr : strOK ds = true) (hok : uszOK (strDs ds) = true) (hr : srcPrimsS root = none)
    (h : classA root (apP es) = true) (hn : namesO es = true) (hj : jarS root (apP es) = true)
    (hs : natS on root (apP es) = true)
    (hP : shapesA M T (finA on lp (tableA (cntOfA e root (nmP es) Kd').dr (cntOfA e root (nmP es) Kd').ss
      (csA root (nmP es)) (bsA root (nmP es)))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true) {n₀ v : Nat}
    (hrun : callDecl (progStrO ds) n₀ root [] = .ok (.num v))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size v r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP ArrFront.decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA (cntOfA e root (nmP es) Kd').dr (cntOfA e root (nmP es) Kd').ss
        (csA root (nmP es)) (bsA root (nmP es))))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op := by
  subst he
  obtain ⟨m, hm⟩ := callDecl_strO hstr hr hrun
  exact class_arr_start_text hT hM hN hR hK hp hf h hn hj hs hP hU
    (ArrFront.USz.callDecl_uszO hok (srcS_none hr).2 hm) l hb

end PureVeir.Proof.RcMain.Gate
