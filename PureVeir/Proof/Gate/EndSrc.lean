module

public import PureVeir.Proof.Gate.StrClass
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The end theorem for a program of the source class

`source_start_text`: `class_str_start_text` where the only condition on the program is `classT root ds`, a check of the source
before all passes.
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
open PureVeir.Proof.ArrFront (cntOfA csA bsA shapesA finA)
open PureVeir.Proof.StrFront (progStrO)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (arA tableA)

attribute [local instance] Mpn.Cnt.cntStart RcMain.Free.cntMode

/-- **The program theorem for a source program of the class `classT`.** The program has one condition, `h`, on its source. -/
theorem source_start_text {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray}
    {k : Nat} {T : MTy → TypeAttr} {on lp : Bool} {e : FVarId} {root : Name} {ds es : List (Decl .impure)} {Kd' : Kd}
    (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (h : classT root ds = true) (he : es = uszDs (strDs ds))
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
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := classT_sound h on
  subst he
  exact class_str_start_text hT hM hN hR hK hp hf rfl h5 h6 h7 h1 h2 h3 h4 hP hU hrun l hb

end PureVeir.Proof.RcMain.Gate
