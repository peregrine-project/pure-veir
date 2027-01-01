module

public import PureVeir.Proof.Gate.Full
public import PureVeir.Proof.Gate.ArrGate
public import PureVeir.Proof.Gate.UniqRun
public import PureVeir.Proof.Gate.EmitProg
public import PureVeir.Proof.Gate.TextOk
public import PureVeir.Proof.Used.End
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The end theorems for a program of the class

The program theorems with the checks of the back end replaced by the class of the source. The premise on the program is
`classR root (apP ds)` or `classA root (apP ds)`: `ds` is in the class if each closure in it is applied to one argument at a
time. The run is one of the λpure program `ds` itself. What is compiled is `nmP ds`, that is `apP ds` with distinct names of
variables. What is left of the checks speaks of the text of the module and its parsed form.

* `class_big`: `used_rcFrontP_big` for the route without arrays;
* `class_arr_start`: `used_rcFrontO_src_start` for the route with arrays, from a run over opaque arrays;
* `class_big_text`, `class_arr_start_text`: the same without the checks of the emitted text.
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
open PureVeir.Proof.ArrFront (cntOfA csA bsA progV namesO outA shapesA finA used_rcFrontO_src_start)
open PureVeir.Proof.RcMain.Free.Reu.ArrS (arA tableA)

attribute [local instance] Mpn.Cnt.cntStart RcMain.Free.cntMode

variable {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray} {k : Nat}
  {T : MTy → TypeAttr} {on lp d : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {Kd' : Kd}

/-- **The emitter succeeds on every program of the class** with the right number of arguments in its jumps: the premise `hC` of
    `class_big` has a `C`. -/
theorem class_emits (hp : Kd'.projB = true) (hf : freshE e = true) (h : classR root (apP ds) = true)
    (hj : jarS root (apP ds) = true) : ∃ C, emitR e root (nmP ds) Kd' = .ok C := classR_emits (ds := apP ds) hp hf h hj

/-- **`used_rcFrontP_big` for a program of the class**: no check of the counted program is left. `hG`: no alternative of a
    `match` in the source has the tag 250 or one from `2^63` on. -/
theorem class_big (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (h : classR root (apP ds) = true) {C : Compiled} (hC : emitR e root (nmP ds) Kd' = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root (cntOf e root (nmP ds) Kd')) = true)
    (hO : rcOutL false on lp (tableSD d C root (cntOf e root (nmP ds) Kd')) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root (cntOf e root (nmP ds) Kd'))
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hG : tagsS root (apP ds) = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRt (wholeP K M M') T F) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root (cntOf e root (nmP ds) Kd')))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨N, hrun'⟩ := callDecl_nmF hrun
  exact used_rcFrontP_big hT hM hN hR hK rfl (classR_accepts (ds := apP ds) hp hf h (Nat.le_refl _)) hC hap hJ hO hP hU
    (classR_tags (ds := apP ds) hp hf h hG) hrun' hinv hgl hnla hm

/-- The main function of the counted program of the route with arrays. -/
theorem classA_root (hp : Kd'.projB = true) (hf : freshE e = true) (h : classA root ds = true) :
    root ∈ (cntOfA e root (uqP ds) Kd').dr.map (·.name) ∧
      Free.Reu.ArrS.arA (cntOfA e root (uqP ds) Kd').dr (cntOfA e root (uqP ds) Kd').ss root = 0 := by
  obtain ⟨-, h1, -⟩ := classA_sound (rrd := Kd'.rrd) hf h
  obtain ⟨d, hd, hn, h0⟩ := h1.root_in
  rw [cntOfA_eq]
  constructor
  · rw [dr_names hp h1]; exact List.mem_map.2 ⟨d, hd, hn⟩
  · have := h1.arA_src hp hd
    rw [hn] at this; exact this.trans h0

theorem namesO_ap (h : namesO ds = true) : namesO (apP ds) = true := by
  unfold namesO apP at *
  rw [List.all_map]
  simpa [Function.comp_def, apD_name] using h

/-- The part of `outA` that speaks of the text of the emitted functions. -/
def textA (on lp : Bool) (t : List (ByteArray × MFunc)) : Bool := loopOKT lp t && rcOutL false on lp t

/-- **Of `outA` only the part on the text is left** for a program of the class with the right number of arguments in its
    jumps. -/
theorem classA_out (hp : Kd'.projB = true) (hf : freshE e = true) (h : classA root (apP ds) = true)
    (hj : jarS root (apP ds) = true)
    (hO : textA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
      (csA root (nmP ds)) (bsA root (nmP ds))) = true) :
    outA on lp (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss (csA root (nmP ds)) (bsA root (nmP ds)) =
      true := by
  unfold textA at hO
  unfold outA
  rw [Bool.and_eq_true] at hO
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨classA_comp (ds := apP ds) hp hf h hj, classA_big (ds := apP ds) hp hf h⟩, hO.1⟩, hO.2⟩

/-- **`used_rcFrontO_src_start` for a program of the class**: no check of the counted program is left. The run of the λpure
    program is over opaque arrays (`progV`). -/
theorem class_arr_start (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (h : classA root (apP ds) = true) (hn : namesO ds = true) (hj : jarS root (apP ds) = true)
    (hO : textA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
      (csA root (nmP ds)) (bsA root (nmP ds))) = true)
    (hP : shapesA M T (finA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
      (csA root (nmP ds)) (bsA root (nmP ds)))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true) {n₀ v : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num v))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size v r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP ArrFront.decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
        (csA root (nmP ds)) (bsA root (nmP ds))))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op := by
  obtain ⟨N, hrun'⟩ := callDecl_nmV hrun
  exact used_rcFrontO_src_start hT hM hN hR hK (classA_frag (ds := apP ds) hp hf h) (classA_out hp hf h hj hO) hP hU
    (classA_root (ds := apP ds) hp hf h).1 (classA_root (ds := apP ds) hp hf h).2
    (classA_accepts (ds := apP ds) hp hf h (namesO_ap hn) (Nat.le_refl _)) hrun' l hb

/-! ## Without the checks of the text

The conditions `jarS` (each jump goes to a join point in scope, with its number of arguments) and `natS` (with tagged words,
no declaration has the symbol of one of nine builtins on `Nat`) speak of the source. With them the checks of the emitted text
hold too, so the parsed form of the module and the linker are all that is left. -/

/-- **`class_big` without the checks of the text**, for all flags: tagged words, loops, closures on registers. -/
theorem class_big_text (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (h : classR root (apP ds) = true) (hj : jarS root (apP ds) = true) (hs : natS on root (apP ds) = true)
    {C : Compiled} (hC : emitR e root (nmP ds) Kd' = .ok C) {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hP : rcParsedL M T false on lp (tableSD d C root (cntOf e root (nmP ds) Kd'))
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hG : tagsS root (apP ds) = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRt (wholeP K M M') T F) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root (cntOf e root (nmP ds) Kd')))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨h1, h2⟩ := classR_text (e := e) (K := Kd') (lp := lp) (ds := apP ds) hp hf h hj hs d C
  exact class_big hT hM hN hR hK hp hf h hC hap h1 h2 hP hU hG hrun hinv hgl hnla hm

/-- **`outA` holds** for a program of the class. -/
theorem classA_outA (hp : Kd'.projB = true) (hf : freshE e = true) (h : classA root (apP ds) = true)
    (hj : jarS root (apP ds) = true) (hs : natS on root (apP ds) = true) :
    outA on lp (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss (csA root (nmP ds)) (bsA root (nmP ds)) =
      true := by
  obtain ⟨h1, h2⟩ := classA_text (e := e) (K := Kd') (lp := lp) (ds := apP ds) hp hf h hj hs
  unfold loopChk at h1
  rw [Bool.and_eq_true] at h1
  exact classA_out hp hf h hj (by unfold textA; rw [Bool.and_eq_true]; exact ⟨h1.1, h2⟩)

/-- **`class_arr_start` without the checks of the text.** -/
theorem class_arr_start_text (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hp : Kd'.projB = true) (hf : freshE e = true)
    (h : classA root (apP ds) = true) (hn : namesO ds = true) (hj : jarS root (apP ds) = true)
    (hs : natS on root (apP ds) = true)
    (hP : shapesA M T (finA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
      (csA root (nmP ds)) (bsA root (nmP ds)))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true) {n₀ v : Nat}
    (hrun : callDecl (progV ds) n₀ root [] = .ok (.num v))
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size v r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP ArrFront.decCArr (numRt (wholeP K M M') T Fu) T fi
      (fueled (fuel + 4) (finA on lp (tableA (cntOfA e root (nmP ds) Kd').dr (cntOfA e root (nmP ds) Kd').ss
        (csA root (nmP ds)) (bsA root (nmP ds))))) n (sym (mangle (nameStr root))) #[]
        (MemoryState.ofModule M' l) = .fail op := by
  obtain ⟨h1, h2⟩ := classA_text (e := e) (K := Kd') (lp := lp) (ds := apP ds) hp hf h hj hs
  unfold loopChk at h1
  rw [Bool.and_eq_true] at h1
  exact class_arr_start hT hM hN hR hK hp hf h hn hj (by unfold textA; rw [Bool.and_eq_true]; exact ⟨h1.1, h2⟩) hP hU hrun l hb

end PureVeir.Proof.RcMain.Gate
