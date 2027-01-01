module

public import PureVeir.Proof.ArrFront.RunA
public import PureVeir.Proof.ArrFront.FwdA
import all PureVeir.Compiler.RC
import all PureVeir.Compiler.RCReuse
import all PureVeir.Compiler.ArrMain
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem from a run of the λpure program

`rcFrontA_big` has the premise that the counted program over opaque arrays returns the number `k`. Here this follows from a
run of the λpure program `ds` with the full table of builtins, over λpure arrays, and from one computed check `srcGateA`:

1. `callDecl_srcA`: the run of `ds` is one of the source of the passes `srcD e root ds`;
2. `opq_of_flow`: that run is one over opaque arrays, by the evaluator with sizes;
3. `ret_of_sourceA`: the counted program follows it.

**`rcFrontA_src`**, `rcFrontA_src_start`: the program theorem from the λpure program.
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
open PureVeir.Proof.Mpn.Cnt (cntStart)

attribute [local instance] cntStart

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {on lp : Bool}
  {dr ds : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}
  {root : Name} {e : FVarId} {A : Fl.Tab} {fa fc : Nat}

/-- **The check that the counted program follows the λpure program** `ds`: the reached names and the pass for erased
    arguments, the flow of the arrays in the table `A`, the comparison of each declaration. -/
def srcGateA (A : Fl.Tab) (fa fc : Nat) (e : FVarId) (root : Name) (ds dr : List (Decl .impure)) (ss : List Sk) : Bool :=
  srcA e root ds && Fl.flowA A fa root (srcD e root ds) && fwdBA fc (srcD e root ds) dr ss

/-- What the simulation asks of the two programs. -/
theorem fsimA (hF : FragA dr ss F Yv Cs Bs) (h1 : Fl.flowA A fa root ds = true) (h2 : fwdBA fc ds dr ss = true) :
    FSimA ds dr ss := by
  simp only [Fl.flowA, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none, Bool.not_eq_true'] at h1
  obtain ⟨⟨⟨-, h3⟩, h4⟩, -⟩ := h1
  refine ⟨fwdBA_sound h2, fun s hs => ?_, fun e he => (hF.mem e he).1 arrO, fun f hf => ?_, opN_both h4.1 h4.2, fun f hf ha hn => ?_⟩
  · simp only [semOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact (hF.sk s (List.mem_of_find?_eq_some hs.1.1.2)).1 arrO
  · refine List.find?_eq_none.2 fun d hd hn => ?_
    have := h3 d hd
    rw [beq_iff_eq.1 hn, hf] at this; cases this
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
        have : Fl.isA f = true := decide_eq_true (List.mem_map.2 ⟨c, hc, hdn⟩)
        rw [ha] at this; cases this

/-- **The counted program returns the number of the λpure program.** -/
theorem counted_runA (hF : FragA dr ss F Yv Cs Bs) (h : srcGateA A fa fc e root ds dr ss = true) {n k : Nat}
    (hrun : callDecl (progFull ds) n root [] = .ok (.num k)) : ∃ m, callDecl (progO dr ss) m root [] = .ok (.num k) := by
  simp only [srcGateA, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hroot : root ∈ (srcD e root ds).map (·.name) := by
    simp only [srcA, Bool.and_eq_true, decide_eq_true_eq] at h1; exact h1.2
  obtain ⟨b, hb⟩ := Fl.opq_of_flow h2 hroot (callDecl_srcA h1 hrun)
  exact ret_of_sourceA (fsimA hF h2 h3) hroot hb

/-- **The program theorem for arrays, closures and numbers of any size, from the λpure program**: the λpure program `ds`
    returns the number `k`; the checks hold of the counted program, of the λpure program and of the parsed module. Then VeIR's
    interpreter returns the box of `k`, or a number object, and every other object that the run allocated is freed; or the
    model fails at every fuel and level (the memory is exhausted). -/
theorem rcFrontA_src (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateA A fa fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨m', h'⟩ := counted_runA (rcFragA_sound h) hS hrun
  exact rcFrontA_big hT hM hN hR hK h hO hP hroot har h' hinv hgl hnla

/-- **`rcFrontA_src` from the memory of the module.** -/
theorem rcFrontA_src_start (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) (hS : srcGateA A fa fc e root ds dr ss = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op := by
  obtain ⟨m', h'⟩ := counted_runA (rcFragA_sound h) hS hrun
  exact rcFrontA_big_start hT hM hN hR hK h hO hP hroot har h' l hb

end PureVeir.Proof.ArrFront
