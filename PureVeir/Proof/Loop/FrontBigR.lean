module

public import PureVeir.Proof.Loop.FrontBig
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with results of any size: the emitter with reset and reuse

`rcFrontS_big_of`: from the end of every world (`WorldsEndJ`) for the emitter's functions to VeIR's interpreter on the
parsed module, with calls or loops.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Bor (compSyms)
open PureVeir.Proof.RcMain.Live.Reu (rcFragR_sound namesR)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns)

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt}

/-- What the gate says about the name of the root. -/
theorem rootR (h : cntGate root X = true) :
    sym (mangle (nameStr root)) ∉ compSyms (X.Cs root) ∧
    sym (mangle (nameStr root)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr root)) ≠ sym "pg_dec" ∧
      sym (mangle (nameStr root)) ≠ sym "pg_free" ∧ sym (mangle (nameStr root)) ≠ sym "pg_alloc" := by
  have G := cntGate_sound h
  have hfr := rcFragR_sound G.frag
  obtain ⟨d, hdm, hdn⟩ := List.mem_map.1 G.root_decl
  have hmem : mangle (nameStr root) ∈ X.dr.map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hdm, by rw [hdn]⟩
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ (List.mem_append_left _ hmem)).1
  refine ⟨fun hin => ?_, n1, n2, n3, n4⟩
  obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
  have h1 := hfr.nodup
  unfold namesR at h1
  exact (List.nodup_append.1 h1).2.2 _ hmem _
    (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm

/-- **The arena side of the program theorem** of the emitter with reset and reuse. -/
theorem rcFrontS_big_of (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X) (h : cntGate root X = true)
    {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true)
    {lo hi k : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hw : WorldsEndJ T 4 (tableGR root X) (sym (mangle (nameStr root))) m k) :
    (ModelReturns T 4 (loopT lp (tableGR root X)) (sym (mangle (nameStr root))) m →
      (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
      ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
        (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m = .fail op) ∧
    ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
      (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
        (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m = .fail op) ∨
      ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi
        (fueled (fuel + 4) (loopT lp (tableGR root X))) n none (sym (mangle (nameStr root))) #[]
        (startW m none) = .fail op) := by
  obtain ⟨hfC, hn⟩ := rootR h
  obtain ⟨-, hl, hinc, hdec⟩ := emit_linkR hX h hC
  have hc := bigChk_loop hO hA (noBigR_of_gate h) hfC hn
  have hsh := shapedL (alc := alc) (on := on) (fun q hq => List.mem_of_find?_eq_some (hl q hq)) hinc hdec hL hO hP
  have hw' := worldsEnd_loop (loopChk_sound hL).1 hw
  exact ⟨big_end (j := 4) hT hM hN hR hK hc hsh hlh hst hw', big_end_or (j := 4) hT hM hN hR hK hc hsh hlh hst hw'⟩

end PureVeir.Proof.Loop
