module

public import PureVeir.Proof.RcFrontT.Prog
public import PureVeir.Proof.RcFrontT.NeedErase
public import PureVeir.Proof.RcFrontT.Model
public import PureVeir.Proof.Loop.FrontBig
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The run of the model returns

`modelReturnsB`: for a program that the gate accepts and whose λpure run makes no closure, the run of the emitted
functions in the model without reuse of addresses returns at some call depth and fuel, if the memory of the model
(`2 ^ 62` bytes) has the bytes of the run (`runNeed`, computed by `runNeedB_sound`). This is the premise `hm` of
`rcFrontB_big` for calls (`modelReturnsB_loop`, with `lp = false`).
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain
open PureVeir.Proof.RcMain.Free
open PureVeir.Proof.RcMain.Live.Bor (flagsB compBB tableB ownProgB callDecl_rcProgB_of_src costF_rcProgB)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcLink (TOK)
open PureVeir.Proof.Arena (NumB numB alStart mRt mRt_free knotR wFree wAl wEnt knotWR ArStart startW modelMem modelMem_inv
  modelMem_glob modelMem_dead modelMem_nb ModelReturns)
open PureVeir.Proof.RcFront (runCost)
open PureVeir.Proof.RcBlink PureVeir.Proof.Loop

attribute [local instance] alStart cntMode

/-- **The run of a checked program in the model returns**, from a memory with the bytes of the run. The total form of
    `rcMainB_num_freedW` for the world without a gap. -/
theorem rcMainB_total [NumB] {T : MTy → Veir.TypeAttr} (hT : TOK T)
    {ds : List (Decl .impure)} {S : RCB.Sig} {projB : Bool} {Cs Bs : List Name}
    (h : rcFragB ds Cs Bs = true) (hown : ownProgB ds S projB Cs Bs = true)
    (hcomp : compBB ds S projB = true) (htag : tagsNB ds = true) (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    {root : Name} (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0)
    {n₀ k : Nat} (hrun : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) {A : Nat} (hneed : needM (progC ds) root [] = some A)
    (hroom : m.nextBase + A ≤ min (2 ^ 64) m.heapLimit) :
    ∃ N r, knotR pgAlloc wFree (mRt none) (fun _ g => g) T N (fueled N (tableB ds S projB Cs Bs)) N
      (sym (mangle (nameStr root))) #[] m = .ok r := by
  letI : LiveB := ⟨m.objects.size⟩
  letI : LimB := ⟨m.nextBase + A, m.depth⟩
  have hno := noRC_progC h
  obtain ⟨hA, hA64⟩ := needM_some hneed
  obtain ⟨n₁, hrun1⟩ := callDecl_rcProgB_of_src (S := S) (projB := projB) hno hrun
  have hc : costF (RCB.rcProgB (progC ds) S true projB) root [] < 2 ^ 32 := by rw [costF_rcProgB hno hrun]; exact hcost
  have hA' : needN (RCB.rcProgB (progC ds) S true projB) root [] = A := by rw [needN_rcProgB hno hrun]; exact hA
  have hfl : (flagsB (progC ds) S root).length = 0 := by
    unfold flagsB RCB.paramFlagsB
    cases hd : (progC ds).decl? root with
    | none => rfl
    | some d =>
      have : d.params.size = 0 := by simpa [arC, IProg.arity?, hd] using har
      simp [this]
  have hS := callSpecCB_total (rt := mRt none) rfl trivial mRt_total (by rw [mRt_free]; exact mFree_total) hT h hown
    hcomp htag hbig (n₁ + 1) root hroot
  rw [List.eq_nil_of_length_eq_zero hfl] at hS
  have hfit : Fits [] (selT [] [] ++ []) (budF (RCB.rcProgB (progC ds) S true projB) root [] + 0) m := by
    refine ⟨?_, ⟨?_, ?_, ?_⟩, Arena.of_nla hnla⟩
    · show total [] (selT [] [] ++ []) + (costF (RCB.rcProgB (progC ds) S true projB) root [] + 0) < 2 ^ 32
      simpa [total, selT] using hc
    · show m.nextBase + (needN (RCB.rcProgB (progC ds) S true projB) root [] + 0) ≤ m.nextBase + A; omega
    · show m.nextBase + A ≤ 2 ^ 64; omega
    · show m.nextBase + A ≤ m.heapLimit; omega
  obtain ⟨r, hr, -⟩ := hS.spec [] [] [] [] [] 0 m m [] (CountView.refl _ m).toD hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    (RcMain.Free.cHeap_init m fun _ => Nat.le_refl _) cClosed_init hfit
    ⟨⟨n₁, _, Nat.lt_succ_self _, hrun1⟩, by simp, by omega⟩
  obtain ⟨N, hN⟩ := limK_ok hr
  exact ⟨N, r, hN⟩

variable {T : MTy → TypeAttr} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- **The run of the model returns** for every program that the gate accepts and whose λpure run returns a number and
    makes no closure, if the bytes `A` of the run fit in the memory of the model. `runNeed` is `none` for a run with a
    closure, for an exponent of `2 ^ 64` or more, and for `2 ^ 64` bytes or more. -/
theorem modelReturnsB (hT : TOK T) (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hG : tagsNB (dsOf e (reachD root ds) ds) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) {A : Nat} (hneed : runNeed e root ds = some A)
    (hroom : m.nextBase + A ≤ 2 ^ 62) :
    ModelReturns T 0 (tableGB e root ds projB) (sym (mangle (nameStr root))) m := by
  obtain ⟨h1, hown, hbig⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hnb : (modelMem (2 ^ 62) m).nextBase = m.nextBase := modelMem_nb
  obtain ⟨N, r, hr⟩ := letI : NumB := numB m.objects.size
    rcMainB_total (m := modelMem (2 ^ 62) m) hT G.frag hown (emit_linkB h hC).1 hG (fun hm => hbig _ hm rfl)
      G.root_decl G.root_ar (callDecl_subD G.ok (callDecl_gate h1 hrun)) hcost (modelMem_inv hst.inv)
      (modelMem_glob hst.glob) (fun o ho _ _ _ => modelMem_dead ho) hneed (by
        rw [hnb]
        show m.nextBase + A ≤ min (2 ^ 64) (2 ^ 62)
        omega)
  exact ⟨N, N, N, r, hr⟩

/-- `modelReturnsB` in the form of the premise `hm` of `rcFrontB_big`, for a module with calls. -/
theorem modelReturnsB_loop (hT : TOK T) (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hG : tagsNB (dsOf e (reachD root ds) ds) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) {A : Nat} (hneed : runNeed e root ds = some A)
    (hroom : m.nextBase + A ≤ 2 ^ 62) :
    ModelReturns T 0 (loopT false (tableGB e root ds projB)) (sym (mangle (nameStr root))) m := by
  rw [loopT_false]; exact modelReturnsB hT h hC hG hrun hcost hst hneed hroom

end PureVeir.Proof.RcRet.Bor
