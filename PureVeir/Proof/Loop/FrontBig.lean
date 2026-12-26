module

public import PureVeir.Proof.Loop.KnotR
public import PureVeir.Proof.RcFront.RunB
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with results of any size: the borrowing emitter

`rcFrontB_big`: for every program of the fragment and every module that the checks accept, VeIR's interpreter runs the
module of the borrowing emitter to the number `k` of the λpure program, of any size, and all other memory is freed, the
number objects as well; or the run of the emitted functions fails at every call depth and fuel. With `lp = false` the
module has calls, with `lp = true` every self tail call is a jump.

The premise `hm` (one run of the model without reuse of addresses returns) is open; `rcFrontB_big_or` states the theorem
without it, with a third alternative.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Bor (compSyms)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcBig (tagsNB)

/-- The check of the table for the arena with number objects, with loops. -/
def arCheckLN (lp : Bool) (t : List (ByteArray × MFunc)) (Cs : List Name) (root : Name) : Bool :=
  arTable (compSyms Cs) (rtTabR (loopT lp t)) && arTableN (compSyms Cs) (rtTabR (loopT lp t)) &&
    compsOKR (compSyms Cs) (loopT lp t) &&
    decide (sigOf (rtTabR (loopT lp t)) (sym (mangle (nameStr root))) = some ([], .ptr))

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool}

/-- The checks of a table with loops are those of `big_end`. -/
theorem bigChk_loop {t : List (ByteArray × MFunc)} {Cs : List Name} {root : Name}
    (hO : rcOutL alc on lp t = true) (hA : arCheckLN lp t Cs root = true)
    (hbig : (t.all fun q => q.1 != sym "pg_free_big") = true) (hfC : sym (mangle (nameStr root)) ∉ compSyms Cs)
    (hn : sym (mangle (nameStr root)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr root)) ≠ sym "pg_dec" ∧
      sym (mangle (nameStr root)) ≠ sym "pg_free" ∧ sym (mangle (nameStr root)) ≠ sym "pg_alloc") :
    BigChk alc on (compSyms Cs) (loopT lp t) (sym (mangle (nameStr root))) := by
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  simp only [arCheckLN, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hA
  refine ⟨⟨a1, a2, a3⟩, a4, hfC, hn, fun q hq => List.all_eq_true.1 hinl q hq, fun h q hq => ?_, fun q hq => ?_, hty, htag⟩
  · have := List.all_eq_true.1 halc q hq
    simpa [h] using this
  · obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    simpa using List.all_eq_true.1 hbig q' hq'

section
variable {e : FVarId} {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- What the gate says about the name of the root. -/
theorem rootB (h : rcCheckBB e root ds projB = true) :
    sym (mangle (nameStr root)) ∉ compSyms (csOf (reachD root ds) ds) ∧
    sym (mangle (nameStr root)) ≠ sym "pg_inc" ∧ sym (mangle (nameStr root)) ≠ sym "pg_dec" ∧
      sym (mangle (nameStr root)) ≠ sym "pg_free" ∧ sym (mangle (nameStr root)) ≠ sym "pg_alloc" := by
  have G := gateR_sound (rcCheckBB_sound h).1
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨d, hdm, hdn⟩ := List.mem_map.1 G.root_decl
  have hmem : mangle (nameStr root) ∈
      ((dsOf e (reachD root ds) ds)).map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hdm, by rw [hdn]⟩
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.2 _ (List.mem_append_left _ hmem)).1
  refine ⟨fun hin => ?_, n1, n2, n3, n4⟩
  obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
  have h1 := nodupS_sound hfr.1.2
  unfold namesC at h1
  exact (List.nodup_append.1 h1).2.2 _ hmem _
    (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm

/-- **The worlds of the borrowing emitter's functions end**: every run of the model fails, or returns the number and
    leaves nothing else. -/
theorem worldsEndB (hT : TOK T) (h : rcCheckBB e root ds projB = true) {C : Compiled}
    (hC : emitRCB0 e root ds projB = .ok C) (hG : tagsNB (dsOf e (reachD root ds) ds) = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) :
    WorldsEndJ T 0 (tableGB e root ds projB) (sym (mangle (nameStr root))) m k := by
  obtain ⟨h1, hown, hbig⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hcomp := (emit_linkB h hC).1
  obtain ⟨pa, hTp⟩ := id hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  intro fi fuel n w
  have hd : ∀ l, ∀ o ∈ (modelMem l m).objects, o.live = false ∧ o.frame = none := fun l o ho =>
    ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩
  have hsz : ∀ l, (modelMem l m).objects.size = m.objects.size := fun l => by simp [modelMem]
  have key : ∀ l, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled fuel (tableGB e root ds projB)) n w
      (sym (mangle (nameStr root))) #[] (modelMem l m)) fun r => @Free.RunFreed alStart m.objects.size k r ∧
        ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → i < m.objects.size → o.frame = none →
          o.live = false := fun l => by
    have := letI : NumB := numB m.objects.size
      Free.Bor.rcMainB_num_freedW (w := w) (mRt_cnt w) (by rw [mRt_free]; exact mFreeBig_ok) hT8 hT32 hT16 hTp fi fuel
        G.frag hown hcomp hG (fun hm => hbig _ hm rfl) G.root_decl G.root_ar
        (callDecl_subD G.ok (callDecl_gate h1 hrun)) hcost (modelMem_inv (l := l) hst.inv) (modelMem_glob hst.glob)
        (hd l) n
    rw [hsz] at this
    exact this
  cases w with
  | none => exact key (2 ^ 62)
  | some c => exact key (2 ^ 64)

/-- **The program theorem of the borrowing emitter, for results of any size.** `rcFrontB_num_loop` with number objects:
    - the result `k` has no bound: below `2^63` it is a boxed word, from `2^63` on a number object of count 1;
    - `RunArenaN`: every object of the arena but the result is free, and of the second allocator only the two objects
      of the result are live;
    - the second alternative is a failure at every call depth and fuel: lack of memory, or no end.
    The premises on the module are the computed checks of `rcFrontB_num_loop`, `arCheckLN` for the runtime's
    declarations, and `tagsNB` (no alternative of a `cases` has the tag of the number objects). The arena has a positive
    length. `hm`: one run of the model, which uses no address again, returns. -/
theorem rcFrontB_big (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 0 (loopT lp (tableGB e root ds projB)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨hfC, hn⟩ := rootB h
  obtain ⟨-, hl, hinc, hdec⟩ := emit_linkB h hC
  exact big_end (j := 0) hT hM hN hR hK (bigChk_loop hO hA (noBigB_of_gate h) hfC hn)
    (shapedL (fun q hq => List.mem_of_find?_eq_some (hl q hq)) hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndB hT h hC hG hrun hcost hst)) hm

/-- **`rcFrontB_big` without a premise on the model's run.** The third alternative: the run of the model, which uses no
    address again and has `2^62` bytes, fails at every call depth and fuel. -/
theorem rcFrontB_big_or (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op) ∨
    ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi (fueled fuel (loopT lp (tableGB e root ds projB))) n none
      (sym (mangle (nameStr root))) #[] (startW m none) = .fail op := by
  obtain ⟨hfC, hn⟩ := rootB h
  obtain ⟨-, hl, hinc, hdec⟩ := emit_linkB h hC
  exact big_end_or (j := 0) hT hM hN hR hK (bigChk_loop hO hA (noBigB_of_gate h) hfC hn)
    (shapedL (fun q hq => List.mem_of_find?_eq_some (hl q hq)) hinc hdec hL hO hP) hlh hst
    (worldsEnd_loop (loopChk_sound hL).1 (worldsEndB hT h hC hG hrun hcost hst))

open PureVeir.Proof.Mpn.X86 PureVeir.Proof.Mpn in
/-- `rcFrontB_big` for a module whose arithmetic kernels are runs of the machine code. -/
theorem rcFrontB_big_link {σ : Type} {X : Machine σ} (Bd : Builds X) (E : BitVec 64) (hB : KernelBytes X)
    (hk : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle X Bd E (sym n))
    (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 0 (loopT lp (tableGB e root ds projB)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontB_big hT hM hN hR (kernelRuns_link Bd E hB hk) h hC hL hO hP hA hG hrun hcost hlh hst hm

/-- `rcFrontB_big_or` from the start of the module, with an arena of `n > 0` bytes. -/
theorem rcFrontB_big_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    (hG : tagsNB (dsOf e (reachD root ds) ds) = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {l n : Nat} (h0 : 0 < n) (hn : 2 ^ 20 + n ≤ 2 ^ 45)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ m.nextBase = arNext ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN (2 ^ 20) (2 ^ 20 + n) m k r) ∨
        (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
          (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n (sym (mangle (nameStr root))) #[] m = .fail op) ∨
        ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi
          (fueled fuel (loopT lp (tableGB e root ds projB))) n none (sym (mangle (nameStr root))) #[]
          (startW m none) = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h3, h4, rcFrontB_big_or hT hM hN hR hK h hC hL hO hP hA hG hrun hcost (by omega) h4⟩

end

end PureVeir.Proof.Loop
