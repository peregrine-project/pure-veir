module

public import PureVeir.Proof.Loop.FrontBigR
public import PureVeir.Proof.RcFrontR.Run
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with results of any size: the emitter with reset and reuse

`rcFrontS_big`: `rcFrontB_big` for the emitter with reset and reuse, with calls or loops. `rcFrontS_big_or`: without the
premise `hm`, with a third alternative.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Reu (namesR)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

/-- **The worlds of the functions with reset and reuse end**: every run of the model fails, or returns the number and
    leaves nothing else. -/
theorem worldsEndS (hT : TOK T) (hX : cntOf e root ds K = X) (h : rcCheckT fc fs A e root ds X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds) {lo hi : Nat}
    {m : MemoryState} (hst : ArStart lo hi m) :
    WorldsEndJ T 4 (tableGR root X) (sym (mangle (nameStr root))) m k := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, hrun'⟩, h4⟩ := counted_run h.1 hrun hb
  have hcost' := Nat.lt_of_le_of_lt h4 (hcost _ _ hb)
  have G := cntGate_sound h1.1.2
  have hcomp := (emit_linkR hX h1.1.2 hC).1
  have hbig : "pg_free_big" ∉ namesR X.dr X.ss (X.Cs root) (X.Bs root) := fun hm => G.aux _ hm List.mem_cons_self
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
  have key : ∀ l, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled (fuel + 4) (tableGR root X)) n w
      (sym (mangle (nameStr root))) #[] (modelMem l m)) fun r => @Free.RunFreed alStart m.objects.size k r ∧
        ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o → i < m.objects.size → o.frame = none →
          o.live = false := fun l => by
    have := letI : NumB := numB m.objects.size
      Free.Reu.rcMainR_num_freedW (w := w) (mRt_cnt w) (by rw [mRt_free]; exact mFreeBig_ok) hT8 hT32 hT16 hTp fi fuel
        G.frag hcomp hG hbig G.root_decl G.root_ar hrun' hcost' (modelMem_inv (l := l) hst.inv)
        (modelMem_glob hst.glob) (hd l) n
    rw [hsz] at this
    exact this
  cases w with
  | none => exact key (2 ^ 62)
  | some c => exact key (2 ^ 64)

/-- **The program theorem of the emitter with reset and reuse, for results of any size**, with calls or loops. The
    conclusion is that of `rcFrontB_big`. The premises are those of `rcFrontS_num_loop` with `arCheckLN` for the runtime's
    declarations, `tagsRB` for the counted program (no alternative of a `cases` has the tag of the number objects, also
    behind the counting and reuse instructions, where `tagsNB` does not look), and an arena of positive length. -/
theorem rcFrontS_big (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 4 (loopT lp (tableGR root X)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m = .fail op := by
  have h0 := h
  simp only [rcCheckT, rcCheckR, Bool.and_eq_true] at h0
  exact (rcFrontS_big_of hT hM hN hR hK hX h0.1.1.2 hC hL hO hP hA hlh hst
    (worldsEndS hT hX h hC hG hrun hcost hst)).1 hm

/-- **`rcFrontS_big` without a premise on the model's run.** The third alternative: the run of the model, which uses no
    address again and has `2^62` bytes, fails at every call depth and fuel. -/
theorem rcFrontS_big_or (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m = .fail op) ∨
    ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi (fueled (fuel + 4) (loopT lp (tableGR root X))) n none
      (sym (mangle (nameStr root))) #[] (startW m none) = .fail op := by
  have h0 := h
  simp only [rcCheckT, rcCheckR, Bool.and_eq_true] at h0
  exact (rcFrontS_big_of hT hM hN hR hK hX h0.1.1.2 hC hL hO hP hA hlh hst
    (worldsEndS hT hX h hC hG hrun hcost hst)).2

open PureVeir.Proof.Mpn.X86 PureVeir.Proof.Mpn in
/-- `rcFrontS_big` for a module whose arithmetic kernels are runs of the machine code. -/
theorem rcFrontS_big_link {σ : Type} {Y : Machine σ} (Bd : Builds Y) (E : BitVec 64) (hB : KernelBytes Y)
    (hk : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle Y Bd E (sym n))
    (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ModelReturns T 4 (loopT lp (tableGR root X)) (sym (mangle (nameStr root))) m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontS_big hT hM hN hR (kernelRuns_link Bd E hB hk) hX h hC hL hO hP hA hG hrun hcost hlh hst hm

/-- `rcFrontS_big_or` from the start of the module, with an arena of `n > 0` bytes. -/
theorem rcFrontS_big_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {l n : Nat} (h0 : 0 < n) (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ m.nextBase = arNext ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN (2 ^ 20) (2 ^ 20 + n) m k r) ∨
        (∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi
          (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m =
            .fail op) ∨
        ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi
          (fueled (fuel + 4) (loopT lp (tableGR root X))) n none (sym (mangle (nameStr root))) #[]
          (startW m none) = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h3, h4, rcFrontS_big_or hT hM hN hR hK hX h hC hL hO hP hA hG hrun hcost (by omega) h4⟩

end PureVeir.Proof.Loop
