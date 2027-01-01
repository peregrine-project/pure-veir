module

public import PureVeir.Proof.Arena.LinkR
public import PureVeir.Proof.Arena.FrontA
public import PureVeir.Proof.RcNumRt.Spec
public import PureVeir.Proof.RcNumAlloc.Front
public import PureVeir.Proof.RcBig.TagCheck
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with results of any size, from the runs of the model

`rcFrontB_big_of`: the end theorem of the borrowing emitter with the arena, the number runtime of the module at all of its
entry points and `pg_free_big`, from the premise `WorldsEnd`: every world of the model fails or ends with the counted result
and nothing else. `WorldsEnd` is about the emitted functions and the model only, not about the module or the arena; it is
proved from the checks in `RcFront`.
-/

@[expose] public section

namespace PureVeir.Proof.Arena

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Bor PureVeir.Proof.Ren PureVeir.Proof.RcLink
open PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcMain.Free (RunFreed)

/-- **The check of the table for the arena with number objects**: both checks of every function, with the `pg_dec` that
    frees numbers and the declarations of the runtime; the companions; the root has no parameter and returns an address. -/
def arCheckBN (ds : List (Decl .impure)) (S : RCB.Sig) (projB : Bool) (Cs Bs : List Name) (root : Name) : Bool :=
  let t := tableB ds S projB Cs Bs
  arTable (compSyms Cs) (rtTabR t) && arTableN (compSyms Cs) (rtTabR t) && compsOKR (compSyms Cs) t &&
    decide (sigOf (rtTabR t) (sym (mangle (nameStr root))) = some ([], .ptr))

/-- The check `arCheckBN` of a program, and no alternative of a `cases` has the tag of the number objects. -/
def rcArBN (e : FVarId) (root : Name) (ds : List (Decl .impure)) (projB : Bool) : Bool :=
  let R := reachD root ds
  arCheckBN (dsOf e R ds) (PureVeir.Proof.RcBlink.sigB root projB (dsOf e R ds)) projB (csOf R ds) (bsOf R ds) root &&
    PureVeir.Proof.RcBig.tagsNB (dsOf e R ds)

/-- **Every world of the model fails or ends with the number `k` and nothing else**: the result is counted once if it is an
    object, and no other heap object is live. -/
def WorldsEnd (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) (f : ByteArray) (m : MemoryState) (k : Nat) : Prop :=
  ∀ fi fuel n w, OkOrFail (@knotWR (numB m.objects.size) mRt T fi (fueled fuel t) n w f #[] (startW m w)) fun r =>
    @RunFreed alStart m.objects.size k r ∧ ∀ (i : Nat) (o : MemoryObject), r.1.objects[i]? = some o →
      i < m.objects.size → o.frame = none → o.live = false

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

theorem moduleCnt_spec (hT : TOK T) (hK : KernelRuns (interpretSym M)) (F : Nat) :
    PureVeir.Proof.Mpn.Cnt.RtSpec (Free.CntLink.moduleCnt M T F) :=
  PureVeir.Proof.Mpn.Cnt.rtSpec_cntRuntime (PureVeir.Proof.Mpn.checkedRun_ok T) hT.int hT.ptr F
    (Free.CntLink.cntKernels_runs hK) (Free.CntLink.cntKernels_arr M T)

/-- **One level**: a run of the knot over the number runtime fails, or it is the interpreter's run, returns the number and
    frees all other memory. -/
theorem rcFrontB_big_level (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBN e root ds projB = true) {k lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hw : WorldsEnd T (tableGB e root ds projB) (sym (mangle (nameStr root))) m k)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotWR (numB m.objects.size) mRt T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁ none
      (sym (mangle (nameStr root))) #[] (startW m none) = .ok r) (F fi fuel n : Nat) :
    OkOrFail (knotAR (numRt M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  have hsh := shapedN_arena h hC hO hP fuel
  have hbig := noBigB_of_gate h
  simp only [rcOutBA, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  simp only [rcArBN, arCheckBN, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hsig⟩, -⟩ := hA
  have hTy : TyOK T := ⟨hT.ptr, fun w _ => hT.int w⟩
  have hnl := ArStart.nla hst
  have hr : OracleNLA (numRt M T F) := numRt_nla F
  -- the names of the runtime are not the root
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨d, hd, hdn⟩ := List.mem_map.1 G.root_decl
  have hmem : mangle (nameStr root) ∈ (dsOf e (reachD root ds) ds).map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hd, by rw [hdn]⟩
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.2 _ (List.mem_append_left _ hmem)).1
  have hfC : sym (mangle (nameStr root)) ∉ compSyms (csOf (reachD root ds) ds) := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := nodupS_sound hfr.1.2
    unfold namesC at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  have h0 : OkOrFail (knotAR (numRt M T F) T fi (fueled fuel (tableGB e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m) (RunArenaN lo hi m k) :=
    letI : NumB := numB m.objects.size
    okOrFail_of_modelR (rtW := mRt) (fun fi f n hnf => run_arenaN hTy ⟨hA1, hA2, hA3⟩ hsig hfC n4 n3
      (moduleCnt_spec hT hK F) (freeRun_cnt (PureVeir.Proof.Mpn.checkedRun_ok T) hT.ptr F _) hlh hst hnf
      (hw fi f n)) hm fi fuel n
  have hf : OkOrFail (knotAR (numRt M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m) (RunArenaN lo hi m k) := by
    have hD : ∀ q ∈ fueled fuel (tableGB e root ds projB), inlOK q.2.2 = true := fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact List.all_eq_true.1 hinl q' hq'
    unfold tableAT
    refine knotAR_tag_okOrFail htag ?_
    cases alc with
    | true =>
      rw [tableIA_true, ← inlFnsA_fueled]
      refine knotAR_okOrFail hr hD (fun q hq => ?_) (noBig_of_fueled hbig fuel) hnl h0
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      simpa using List.all_eq_true.1 halc q' hq'
    | false =>
      rw [tableIA_false, ← inlFnsD_fueled]
      exact knotAR_okOrFailD hr hD (noBig_of_fueled hbig fuel) hnl h0
  have hty' : typedRC (fueled fuel (tableAT alc on e root ds projB)) = true := by
    rw [typedRC_fueled]; exact hty
  have hs : sgRt (sym (mangle (nameStr root))) = none := by simp [sgRt, n1, n2, n3, n4]
  have hbel := numRt_below hT hN hR F
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · obtain ⟨t, ht⟩ := knotAR_nullary hbel hty' hs hr
    exact .inr ⟨r, hr, (PureVeir.Proof.RcBlink.nlaO_interp (knotAR_below hT hM hbel (numRt_nla F) hty' hsh n).1 ht (a := #[]) trivial
      hnl hr).1, hq⟩

/-- **The program theorem from the runs of the model.** -/
theorem rcFrontB_big_of (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C) (hO : rcOutBA alc on e root ds projB = true)
    (hP : rcParsedBA M T alc on e root ds projB (arMod alc on C) = true)
    (hA : rcArBN e root ds projB = true) {k lo hi : Nat} (hlh : lo < hi) {m : MemoryState} (hst : ArStart lo hi m)
    (hw : WorldsEnd T (tableGB e root ds projB) (sym (mangle (nameStr root))) m k)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotWR (numB m.objects.size) mRt T fi₁ (fueled fuel₁ (tableGB e root ds projB)) n₁ none
      (sym (mangle (nameStr root))) #[] (startW m none) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r) ∨
    ∀ F fi fuel n, ∃ op, knotAR (numRt M T F) T fi (fueled fuel (tableAT alc on e root ds projB)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have hl := rcFrontB_big_level hT hM hN hR hK h hC hO hP hA hlh hst hw hm
  by_cases hex : ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN lo hi m k r
  · exact .inl hex
  · refine .inr fun F fi fuel n => ?_
    rcases hl F fi fuel n with hf | ⟨a, -, ha⟩
    · exact hf
    · exact absurd ⟨a, ha⟩ hex

end PureVeir.Proof.Arena
