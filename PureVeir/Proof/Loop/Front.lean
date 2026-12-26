module

public import PureVeir.Proof.Loop.Knot
public import PureVeir.Proof.RcNumAlloc.FrontS
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorems with self tail calls as loops

`rcFrontB_num_loop` and `rcFrontS_num_loop` are `rcFrontB_num` and `rcFrontS_num` for the module
`arMod alc on (loopMod lp C)`: the output `C` of the same emitter, with loops if `lp` holds. The checks of the emitted
functions are those of the two theorems on the table with loops, and `loopChk` is new. With `lp = false` the module
is the one of `rcFrontB_num`.

The new part of the proof is `Loop/Knot.lean`: the model's run with loops has the outcome of the run with calls. The
simulation of the arena, the inline paths, `natTag` and the interpreter are generic in the table.
-/

@[expose] public section

namespace PureVeir.Proof.Loop

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc
open PureVeir.Proof.RcMain.Live.Bor (compSyms RunArena rcMainB_model)
open PureVeir.Proof.RcMain.Live.Reu (rcMainR_model rcFragR_sound namesR)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns kernelNames)

/-! ## The tables and the checks -/

/-- The table with loops and the inline paths, before `natTag`. -/
def tableLA (alc lp : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) :=
  (loopT lp t).map fun q => (q.1, alcFn alc (inlineDec q.2))

/-- The functions that the knot runs. -/
def tableLT (alc on lp : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) := tagT on (tableLA alc lp t)

/-- **The check of the loops** on the table `t` of the emitter: `loopOKT`, and the pass commutes with the inline path
    of `pg_dec`, which the emitter's output already has. -/
def loopChk (lp : Bool) (t : List (ByteArray × MFunc)) : Bool :=
  loopOKT lp t && (!lp || t.all fun q => decide (loopFn (inlineDec q.2) = inlineDec (loopFn q.2)))

/-- The checks of the emitted functions (`rcOutBA`, `rcOutRA`) for the table with loops. -/
def rcOutL (alc on lp : Bool) (t : List (ByteArray × MFunc)) : Bool :=
  (loopT lp t).all (fun q => inlOK q.2) &&
  (loopT lp t).all (fun q => !alc || allocInlOK (inlineDec q.2)) &&
  typedRC (fueled 0 (tableLT alc on lp t)) &&
  (tableLT alc on lp t).all (fun q => !q.2.blocks.isEmpty) &&
  tagOKT on (tableLA alc lp t)

/-- The check of the parsed module `M` (`rcParsedBA`, `rcParsedRA`) for the table with loops. -/
def rcParsedL {vctx : WfIRContext OpCode} (M : ModuleEnv vctx) (T : MTy → TypeAttr) (alc on lp : Bool)
    (t : List (ByteArray × MFunc)) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty || shapedB M T (tableLT alc on lp t) fn

/-- The check of the table for the arena (`arCheckB`, `arCheckR`), with loops. -/
def arCheckL (lp : Bool) (t : List (ByteArray × MFunc)) (Cs : List Name) (root : Name) : Bool :=
  arTable (compSyms Cs) (rtTab (loopT lp t)) && compsOK (compSyms Cs) (loopT lp t) &&
    decide (sigOf (rtTab (loopT lp t)) (sym (mangle (nameStr root))) = some ([], .ptr))

/-! ## One table -/

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool}
  {t : List (ByteArray × MFunc)} {C : Compiled}

theorem loopFnIf_inc : loopFnIf lp incFnLit = incFnLit := by
  cases lp
  · rfl
  · show loopFn incFnLit = incFnLit
    unfold loopFn
    split
    · rfl
    · rw [ite_eq_left (by decide)]

theorem loopFnIf_dec : loopFnIf lp decFnNLit = decFnNLit := by
  cases lp
  · rfl
  · show loopFn decFnNLit = decFnNLit
    unfold loopFn
    split
    · rfl
    · rw [ite_eq_left (by decide)]

theorem loopChk_sound (h : loopChk lp t = true) : loopOKT lp t = true ∧
    ∀ q ∈ t, loopFnIf lp (inlineDec q.2) = inlineDec (loopFnIf lp q.2) := by
  simp only [loopChk, Bool.and_eq_true] at h
  refine ⟨h.1, fun q hq => ?_⟩
  cases lp with
  | false => rfl
  | true =>
    have h2 := h.2
    simp only [Bool.not_true, Bool.false_or, List.all_eq_true, decide_eq_true_eq] at h2
    exact h2 q hq

/-- The functions of the knot have their shapes in the parsed module. -/
theorem shapedL (hl : ∀ q ∈ t, inlineDec q.2 ∈ C.module.funcs) (hi : incFnLit ∈ C.module.funcs)
    (hd : decFnNLit ∈ C.module.funcs) (hck : loopChk lp t = true) (hO : rcOutL alc on lp t = true)
    (hP : rcParsedL M T alc on lp t (arMod alc on (loopMod lp C)) = true) (fuel : Nat) :
    RcShapedN M T (fueled fuel (tableLT alc on lp t)) := by
  have hp : ∀ fn ∈ C.module.funcs,
      (PureVeir.Proof.RcTag.tagFn on (alcFn alc (loopFnIf lp fn))).blocks.isEmpty = false →
      FuncShapedC M T (tyFor (fueled fuel (tableLT alc on lp t))
        (PureVeir.Proof.RcTag.tagFn on (alcFn alc (loopFnIf lp fn))))
        (PureVeir.Proof.RcTag.tagFn on (alcFn alc (loopFnIf lp fn))) := by
    intro fn hf hb
    have h1 := List.all_eq_true.1 hP _ (by
      rw [arMod_funcs, loopMod_funcs, List.map_map]; exact List.mem_map.2 ⟨fn, hf, rfl⟩)
    simp only [Function.comp] at h1
    rw [hb, Bool.false_or] at h1
    rw [tyFor_fueled fuel]
    exact shapedB_sound h1
  simp only [rcOutL, Bool.and_eq_true] at hO
  have h1 := hp _ hi (by rw [loopFnIf_inc, alcFn_inc, tagFn_inc]; decide +kernel)
  have h2 := hp _ hd (by rw [loopFnIf_dec, alcFn_dec, tagFn_dec]; decide +kernel)
  rw [loopFnIf_inc, alcFn_inc, tagFn_inc] at h1
  rw [loopFnIf_dec, alcFn_dec, tagFn_dec] at h2
  refine ⟨h1, h2, fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have hb := List.all_eq_true.1 hO.1.2 q' hq'
  obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq'
  obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
  obtain ⟨q₄, hq₄, rfl⟩ := List.mem_map.1 hq₃
  have h3 := hp _ (hl q₄ hq₄)
  rw [(loopChk_sound hck).2 q₄ hq₄] at h3
  exact h3 (by simpa using hb)

theorem noBigL (h : (t.all fun q => q.1 != sym "pg_free_big") = true) (fuel : Nat) :
    NoBig (fueled fuel (loopT lp t)) ∧ NoBig (fueled fuel (tableLT alc on lp t)) := by
  refine ⟨fun q hq => ?_, noBig_tagT fun q hq => ?_⟩
  · obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    simpa using List.all_eq_true.1 h q₂ hq₂
  · obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    obtain ⟨q₃, hq₃, rfl⟩ := List.mem_map.1 hq₂
    simpa using List.all_eq_true.1 h q₃ hq₃

/-- **From the arena's knot over the table with loops to the interpreter's run**, for any table. -/
theorem level_loop (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hl : ∀ q ∈ t, inlineDec q.2 ∈ C.module.funcs)
    (hi : incFnLit ∈ C.module.funcs) (hd : decFnNLit ∈ C.module.funcs) (hck : loopChk lp t = true)
    (hO : rcOutL alc on lp t = true) (hP : rcParsedL M T alc on lp t (arMod alc on (loopMod lp C)) = true)
    (hbig : (t.all fun q => q.1 != sym "pg_free_big") = true) {s : ByteArray} (hs : sgRt s = none)
    {lo hi' k : Nat} {m : MemoryState} (hst : ArStart lo hi' m) {F fi fuel n : Nat}
    (h0 : OkOrFail (knotMA (mulB (numMul M T F)) T fi (fueled fuel (loopT lp t)) n s #[] m) (RunArena lo hi' k)) :
    OkOrFail (knotM (numMul M T F) T fi (fueled fuel (tableLT alc on lp t)) n s #[] m) fun r =>
      interpretSym M s #[] m = .ok r ∧ RunArena lo hi' k r ∧ NumFreed m r.1 := by
  have hsh := shapedL hl hi hd hck hO hP fuel
  obtain ⟨hb1, hb2⟩ := noBigL (alc := alc) (on := on) (lp := lp) hbig fuel
  have hmu := mulB_mu (numMul_good hT hN hR hK F)
  have hnl := RcMain.Live.Bor.ArStart.nla hst
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  have hty' : typedRC (fueled fuel (tableLT alc on lp t)) = true := by rw [typedRC_fueled]; exact hty
  refine level_end hT hM hN hR hty' hsh hb2 hs hst ?_
  have hD : ∀ q ∈ fueled fuel (loopT lp t), inlOK q.2.2 = true := fun q hq => by
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'
  unfold tableLT
  refine knotM_tag_okOrFail htag ?_
  cases alc with
  | true =>
    have e1 : tableLA true lp t = inlAT (loopT lp t) := by simp [tableLA, inlAT, alcFn]
    rw [e1, ← inlFnsA_fueled]
    refine knotM_okOrFail hmu hD (fun q hq => ?_) hb1 hnl h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    simpa using List.all_eq_true.1 halc q' hq'
  | false =>
    have e1 : tableLA false lp t = inlT (loopT lp t) := by simp [tableLA, inlT, alcFn]
    rw [e1, ← inlFnsD_fueled]
    exact knotM_okOrFailD hmu hD hb1 hnl h0

/-- **The arena's knot over the table with loops**, from the model's runs over the table with calls. -/
theorem arena_loop {mu : AllocFn} (hmu : MuOK mu) (hT : TyOK T) {Cs : List Name} {root : Name}
    (hA : arCheckL lp t Cs root = true) (hck : loopOKT lp t = true)
    (hfC : sym (mangle (nameStr root)) ∉ compSyms Cs) (ha : sym (mangle (nameStr root)) ≠ sym "pg_alloc")
    (hf : sym (mangle (nameStr root)) ≠ sym "pg_free") {lo hi k : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (fi fuel n : Nat)
    (hm : ∀ g n, fuel ≤ g → OkOrFail (@knotRC OvfRt.model T fi (fueled g t) n (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m)) fun r => k < 2 ^ 63 ∧ r.2 = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)] ∧
        ∀ o ∈ r.1.objects, o.frame = none → o.live = false)
    (hub : ∀ g n c e, fuel ≤ g → knotW T fi (fueled g t) n (some c) (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 64) m) ≠ .ub e)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled fuel (loopT lp t)) n (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) ≠ .fail e) :
    OkOrFail (knotMA mu T fi (fueled fuel (loopT lp t)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  simp only [arCheckL, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨⟨hs, hC⟩, hsig⟩ := hA
  have hW : ∀ g t n, knotW T fi (fueled g t) n none = @knotRC OvfRt.model T fi (fueled g t) n :=
    fun g t n => @knotG_model T fi OvfRt.model _ n
  have hdead : ∀ l, NLA (modelMem l m) := fun l o ho _ _ _ => modelMem_dead ho
  have hm' := loop_okOrFail (T := T) (fi := fi) hck (w := none) (s := sym (mangle (nameStr root))) (a := #[])
    (hdead (2 ^ 62)) (P := fun v => k < 2 ^ 63 ∧ v = #[.addr (.val ⟨UInt64.ofNat (2 * k + 1)⟩)]) fuel n
    fun g n hg => by rw [hW]; exact (hm g n hg).mono fun r hr => ⟨⟨hr.1, hr.2.1⟩, hr.2.2⟩
  rw [hW] at hm'
  have hk : k < 2 ^ 63 := by
    rcases hm' with ⟨e, he⟩ | ⟨r, -, hr⟩
    · exact absurd he (hnf e)
    · exact hr.1.1
  refine (run_arenaM hmu hT hs hC hsig hfC ha hf hst (j := k) (by omega) hnf
    (hm'.mono fun r hr => ⟨hr.1.2, hr.2⟩)
    fun c e => loop_noUB hck (hdead _) fuel n (fun g n e hg => hub g n c e hg) e).mono ?_
  rintro r ⟨h1, h2⟩
  exact ⟨hk, h1, h2⟩

/-- The two alternatives, from the runs of the knot. -/
theorem two_ways {s : ByteArray} {m : MemoryState} {P : MemoryState × Array RuntimeValue → Prop} {ι : Type}
    {x : ι → Interp (MemoryState × Array RuntimeValue)}
    (h : ∀ i, OkOrFail (x i) fun r => interpretSym M s #[] m = .ok r ∧ P r) :
    (∃ r, interpretSym M s #[] m = .ok r ∧ P r) ∨ ∀ i, ∃ op, x i = .fail op := by
  by_cases hex : ∃ r, interpretSym M s #[] m = .ok r ∧ P r
  · exact .inl hex
  · refine .inr fun i => ?_
    rcases h i with hf | ⟨a, -, ha⟩
    · exact hf
    · exact absurd ⟨a, ha⟩ hex

theorem tyOK_of (hT : TOK T) : TyOK T := ⟨hT.ptr, fun w _ => hT.int w⟩

end

/-! ## The borrowing emitter -/

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {projB : Bool}

/-- **The program theorem of the borrowing emitter with two allocators and with loops.** The statement of
    `rcFrontB_num` for the module `arMod alc on (loopMod lp C)`: with `lp` every self tail call of the counted
    program is a jump, also behind an `inc` or a `dec`. The premises `hO`, `hP`, `hA` and `hm` are those of
    `rcFrontB_num` for the table with loops; `hL` is the computed check of the pass. -/
theorem rcFrontB_num_loop (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckL lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled fuel₁ (loopT lp (tableGB e root ds projB))) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  obtain ⟨h1, hown, -⟩ := rcCheckBB_sound h
  have G := gateR_sound h1
  obtain ⟨hcomp, hl, hinc, hdec⟩ := emit_linkB h hC
  have hfr := G.frag
  simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  obtain ⟨d, hdm, hdn⟩ := List.mem_map.1 G.root_decl
  have hmem : mangle (nameStr root) ∈
      ((dsOf e (reachD root ds) ds)).map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hdm, by rw [hdn]⟩
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.2 _ (List.mem_append_left _ hmem)).1
  have hs : sgRt (sym (mangle (nameStr root))) = none := by simp [sgRt, n1, n2, n3, n4]
  have hfC : sym (mangle (nameStr root)) ∉ compSyms (csOf (reachD root ds) ds) := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := nodupS_sound hfr.1.2
    unfold namesC at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  obtain ⟨pa, hTp⟩ := id hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hrun' := callDecl_gate h1 hrun
  have key : ∀ F fi fuel n, OkOrFail (knotM (numMul M T F) T fi
      (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n (sym (mangle (nameStr root))) #[] m) fun r =>
        interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1 := by
    intro F fi fuel n
    refine level_loop hT hM hN hR hK (fun q hq => List.mem_of_find?_eq_some (hl q hq)) hinc hdec hL hO hP
      (noBigB_of_gate h) hs hst ?_
    refine okOrFail_of_modelM 0 (fun fi f n hnf => ?_) hm fi fuel n
    refine arena_loop (mulB_mu (numMul_good hT hN hR hK F)) (tyOK_of hT) hA (loopChk_sound hL).1 hfC n4 n3 hst
      fi f n (fun g n _ => ?_) (fun g n c e _ => ?_) hnf
    · exact letI : OvfRt := OvfRt.model; rcMainB_model hT8 hT32 hT16 hT64 hTp fi g G.frag hown hcomp G.root_decl
        G.root_ar (callDecl_subD G.ok hrun') hcost (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob)
        (fun o ho => ⟨modelMem_dead ho, by
          simp only [modelMem, Array.mem_map] at ho
          obtain ⟨o', ho', rfl⟩ := ho
          exact hst.noframe o' ho'⟩) n
    · exact RcMain.Live.Bor.knotW_noUB hT8 hT32 hT16 hT64 hTp fi g G.frag hown hcomp G.root_decl G.root_ar
        (callDecl_subD G.ok hrun') hcost (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e
  rcases two_ways (ι := Nat × Nat × Nat × Nat) (fun i => key i.1 i.2.1 i.2.2.1 i.2.2.2) with h | h
  · exact .inl h
  · exact .inr fun F fi fuel n => h (F, fi, fuel, n)

open PureVeir.Proof.ArenaHm in
/-- `rcFrontB_num_loop` from the start of the module, with `hm` computed. -/
theorem rcFrontB_num_loop_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (h : rcCheckBB e root ds projB = true)
    {C : Compiled} (hC : emitRCB0 e root ds projB = .ok C)
    (hL : loopChk lp (tableGB e root ds projB) = true)
    (hO : rcOutL alc on lp (tableGB e root ds projB) = true)
    (hP : rcParsedL M T alc on lp (tableGB e root ds projB) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckL lp (tableGB e root ds projB) (csOf (reachD root ds) ds) root = true)
    {n₀ k : Nat} (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (hcost : runCost e root ds < 2 ^ 32) {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45)
    (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM F (loopT lp (tableGB e root ds projB)) n₁ (mangle (nameStr root)) []
      (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧
          RunArena (2 ^ 20) (2 ^ 20 + n) k r ∧ NumFreed m r.1) ∨
        ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi
          (fueled fuel (tableLT alc on lp (tableGB e root ds projB))) n (sym (mangle (nameStr root))) #[] m =
            .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontB_num_loop hT hM hN hR hK h hC hL hO hP hA hrun hcost h4
    (hm_of_eval (j := 0) hT h4.inv (by rw [h3]; exact hev))⟩

end

/-! ## The emitter with reset and reuse -/

section
variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on lp : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

/-- **The program theorem of the emitter with reset and reuse, with two allocators and with loops**: the statement
    of `rcFrontS_num` for the module `arMod alc on (loopMod lp C)`. The premises on the table are those of
    `rcFrontB_num_loop`. -/
theorem rcFrontS_num_loop (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckL lp (tableGR root X) (X.Cs root) root = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (loopT lp (tableGR root X))) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m =
        .fail op := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, hrun'⟩, h4⟩ := counted_run h.1 hrun hb
  have hcost' := Nat.lt_of_le_of_lt h4 (hcost _ _ hb)
  have hg := h1.1.2
  have G := cntGate_sound hg
  obtain ⟨hcomp, hl, hinc, hdec⟩ := emit_linkR hX hg hC
  have hfr := rcFragR_sound G.frag
  obtain ⟨d, hdm, hdn⟩ := List.mem_map.1 G.root_decl
  have hmem : mangle (nameStr root) ∈ X.dr.map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hdm, by rw [hdn]⟩
  obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.names _ (List.mem_append_left _ hmem)).1
  have hs : sgRt (sym (mangle (nameStr root))) = none := by simp [sgRt, n1, n2, n3, n4]
  have hfC : sym (mangle (nameStr root)) ∉ compSyms (X.Cs root) := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := hfr.nodup
    unfold namesR at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  obtain ⟨pa, hTp⟩ := id hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have key : ∀ F fi fuel n, OkOrFail (knotM (numMul M T F) T fi
      (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m) fun r =>
        interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1 := by
    intro F fi fuel n
    refine level_loop hT hM hN hR hK (fun q hq => List.mem_of_find?_eq_some (hl q hq)) hinc hdec hL hO hP
      (noBigR_of_gate hg) hs hst ?_
    refine okOrFail_of_modelM 4 (fun fi f n hnf => ?_) hm fi fuel n
    refine arena_loop (mulB_mu (numMul_good hT hN hR hK F)) (tyOK_of hT) hA (loopChk_sound hL).1 hfC n4 n3 hst
      fi (f + 4) n (fun g n hg => ?_) (fun g n c e hg => ?_) hnf
    · obtain ⟨g, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
      exact letI : OvfRt := OvfRt.model; rcMainR_model hT8 hT32 hT16 hT64 hTp fi g G.frag hcomp G.root_decl
        G.root_ar hrun' hcost' (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob)
        (fun o ho => ⟨modelMem_dead ho, by
          simp only [modelMem, Array.mem_map] at ho
          obtain ⟨o', ho', rfl⟩ := ho
          exact hst.noframe o' ho'⟩) n
    · obtain ⟨g, rfl⟩ : ∃ j, g = j + 4 := ⟨g - 4, by omega⟩
      exact RcMain.Live.Reu.knotW_noUB hT8 hT32 hT16 hT64 hTp fi g G.frag hcomp G.root_decl G.root_ar hrun' hcost'
        (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e
  rcases two_ways (ι := Nat × Nat × Nat × Nat) (fun i => key i.1 i.2.1 i.2.2.1 i.2.2.2) with h | h
  · exact .inl h
  · exact .inr fun F fi fuel n => h (F, fi, fuel, n)

open PureVeir.Proof.ArenaHm in
/-- `rcFrontS_num_loop` from the start of the module, with `hm` computed. -/
theorem rcFrontS_num_loop_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M)
    (hR : ownShapesB M T = true) (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hA : arCheckL lp (tableGR root X) (X.Cs root) root = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM (F + 4) (loopT lp (tableGR root X)) n₁ (mangle (nameStr root)) []
      (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧
          RunArena (2 ^ 20) (2 ^ 20 + n) k r ∧ NumFreed m r.1) ∨
        ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi
          (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m =
            .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontS_num_loop hT hM hN hR hK hX h hC hL hO hP hA hrun hcost h4
    (hm_of_eval (j := 4) hT h4.inv (by rw [h3]; exact hev))⟩

end

end PureVeir.Proof.Loop
