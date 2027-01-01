module

public import PureVeir.Proof.RcNumR.Linked
public import PureVeir.Proof.DirApply.FrontS
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem of the emitter with reset and reuse for the plain allocator, with numbers of any size

The module is `arMod false on (loopMod lp (dirMod d ap inlineDec C))`: the output `C` of the emitter with borrowed arguments,
reset and reuse; with `d` calls of closures on registers, with `lp` self tail calls as jumps, with `on` the tagged words.
`pg_alloc` and `pg_free` are the plain allocator (`RcHandlers`).

* `rcFrontP_linked`: for any linked number functions that meet the contract (`LinkedRt`).
* `rcFrontP_big`: for the VeIR number functions over the module's own allocator, from `KernelRuns`.
* `rcFrontP_big_start`: from the memory of the module.
* `rcFrontP_assumed`: for the functions of the module itself, whatever they are, from an assumed contract.

The conclusion has two alternatives: VeIR's run returns the number `k`, of any size, and nothing but the result is left, or
the run of the model fails at every fuel and call depth. No premise says that a run returns.
-/

@[expose] public section

namespace PureVeir.Proof.RcNumR

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcMain.Live.Reu (namesR progR)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns guardOracle)
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain.Free (cntMode cntRep RtCnt FreeBigOK RunFreed)
open PureVeir.Proof.RcMain.Free.Reu (tagsRB tableRD callSpecCB_of_checkR callSpecCB_of_checkRD rcMainR_num_new_spec)
open PureVeir.Proof.Dir (padC padC_le)

attribute [local instance] cntStart cntMode

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {rt : CallOracle} {on lp d : Bool}
  {e : FVarId} {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc : Nat}

/-! ## The functions with calls -/

/-- Every run of the plain knot over the table `t` fails, or ends with the number `k` and nothing else. -/
def EndsP (T : MTy → TypeAttr) (rt : CallOracle) (j : Nat) (t : List (ByteArray × MFunc)) (f : ByteArray)
    (m : MemoryState) (k : Nat) : Prop :=
  ∀ fi fuel n, OkOrFail (knotP rt T fi (fueled (fuel + j) t) n f #[] m) (RunFreed m.objects.size k)

/-! ## The limit of the counts -/

/-- **The run of the counted program counts `2 ^ 32` or more**, so an object may get more references than its count word of
    32 bits holds. The count is `costF`, an upper bound of the references that the run makes. An increment past the limit
    fails, in `pg_inc` and in `lean_nat_big_mod` (`PureVeirTest/RcNumR/CountWrap.lean`). So `rcFrontP_linked` and
    `rcFrontP_big` have no premise on the count; the returning theorems of `Returns.lean` say nothing of such a run.
    `BudgetS` excludes this case (`not_countLimit_of_budget`). -/
def CountLimit (X : Cnt) (root : Name) : Prop := 2 ^ 32 ≤ costF (progR X.dr X.ss) root []

/-- **The budget of the source bounds the count of the counted program.** -/
theorem cost_of_budget (h : rcCheckR fc e root ds X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds) :
    costF (progR X.dr X.ss) root [] < 2 ^ 32 := by
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := budget_of_check h (callDecl_srcD h1.1.1 hrun)
  exact Nat.lt_of_le_of_lt (counted_run h hrun hb).2 (hcost _ _ hb)

theorem not_countLimit_of_budget (h : rcCheckR fc e root ds X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds) : ¬ CountLimit X root :=
  Nat.not_le.2 (cost_of_budget h hrun hcost)

/-- **The emitted functions with calls end**, for any number functions that meet the contract. -/
theorem endsP (hT : TOK T) (hC' : RtCnt cntRep rt) (hF : FreeBigOK (rt (sym "pg_free_big")))
    (hX : cntOf e root ds K = X) (h : rcCheckR fc e root ds X = true) {C : Compiled}
    (hC : emitR e root ds K = .ok C) (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) :
    EndsP T rt 4 (tableSD d C root X) (sym (mangle (nameStr root))) m k := by
  letI : PureVeir.Proof.RcMain.Live.Reu.CntBound := ⟨costF (progR X.dr X.ss) root [] + 1⟩
  have hcost : costF (progR X.dr X.ss) root [] < PureVeir.Proof.RcMain.Live.Reu.CntBound.W := Nat.lt_succ_self _
  have h1 := h
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := budget_of_check h (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, hrun'⟩, -⟩ := counted_run h hrun hb
  have G := cntGate_sound h1.1.2
  have hcomp := (emit_linkR hX h1.1.2 hC).1
  have hbig : "pg_free_big" ∉ namesR X.dr X.ss (X.Cs root) (X.Bs root) := fun hm => G.aux _ hm List.mem_cons_self
  obtain ⟨pa, hTp⟩ := id hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  intro fi fuel n
  letI : NumB := plainB
  letI : Free.LiveB := ⟨m.objects.size⟩
  unfold tableSD
  split
  · exact (rcMainR_num_new_spec (call := knotP rt T fi (fueled (fuel + 4)
      (tableRD (padC C) X.dr X.ss (X.Cs root) (X.Bs root))) n) G.frag G.root_decl
      (callSpecCB_of_checkRD (w := none) (padC_le C) rfl (.inl ⟨rfl, rfl⟩) hC' hF hT8 hT32 hT16 hTp fi fuel G.frag hcomp
        hG hbig n root G.root_decl) G.root_ar hrun' hcost hinv hgl).mono fun _ h => h.1
  · exact (rcMainR_num_new_spec (call := knotP rt T fi (fueled (fuel + 4) (tableGR root X)) n) G.frag G.root_decl
      (callSpecCB_of_checkR (w := none) rfl (.inl ⟨rfl, rfl⟩) hC' hF hT8 hT32 hT16 hTp fi fuel G.frag hcomp hG hbig n
        root G.root_decl) G.root_ar hrun' hcost hinv hgl).mono fun _ h => h.1

/-! ## Jumps, the inline path and the tagged words -/

theorem noBig_fueled {t : List (ByteArray × MFunc)} (h : (t.all fun q => q.1 != sym "pg_free_big") = true) (fuel : Nat) :
    NoBig (fueled fuel t) := by
  intro q hq
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  simpa using List.all_eq_true.1 h q' hq'

/-- **From the contract's functions with calls to the linked functions with jumps.** -/
theorem endsP_loop {j k : Nat} {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState} (hL : LinkedRt M T lp rt)
    (hck : loopOKT lp t = true) (hbig : (t.all fun q => q.1 != sym "pg_free_big") = true) (hnla : NLA m)
    (h : ∀ rt', RtCnt cntRep rt' → FreeBigOK (rt' (sym "pg_free_big")) → EndsP T rt' j t f m k) :
    EndsP T rt j (loopT lp t) f m k := by
  obtain ⟨rt', hr, hC, hF⟩ := hL.model
  have h := h rt' hC hF
  intro fi fuel n
  rcases hr with hr | ⟨rfl, hr⟩
  · refine knotP_okOrFail ?_
    have hbf : t.find? (fun q => q.1 == sym "pg_free_big") = none := by
      rw [List.find?_eq_none]; intro q hq; simpa using List.all_eq_true.1 hbig q hq
    have hnum := knotF_okOrFail (noBig_fueled hbig _) (h fi (fuel + maxBlocks t)) (n * (fuel + j + 1))
    rw [show fuel + maxBlocks t + j = fuel + j + maxBlocks t by omega, knotFr] at hnum
    rcases knotF_loop (T := T) (fi := fi) (hr _) hr hck hbf (g := fuel + j) le_maxBlocks (Nat.le_refl _) n _
      (Nat.le_refl _) f id (fun _ _ h => h) #[] m m (MR.start hnla) with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
    · exact .inl ⟨e, he⟩
    · rw [he] at hnum; rcases hnum with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
    · rw [h2] at hnum
      rcases hnum with ⟨_, h⟩ | ⟨_, h, h5⟩
      · cases h
      · cases h; exact .inr ⟨r₁, h1, runFreed_mr h3 h4.mr h5⟩
  · rw [loopT_false, knotP_eqNLA hL.nla hr _ n f #[] m hnla]
    exact h fi fuel n

/-- **One level**: a run of the plain knot over the final functions fails, or it is the interpreter's run, returns the
    number and frees all other memory. -/
theorem plain_level (hT : TOK T) (hM : RcHandlers M) (hL : LinkedRt M T lp rt) {j k : Nat}
    {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState}
    (hck : loopOKT lp t = true) (hO : rcOutL false on lp t = true)
    (hsh : ∀ fuel, RcShapedN M T (fueled fuel (tableLT false on lp t)))
    (hbig : (t.all fun q => q.1 != sym "pg_free_big") = true) (hs : sgRt f = none) (hnla : NLA m)
    (h : ∀ rt', RtCnt cntRep rt' → FreeBigOK (rt' (sym "pg_free_big")) → EndsP T rt' j t f m k) (fi fuel n : Nat) :
    OkOrFail (knotP rt T fi (fueled (fuel + j) (tableLT false on lp t)) n f #[] m) fun r =>
      interpretSym M f #[] m = .ok r ∧ RunFreed m.objects.size k r := by
  have h0 := endsP_loop hL hck hbig hnla h fi fuel n
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, -⟩, hty⟩, -⟩, htag⟩ := hO
  have hf : OkOrFail (knotP rt T fi (fueled (fuel + j) (tableLT false on lp t)) n f #[] m)
      (RunFreed m.objects.size k) := by
    refine knotR_tag_okOrFail htag ?_
    have e1 : tableLA false lp t = inlT (loopT lp t) := by simp [tableLA, inlT, alcFn]
    rw [e1, ← inlFnsD_fueled]
    refine knotR_okOrFailD (knotP_nla hL.nla _) (fun q hq => ?_) (noBigL (alc := false) (on := on) hbig _).1 hnla h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'
  have hty' : typedRC (fueled (fuel + j) (tableLT false on lp t)) = true := by rw [typedRC_fueled]; exact hty
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · obtain ⟨t', ht⟩ := knotR_nullary hL.below hty' hs hr
    exact .inr ⟨r, hr, (PureVeir.Proof.RcBlink.nlaO_interp (knotP_below hT hM hL.below hL.nla hty' (hsh _) n) ht (a := #[]) trivial
      hnla hr).1, hq⟩

/-! ## The program theorems -/

/-- **The program theorem for any linked number functions that meet the contract.** `rt i` are the functions, for each `i`
    (the fuel of VeIR functions, or nothing). VeIR's run of the parsed module returns the number `k`, of any size, and
    leaves only the result allocated; or the model fails at every `i`, fuel and call depth.

    `RunFreed` speaks of heap objects only. `NLA r.1` with `r.1.depth = m.depth` says that no live stack object belongs to a
    frame above that of the caller. Objects older than the run are not mentioned. -/
theorem rcFrontP_linked {ι : Type} {rt : ι → CallOracle} (hT : TOK T) (hM : RcHandlers M)
    (hL : ∀ i, LinkedRt M T lp (rt i)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root X)
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ i fi fuel n, ∃ op, knotP (rt i) T fi (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have h0 := h
  simp only [rcCheckR, Bool.and_eq_true] at h0
  obtain ⟨-, n1, n2, n3, n4⟩ := rootR h0.1.2
  obtain ⟨hl, hinc, hdec⟩ := dir_linkS (d := d) hX h0.1.2 hC hap
  rcases two_ways (M := M) (m := m) (P := fun r => RunFreed m.objects.size k r ∧ NLA r.1 ∧ r.1.depth = m.depth)
      (ι := ι × Nat × Nat × Nat) (fun i => by
    rcases plain_level hT hM (hL i.1) (loopChk_sound hJ).1 hO
      (shapedL hl hinc hdec hJ hO hP) (noBigSD h0.1.2 C) (by simp [sgRt, n1, n2, n3, n4]) hnla
      (fun rt' hC' hF => endsP hT hC' hF hX h hC hG hrun hinv hgl) i.2.1 i.2.2.1 i.2.2.2 with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, h1, h2, knotP_nla (hL i.1).nla _ _ _ _ _ _ hr hnla⟩) with h | h
  · exact .inl h
  · exact .inr fun i fi fuel n => h (i, fi, fuel, n)

/-- **The program theorem of the emitter of the command for the plain allocator, with numbers of any size.** The number
    functions are the VeIR functions `ownFns` in the module, over the module's allocator for numbers `pg_num_alloc`,
    `pg_num_free` (`NumHandlers`), and the arithmetic kernels meet their contracts (`KernelRuns`).

    Either VeIR's run of the parsed module returns the number `k` of the λpure program, of any size, and nothing but the
    result is left, or the run of the model fails at every fuel and call depth. -/
theorem rcFrontP_big (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root X)
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontP_linked hT hM (linked_numRt hT hN hR hK) hX h hC hap hJ hO hP hG hrun hinv hgl hnla

/-- **`rcFrontP_big` from the memory of the module.** -/
theorem rcFrontP_big_start (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root X)
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M l).depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRt M T F) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[]
      (MemoryState.ofModule M l) = .fail op :=
  rcFrontP_big hT hM hN hR hK hX h hC hap hJ hO hP hG hrun (ofModule_ok M l hb).1 (ofModule_ok M l hb).2
    (nla_ofModule M l)

/-- **The program theorem with an assumed contract**: the number functions are those that the module `M` has under Lean's
    names, whatever they are. Assumed: they meet `RtCnt` and `FreeBigOK`, they leave no stack object, and with jumps they
    do not see the frame numbers.

    **Lean 4.37's own functions do not meet this contract.** `cntRep` asks for a number object of 32 bytes with the length in
    word 2 and the pointer to digits of 64 bits in word 3. With GMP the object of Lean 4.37 has 24 bytes, with the pointer in
    word 2; without GMP its digits have 32 bits. So this theorem says nothing of a module linked with Lean's runtime. -/
theorem rcFrontP_assumed (hT : TOK T) (hM : RcHandlers M) (hNL : OracleNLA (modRt M T))
    (hCnt : RtCnt cntRep (modRt M T)) (hFree : FreeBigOK (modRt M T (sym "pg_free_big")))
    (hResp : lp = true → RespO (modRt M T) (modRt M T)) (hX : cntOf e root ds K = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root X)
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hG : tagsRB X.dr = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ fi fuel n, ∃ op, knotP (modRt M T) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[] m = .fail op := by
  have hL : LinkedRt M T lp (modRt M T) := by
    cases lp with
    | false => exact ⟨modRt_below, hNL, _, .inr ⟨rfl, fun _ _ _ _ => rfl⟩, hCnt, hFree⟩
    | true => exact linked_of_resp modRt_below hNL (hResp rfl) hCnt hFree
  exact (rcFrontP_linked (ι := Unit) (rt := fun _ => modRt M T) hT hM (fun _ => hL) hX h hC hap hJ hO hP hG hrun
    hinv hgl hnla).imp_right fun h => h ()

end PureVeir.Proof.RcNumR
