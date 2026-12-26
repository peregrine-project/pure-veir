module

public import PureVeir.Proof.RcNumAlloc.Front
public import PureVeir.Proof.Arena.FrontE
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The program theorem with two allocators for the emitter with reset and reuse

`rcFrontS_num` is `rcFrontS_arena` (the arena-program development) for a module with the number runtime `ownFns` and its own allocator:
the method and the new premises are those of `rcFrontB_num`. `rcFrontS_num_link`: with the machine code of the
kernels. `rcFrontS_num_start`: from the start of the module.
-/

@[expose] public section

namespace PureVeir.Proof.NumAlloc

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.RcMain.Live.Reu PureVeir.Proof.Ren
open PureVeir.Proof.RcMain.Live.Bor (compSyms RunArena)
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns kernelNames)

/-- `rcMainR_arena_level` for `mu`. -/
theorem rcMainR_level {mu : AllocFn} (hmu : MuOK mu) {sg8 sg : IntegerType.Signedness} {T : MTy → Veir.TypeAttr}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi fuel : Nat)
    {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId}
    {Cs Bs : List Name} (h : rcFragR dr ss F Yv Cs Bs = true) (hcomp : compBR dr ss = true)
    {root : Name} (hck : arCheckR dr ss Cs Bs root = true)
    (hroot : root ∈ dr.map (·.name)) (har : arR dr ss root = 0)
    {n₀ k : Nat} (hrun : callDecl (progR dr ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR dr ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (n : Nat)
    (hnf : ∀ e, @knotRC OvfRt.model T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[]
      (modelMem (2 ^ 62) m) ≠ .fail e) :
    OkOrFail (knotMA mu T fi (fueled (fuel + 4) (tableR dr ss Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunArena lo hi k) := by
  have hTy : TyOK T := ⟨⟨pa, hTp⟩, fun w hw => by
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, hT8⟩
    · exact ⟨_, hT16⟩
    · exact ⟨_, hT⟩⟩
  simp only [arCheckR, Bool.and_eq_true, decide_eq_true_eq] at hck
  obtain ⟨⟨hs, hC⟩, hsig⟩ := hck
  have hm := letI : OvfRt := OvfRt.model; rcMainR_model hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost
    (modelMem_inv (l := 2 ^ 62) hst.inv) (modelMem_glob hst.glob) (fun o ho => ⟨modelMem_dead ho, by
      simp only [modelMem, Array.mem_map] at ho
      obtain ⟨o', ho', rfl⟩ := ho
      exact hst.noframe o' ho'⟩) n
  have hk : k < 2 ^ 63 := by
    rcases hm with ⟨e, he⟩ | ⟨r, -, hr⟩
    · exact absurd he (hnf e)
    · exact hr.1
  have hfr := rcFragR_sound h
  obtain ⟨d, hd, hdn⟩ := List.mem_map.1 hroot
  have hmem : mangle (nameStr root) ∈ dr.map (fun d => mangle (nameStr d.name)) :=
    List.mem_map.2 ⟨d, hd, by rw [hdn]⟩
  have hfC : sym (mangle (nameStr root)) ∉ compSyms Cs := by
    intro hin
    obtain ⟨g, hg, he⟩ := List.mem_map.1 hin
    have h1 := hfr.nodup
    unfold namesR at h1
    exact (List.nodup_append.1 h1).2.2 _ hmem _
      (List.mem_append_left _ (List.mem_map.2 ⟨g, hg, rfl⟩)) (sym_inj he).symm
  have hne := hfr.names _ (List.mem_append_left _ hmem)
  obtain ⟨-, -, hf, ha⟩ := rcNames_sound hne.1
  refine (run_arenaM hmu hTy hs hC hsig hfC ha hf hst (j := k) (by omega) hnf
    (hm.mono fun r hr => ⟨hr.2.1, hr.2.2⟩)
    fun c e => knotW_noUB hT8 hT hT16 hT64 hTp fi fuel h hcomp hroot har hrun hcost
      (modelMem_inv hst.inv) (modelMem_glob hst.glob) n c e).mono ?_
  rintro r ⟨h1, h2⟩
  exact ⟨hk, h1, h2⟩

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {alc on : Bool} {e : FVarId}
  {root : Name} {ds : List (Decl .impure)} {K : Kd} {X : Cnt} {fc fs : Nat} {A : Tab}

/-- **One level**, from a run of the counted program. -/
theorem knotR_num_level (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : cntGate root X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progR X.dr X.ss) n₀ root [] = .ok (.num k))
    (hcost : costF (progR X.dr X.ss) root [] < 2 ^ 32) {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableGR root X)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) (F fi fuel n : Nat) :
    OkOrFail (knotM (numMul M T F) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
        (sym (mangle (nameStr root))) #[] m)
      fun r => interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧
        NumFreed m r.1 := by
  have G := cntGate_sound h
  have hcomp := (emit_linkR hX h hC).1
  have hsh := shapedR_arena hX h hC hO hP (fuel + 4)
  have hbig := noBigR_of_gate h
  simp only [rcOutRA, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, halc⟩, hty⟩, -⟩, htag⟩ := hO
  obtain ⟨pa, hTp⟩ := hT.ptr
  obtain ⟨_, hT8⟩ := hT.int 8
  obtain ⟨_, hT16⟩ := hT.int 16
  obtain ⟨_, hT32⟩ := hT.int 32
  obtain ⟨_, hT64⟩ := hT.int 64
  have hmu := mulB_mu (numMul_good hT hN hR hK F)
  have hnl := RcMain.Live.Bor.ArStart.nla hst
  have hf : OkOrFail (knotM (mulB (numMul M T F)) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) := by
    have h0 : OkOrFail (knotMA (mulB (numMul M T F)) T fi (fueled (fuel + 4) (tableGR root X)) n
        (sym (mangle (nameStr root))) #[] m) (RunArena lo hi k) :=
      okOrFail_of_modelM 4 (fun fi f n hnf => rcMainR_level hmu hT8 hT32 hT16 hT64 hTp fi f G.frag hcomp hA
        G.root_decl G.root_ar hrun hcost hst n hnf) hm fi fuel n
    have hD : ∀ q ∈ fueled (fuel + 4) (tableGR root X), inlOK q.2.2 = true := fun q hq => by
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      exact List.all_eq_true.1 hinl q' hq'
    unfold tableRT
    refine knotM_tag_okOrFail htag ?_
    cases alc with
    | true =>
      have e1 : tableRA true root X = inlAT (tableGR root X) := by simp [tableRA, tableIR, inlAT, alcFn]
      rw [e1, ← inlFnsA_fueled]
      refine knotM_okOrFail hmu hD (fun q hq => ?_) (noBig_of_fueled hbig (fuel + 4)) hnl h0
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      simpa using List.all_eq_true.1 halc q' hq'
    | false =>
      have e1 : tableRA false root X = inlT (tableGR root X) := by simp [tableRA, tableIR, inlT, alcFn]
      rw [e1, ← inlFnsD_fueled]
      exact knotM_okOrFailD hmu hD (noBig_of_fueled hbig (fuel + 4)) hnl h0
  have hno : NoBig (fueled (fuel + 4) (tableRT alc on root X)) := by
    refine noBig_tagT fun q hq => ?_
    obtain ⟨q₁, hq₁, rfl⟩ := List.mem_map.1 hq
    obtain ⟨q₂, hq₂, rfl⟩ := List.mem_map.1 hq₁
    exact noBig_inlT hbig (fuel + 4) (q₂.1, fuel + 4, q₂.2) (List.mem_map.2 ⟨q₂, hq₂, rfl⟩)
  have hty' : typedRC (fueled (fuel + 4) (tableRT alc on root X)) = true := by
    rw [typedRC_fueled]; exact hty
  have hs : sgRt (sym (mangle (nameStr root))) = none := by
    obtain ⟨d, hd, he⟩ := List.mem_map.1 G.root_decl
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound
      ((rcFragR_sound G.frag).names _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
    rw [he] at n1 n2 n3 n4
    simp [sgRt, n1, n2, n3, n4]
  exact level_end hT hM hN hR hty' hsh hno hs hst hf

/-- **The program theorem of the emitter with reset and reuse, with two allocators.** The conclusion and the
    premises `hN`, `hR`, `hK` are those of `rcFrontB_num`, the others are those of `rcFrontS_arena`. -/
theorem rcFrontS_num (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableGR root X)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  simp only [rcCheckT, Bool.and_eq_true] at h
  have h1 := h.1
  simp only [rcCheckR, Bool.and_eq_true] at h1
  obtain ⟨b, hb⟩ := sizes_of_flow h.2 (srcB_sound h1.1.1).2.2.2.1 (callDecl_srcD h1.1.1 hrun)
  obtain ⟨⟨m₁, h3⟩, h4⟩ := counted_run h.1 hrun hb
  have key := knotR_num_level hT hM hN hR hK hX h1.1.2 hC hO hP hA h3 (Nat.lt_of_le_of_lt h4 (hcost _ _ hb)) hst hm
  by_cases hex : ∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧
      NumFreed m r.1
  · exact .inl hex
  · refine .inr fun F fi fuel n => ?_
    rcases key F fi fuel n with hf | ⟨a, -, ha⟩
    · exact hf
    · exact absurd ⟨a, ha⟩ hex

open PureVeir.Proof.Mpn.X86 in
/-- `rcFrontS_num` with the machine code of the kernels. -/
theorem rcFrontS_num_link {σ : Type} {Y : Machine σ} (Bd : Builds Y) (E : BitVec 64) (hB : KernelBytes Y)
    (hk : ∀ n ∈ kernelNames, interpretSym M (sym n) = linkOracle Y Bd E (sym n))
    (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {lo hi : Nat} {m : MemoryState} (hst : ArStart lo hi m)
    (hm : ∃ fi₁ fuel₁ n₁ r, @knotRC OvfRt.model T fi₁ (fueled (fuel₁ + 4) (tableGR root X)) n₁
      (sym (mangle (nameStr root))) #[] (modelMem (2 ^ 62) m) = .ok r) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArena lo hi k r ∧ NumFreed m r.1) ∨
    ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontS_num hT hM hN hR (kernelRuns_link Bd E hB hk) hX h hC hO hP hA hrun hcost hst hm

open PureVeir.Proof.ArenaHm in
/-- `rcFrontS_num` from the start of the module, with `hm` computed. -/
theorem rcFrontS_num_start (hT : TOK T) (hM : ArHandlers M T) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (hX : cntOf e root ds K = X)
    (h : rcCheckT fc fs A e root ds X = true) {C : Compiled} (hC : emitR e root ds K = .ok C)
    (hO : rcOutRA alc on root X = true) (hP : rcParsedRA M T alc on root X (arMod alc on C) = true)
    (hA : rcArR root X = true) {n₀ k : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num k)) (hcost : BudgetS e root ds)
    {l n : Nat} (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : (MemoryState.ofModule M l).nextBase ≤ 2 ^ 20) {F n₁ : Nat}
    (hev : (evalM (F + 4) (tableGR root X) n₁ (mangle (nameStr root)) [] (startK arNext)).isSome = true) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M l)) m allocState stLen ∧
      m.heapLimit = l ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧
          RunArena (2 ^ 20) (2 ^ 20 + n) k r ∧ NumFreed m r.1) ∨
        ∀ F fi fuel n, ∃ op, knotM (numMul M T F) T fi (fueled (fuel + 4) (tableRT alc on root X)) n
          (sym (mangle (nameStr root))) #[] m = .fail op) := by
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M l n hn hb
  exact ⟨m, h1, h2, h4, rcFrontS_num hT hM hN hR hK hX h hC hO hP hA hrun hcost h4
    (hm_of_eval (j := 4) hT h4.inv (by rw [h3]; exact hev))⟩

end PureVeir.Proof.NumAlloc
