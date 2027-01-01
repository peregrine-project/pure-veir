module

public import PureVeir.Proof.ArrFront.ProgA
public import PureVeir.Proof.ArrFront.DecArr
public import PureVeir.Proof.ArrFront.Mode
public import PureVeir.Proof.RcNumR.Linked
public import PureVeir.Proof.Loop.KnotR
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# The run of a program with arrays, closures and numbers of any size

The text of `RcNumR/Front.lean` for a counted program `dr`, `ss` that calls the array functions. The functions of the module
are the table `tableA` with the flags for loops (`lp`) and tagged words (`on`), `pg_inc`, `decFnAI` and the number functions.

* `endsA`: every run of the plain knot over `tableA` fails, or returns the number `k` and leaves nothing else;
* `endsA_loop`: the same with self tail calls as jumps, over linked number functions;
* `shapesA`: the check that the parsed module has the functions; `plain_levelA`: a run of the knot is the interpreter's;
* **`rcFrontA_linked`**, **`rcFrontA_big`**, `rcFrontA_big_start`: the program theorem. Its premise `hrun` is a run of the
  counted program over opaque arrays (`progO`); `Src.lean` derives it from a run of the λpure program.
-/

@[expose] public section

namespace PureVeir.Proof.ArrFront

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.Loop PureVeir.Proof.RcNumR
open PureVeir.Proof.RcMain.Live.Reu (Sk)
open PureVeir.Proof.RcMain.ArrF
open PureVeir.Proof.RcMain.Free.Reu.ArrS
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag
open PureVeir.Proof.NumAlloc (NumHandlers ownShapesB)
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.Mpn.Cnt (cntStart)
open PureVeir.Proof.RcMain.Free (cntMode cntModeA cntRep RtCnt FreeBigOK RunFreed CNum)

attribute [local instance] cntStart

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr} {rt : CallOracle} {on lp : Bool}
  {dr : List (Decl .impure)} {ss : List Sk} {F : Name → List Bool} {Yv : Name → List FVarId} {Cs Bs : List Name}
  {root : Name}

/-! ## The functions with calls -/

/-- **Every run of the plain knot over the functions of a checked program fails, or returns the number `k` and leaves
    nothing else.** -/
theorem endsA (hT : TOK T) (hC : @RtCnt cntMode cntRep rt) (hF : @FreeBigOK cntMode (rt (sym "pg_free_big")))
    (h : rcFragA dr ss F Yv Cs Bs = true) (hcomp : compBA dr ss = true) (hbig : "pg_free_big" ∉ namesA dr ss Cs Bs)
    (hroot : root ∈ dr.map (·.name)) (har : arA dr ss root = 0) {n₀ k : Nat}
    (hrun : callDecl (progO dr ss) n₀ root [] = .ok (.num k)) {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m)
    (fi fuel n : Nat) : OkOrFail (@knotP decCArr rt T fi (fueled (fuel + 4) (tableA dr ss Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m) (RunFreed m.objects.size k) := by
  letI : DecC := decCArr
  letI : Free.NumM := cntModeA
  letI : Free.LiveB := ⟨m.objects.size⟩
  letI : NumB := plainB
  letI : Free.Reu.CntBound := ⟨BfA pcA (progO dr ss) Cs (arA dr ss) root [] + 1⟩
  have hfr := rcFragA_sound h
  have hfl : F root = [] := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨d', -, hd', hn, b, tys, hdr⟩ := hfr.decl d hd
    have h1 := hdr.fl
    have h2 : d'.params.size = 0 := by simpa [arA, IProg.arity?, hd'] using har
    rw [hn, h2] at h1
    exact List.eq_nil_of_length_eq_zero h1
  have hS := callSpecCB_of_tabA (w := none) (rt := rt) (decModeA rfl) (.inl ⟨rfl, rfl⟩) (rtCnt_A hC) (freeBig_A hF) hT fi fuel h hcomp
    hbig (tableA_fst dr ss Cs Bs) (fun _ h => h) n root hroot
  rw [hfl] at hS
  have hst := Free.Arr.stA_init hinv (fun _ => Nat.le_refl _)
  have hs := hS.spec [] [] [] [] [] [] 0 m m [] hst.view hinv hgl rfl rfl
    (fun j h1 _ => absurd h1 (Nat.not_lt_zero j)) (fun _ h => by cases h) (fun _ h => by cases h)
    hst.heap hst.closed (by simp only [Free.total, selT]; exact Nat.lt_succ_of_le (by simp))
    ⟨[], rfl, ⟨n₀, _, hrun⟩, fun _ h => by cases h⟩
  refine OkOrFail.mono hs ?_
  rintro r ⟨w, ⟨n', hw⟩, -, p, hr, hp, U, m₀', D, G, hv, hi, hk, hrel, hch, hcl, ht⟩
  have h1 := phi_call hfr.phi hrun
  rw [phi_num] at h1
  obtain rfl := callDecl_det h1 hw
  refine Free.Arr.memRet_end (R := rtA dr ss) ⟨p, hr, hp, U, D, m₀', G, ⟨hv, hi, hch, hcl⟩, hk, ?_, ht⟩
  show RObj _ m₀' _ (UInt64.ofNat p).toNat
  rwa [UInt64.toNat_ofNat_of_lt' hp]

/-! ## The knot for any `pg_dec` -/

section
variable [DecC] {fi : Nat} {fns : List (ByteArray × Nat × MFunc)}

theorem chainP_nla {E : CallOracle} (hE : OracleNLA E) :
    ∀ k, OracleNLA (chainF (rcGR pgAlloc pgFreeModel T fi E) k)
  | 0 => fun _ _ _ _ h => by cases h
  | k + 1 => fun s a m r h hm => by
    have ih := chainP_nla hE k
    have h : rcGR pgAlloc pgFreeModel T fi E (chainF (rcGR pgAlloc pgFreeModel T fi E) k) s a m = .ok r := h
    unfold rcGR at h
    split at h
    · exact runFuncCFG_nla ih h hm
    split at h
    · exact runFuncCFG_nla ih h hm
    split at h
    · exact pgFreeModel_nla h hm
    split at h
    · exact pgAlloc_nla h hm
    · exact hE s a m r h hm

theorem limP_nla {E : CallOracle} (hE : OracleNLA E) : OracleNLA (limF (rcGR pgAlloc pgFreeModel T fi E)) := by
  intro s a m r h hm
  by_cases hex : ∃ k, chainF (rcGR pgAlloc pgFreeModel T fi E) k s a m ≠ .fail none
  · obtain ⟨k, hn⟩ := hex
    rw [limF_eq rcGR_mono hn] at h
    exact chainP_nla hE k s a m r h hm
  · unfold limF at h; rw [dite_eq_right hex] at h; cases h

/-- `knotP_nla` for any `pg_dec`. -/
theorem knotP_nlaD (hr : OracleNLA rt) : ∀ n, OracleNLA (knotP rt T fi fns n)
  | 0 => limP_nla fun _ _ _ _ h => by cases h
  | n + 1 => limP_nla fun s a m r h hm => by
    unfold tabR at h
    split at h
    · exact runFuncCFG_nla (knotP_nlaD hr n) h hm
    · exact hr s a m r h hm

/-- `knotP_below` for any `pg_dec`. -/
theorem knotP_belowD [DecI] (hT : TOK T) (hM : RcHandlers M) (hb : BelowRt M T rt) (hr : OracleNLA rt)
    (hty : typedRC fns = true) (hsh : RcShapedN M T fns) (n : Nat) : Below M T fns (nlaO (knotP rt T fi fns n)) := by
  obtain ⟨pa, hpa⟩ := id hT.ptr
  exact (knotR_below hT (rcGR_step (fun a m r h => ⟨⟨by rw [hM.free]; exact h, pgFree_conf hT h⟩, pgFreeModel_nla h⟩)
    fun a m r h => ⟨⟨by rw [hM.alloc]; exact h, pgAlloc_conforms hpa h⟩, pgAlloc_nla h⟩) hb hr hty hsh n).1

end

/-! ## Jumps, the inline path and the tagged words -/

/-- **From the contract's functions with calls to the linked functions with jumps**, for any table. -/
theorem ends_loopA [DecC] {k : Nat} {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState}
    (hL : LinkedRt M T true rt) (hck : loopOKT lp t = true) (hnla : NLA m)
    (h : ∀ rt', @RtCnt cntMode cntRep rt' → @FreeBigOK cntMode (rt' (sym "pg_free_big")) → ∀ fi fuel n,
      OkOrFail (knotP rt' T fi (fueled (fuel + 4) t) n f #[] m) (RunFreed m.objects.size k)) (fi fuel n : Nat) :
    OkOrFail (knotP rt T fi (fueled (fuel + 4) (loopT lp t)) n f #[] m) (RunFreed m.objects.size k) := by
  obtain ⟨rt', hr, hC, hF⟩ := hL.model
  have hr : RespO rt rt' := hr.resolve_right fun h => by cases h.1
  obtain ⟨fu, N, hfu, hR⟩ := knotR_loopIf (T := T) (fi := fi) (ent := fun _ g => g) pgAlloc_resp pgFreeModel_resp hr entOK_id
    hck (fuel + 4) n
  obtain ⟨fu, rfl⟩ : ∃ g, fu = g + 4 := ⟨fu - 4, by omega⟩
  have h0 := h rt' hC hF fi fu N
  rcases hR f id (fun _ _ h => h) #[] m m (MR.start hnla) with ⟨e, he⟩ | ⟨e, he⟩ | ⟨r₁, r₂, h1, h2, h3, h4⟩
  · exact .inl ⟨e, he⟩
  · have he : knotP rt' T fi (fueled (fu + 4) t) N f #[] m = .ub e := he
    rw [he] at h0; rcases h0 with ⟨_, h⟩ | ⟨_, h, -⟩ <;> cases h
  · have h2 : knotP rt' T fi (fueled (fu + 4) t) N f #[] m = .ok r₂ := h2
    rw [h2] at h0
    rcases h0 with ⟨_, h⟩ | ⟨_, h, h5⟩
    · cases h
    · cases h; exact .inr ⟨r₁, h1, letI : Free.NumM := cntMode; runFreed_mr h3 h4.mr h5⟩

/-- **The functions of the module that the knot runs**, by the flags for tagged words and for loops: the table with the
    inline paths of `pg_dec`. -/
abbrev finA (on lp : Bool) (t : List (ByteArray × MFunc)) : List (ByteArray × MFunc) := tableLT false on lp t

/-- The shapes of one function in the parsed module. The array functions use a dynamic `getelementptr`, which `shapedB`
    allows only in the functions of `rtBodies`; they have no call through a pointer. -/
def shapedN (M : ModuleEnv vctx) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) (fn : MFunc) : Bool :=
  if fn.name ∉ rtBodies ∧ Mpn.noIndFn fn = true then funcShapedA M T (tyRC (fueled 0 t)) fn (vmList M fn) (ptrList M fn)
  else shapedB M T t fn

theorem shapedN_sound {t : List (ByteArray × MFunc)} {fn : MFunc} (h : shapedN M T t fn = true) :
    FuncShapedC M T (tyFor (fueled 0 t) fn) fn := by
  unfold shapedN at h
  split at h
  · rename_i hn
    unfold tyFor
    rw [ite_eq_right hn.1]
    exact Mpn.funcShapedA_sound' hn.2 h
  · exact shapedB_sound h

/-- **The check that the parsed module `M` has the functions of the program**, with `pg_inc` and `pg_dec`. -/
def shapesA (M : ModuleEnv vctx) (T : MTy → TypeAttr) (t : List (ByteArray × MFunc)) : Bool :=
  shapedB M T t incFnLit && shapedB M T t decFnAI && t.all fun q => shapedN M T t q.2

theorem shapesA_sound {t : List (ByteArray × MFunc)} (h : shapesA M T t = true) (fuel : Nat) :
    @RcShapedN decCArr decIArr _ M T (fueled fuel t) := by
  simp only [shapesA, Bool.and_eq_true, List.all_eq_true] at h
  letI : DecC := decCArr
  letI : DecI := decIArr
  unfold RcShapedN
  rw [tyFor_fueled fuel]
  refine ⟨shapedB_sound h.1.1, shapedB_sound h.1.2, fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact shapedN_sound (h.2 q' hq')

/-- **One level**: a run of the plain knot over the functions of the module fails, or it is the interpreter's run, returns
    the number and frees all other memory. -/
theorem plain_levelA (hT : TOK T) (hM : RcHandlers M) (hL : LinkedRt M T true rt) {k : Nat}
    {t : List (ByteArray × MFunc)} {f : ByteArray} {m : MemoryState} (hck : loopOKT lp t = true)
    (hO : rcOutL false on lp t = true) (hsh : shapesA M T (finA on lp t) = true)
    (hbig : (t.all fun q => q.1 != sym "pg_free_big") = true) (hs : sgRt f = none) (hnla : NLA m)
    (h : ∀ rt', @RtCnt cntMode cntRep rt' → @FreeBigOK cntMode (rt' (sym "pg_free_big")) → ∀ fi fuel n,
      OkOrFail (@knotP decCArr rt' T fi (fueled (fuel + 4) t) n f #[] m) (RunFreed m.objects.size k)) (fi fuel n : Nat) :
    OkOrFail (@knotP decCArr rt T fi (fueled (fuel + 4) (finA on lp t)) n f #[] m) fun r =>
      interpretSym M f #[] m = .ok r ∧ RunFreed m.objects.size k r := by
  letI : DecC := decCArr
  letI : DecI := decIArr
  letI : DecCF := decCFArr
  have h0 := ends_loopA hL hck hnla h fi fuel n
  simp only [rcOutL, Bool.and_eq_true] at hO
  obtain ⟨⟨⟨⟨hinl, -⟩, hty⟩, -⟩, htag⟩ := hO
  have hf : OkOrFail (knotP rt T fi (fueled (fuel + 4) (finA on lp t)) n f #[] m) (RunFreed m.objects.size k) := by
    refine knotR_tag_okOrFail htag ?_
    have e1 : tableLA false lp t = inlT (loopT lp t) := by simp [tableLA, inlT, alcFn]
    rw [e1, ← inlFnsD_fueled]
    refine knotR_okOrFailD (knotP_nlaD hL.nla) (fun q hq => ?_) (noBigL (alc := false) (on := on) hbig _).1 hnla h0
    obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
    exact List.all_eq_true.1 hinl q' hq'
  have hty' : typedRC (fueled (fuel + 4) (finA on lp t)) = true := by rw [typedRC_fueled]; exact hty
  rcases hf with hf | ⟨r, hr, hq⟩
  · exact .inl hf
  · obtain ⟨t', ht⟩ := knotR_nullary hL.below hty' hs hr
    exact .inr ⟨r, hr, (nlaO_interp (knotP_belowD hT hM hL.below hL.nla hty' (shapesA_sound hsh _) n) ht (a := #[]) trivial
      hnla hr).1, hq⟩

/-! ## The program theorems -/

/-- **The check of the functions of the module**, by the flags for tagged words and for loops: the passes for loops, for the
    inline path of `pg_dec` and for tagged words apply, and the functions are well typed. -/
def outA (on lp : Bool) (dr : List (Decl .impure)) (ss : List Sk) (Cs Bs : List Name) : Bool :=
  compBA dr ss && decide ("pg_free_big" ∉ namesA dr ss Cs Bs) && loopOKT lp (tableA dr ss Cs Bs) &&
    rcOutL false on lp (tableA dr ss Cs Bs)

/-- **The program theorem with arrays, for any linked number functions that meet the contract.** The counted program `dr`,
    `ss` passes the check `rcFragA`; its functions pass `outA`; the parsed module `M` has them (`shapesA`). If the evaluation
    of the counted program over opaque arrays returns the number `k`, then VeIR's run of the parsed module returns `k`, of any
    size, and leaves only the result allocated: every array, constructor object, closure and other number is freed. Or the
    model fails at every fuel and call depth. -/
theorem rcFrontA_linked {ι : Type} {rt : ι → CallOracle} (hT : TOK T) (hM : RcHandlers M)
    (hL : ∀ i, LinkedRt M T true (rt i)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) {n₀ k : Nat} (hrun : callDecl (progO dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ i fi fuel n, ∃ op, @knotP decCArr (rt i) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  simp only [outA, Bool.and_eq_true, decide_eq_true_eq] at hO
  obtain ⟨⟨⟨hcomp, hbig⟩, hck⟩, hO⟩ := hO
  have hfr := rcFragA_sound h
  have hs : sgRt (sym (mangle (nameStr root))) = none := by
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨n1, n2, n3, n4⟩ := rcNames_sound (hfr.nrc (names_mem (nameD (ss := ss) (Cs := Cs) (Bs := Bs) hd)))
    simp [sgRt, n1, n2, n3, n4]
  have hb : ((tableA dr ss Cs Bs).all fun q => q.1 != sym "pg_free_big") = true := by
    refine List.all_eq_true.2 fun q hq => ?_
    have h1 : q.1 ∈ (tableA dr ss Cs Bs).map (·.1) := List.mem_map_of_mem hq
    rw [tableA_fst] at h1
    obtain ⟨s, hs, he⟩ := List.mem_map.1 h1
    simp only [bne_iff_ne, ne_eq]
    intro e
    exact hbig (sym_inj (he.trans e) ▸ hs)
  rcases two_ways (M := M) (m := m) (P := fun r => RunFreed m.objects.size k r ∧ NLA r.1 ∧ r.1.depth = m.depth)
      (ι := ι × Nat × Nat × Nat) (fun i => by
    rcases plain_levelA hT hM (hL i.1) hck hO hP hb hs hnla
      (fun rt' hC' hF fi fuel n => endsA hT hC' hF h hcomp hbig hroot har hrun hinv hgl fi fuel n) i.2.1 i.2.2.1 i.2.2.2
      with h | ⟨r, hr, h1, h2⟩
    · exact .inl h
    · exact .inr ⟨r, hr, h1, h2, @knotP_nlaD _ _ decCArr _ _ (hL i.1).nla _ _ _ _ _ hr hnla⟩) with h | h
  · exact .inl h
  · exact .inr fun i fi fuel n => h (i, fi, fuel, n)

/-- **The program theorem with arrays, closures and numbers of any size in one program.** The number functions are the VeIR
    functions in the module over the module's allocator for numbers, and the arithmetic kernels meet their contracts. -/
theorem rcFrontA_big (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) {n₀ k : Nat} (hrun : callDecl (progO dr ss) n₀ root [] = .ok (.num k))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcFrontA_linked hT hM (linked_numRt hT hN hR hK) h hO hP hroot har hrun hinv hgl hnla

/-- **`rcFrontA_big` from the memory of the module.** -/
theorem rcFrontA_big_start (hT : TOK T) (hM : RcHandlers M) (hN : NumHandlers M) (hR : ownShapesB M T = true)
    (hK : KernelRuns (interpretSym M)) (h : rcFragA dr ss F Yv Cs Bs = true) (hO : outA on lp dr ss Cs Bs = true)
    (hP : shapesA M T (finA on lp (tableA dr ss Cs Bs)) = true) (hroot : root ∈ dr.map (·.name))
    (har : arA dr ss root = 0) {n₀ k : Nat} (hrun : callDecl (progO dr ss) n₀ root [] = .ok (.num k))
    (l : Nat) (hb : (MemoryState.ofModule M l).nextBase < 2 ^ 64) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .ok r ∧
      RunFreed (MemoryState.ofModule M l).objects.size k r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M l).depth) ∨
    ∀ Fu fi fuel n, ∃ op, @knotP decCArr (numRt M T Fu) T fi (fueled (fuel + 4) (finA on lp (tableA dr ss Cs Bs))) n
      (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M l) = .fail op :=
  rcFrontA_big hT hM hN hR hK h hO hP hroot har hrun (ofModule_ok M l hb).1 (ofModule_ok M l hb).2 (nla_ofModule M l)

end PureVeir.Proof.ArrFront
