module

public import PureVeir.Proof.RcNumRt.LinkCnt
public import PureVeir.Proof.RcBig.NoGuard
public import PureVeir.Proof.RcLink.MainLink
public import PureVeir.Compiler.EmitRCNum
import all Veir.Interpreter.Memory

/-!
# The run theorem of `compileProgRCN` for VeIR's interpreter

The module that `compileProgRCN` emits contains the number runtime with counts (`cntFns`, with
`pg_free_big`). The handlers are `pg_alloc`, `pg_free` and the arithmetic kernels.

* `rcCnt_link`: every run of the counted knot from `root` fails or returns the number `k` and leaves only the
  result allocated (`RunFreed`); a run that returns is the run of VeIR's interpreter.
* `rcCnt_interp`, `rcCnt_module`: VeIR's run returns the number and leaves only the result allocated, or the
  model fails at every fuel and level.

Of the runtime they assume the computed shapes of its functions in `M` (`cntShapesB`) and the contracts of the
arithmetic kernels (`KernelRuns`). A kernel on arrays that does not meet `KernelSpec` fails in the model, so for a program that
calls one the theorems say something only with `ArrRuns (interpretSym M)` (`cntKernels_eq`). The start memory has no live object of a deeper frame (`NLA`); the memory of a module
has none (`nla_ofModule`).

The handler of `pg_free_big` in the knot is the run of its code (`knotCnt`), with its undefined behaviour. So
`rcCnt_link` says that `pg_free_big` has no undefined behaviour in a run of the knot: the code returns on every
counted number (`freeBigFn_run`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.CntLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (KernelRuns guardOracle guardExt_eq guardExt_not guardOracle_le checkedRun
  checkedRun_ok moduleKernels EqNLA)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcBig.RcLink (binRt binRt_iff binRt_le binRt_ok binRt_nla binRt_guard)
open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof

attribute [local instance] cntStart cntMode

/-- `binRt` keeps the contract: of the entry points of `RtCnt`, only linked primitives are called on one pointer. -/
theorem rtCnt_bin {N : NatRep} {E : CallOracle} (h : RtCnt N E) : RtCnt N (binRt E) := by
  have h2 : ∀ {s : ByteArray} {P : Nat → Nat → Prop} {op : Nat → Nat → Nat}, CFn2 N (E s) P op →
      CFn2 N (binRt E s) P op := fun hf m p q a b h1 h2 h3 h4 h5 h6 h7 =>
    binRt_ok (hf m p q a b h1 h2 h3 h4 h5 h6 h7)
  have hc : ∀ {s : ByteArray} {rel : Nat → Nat → Bool}, CCmp2 N (E s) rel → CCmp2 N (binRt E s) rel :=
    fun hf m p q a b h1 h2 h3 h4 h5 h6 h7 => binRt_ok (hf m p q a b h1 h2 h3 h4 h5 h6 h7)
  exact ⟨h2 h.add, h2 h.sub, h2 h.mul, h2 h.div, h2 h.mod, hc h.eq, hc h.lt, hc h.le,
    fun m x h1 h2 => binRt_ok (h.word m x h1 h2), fun m x y h1 => binRt_ok (h.ovf m x y h1),
    h2 h.shiftr, fun o => h2 (h.bit o),
    fun e he m xs h1 h2 h3 h4 h5 => binRt_ok (h.calls e he m xs h1 h2 h3 h4 h5)⟩

theorem binRt_nlaC {E : CallOracle} (hE : OracleNLA E) : OracleNLA (binRt (guardOracle E)) :=
  fun s a m r h hm => hE s a m r (guardOracle_le E _ _ _ _ (binRt_le _ _ _ _ _ h)) hm

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}

/-- The runtime of the module `M` for `knotRC`: the entry points, guarded, and the code of `pg_free_big` with the
    proof of its specification. -/
@[reducible] noncomputable def moduleRt (hT : TOK T) (M : ModuleEnv vctx) (F : Nat) : NumRt :=
  ⟨binRt (guardOracle (moduleCnt M T F)), moduleCnt M T F (sym "pg_free_big"),
    fun _ => cntRuntime_freeOK (checkedRun_ok T) hT.ptr F _⟩

/-- **On memories with `NLA` the knot of the module is the counted knot of `rcMain_num_freed`.** -/
theorem knotCnt_eq (hT : TOK T) (F fi : Nat) (fns : List (ByteArray × Nat × MFunc)) (n : Nat) :
    EqNLA (knotCnt M T F fi fns n) (@RcMain.Free.knotRC cntMode (moduleRt hT M F) T fi fns n) := by
  rw [← knotF_rc]
  have hN := cntRuntime_nla (T := T) (checkedRun_ok T) F (cntKernels M T)
  exact knotF_eqNLA (hN _) (binRt_nla hN) (binRt_guard _) fi fns n

/-! ## The computed checks -/

/-- The functions of the module of `compileProgRCN` that the knot runs. -/
def bodiesN (ds : List (Decl .impure)) (Cs Bs : List Name) : List MFunc :=
  incFnLit :: decFnNLit :: (tableC ds Cs Bs).map (·.2)

/-- **The functions that the knot runs have their shapes in the parsed module.** -/
def rcShapesNB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ds : List (Decl .impure))
    (Cs Bs : List Name) : Bool :=
  (bodiesN ds Cs Bs).all (shapedB M T (tableC ds Cs Bs))

theorem rcShapesNB_sound {ds : List (Decl .impure)} {Cs Bs : List Name} (h : rcShapesNB M T ds Cs Bs = true)
    (fuel : Nat) : RcShapedN M T (fueled fuel (tableC ds Cs Bs)) := by
  have hall := List.all_eq_true.1 h
  have hd : tyFor (fueled 0 (tableC ds Cs Bs)) decFnNLit = tyPtrAll := by
    unfold tyFor; rw [ite_eq_left (by decide)]
  unfold RcShapedN
  rw [tyFor_fueled fuel]
  refine ⟨shapedB_sound (hall _ (by simp [bodiesN])), hd ▸ shapedB_sound (hall _ (by simp [bodiesN])),
    fun q hq => ?_⟩
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  exact shapedB_sound (hall _ (by
    simp only [bodiesN, List.mem_cons]
    exact .inr (.inr (List.mem_map.2 ⟨q', hq', rfl⟩))))

/-- The functions that the knot runs are functions of the module `C`, with bodies. -/
def rcModNB (ds : List (Decl .impure)) (Cs Bs : List Name) (C : Compiled) : Bool :=
  (bodiesN ds Cs Bs).all fun fn => !fn.blocks.isEmpty && C.module.funcs.any fun fn' => decide (fn' = fn)

/-- **The functions of the module `C` that have a body have their shapes in the parsed module**: those of the
    number runtime with the types of its callees (`cntTy`), the others with those of the table. -/
def numShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) (ds : List (Decl .impure))
    (Cs Bs : List Name) (C : Compiled) : Bool :=
  C.module.funcs.all fun fn => fn.blocks.isEmpty ||
    ((!decide (fn ∈ cntFns) || funcShapedA M T cntTy fn (vmList M fn) (ptrList M fn)) &&
      (decide (fn ∈ cntFns ∧ fn ∉ bodiesN ds Cs Bs) || shapedB M T (tableC ds Cs Bs) fn))

theorem cntFns_blocks : ∀ fn ∈ cntFns, fn.blocks.isEmpty = false := by decide

/-- The shapes of the runtime, from the emitted module. -/
theorem cntShapesB_of_module {ds : List (Decl .impure)} {Cs Bs : List Name} {C : Compiled} {P : IProg}
    {roots : List Name} (hC : compileProgRCN P roots = .ok C) (hsh : numShapesB M T ds Cs Bs C = true) :
    cntShapesB M T = true := by
  refine List.all_eq_true.2 fun fn hfn => ?_
  have h := List.all_eq_true.1 hsh fn (compileProgRCN_rt hC fn hfn)
  rw [cntFns_blocks fn hfn, Bool.false_or, Bool.and_eq_true, decide_eq_true hfn] at h
  simpa using h.1

theorem rcShapesNB_of_module {ds : List (Decl .impure)} {Cs Bs : List Name} {C : Compiled}
    (h : rcModNB ds Cs Bs C = true) (hsh : numShapesB M T ds Cs Bs C = true) :
    rcShapesNB M T ds Cs Bs = true := by
  refine List.all_eq_true.2 fun fn hfn => ?_
  have h1 := List.all_eq_true.1 h fn hfn
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true, decide_eq_true_eq] at h1
  obtain ⟨hb, fn', hm, rfl⟩ := h1
  have h2 := List.all_eq_true.1 hsh fn' hm
  rw [hb, Bool.false_or, Bool.and_eq_true] at h2
  have h3 := h2.2
  rwa [decide_eq_false (p := fn' ∈ cntFns ∧ fn' ∉ bodiesN ds Cs Bs) fun h => h.2 hfn, Bool.false_or] at h3

/-! ## The run theorems -/

section
variable {ds : List (Decl .impure)} {Cs Bs : List Name}

theorem noBig_find (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (fuel : Nat) :
    (fueled fuel (tableC ds Cs Bs)).find? (fun q => q.1 == sym "pg_free_big") = none := by
  refine List.find?_eq_none.mpr fun q hq he => hbig ?_
  obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
  have h1 : q'.1 ∈ (tableC ds Cs Bs).map (·.1) := List.mem_map.2 ⟨q', hq', rfl⟩
  rw [tableC_fst] at h1
  obtain ⟨n, hn, e⟩ := List.mem_map.1 h1
  simp only [beq_iff_eq] at he
  exact sym_inj (e.trans he) ▸ hn

/-- **Every run of the emitted `root` with the runtime of VeIR functions fails or returns the number `k` and
    leaves only the result allocated**; a run that returns is the run of VeIR's interpreter. -/
theorem rcCnt_link (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesNB M T ds Cs Bs = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (F fi fuel n : Nat) :
    OkOrFail (knotCnt M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m)
      (RunFreed m.objects.size k) ∧
    ∀ r, knotCnt M T F fi (fueled fuel (tableC ds Cs Bs)) n (sym (mangle (nameStr root))) #[] m = .ok r →
      interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r := by
  have hC : RtCnt cntRep (binRt (guardOracle (moduleCnt M T F))) :=
    rtCnt_bin (rtCnt_cntRuntime (checkedRun_ok T) hT.int hT.ptr F (cntKernels_runs hK) (cntKernels_arr M T))
  obtain ⟨_, h8⟩ := hT.int 8
  obtain ⟨_, h16⟩ := hT.int 16
  obtain ⟨_, h32⟩ := hT.int 32
  obtain ⟨_, h64⟩ := hT.int 64
  obtain ⟨_, hp⟩ := id hT.ptr
  letI : NumRt := moduleRt hT M F
  have hnum := rcMain_num_freed h8 h32 h16 h64 hp fi fuel h hcomp htag hbig hC hroot har hev hcost hinv hgl n
  have hres := hnum
  rw [← knotCnt_eq (M := M) hT F fi (fueled fuel (tableC ds Cs Bs)) n _ _ m hnla] at hres
  refine ⟨hres, fun r hr => ⟨?_, ?_⟩⟩
  · have hty' : typedRC (fueled fuel (tableC ds Cs Bs)) = true := by rw [typedRC_fueled]; exact hty
    have hbf := noBig_find hbig fuel
    have hbel := knotCnt_below hT hM hrun hty' (rcShapesNB_sound hsh fuel) hbf F fi n
    simp only [rcFragB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hroot
    obtain ⟨h1, h2, h3, h4⟩ := rcNames_sound
      (h.2 _ (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩))).1
    have hs : sgRt (sym (mangle (nameStr d.name))) = none := by simp [sgRt, h1, h2, h3, h4]
    have hndt : ((tableC ds Cs Bs).map (·.1)).Nodup := by
      rw [tableC_fst]
      exact List.Pairwise.map _ (fun _ _ hne e => hne (sym_inj e)) (nodupS_sound h.1.2)
    obtain ⟨q, hq⟩ : ∃ q, (fueled fuel (tableC ds Cs Bs)).find?
        (fun q => q.1 == sym (mangle (nameStr d.name))) = some q :=
      ⟨_, fueled_find fuel (find_of_mem hndt (List.mem_append_left _ (List.mem_map.2 ⟨d, hd, rfl⟩)))⟩
    have hne : sym (mangle (nameStr d.name)) ≠ sym "pg_free_big" := fun e => by
      rw [e] at hq; rw [hq] at hbf; cases hbf
    -- `root` has no parameters
    have hsg : ∃ rt, sgRC (fueled fuel (tableC ds Cs Bs)) (sym (mangle (nameStr d.name))) = some ([], rt) := by
      cases n with
      | zero =>
        unfold knotCnt knotF at hr
        rw [rcLim_other h1 h2 h3 h4] at hr
        unfold restF at hr
        rw [ite_eq_right hne] at hr; cases hr
      | succ n =>
        unfold knotCnt knotF at hr
        rw [rcLim_other h1 h2 h3 h4] at hr
        simp only [hq] at hr
        have ht := List.all_eq_true.1 hty' _ (find?_some_mem hq).1
        simp only [Bool.and_eq_true] at ht
        have hsz := runFuncCFG_size ht.1.1 hr
        have hnil : q.2.2.params = [] := List.eq_nil_of_length_eq_zero (by simpa using hsz.symm)
        exact ⟨q.2.2.ret, by simp only [sgRC, hs, hq, hnil]⟩
    obtain ⟨rt, hrt⟩ := hsg
    exact (hbel.dir _ [] rt #[] m r hrt trivial hr).1
  · rcases hres with ⟨op, hf⟩ | ⟨a, ha, hq⟩
    · rw [hr] at hf; cases hf
    · rw [hr] at ha; cases ha; exact hq

/-- **The run theorem on the interpreter**: VeIR's run of the parsed module returns the number `k` and leaves only
    the result allocated, or the model fails at every fuel and level. -/
theorem rcCnt_interp (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs)
    (hty : rcTypB ds Cs Bs = true) (hsh : rcShapesNB M T ds Cs Bs = true) {root : Name}
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op := by
  have key := fun F fi fuel n => rcCnt_link hT hM hrun hK h hcomp htag hbig hty hsh hroot har hev
    hcost hinv hgl hnla F fi fuel n
  by_cases hex : ∃ F fi fuel n r, knotCnt M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .ok r
  · obtain ⟨F, fi, fuel, n, r, hr⟩ := hex
    exact .inl ⟨r, (key F fi fuel n).2 r hr⟩
  · refine .inr fun F fi fuel n => ?_
    rcases (key F fi fuel n).1 with hf | ⟨a, ha, -⟩
    · exact hf
    · exact absurd ⟨F, fi, fuel, n, a, ha⟩ hex

/-- **The run theorem for the module that `compileProgRCN` emits**, which contains the runtime with counts and
    `pg_free_big`: big numbers are right and freed. `M` is a module in which the functions of the emitted module
    have their shapes (the parsed text). -/
theorem rcCnt_module (hT : TOK T) (hM : RcHandlers M)
    (hK : KernelRuns (interpretSym M))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hty : rcTypB ds Cs Bs = true) {root : Name} {C : Compiled}
    (hC : compileProgRCN (progC ds) [root] = .ok C) (hmod : rcModNB ds Cs Bs C = true)
    (hsh : numShapesB M T ds Cs Bs C = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ k : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num k))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) :
    (∃ r, interpretSym M (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size k r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt M T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  rcCnt_interp hT hM (cntShapesB_of_module hC hsh) hK h hcomp htag hbig hty (rcShapesNB_of_module hmod hsh)
    hroot har hev hcost hinv
    hgl hnla

end

end PureVeir.Proof.RcMain.Free.CntLink
