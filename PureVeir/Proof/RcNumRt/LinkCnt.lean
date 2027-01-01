module

public import PureVeir.Proof.RcNumRt.KnotFree
public import PureVeir.Proof.RcBig.ModRt
import all Veir.Interpreter.Memory

/-!
# The runtime with counts inside a module

`moduleCnt M T F` is `cntRuntime` with the kernels of the module `M`. `moduleCnt_le_mask`: its results are typed
results of `M`, from the shape check `cntShapesB` of its functions.

A kernel of `M` is used only where it changes no object (`objK`); the contracts of the kernels say that this
holds on their arguments (`KernelRuns.obj`), so the runtime keeps `NLA` without a further hypothesis.

`knotCnt_below`: the counted knot whose `pg_free_big` runs the code is below the interpreter of `M`. The proof is that
of `RcBig/KnotLink.lean`, with the `pg_dec` of `compileProgRCN`, which calls `pg_free_big`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Free.CntLink

open PureVeir.Proof.RcLink PureVeir.Proof.Mpn.Cnt
open PureVeir.Proof.Mpn (Ext Wrapper KernelNLA KernelRuns guardOracle guardExt_eq guardExt_not checkedRun
  checkedRun_ok checkedRun_iff checkRes_iff mask_of moduleKernels layer layer_nla noIndFn funcShapedA_sound'
  kernelNames baseOracle checkRes_ok okOrFail_guard)
open PureVeir.Proof.RcBig.RcLink (binRt binRt_iff binRt_le binRt_ok Fit3 layer_fit3 baseOracle_fit3)
open Veir Veir.Data PureVeir.Compiler PureVeir.Impure PureVeir.Proof

attribute [local instance] cntStart cntMode

variable {vctx : WfIRContext OpCode} {M : ModuleEnv vctx} {T : MTy → TypeAttr}
  {fns : List (ByteArray × Nat × MFunc)}

/-! ## Kernels that change no object -/

open Classical in
/-- `K` with a failure for a call that changes the objects or the depth. -/
noncomputable def objK (K : CallOracle) : CallOracle := fun s a m =>
  match K s a m with
  | .ok r => if r.1.objects = m.objects ∧ r.1.depth = m.depth then .ok r else .fail none
  | .fail o => .fail o
  | .ub o => .ub o

theorem objK_iff {K : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} :
    objK K s a m = .ok r ↔ K s a m = .ok r ∧ r.1.objects = m.objects ∧ r.1.depth = m.depth := by
  unfold objK
  split
  · rename_i r' h
    split
    · rename_i hc
      rw [h]; exact ⟨fun h' => by cases h'; exact ⟨rfl, hc⟩, fun h' => h'.1⟩
    · rename_i hc
      rw [h]
      exact ⟨fun h' => (by cases h'), fun ⟨h1, h2⟩ => (by cases h1; exact absurd h2 hc)⟩
  · rename_i h; rw [h]; exact ⟨fun h' => (by cases h'), fun ⟨h1, _⟩ => (by cases h1)⟩
  · rename_i h; rw [h]; exact ⟨fun h' => (by cases h'), fun ⟨h1, _⟩ => (by cases h1)⟩

theorem objK_ok {K : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {Q : MemoryState × Array RuntimeValue → Prop} (h : OkOrFail (K s a m) Q)
    (hQ : ∀ r, Q r → r.1.objects = m.objects ∧ r.1.depth = m.depth) : OkOrFail (objK K s a m) Q := by
  rcases h with ⟨e, he⟩ | ⟨r, he, hq⟩
  · exact .inl ⟨e, by unfold objK; rw [he]⟩
  · exact .inr ⟨r, objK_iff.mpr ⟨he, hQ r hq⟩, hq⟩

/-- **The contracts of the kernels hold with the check.** -/
theorem kernelRuns_obj {K : CallOracle} (h : KernelRuns K) : KernelRuns (objK K) where
  add := fun m rp ap bp as bs n hp => objK_ok (h.add m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => ⟨w.objects, w.depth⟩
  sub := fun m rp ap bp as bs n hp => objK_ok (h.sub m rp ap bp as bs n hp) fun _ ⟨_, w, _⟩ => ⟨w.objects, w.depth⟩
  mul := fun m rp up vp us vs hp => objK_ok (h.mul m rp up vp us vs hp) fun _ ⟨_, _, w, _⟩ => ⟨w.objects, w.depth⟩
  and := fun m rp ap bp as bs n hp => objK_ok (h.and m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => ⟨w.objects, w.depth⟩
  ior := fun m rp ap bp as bs n hp => objK_ok (h.ior m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => ⟨w.objects, w.depth⟩
  xor := fun m rp ap bp as bs n hp => objK_ok (h.xor m rp ap bp as bs n hp) fun _ ⟨_, _, w, _⟩ => ⟨w.objects, w.depth⟩
  shift := fun m rp up us sh lo hp => objK_ok (h.shift m rp up us sh lo hp) fun _ ⟨_, _, w, _⟩ => ⟨w.objects, w.depth⟩

/-! ## The kernels on arrays

The contracts of these kernels (`ArrRuns`) are a premise of its own: a program that does not call them has no use for it. The
runtime of a module uses such a kernel only if `ArrRuns` holds; else a call of it fails in the model (`arrK`). So the theorems on
modules need no new premise, and say nothing on a run that calls a kernel without its contract. With the contract the filter is
the identity (`cntKernels_eq`). -/

/-- The contracts go to an oracle that keeps the runs that change no object. -/
theorem arrRuns_imp {K K' : CallOracle} (h : ArrRuns K)
    (hi : ∀ (s : ByteArray) (a : Array RuntimeValue) (m : MemoryState) (Q : MemoryState × Array RuntimeValue → Prop),
      (∀ r, Q r → r.1.objects = m.objects ∧ r.1.depth = m.depth) → OkOrFail (K s a m) Q → OkOrFail (K' s a m) Q) :
    ArrRuns K' := fun A hA => Prim.StubSig.kernelSpec_guard.mpr fun m hinv hn dst x vs hd hp =>
  hi _ _ _ _ (fun _ hq => ⟨hq.1.objects, hq.1.depth⟩) (Prim.StubSig.kernelSpec_guard.mp (h A hA) m hinv hn dst x vs hd hp)

theorem arrRuns_obj {K : CallOracle} (h : ArrRuns K) : ArrRuns (objK K) :=
  arrRuns_imp h fun _ _ _ _ hQ hk => objK_ok hk hQ

open Classical in
/-- `K`, but the kernels on arrays fail if they do not meet their contracts. -/
noncomputable def arrK (K : CallOracle) : CallOracle := fun s =>
  if s ∈ arrKernels.map sym ∧ ¬ ArrRuns K then fun _ _ => .fail none else K s

theorem arrK_ok {K : CallOracle} {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h : arrK K s a m = .ok r) : K s a m = .ok r := by
  unfold arrK at h
  split at h
  · cases h
  · exact h

/-- With the contracts the filter is the identity. -/
theorem arrK_id {K : CallOracle} (h : ArrRuns K) : arrK K = K := by
  funext s; unfold arrK; rw [ite_eq_right fun hc => hc.2 h]

theorem arrK_runs (K : CallOracle) : ArrRuns (arrK K) := by
  by_cases h : ArrRuns K
  · rw [arrK_id h]; exact h
  · refine fun A hA => Prim.StubSig.kernelSpec_guard.mpr fun m _ _ dst x vs _ _ => .inl ⟨none, ?_⟩
    unfold arrK
    rw [ite_eq_left ⟨List.mem_map.2 ⟨_, List.mem_map.2 ⟨A, hA, rfl⟩, rfl⟩, h⟩]

theorem arrK_kernel (K : CallOracle) {n : String} (h : n ∈ kernelNames) : arrK K (sym n) = K (sym n) := by
  unfold arrK
  rw [ite_eq_right fun hc => not_arr ((show ∀ n ∈ kernelNames, n ∉ arrKernels by decide) n h) hc.1]

theorem kernelRuns_arrK {K : CallOracle} (h : KernelRuns K) : KernelRuns (arrK K) where
  add := by rw [arrK_kernel K (by decide)]; exact h.add
  sub := by rw [arrK_kernel K (by decide)]; exact h.sub
  mul := by rw [arrK_kernel K (by decide)]; exact h.mul
  and := by rw [arrK_kernel K (by decide)]; exact h.and
  ior := by rw [arrK_kernel K (by decide)]; exact h.ior
  xor := by rw [arrK_kernel K (by decide)]; exact h.xor
  shift := by rw [arrK_kernel K (by decide)]; exact h.shift

/-- The kernels of the module `M` as its runtime uses them. -/
noncomputable def cntKernels (M : ModuleEnv vctx) (T : MTy → TypeAttr) : CallOracle := arrK (moduleKernels M T)

theorem cntKernels_runs (hK : KernelRuns (interpretSym M)) : KernelRuns (objK (cntKernels M T)) :=
  kernelRuns_obj (kernelRuns_arrK (hK.check fun _ => rfl))

theorem cntKernels_arr (M : ModuleEnv vctx) (T : MTy → TypeAttr) : ArrRuns (objK (cntKernels M T)) :=
  arrRuns_obj (arrK_runs _)

/-- **If the kernels on arrays of the module meet `KernelSpec`, the runtime of the module uses them as they are.** -/
theorem cntKernels_eq (h : ArrRuns (interpretSym M)) : cntKernels M T = moduleKernels M T :=
  arrK_id (arrRuns_imp h fun _ _ _ _ _ hk => checkRes_ok hk)

/-! ## The runtime keeps `NLA` -/

theorem baseC_nla (K : CallOracle) : OracleNLA (baseOracleC (objK K)) := by
  intro s a m r h hm
  unfold baseOracleC at h
  split at h
  · exact pgFreeModel_nla h hm
  split at h
  · obtain ⟨-, h1, h2⟩ := objK_iff.mp h
    exact ⟨hm.of_objects h1 h2, h2⟩
  · unfold baseOracle at h
    split at h
    · exact pgAlloc_nla h hm
    · split at h
      · obtain ⟨-, h1, h2⟩ := objK_iff.mp h
        exact ⟨hm.of_objects h1 h2, h2⟩
      · cases h

theorem cntRuntime_nla {W : Wrapper} (hW : W.Ok) (F : Nat) (K : CallOracle) :
    OracleNLA (cntRuntime W T F (objK K)) :=
  layer_nla hW (layer_nla hW (layer_nla hW (layer_nla hW (recRuntimeC_ind (P := fun c => OracleNLA c)
    (layer_nla hW (baseC_nla K) _) (fun _ h => layer_nla hW h _) F) _) _) _) _

/-! ## The runtime of a module -/

/-- The result types of the callees of the runtime. -/
def cntTy (s : ByteArray) : Option MTy :=
  if s = sym "pg_alloc" then some .ptr else
  if s = sym "pg_free" then some .ptr else
  if s ∈ arrKernels.map sym then some (.i 64) else
  if s ∈ kernelNames.map sym then some (.i 64) else
  match cntFns.find? (fun fn => sym fn.name == s) with
  | some fn => some fn.ret
  | none => rtTy s

/-- **The runtime with counts of the module `M`.** -/
noncomputable def moduleCnt (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F : Nat) : CallOracle :=
  cntRuntime (checkedRun T) T F (objK (cntKernels M T))

theorem cntTy_arr : ∀ n ∈ arrKernels, cntTy (sym n) = some (.i 64) := by decide +kernel
theorem cntFns_ty : ∀ fn ∈ cntFns, cntTy (sym fn.name) = some fn.ret := by decide +kernel
theorem cntFns_noInd : ∀ fn ∈ cntFns, noIndFn fn = true := by decide
theorem cntTy_ext : ∀ e ∈ rtExterns, cntTy (sym e.name) = some e.ret := by decide +kernel

/-- **The shape check of the functions of the runtime in `M`.** -/
def cntShapesB (M : ModuleEnv vctx) (T : MTy → TypeAttr) : Bool :=
  cntFns.all fun fn => funcShapedA M T cntTy fn (vmList M fn) (ptrList M fn)

theorem layer_le_maskC {F : Nat} {c : CallOracle} (hc : OracleLe c (maskOracle M T cntTy)) :
    ∀ fs, (∀ fn ∈ fs, cntTy (sym fn.name) = some fn.ret ∧ FuncLinkMask M T cntTy fn) →
      OracleLe (layer (checkedRun T) T F c fs) (maskOracle M T cntTy)
  | [], _ => hc
  | f :: fs, hf => fun s a m r h => by
    simp only [layer] at h
    split at h
    · rename_i hs; subst hs
      obtain ⟨hty, hl⟩ := hf f (List.mem_cons_self ..)
      obtain ⟨hfit, hrun, hres⟩ := checkedRun_iff.mp h
      refine mask_of (hl a m F r hfit (runFuncCFG_le hc F f a m r hrun)) fun t ht => ?_
      rw [hty] at ht; cases ht; exact hres
    · exact layer_le_maskC hc fs (fun fn h => hf fn (List.mem_cons_of_mem _ h)) s a m r h

/-- **The results of the runtime are typed results of the module.** -/
theorem moduleCnt_le_mask (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true) (F : Nat) :
    OracleLe (moduleCnt M T F) (maskOracle M T cntTy) := by
  obtain ⟨pa, hP⟩ := hT.ptr
  have hb : OracleLe (baseOracleC (objK (cntKernels M T))) (maskOracle M T cntTy) := by
    intro s a m r h
    unfold baseOracleC at h
    split at h
    · rename_i hs; subst hs
      refine mask_of ((hM.free a m).trans h) fun t ht => ?_
      rw [cntTy, ite_eq_right (sym_ne (by decide)), ite_eq_left rfl] at ht
      cases ht; exact pgFree_conf hT h
    rename_i hnf
    split at h
    · rename_i har
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp har
      obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
      refine mask_of h1 fun t ht => ?_
      rw [cntTy_arr n hn] at ht
      cases ht; exact h2
    · rename_i har
      unfold baseOracle at h
      split at h
      · rename_i hs; subst hs
        refine mask_of ((hM.alloc a m).trans h) fun t ht => ?_
        rw [cntTy, ite_eq_left rfl] at ht
        cases ht; exact pgAlloc_conforms hP h
      · rename_i hna
        split at h
        · rename_i hk
          obtain ⟨h1, h2⟩ := checkRes_iff.mp (arrK_ok (objK_iff.mp h).1)
          refine mask_of h1 fun t ht => ?_
          rw [cntTy, ite_eq_right hna, ite_eq_right hnf, ite_eq_right har, ite_eq_left hk] at ht
          cases ht; exact h2
        · cases h
  have hl : ∀ fn ∈ cntFns, cntTy (sym fn.name) = some fn.ret ∧ FuncLinkMask M T cntTy fn := fun fn hf =>
    ⟨cntFns_ty fn hf, funcLinkMask_of_shaped
      (funcShapedA_sound' (cntFns_noInd fn hf) (List.all_eq_true.mp hrun fn hf))⟩
  exact layer_le_maskC (F := F) (layer_le_maskC (F := F) (layer_le_maskC (F := F) (layer_le_maskC (F := F)
    (recRuntimeC_ind (F := F) (P := fun c => OracleLe c (maskOracle M T cntTy))
      (layer_le_maskC (F := F) hb limbFnsC fun fn h => hl fn (by simp [cntFns, h]))
      (fun _ hc => layer_le_maskC (F := F) hc recFnsC fun fn h => hl fn (by simp [cntFns, h])) F) midFnsC
    fun fn h => hl fn (by simp [cntFns, h])) mulFnsC
    fun fn h => hl fn (by simp [cntFns, h])) bigFnsC fun fn h => hl fn (by simp [cntFns, h])) glFnsC
    fun fn h => hl fn (by simp [cntFns, h])

/-! ## The runtime functions of the counted module -/

/-- The signatures of what `pg_dec` calls. -/
def sgDec (s : ByteArray) : Option (List MTy × MTy) :=
  if s = sym "pg_free_big" then some ([.ptr], .ptr) else sgRt s

theorem decN_typed (b : Nat → Bool) : fnTyB ⟨sgDec, true, b⟩ decFnNLit = true := by
  have h : fnTyB ⟨sgDec, true, fun _ => false⟩ decFnNLit = true := by decide +kernel
  exact h

/-- The shapes of the parsed module: `pg_inc`, the `pg_dec` of `compileProgRCN` and the functions of the table. -/
def RcShapedN (M : ModuleEnv vctx) (T : MTy → TypeAttr) (fns : List (ByteArray × Nat × MFunc)) : Prop :=
  FuncShapedC M T (tyFor fns incFnLit) incFnLit ∧ FuncShapedC M T tyPtrAll decFnNLit ∧
    ∀ q ∈ fns, FuncShapedC M T (tyFor fns q.2.2) q.2.2

theorem below_maskD {c : CallOracle} (h : Below M T fns c) :
    TyLe T ⟨sgDec, true, ptrN fns⟩ c (maskOracle M T tyPtrAll) := by
  refine ⟨fun s ps rt a m r hs ha hr => ?_, h.maskA.ind, h.maskA.ind3⟩
  simp only [sgDec] at hs
  split at hs
  · cases hs
    obtain ⟨l⟩ := a
    match l, ha with
    | [v], ha => exact h.maskA.ind rfl s v m r ha.1 hr
  · exact h.maskA.dir s ps rt a m r hs ha hr

theorem run_dec (hT : TOK T) {c : CallOracle} (hc : Below M T fns c) (hsh : FuncShapedC M T tyPtrAll decFnNLit)
    {fuel : Nat} {a : Array RuntimeValue} {m : MemoryState} {r : MemoryState × Array RuntimeValue}
    (ha : ConfL T [.ptr] a.toList) (h : runFuncCFG T c fuel decFnNLit a m = .ok r) :
    interpretSym M (sym "pg_dec") a m = .ok r ∧ RsConform T .ptr r.2 := by
  have ha' : ConfL T decFnNLit.params a.toList := ha
  obtain ⟨h1, h2⟩ := runFuncCFG_typed hT (below_maskD hc) (decN_typed _) ha' h
  exact ⟨funcLinkMask_of_shaped hsh a m fuel r ha'.fit h1, h2⟩

theorem rcF_belowN (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T tyPtrAll decFnNLit) {fi : Nat} {E c : CallOracle}
    (hE : BelowE M T fns E) (hc : Below M T fns c) : Below M T fns (rcF T fi [] E c) := by
  have key : ∀ s x a m r, sgRt s = some x → RtArgs T x.1 a →
      rcF T fi [] E c s a m = .ok r → interpretSym M s a m = .ok r ∧ RsConform T .ptr r.2 := by
    intro s x a m r hs ha h
    unfold sgRt at hs
    simp only [rcF] at h
    split at hs
    · rename_i h1; cases hs
      rw [ite_eq_left h1] at h; rw [h1]
      exact run_below hT hc (inc_typed fns) hinc (ha.one (runFuncCFG_size (inc_typed fns) h)) h
    · rename_i h1
      rw [ite_eq_right h1] at h
      split at hs
      · rename_i h2; cases hs
        rw [ite_eq_left h2] at h; rw [h2]
        exact run_dec hT hc hdec (ha.one (runFuncCFG_size (decN_typed fun _ => false) h)) h
      · rename_i h2
        rw [ite_eq_right h2] at h
        split at hs
        · rename_i h3; cases hs
          rw [ite_eq_left h3] at h; rw [h3, hM.free]
          exact ⟨h, pgFree_conf hT h⟩
        · rename_i h3
          rw [ite_eq_right h3] at h
          split at hs
          · rename_i h4; cases hs
            rw [ite_eq_left h4] at h; rw [h4, hM.alloc]
            obtain ⟨pa, hpa⟩ := hT.ptr
            exact ⟨h, pgAlloc_conforms hpa h⟩
          · cases hs
  have other : ∀ s a m, sgRt s = none → rcF T fi [] E c s a m = E s a m := by
    intro s a m hs
    obtain ⟨h1, h2, h3, h4⟩ := sgRt_none hs
    simp [rcF, h1, h2, h3, h4]
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun _ s v m r hv h => ?_, fun _ s a m r h3 ha h => ?_⟩
  · cases hrt : sgRt s with
    | some x =>
      have hs' : sgRC fns s = some (ps, rt) := hs
      rw [sgRC_of_rt hrt] at hs'
      cases hs'
      have := key s _ a m r hrt (.inl ha) h
      rwa [sgRt_ret hrt]
    | none => rw [other s a m hrt] at h; exact hE.dir s ps rt a m r hrt hs ha h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inl ⟨v, hv, rfl⟩)) h
    | none => rw [other s _ m hrt] at h; exact hE.ind s v m r hrt hv h
  · cases hrt : sgRt s with
    | some x => exact key s x _ m r hrt (.inr (.inr (ptrN_three h3))) h
    | none => rw [other s _ m hrt] at h; exact hE.ind3 s a m r hrt h3 ha h

theorem rcLim_belowN (hT : TOK T) (hM : RcHandlers M)
    (hinc : FuncShapedC M T (tyFor fns incFnLit) incFnLit)
    (hdec : FuncShapedC M T tyPtrAll decFnNLit) {fi : Nat} {E : CallOracle}
    (hE : BelowE M T fns E) : Below M T fns (rcLim T fi [] E) := by
  have hch : ∀ n, Below M T fns (rcChain T fi [] E n) := by
    intro n
    induction n with
    | zero => exact ⟨fun _ _ _ _ _ _ _ _ h => by simp [rcChain] at h,
        fun _ _ _ _ _ _ h => by simp [rcChain] at h, fun _ _ _ _ _ _ _ h => by simp [rcChain] at h⟩
    | succ n ih => exact rcF_belowN hT hM hinc hdec hE ih
  have hok : ∀ {s a m r}, rcLim T fi [] E s a m = .ok r → ∃ n, rcChain T fi [] E n s a m = .ok r := by
    intro s a m r h
    obtain ⟨N, hN⟩ := rcLim_stable s a m (by rw [h]; simp)
    exact ⟨N, by rw [hN N (Nat.le_refl _), h]⟩
  refine ⟨fun s ps rt a m r hs ha h => ?_, fun hci s v m r hv h => ?_, fun hci s a m r h3 ha h => ?_⟩
  · obtain ⟨n, hn⟩ := hok h; exact (hch n).dir s ps rt a m r hs ha hn
  · obtain ⟨n, hn⟩ := hok h; exact (hch n).ind hci s v m r hv hn
  · obtain ⟨n, hk⟩ := hok h; exact (hch n).ind3 hci s a m r h3 ha hk

/-! ## The knot -/

/-- No entry point of the runtime with counts, and not `pg_free_big`, returns on three arguments. -/
theorem moduleCnt_fit3 (F : Nat) : Fit3 ("pg_free_big" :: rtNames) (moduleCnt M T F) := by
  refine layer_fit3 (layer_fit3 (layer_fit3 (layer_fit3 (recRuntimeC_ind
    (P := fun c => Fit3 ("pg_free_big" :: rtNames) c) (layer_fit3 (fun n hn a m r h => ?_) limbFnsC
    (by decide +kernel)) (fun _ hc => layer_fit3 hc recFnsC (by decide +kernel)) F) midFnsC (by decide +kernel))
    mulFnsC (by decide +kernel)) bigFnsC (by decide +kernel))
    glFnsC (by decide +kernel)
  have hne : ∀ n ∈ "pg_free_big" :: rtNames, n ≠ "pg_free" ∧ n ∉ arrKernels := by decide +kernel
  unfold baseOracleC at h
  rw [ite_eq_right (sym_ne (hne n hn).1), ite_eq_right (not_arr (hne n hn).2)] at h
  exact baseOracle_fit3 (N := "pg_free_big" :: rtNames) _ (by decide +kernel) n hn a m r h

theorem restF_three (F : Nat) {s : ByteArray} {a : Array RuntimeValue} {m : MemoryState}
    {r : MemoryState × Array RuntimeValue} (h3 : 3 ≤ a.size) :
    restF (moduleCnt M T F (sym "pg_free_big")) (binRt (moduleCnt M T F)) s a m ≠ .ok r := by
  intro h
  unfold restF at h
  split at h
  · have := moduleCnt_fit3 F _ (List.mem_cons_self ..) a m r h
    omega
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (binRt_iff.mp h).1.1
    have := moduleCnt_fit3 F n (List.mem_cons_of_mem _ hn) a m r (binRt_iff.mp h).2
    omega

/-- The answers to the symbols that the table lacks are typed results of the module. -/
theorem restF_below (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true) (F : Nat) :
    (∀ s ps rt a m r, sgRt s = none → fns.find? (fun q => q.1 == s) = none → sgRC fns s = some (ps, rt) →
      restF (moduleCnt M T F (sym "pg_free_big")) (binRt (moduleCnt M T F)) s a m = .ok r →
      interpretSym M s a m = .ok r ∧ RsConform T rt r.2) ∧
    ∀ s v m r, v.Conforms (T .ptr) →
      restF (moduleCnt M T F (sym "pg_free_big")) (binRt (moduleCnt M T F)) s #[v] m = .ok r →
      interpretSym M s #[v] m = .ok r ∧ RsConform T .ptr r.2 := by
  have hle := moduleCnt_le_mask hT hM hrun F
  have hin : ∀ {s a m r}, moduleCnt M T F s a m = .ok r → interpretSym M s a m = .ok r := fun h =>
    mask_oracleLe M T cntTy _ _ _ _ (hle _ _ _ _ h)
  have hco : ∀ {s a m r t}, cntTy s = some t → moduleCnt M T F s a m = .ok r → RsConform T t r.2 := fun ht h =>
    mask_conforms M T cntTy _ _ _ _ _ _ ht (hle _ _ _ _ h)
  refine ⟨fun s ps rt a m r hs hf hsg h => ?_, fun s v m r hv h => ?_⟩
  · unfold restF at h
    split at h
    · rename_i he; subst he
      have : sgRC fns (sym "pg_free_big") = none := by
        simp only [sgRC, hs, hf]
        decide +kernel
      rw [this] at hsg; cases hsg
    · have hmem := (binRt_iff.mp h).1.1
      have h := (binRt_iff.mp h).2
      refine ⟨hin h, hco ?_ h⟩
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hmem
      have hne : sym n ≠ sym "pg_unsupported" := fun e => absurd (sym_inj e ▸ hn) (by decide)
      simp only [sgRC, hs, hf, ite_eq_right hne, Option.map_eq_some_iff, Prod.mk.injEq] at hsg
      obtain ⟨e, he, -, rfl⟩ := hsg
      obtain ⟨hem, hes⟩ := find?_some_mem he
      simp only [beq_iff_eq] at hes
      rw [← hes]; exact cntTy_ext e hem
  · unfold restF at h
    split at h
    · rename_i he; subst he
      exact ⟨hin h, hco (cntFns_ty freeBigFn (by simp [cntFns, limbFnsC])) h⟩
    · obtain ⟨pa, hP⟩ := hT.ptr
      rcases (binRt_iff.mp h).1.2 with h1 | h1
      case inr =>
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp h1
        exact ⟨hin (binRt_iff.mp h).2, hco ((show ∀ e ∈ natCalls, cntTy (sym e.sym) = some .ptr by decide +kernel) e he)
          (binRt_iff.mp h).2⟩
      generalize T .ptr = τ at hP hv
      obtain ⟨val, pf⟩ := τ
      simp only at hP; subst hP
      cases v with
      | addr p => exact absurd rfl (h1 p)
      | _ => simp [RuntimeValue.Conforms] at hv

/-- The counted knot of `compileProgRCN` with the runtime of the module `M`: `pg_free_big` and the entry points are
    runs of the VeIR functions. -/
noncomputable abbrev knotCnt (M : ModuleEnv vctx) (T : MTy → TypeAttr) (F fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : CallOracle :=
  knotF T fi (moduleCnt M T F (sym "pg_free_big")) (binRt (moduleCnt M T F)) fns n

/-- **The counted knot is below VeIR's interpreter**, at every level. -/
theorem knotCnt_below (hT : TOK T) (hM : RcHandlers M) (hrun : cntShapesB M T = true)
    (hty : typedRC fns = true) (hsh : RcShapedN M T fns)
    (hb : fns.find? (fun q => q.1 == sym "pg_free_big") = none) (F fi : Nat) :
    ∀ n, Below M T fns (knotCnt M T F fi fns n) := by
  obtain ⟨hinc, hdec, hfn⟩ := hsh
  obtain ⟨hr1, hr2⟩ := restF_below (fns := fns) hT hM hrun F
  intro n
  induction n with
  | zero =>
    refine rcLim_belowN hT hM hinc hdec ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
      fun s a m r hrt h3 ha h => ?_⟩
    rotate_right
    · refine absurd ?_ (restF_three (M := M) (T := T) F (s := s) (m := m) (r := r) (ptrN_three h3))
      unfold restF at h ⊢
      split at h
      · rename_i he; rw [ite_eq_left he]; exact h
      · cases h
    · unfold restF at h
      split at h
      · rename_i he; subst he
        exact hr1 _ ps rt a m r hrt hb hs (by unfold restF; rw [ite_eq_left rfl]; exact h)
      · cases h
    · refine hr2 s v m r hv ?_
      unfold restF at h ⊢
      split at h
      · rename_i he; rw [ite_eq_left he]; exact h
      · cases h
  | succ n ih =>
    have step : ∀ q ∈ fns, ∀ a m r, ConfL T q.2.2.params a.toList →
        runFuncCFG T (knotCnt M T F fi fns n) q.2.1 q.2.2 a m = .ok r →
        interpretSym M q.1 a m = .ok r ∧ RsConform T q.2.2.ret r.2 := by
      intro q hq a m r ha h
      have h1 := List.all_eq_true.1 hty q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      rw [← h1.1.2]
      exact run_below hT ih h1.1.1 (hfn q hq) ha h
    refine rcLim_belowN hT hM hinc hdec ⟨fun s ps rt a m r hrt hs ha h => ?_, fun s v m r hrt hv h => ?_,
      fun s a m r hrt h3 ha h => ?_⟩
    rotate_right
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true] at h1
        obtain ⟨h4, h5⟩ := ptrN_sound hmem h3 (runFuncCFG_size h1.1.1 h) ha
        rw [← hk, ← h5]
        exact step q hmem _ m r h4 h
      · exact absurd h (restF_three F (ptrN_three h3))
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        simp only [sgRC, hrt, hq, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨rfl, rfl⟩ := hs
        rw [← hk]; exact step q hmem a m r ha h
      · rename_i hq
        exact hr1 s ps rt a m r hrt hq hs h
    · split at h
      · rename_i q hq
        obtain ⟨hmem, hk⟩ := find?_some_mem hq
        simp only [beq_iff_eq] at hk
        have h1 := List.all_eq_true.1 hty q hmem
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h1
        have hsz : 1 = q.2.2.params.length := by simpa using runFuncCFG_size h1.1.1 h
        rcases h1.2 with h2 | ⟨h2, h3⟩
        · exact absurd hsz.symm h2
        · rw [← hk, ← h3]
          exact step q hmem _ m r (by rw [h2]; exact ⟨hv, trivial⟩) h
      · exact hr2 s v m r hv h

end PureVeir.Proof.RcMain.Free.CntLink
