module

public import PureVeir.Proof.Used.Whole
public import PureVeir.Proof.RcNumR.Returns
public import PureVeir.Proof.RcEval.Freed
public import PureVeir.Proof.Loop.Cnt
public import PureVeir.Proof.Loop.FrontBigS

/-!
# The end theorems for the part of the module that a run can reach

`M` is the parsed text of the whole module, `M'` that of its part, `K` the names of the part. The checks of the functions run
on `M` as before. New is the check `partB` on `M` and `M'`. The handlers and the kernels are asked for in `M'`, and only if
`K` has their names. The conclusion is on `M'`: the run of the module that is compiled.

`part_run` moves any theorem on a run that returns. The theorems below are its uses: for the counted route
(`rcCnt_module`, with loops, `rcCnt_returns`), for the emitter of the command over the plain allocator (`rcFrontP_big`,
`rcFrontP_returns`, `rcFrontP_returns_start_of_budget`) and over the arena (`rcFrontS_big_start`).

Where a theorem has the alternative that the model fails, the model is that of the whole module over the externals of the
part (`wholeP`, `wholeA`).
-/

@[expose] public section

namespace PureVeir.Proof.Used

open Lean Lean.Compiler.LCNF PureVeir.Impure PureVeir.Compiler Veir Veir.Data PureVeir.Proof
open PureVeir.Proof.Arena PureVeir.Proof.RcMain PureVeir.Proof.Ren PureVeir.Proof.NumAlloc PureVeir.Proof.Loop
open PureVeir.Proof.RcLink PureVeir.Proof.RcFront PureVeir.Proof.RcBlink PureVeir.Proof.RcTag PureVeir.Proof.RcRlink
open PureVeir.Proof.Mpn (KernelRuns)
open PureVeir.Proof.RcBig (tagsNB)
open PureVeir.Proof.RcMain.Free (RunFreed)
open PureVeir.Proof.RcMain.Free.CntLink
open PureVeir.Proof.RcMain.Free.Reu (tagsRB)
open PureVeir.Proof.RcRet (needF)
open PureVeir.Proof.Mpn.Cnt (arrKernels ArrRuns)
open PureVeir.Proof.RcEval

attribute [local instance] Mpn.Cnt.cntStart RcMain.Free.cntMode

variable {ctx ctx' : WfIRContext OpCode} {M : ModuleEnv ctx} {M' : ModuleEnv ctx'} {K : List ByteArray} {k : Nat}
  {T : MTy → TypeAttr}

/-- **The check of the part**: `M'` has the functions of `M` with names in `K`, with the same bodies, and these call only names
    of `K`; `M` has no function with the name of an external of the runtime; `M'` has no name outside `K`; and `K` has the
    name `s`. -/
def partB (K : List ByteArray) (k : Nat) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') (s : ByteArray) : Bool :=
  usedB K k M M' && extsB M && onlyB K M' && decide (s ∈ K)

/-- The whole module over the externals of its part, with the plain allocator. -/
noncomputable abbrev wholeP (K : List ByteArray) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') : ModuleEnv ctx :=
  whole K (modelExt pgAlloc pgFreeModel) M M'

/-- The whole module over the externals of its part, with the arena. -/
noncomputable abbrev wholeA (K : List ByteArray) (T : MTy → TypeAttr) (M : ModuleEnv ctx) (M' : ModuleEnv ctx') :
    ModuleEnv ctx :=
  whole K (modelExt (raAlloc T slowFail) (raFree T)) M M'

theorem partB_sound {s : ByteArray} (h : partB K k M M' s = true) :
    usedB K k M M' = true ∧ extsB M = true ∧ onlyB K M' = true ∧ s ∈ K := by
  simp only [partB, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- **A property of a run of the whole module that returns is one of the run of its part.** -/
theorem part_run {D : ByteArray → Option Hdl} {s : ByteArray} (h : partB K k M M' s = true) {m : MemoryState} (hm : GIn K m)
    {a : Array RuntimeValue} {Q : MemoryState × Array RuntimeValue → Prop}
    (hr : ∃ r, interpretSym (whole K D M M') s a m = .ok r ∧ Q r) : ∃ r, interpretSym M' s a m = .ok r ∧ Q r :=
  hr.imp fun _ h1 => ⟨whole_ok (partB_sound h).1 (partB_sound h).2.2.2 hm h1.1, h1.2⟩

/-- The handlers of the plain allocator that the part keeps. -/
structure KeptP (K : List ByteArray) (M' : ModuleEnv ctx') : Prop where
  alloc : KeptExt K M' "pg_alloc" pgAlloc
  free : KeptExt K M' "pg_free" pgFreeModel

/-- The handlers of the arena that the part keeps. -/
structure KeptA (K : List ByteArray) (T : MTy → TypeAttr) (M' : ModuleEnv ctx') : Prop where
  alloc : KeptExt K M' "pg_alloc" (raAlloc T slowFail)
  free : KeptExt K M' "pg_free" (raFree T)

/-- The handlers of the allocator for numbers that the part keeps. -/
structure KeptN (K : List ByteArray) (M' : ModuleEnv ctx') : Prop where
  alloc : KeptExt K M' "pg_num_alloc" pgAlloc
  free : KeptExt K M' "pg_num_free" pgFreeModel

/-! ## The kernels on arrays

The theorems of the counted route say something of a program that calls such a kernel only if the whole module meets `ArrRuns`
(`cntKernels_eq`). That follows from the contract of the kernels that the part keeps. -/

/-- The module `M` has no function with the name of a kernel on arrays. -/
def arrB (M : ModuleEnv ctx) : Bool := arrKernels.all fun n => (M.functions[sym n]?).isNone

/-- **The contracts of the kernels on arrays of the whole module**, from those of the kernels that the part keeps. -/
theorem whole_arr {al fr : Hdl} (hu : usedB K k M M' = true) (hx : arrB M = true)
    (h : ArrRuns (keptO K (interpretSym M'))) : ArrRuns (interpretSym (whole K (modelExt al fr) M M')) := fun A hA =>
  Prim.StubSig.kernelSpec_guard.mpr fun m hi hn dst x vs hd hp => by
    have hk : A.kernel ∈ arrKernels := List.mem_map.2 ⟨A, hA, rfl⟩
    rw [whole_other hu (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hx _ hk)) ((show ∀ n ∈ arrKernels,
      n ≠ "pg_alloc" ∧ n ≠ "pg_free" ∧ n ≠ "pg_num_alloc" ∧ n ≠ "pg_num_free" by decide) _ hk)]
    exact keepG_run (Prim.StubSig.kernelSpec_guard.mp (h A hA) m hi hn dst x vs hd hp) fun _ hq => hq.1.globals

/-- If the part keeps no kernel on arrays, nothing is asked of them. -/
theorem keptO_arr (h : (arrKernels.all fun n => decide (sym n ∉ K)) = true) (c : CallOracle) : ArrRuns (keptO K c) :=
  fun A hA => Prim.StubSig.kernelSpec_guard.mpr fun m _ _ dst x vs _ _ => by
    have hk : A.kernel ∈ arrKernels := List.mem_map.2 ⟨A, hA, rfl⟩
    have e : ∀ n ∈ arrKernels, ∀ a m, Mpn.kernelOracle (sym n) a m = .fail none := by
      intro n hn a m
      have hne := (show ∀ n ∈ arrKernels, n ∉ Mpn.kernelNames by decide) n hn
      simp only [Mpn.kernelNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hne
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hne
      simp only [Mpn.kernelOracle, ite_eq_right (sym_ne h1), ite_eq_right (sym_ne h2), ite_eq_right (sym_ne h3),
        ite_eq_right (sym_ne h4), ite_eq_right (sym_ne h5), ite_eq_right (sym_ne h6), ite_eq_right (sym_ne h7),
        ite_eq_right (sym_ne h8)]
    unfold keptO
    rw [ite_eq_right (of_decide_eq_true (List.all_eq_true.mp h _ hk)), e _ hk]
    exact .inl ⟨none, rfl⟩

/-! ## The counted route -/

section
variable {ds : List (Decl .impure)} {Cs Bs : List Name}

/-- **`rcCnt_module` for the part of the module.** -/
theorem used_rcCnt_module (hT : TOK T) (hM : KeptP K M') (hK : KernelRuns (keptO K (interpretSym M')))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hty : rcTypB ds Cs Bs = true) {root : Name} {C : Compiled}
    (hC : compileProgRCN (progC ds) [root] = .ok C) (hmod : rcModNB ds Cs Bs C = true)
    (hsh : numShapesB M T ds Cs Bs C = true) (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ v : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num v))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (wholeP K M M') T F fi (fueled fuel (tableC ds Cs Bs)) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  have hP := partB_sound hU
  (rcCnt_module (M := wholeP K M M') hT (whole_rc hP.2.1 hM.alloc hM.free) (whole_runs hP.1 hP.2.1 hK) h hcomp htag hbig hty
    hC hmod hsh hroot har hev hcost hinv hgl hnla).imp_left (part_run hU hm)

/-- **`rcCnt_module_loop` for the part of the module.** -/
theorem used_rcCnt_module_loop {lp : Bool} (hT : TOK T) (hM : KeptP K M') (hK : KernelRuns (keptO K (interpretSym M')))
    (h : rcFragB ds Cs Bs = true) (hcomp : compB ds = true) (htag : tagsNB ds = true)
    (hbig : "pg_free_big" ∉ namesC ds Cs Bs) (hL : loopOKT lp (tableC ds Cs Bs) = true)
    (hty : typedRC (fueled 0 (loopT lp (tableC ds Cs Bs))) = true) {root : Name} {C : Compiled}
    (hC : compileProgRCN (progC ds) [root] = .ok C) (hmod : modNL lp (tableC ds Cs Bs) C = true)
    (hsh : numShapesL M T lp (tableC ds Cs Bs) C = true) (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hroot : root ∈ ds.map (·.name)) (har : arC ds root = 0) {n₀ v : Nat}
    (hev : callDecl (progC ds) n₀ root [] = .ok (.num v))
    (hcost : costF (progC ds) root [] < 2 ^ 32) {m : MemoryState} (hinv : HeapInv m)
    (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r) ∨
    ∀ F fi fuel n, ∃ op, knotCnt (wholeP K M M') T F fi (fueled fuel (loopT lp (tableC ds Cs Bs))) n
      (sym (mangle (nameStr root))) #[] m = .fail op :=
  have hP := partB_sound hU
  (rcCnt_module_loop (M := wholeP K M M') hT (whole_rc hP.2.1 hM.alloc hM.free) (whole_runs hP.1 hP.2.1 hK) h hcomp htag
    hbig hL hty hC hmod hsh hroot har hev hcost hinv hgl hnla).imp_left (part_run hU hm)

/-- **`rcCnt_returns` for the part of the module**: the run returns. -/
theorem used_rcCnt_returns (hT : TOK T) (hM : KeptP K M') {L : List MFunc} {root : Name} {roots : List Name} {C : Compiled}
    (hlit : ds.map (compC (progC ds)) = L.map some) (hC : compileProgRCN (progC ds) roots = .ok C)
    (hmod : rcModNB ds Cs Bs C = true) (hsh : numShapesB M T ds Cs Bs C = true)
    (hty : tyB (tableL ds Cs Bs L) (codeL ds Cs Bs L) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true) {F l n base lim : Nat}
    (hK : KernelsRet (keptO K (interpretSym M')) lim)
    (he : freedB (evalCall (codeL ds Cs Bs L ++ Mpn.Cnt.cntFns) F l (mangle (nameStr root)) [] ⟨base, base, lim, 0, []⟩) n =
      true) {m : MemoryState} (hinv : HeapInv m) (hnla : NLA m) (hm : GIn K m) (hb : m.nextBase = base) (h1 : lim ≤ 2 ^ 64)
    (h2 : lim ≤ m.heapLimit) :
    ∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size n r :=
  have hP := partB_sound hU
  part_run hU hm (rcCnt_returns (M := wholeP K M M') hT (whole_rc hP.2.1 hM.alloc hM.free) hlit hC hmod hsh hty
    (whole_eval hP.1 hP.2.1 hK) he hinv hnla hb h1 h2)

end

/-! ## The emitter of the command -/

section
open PureVeir.Proof.RcNumR

variable {on lp d alc : Bool} {e : FVarId} {root : Name} {ds : List (Decl .impure)} {Kd' : Kd} {X : Cnt} {fc : Nat}

/-- **`rcFrontP_big` for the part of the module.** -/
theorem used_rcFrontP_big (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hX : cntOf e root ds Kd' = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds Kd' = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD d C root X) = true) (hO : rcOutL false on lp (tableSD d C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD d C root X)
      (arMod false on (loopMod lp (dirMod d ap inlineDec C))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hG : tagsRB X.dr = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r ∧ NLA r.1 ∧
      r.1.depth = m.depth) ∨
    ∀ F fi fuel n, ∃ op, knotP (numRt (wholeP K M M') T F) T fi
      (fueled (fuel + 4) (tableLT false on lp (tableSD d C root X))) n (sym (mangle (nameStr root))) #[] m = .fail op :=
  have hW := partB_sound hU
  (rcFrontP_big (M := wholeP K M M') hT (whole_rc hW.2.1 hM.alloc hM.free) (whole_num hW.2.1 hN.alloc hN.free) hR
    (whole_runs hW.1 hW.2.1 hK) hX h hC hap hJ hO hP hG hrun hinv hgl hnla).imp_left (part_run hU hm)

/-- **`rcFrontP_returns` for the part of the module.** -/
theorem used_rcFrontP_returns (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M') (hR : ownShapesB M T = true) {B : Nat}
    (hK : KernelsRet (keptO K (interpretSym M')) B) (hX : cntOf e root ds Kd' = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds Kd' = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hG : tagsRB X.dr = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v))
    {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m) (hnla : NLA m) (hm : GIn K m) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a)
    (hroom : m.nextBase + a ≤ min B (min (2 ^ 64) m.heapLimit)) :
    (∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunFreed m.objects.size v r ∧
      NLA r.1 ∧ r.1.depth = m.depth) ∨ CountLimit X root :=
  have hW := partB_sound hU
  (rcFrontP_returns (M := wholeP K M M') hT (whole_rc hW.2.1 hM.alloc hM.free) (whole_num hW.2.1 hN.alloc hN.free) hR
    (whole_eval hW.1 hW.2.1 hK) hX h hC hap hJ hO hP hG hrun hinv hgl hnla hneed hroom).imp_left (part_run hU hm)

/-- **`rcFrontP_returns_start_of_budget` for the part of the module**, from the memory of the part. No alternative is left. -/
theorem used_rcFrontP_returns_start_of_budget (hT : TOK T) (hM : KeptP K M') (hN : KeptN K M')
    (hR : ownShapesB M T = true) {B : Nat} (hK : KernelsRet (keptO K (interpretSym M')) B) (hX : cntOf e root ds Kd' = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds Kd' = .ok C)
    {P : IProg} {ap : MFunc} (hap : applyFnRC P = .ok ap)
    (hJ : loopChk lp (tableSD false C root X) = true) (hO : rcOutL false on lp (tableSD false C root X) = true)
    (hP : rcParsedL M T false on lp (tableSD false C root X)
      (arMod false on (loopMod lp (dirMod false ap inlineDec C))) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hG : tagsRB X.dr = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v)) (hcost : BudgetS e root ds)
    (l : Nat) (hb : (MemoryState.ofModule M' l).nextBase < 2 ^ 64) {a : Nat}
    (hneed : needF (progC (srcD e root ds)) root [] = some a)
    (hroom : (MemoryState.ofModule M' l).nextBase + a ≤ min B (min (2 ^ 64) l)) :
    ∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] (MemoryState.ofModule M' l) = .ok r ∧
      RunFreed (MemoryState.ofModule M' l).objects.size v r ∧ NLA r.1 ∧
      r.1.depth = (MemoryState.ofModule M' l).depth :=
  (used_rcFrontP_returns hT hM hN hR hK hX h hC hap hJ hO hP hU hG hrun (ofModule_ok M' l hb).1 (ofModule_ok M' l hb).2
    (nla_ofModule M' l) (gin_ofModule (partB_sound hU).2.2.1 l) hneed (by rw [ofModule_limit]; exact hroom)).resolve_right
    (not_countLimit_of_budget h hrun hcost)

/-- **`rcFrontS_big_start` for the part of the module**: reset and reuse over the arena, from the memory of the part. -/
theorem used_rcFrontS_big_start (hT : TOK T) (hM : KeptA K T M') (hN : KeptN K M') (hR : ownShapesB M T = true)
    (hK : KernelRuns (keptO K (interpretSym M'))) (hX : cntOf e root ds Kd' = X)
    (h : rcCheckR fc e root ds X = true) {C : Compiled} (hC : emitR e root ds Kd' = .ok C)
    (hL : loopChk lp (tableGR root X) = true) (hO : rcOutL alc on lp (tableGR root X) = true)
    (hP : rcParsedL M T alc on lp (tableGR root X) (arMod alc on (loopMod lp C)) = true)
    (hU : partB K k M M' (sym (mangle (nameStr root))) = true)
    (hA : arCheckLN lp (tableGR root X) (X.Cs root) root = true) (hG : tagsRB X.dr = true) {n₀ v : Nat}
    (hrun : callDecl (progFull ds) n₀ root [] = .ok (.num v)) (hcost : BudgetS e root ds)
    {l n : Nat} (h0 : 0 < n) (hn : 2 ^ 20 + n ≤ 2 ^ 45) (hb : (MemoryState.ofModule M' l).nextBase ≤ 2 ^ 20) :
    ∃ m, SameOutside (withArena n (MemoryState.ofModule M' l)) m allocState stLen ∧
      m.heapLimit = l ∧ m.nextBase = arNext ∧ ArStart (2 ^ 20) (2 ^ 20 + n) m ∧
      ((∃ r, interpretSym M' (sym (mangle (nameStr root))) #[] m = .ok r ∧ RunArenaN (2 ^ 20) (2 ^ 20 + n) m v r) ∨
        (∀ F fi fuel n, ∃ op, knotAR (numRt (wholeA K T M M') T F) T fi
          (fueled (fuel + 4) (tableLT alc on lp (tableGR root X))) n (sym (mangle (nameStr root))) #[] m =
            .fail op) ∨
        ∀ fi fuel n, ∃ op, @knotWR (numB m.objects.size) mRt T fi
          (fueled (fuel + 4) (loopT lp (tableGR root X))) n none (sym (mangle (nameStr root))) #[]
          (startW m none) = .fail op) := by
  have hW := partB_sound hU
  obtain ⟨m, h1, h2, h3, h4⟩ := arStart_module M' l n hn hb
  have hm : GIn K m := fun s hs => gin_ofModule hW.2.2.1 l s (by rw [h1.globals] at hs; exact hs)
  exact ⟨m, h1, h2, h3, h4, (rcFrontS_big_or (M := wholeA K T M M') hT (whole_ar hW.2.1 hM.alloc hM.free)
    (whole_num hW.2.1 hN.alloc hN.free) hR (whole_runs hW.1 hW.2.1 hK) hX h hC hL hO hP hA hG hrun hcost (by omega)
    h4).imp_left (part_run hU hm)⟩

end

end PureVeir.Proof.Used
