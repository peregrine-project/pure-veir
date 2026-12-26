module

public import PureVeir.Proof.GenOkCfg
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Declarations with scalar parameters

`compileDecl_cfg_correctT`: `compileDecl_cfg_correct` for parameters of any representation `tys`
(objects and fixed-width scalars, as `rtyOf` gives them), related to the arguments at their
representations, and a result of any representation `rt`.

`compileDecl_cfg_correctT_of_sim` and `compileDecl_loop_correctT_of_sim` take the code-level
simulation as a parameter `SIM : SimCfgStatement` (`main_correct_of_sim`) and the allocation as the clause `AllocSpecN`;
`compileDecl_cfg_correctT` and `compileDecl_loop_correctT` are their instances at `sim_cfg_split`
and VeIR's allocation.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

theorem params_setupT {R : RtCtx} {m : MemoryState} {d : Decl .impure} {vs : List IVal}
    {args : List RuntimeValue} {tys : List RTy} (hlen : vs.length = d.params.size)
    (hargs : args.length = d.params.size) (htl : tys.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m tys[j] vs[j] args[j]) (k : Nat) :
    ∃ regs0, bindArgs (((List.range' k d.params.size).map (nm "x")).zip (tys.map RTy.mty)) args =
        some regs0 ∧
      VarState R m
        { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) regs0 ∧
      NamesBelow
        { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (k + d.params.size) ∧
      (∀ v ∈ vs, IVal.FirstClass v) := by
  obtain ⟨regs0, hb0, hr0⟩ := bindArgs_names d.params.size k (tys.map RTy.mty) args (by simp [htl])
    hargs
  refine ⟨regs0, hb0, ?_, ?_, ?_⟩
  · have := varState_paramsT (R := R) (m := m) (regs := regs0)
      d.params.toList ((List.range' k d.params.size).map (nm "x")) tys vs args (by simp)
      (by simp [htl]) (by simp [hlen]) (by simp [hargs]) ?_ ∅ []
      (by intro y v hy; simp [IEnv.find?] at hy)
    · simpa [bindParams, declParams] using this
    · intro j hj
      have hj' : j < d.params.size := by simpa using hj
      refine ⟨nm "x" (k + j), args[j]'(by omega), tys[j]'(by omega), by simp [hj'], by simp,
        by simp, ?_, vs[j]'(by omega), by simp, hrel j (by omega) (by omega) (by omega)⟩
      rw [hr0 j hj']; simp
  · refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
    simp only [List.mem_map, List.mem_range'] at h1
    obtain ⟨c, ⟨i, hi, hci⟩, hce⟩ := h1
    rw [← hce]; exact ⟨"x", c, digitFree_x, by omega, rfl⟩
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (hrel j hj (by omega) (by omega)).firstClassT

/-- With parameters and result of any representation (objects and fixed-width scalars): a
    declaration of the fragment without self tail call, against `runFuncCFG`, from a proof `SIM`
    of the code-level simulation `SimCfgStatement`. -/
theorem compileDecl_cfg_correctT_of_sim (SIM : SimCfgStatement) {N : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hA : AllocSpecN (call (sym "pg_alloc")))
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)} {rcOn : Bool} (hC : CodeOKB rcOn R Pg none Δ rt Γ body) {tys : List RTy} (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length), Rv R m tys[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpecM N R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat)
    (hrc : rcOn = true → RCNop R call := by exact fun h => Bool.noConfusion h) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  let ps := tys
  have htl : tys.length = d.params.size := by
    simpa using mapM_rtyOf_length _ _ htys
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := rt, loop := none, applyN := N }
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hext1 : Extends m m1 := extends_depth m _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m1) (tys := tys) hlen hargs htl
    (fun j h1 h2 h3 => Rv_mono_ext hext1 (hrel j h1 h2 h3)) 0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body R.bitTag)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1) (CodePostR R rt m1 w) := by
    refine CTriple.bind (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · refine CTriple.conseq (sim_cfgB_of SIM (ctx := ctx) (R := R) (Pg := Pg) hT hA hrc
        (fun _ h => by simp [ctx] at h)
        rfl (fun _ _ h => by cases h) (fun _ => rfl) rfl kf hcs hcsT hap hRar hT8 hT64 hT16 hT32 hRclo har16 m1 (hpm.mono hext1) hC _ ?_ ?_ (bindParams [] (declParams d) vs) w) ?_ (fun _ _ h => h)
      · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
        obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
        simp only [List.getElem_zip, List.length_zip] at hjj ⊢
        exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)
      · intro j l ps' hj; simp at hj
      · rintro bs n r m' ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, by simpa using hnb0, hinv1, Extends.refl _, ⟨kf, Nat.le_refl _, hsrc, hsok⟩,
          fun j l ps' _ _ _ hj => by simp at hj, fun l hl => by simp [ctx] at hl⟩
        rw [fcEnv_bindParams_nil hfc0]; exact hvs0
  obtain ⟨-, new, term, more, hb, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hb]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append]
    rfl
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip
      (tys.map RTy.mty) := by
    simp only [params, ps, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩ f
  have hb0' : bindArgs params args = some regs0 := by rw [hparams]; exact hb0
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, hb0'] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  refine hs0.bind fun s ⟨hext, hinv', hrel'⟩ => ?_
  exact OkOrFail.ok ⟨(hext1.trans hext).trans (extends_popFrame _ _), heapInv_popFrame hinv' _,
    s.1, rfl, Rv_mono_ext (extends_popFrame _ _) hrel'⟩


/-- With parameters and result of any representation (objects and fixed-width scalars): a
    declaration of the fragment without self tail call, against `runFuncCFG`. -/
theorem compileDecl_cfg_correctT {N : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)} {rcOn : Bool} (hC : CodeOKB rcOn R Pg none Δ rt Γ body) {tys : List RTy} (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length), Rv R m tys[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpecM N R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat)
    (hrc : rcOn = true → RCNop R call := by exact fun h => Bool.noConfusion h) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv :=
  compileDecl_cfg_correctT_of_sim sim_cfg_split hT (allocSpecN_of_eq hcall) hT8 hT64 hT16 hT32 hbody hC hΓp hself
    htys hr hc hlen hargs hrel hinv hsrc hsok hcs hcsT hap hRar hRclo har16 hpm f hrc

/-- `compileDecl_okC` with parameters of any representation `tys`. -/
theorem compileDecl_okCT {N : Bool} {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {R : RtCtx} {rt : RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg none Δ rt Γ body) {tys : List RTy} (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j]) (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hsc : ∀ k : Nat, CodeScopedC
      { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip
        tys)) ∅ } body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d N = .ok (fn, ms') := by
  have htl : tys.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
  have hg : GOk { prog := Pg, self := d.name, selfParams := tys, selfRet := rt, loop := none, applyN := N }
      (((tys.mapM (fun _ => fresh "x")) >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip tys)) ∅ } body)) := by
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
    refine genCode_okC (fun _ h => by simp at h) rfl (fun _ _ h => by cases h) (fun _ => rfl) rfl ?_ hC.toGen ?_ (fun _ _ _ h => by simp at h) _ _
    · have := hsc fs.next
      simpa [htl] using this
    · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip, List.length_zip] at hjj ⊢
      exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)
  obtain ⟨u, fs', ms'', hok⟩ := hg { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range tys.length)).zip (List.map RTy.mty tys) } ms
  unfold Compiler.compileDecl
  simp only [hbody, htys, hr, hself, Bool.false_eq_true, ite_false, runFn]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e heq
    split at heq
    · rename_i e' heq'
      exact absurd (hok.symm.trans heq') (by simp)
    · cases heq
  · exact ⟨_, _, rfl⟩


/-- With parameters and result of any representation: a declaration of the fragment
    with self tail calls, against `runFuncCFG`, from a proof `SIM` of the code-level simulation
    `SimCfgStatement`. -/
theorem compileDecl_loop_correctT_of_sim (SIM : SimCfgStatement) {N : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hA : AllocSpecN (call (sym "pg_alloc")))
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {rts : List RTy} {Δ : FVarId → Option (List RTy)} {rcOn : Bool} (hC : CodeOKB rcOn R Pg (some (d.name, rts)) Δ rt Γ body)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < rts.length), Γ d.params[j].fvarId = some rts[j])
    (hself : hasSelfTail d.name body = true)
    (hd : Pg.decl? d.name = some d)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok rts) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < rts.length),
      Rv R m rts[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : callDecl Pg kf d.name vs = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpecM N R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat)
    (hrc : rcOn = true → RCNop R call := by exact fun h => Bool.noConfusion h) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, htys, hr, hself, ite_true, runFn] at hc
  simp only [bind, Except.bind, pure, Except.pure] at hc
  split at hc
  · cases hc
  rename_i res hres
  simp only [Except.ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨rfl, -⟩ := hc
  split at hres
  · cases hres
  rename_i v0 hv0
  simp only [Except.ok.injEq] at hres
  subst hres
  obtain ⟨⟨u, fs'⟩, ms''⟩ := v0
  let ps := rts
  let tys := ps.map RTy.mty
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := rt, loop := some "loop", applyN := N }
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip tys
  have hpl : ps.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
  obtain ⟨names, fs1, ms1, hn, h⟩ := GenM.bind_ok hv0
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨lnames, fs2, ms2, hl, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hl; cases hl
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hspT : (∀ t ∈ ctx.selfParams, t = .obj) ∨ ∀ d', ¬ ObjSig Pg ctx.self d' := by
    by_cases hall : ∀ t ∈ rts, t = .obj
    · exact .inl hall
    · refine .inr fun d' hsig => hall ?_
      obtain ⟨hd', -, hps', -⟩ := hsig
      have hd'' : Pg.decl? d.name = some d' := hd'
      rw [hd] at hd''; cases hd''
      rw [mapM_rtyOf hps'] at htys; cases htys
      intro t ht; simp only [List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl
  have hobjL : ∀ L : List String, EnvTy Γ { vars := foldVars (d.params.toList.zip (L.zip ps)) ∅ } := by
    intro L
    refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
    simp only [List.getElem_zip, List.length_zip] at hjj ⊢
    exact hΓp jj (by simp at hjj; omega) (by simp [ps] at hjj; omega)
  have hjL : ∀ L : List String, JpsTy Δ { vars := foldVars (d.params.toList.zip (L.zip ps)) ∅ } :=
    fun L j l ps' hj => by simp at hj
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hext1 : Extends m m1 := extends_depth m _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  -- the shape of the loop header and the blocks after it
  obtain ⟨hnL, newL, termL, moreL, hbL, hlL, -⟩ := sim_cfgB_of SIM (ctx := ctx) (R := R) (Pg := Pg) hT hA hrc (fun _ _ => hspT)
    rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩) (fun h => by cases h) rfl 0 (fun _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) (fun k hk => absurd hk (Nat.not_lt_zero _))
    hRar hT8 hT64 hT16 hT32 hRclo har16 m1 (hpm.mono hext1) hC _ (by exact hobjL _) (by exact hjL _) [] w _ _ _ _ h
  let len := ps.length
  let xs := (List.range' 0 len).map (nm "x")
  let ls := (List.range' (0 + len) len).map (nm "l")
  let entryB : MBlock := MBlock.mk "entry" params #[] (.br "loop" (xs.zip tys))
  let loopB : MBlock := MBlock.mk "loop" (ls.zip tys) (#[] ++ newL.toArray) termL
  have hbs : fs'.blocks.toList = entryB :: loopB :: moreL := by
    rw [hbL]
    simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
      List.singleton_append, List.cons_append]
    rfl
  have hnd : (fs'.blocks.toList.map (·.label)).Nodup := by
    rw [hbs]
    simp only [List.map_cons, List.nodup_cons, List.mem_cons, List.mem_map, not_or]
    refine ⟨⟨by simp only [entryB, loopB]; decide, fun ⟨b, hb, e⟩ => entry_not_new (e ▸ hlL.2 b hb)⟩,
      fun ⟨b, hb, e⟩ => loop_not_new (e ▸ hlL.2 b hb), hlL.1⟩
  have hall := resolves_of_nodup hnd
  have hblk : blockOf fs'.blocks.toList "loop" = some loopB :=
    hall loopB (by rw [hbs]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hres : Resolves fs'.blocks.toList moreL := fun b hb =>
    hall b (by rw [hbs]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  -- the loop header, by induction on the fuel
  have hloopOK : ∀ N, N ≤ kf + 1 → LoopOK R Pg N ctx T call fs'.blocks.toList m1 := by
    intro N
    induction N with
    | zero =>
      intro _ l hl
      cases hl
      exact ⟨loopB, hblk, by simp [loopB, ls, len, tys, ctx], fun _ _ _ _ _ _ hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro hN l hl
      cases hl
      refine ⟨loopB, hblk, by simp [loopB, ls, len, tys, ctx], ?_⟩
      intro regs m' vs' rvs kf' w' hkf' hinv' hext' hrv hcd hsc regs'' hbind f'
      obtain ⟨j, rfl, hvl, heval⟩ := callDecl_inv' hd hbody hcd
      obtain ⟨-, newL', termL', moreL', hbL', -, hsem⟩ := sim_cfgB_of SIM (ctx := ctx) (R := R) (Pg := Pg) hT hA hrc
        (fun _ _ => hspT) rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩) (fun h => by cases h) rfl j (fun g d' hg k hk => hcs g d' hg k (by omega)) (fun g d' pps rt'' hg k hk => hcsT g d' pps rt'' hg k (by omega)) (fun k hk => hap k (by omega))
        hRar hT8 hT64 hT16 hT32 hRclo har16 m1 (hpm.mono hext1) hC _ (by exact hobjL _) (by exact hjL _) (bindParams [] (declParams d) vs') w' _ _ _ _ h
      obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbL.symm.trans hbL')
      have hlr : rvs.length = len := by
        have := bindInto_length hbind
        simp only [loopB, ls, List.length_zip, List.length_map, List.length_range', tys] at this
        omega
      obtain ⟨hreg, -⟩ := bindInto_names_q (q := "l") (by simp [DigitFree]) regs len (0 + len) tys rvs
        regs'' (by simp [tys, len]) hbind
      have hfcv := hrv.firstClass
      have hops : loopB.ops.toList = newL := by simp [loopB]
      rw [hops]
      refine hsem _ hres regs'' m' ⟨?_, ?_, hinv', hext', ⟨j, Nat.le_refl _, heval, hsc d body j hd hbody rfl⟩,
        fun _ _ _ _ _ _ hj => by simp at hj, (ih (by omega)).mono (by omega)⟩ f'
      · rw [fcEnv_bindParams_nil hfcv]
        have := varState_paramsT (R := R) (m := m') (regs := regs'') d.params.toList ls ps vs' rvs
          (by simp [ls, len, hpl]) (by simp [hpl]) (by omega) (by rw [hlr]; simp [len, hpl])
          (fun j hj => by
            have hj' : j < rvs.length := by rw [hlr]; simpa [len, hpl] using hj
            have hjv : j < vs'.length := by rw [hrv.1]; exact hj'
            have hjt : j < ps.length := by rw [hpl]; simpa using hj
            refine ⟨nm "l" (0 + len + j), rvs[j], ps[j], ?_, by simp [hj'], by simp [hjt], ?_, vs'[j],
              by simp [hjv], hrv.2.2 j hjv hj' hjt⟩
            · simp only [ls, List.getElem?_map]
              rw [List.getElem?_range' (by simpa [len, hpl] using hj)]; simp
            · rw [hreg j (by simpa [len, hpl] using hj)]; simp [hj'])
          ∅ [] (by intro y v hy; simp [IEnv.find?, fcEnv] at hy)
        simpa [bindParams, declParams, ls, len, ps, foldVars] using this
      · refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
        have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
        simp only [ls, List.mem_map, List.mem_range'] at h1
        obtain ⟨c, ⟨i, hi, hci⟩, hce⟩ := h1
        rw [← hce]; exact ⟨"l", c, by simp [DigitFree], by simp only [len] at hi ⊢; omega, rfl⟩
  -- the run: the entry block jumps to the loop header with the arguments
  obtain ⟨regs0, hb0, hr0⟩ := bindArgs_names d.params.size 0 tys args (by simp [tys, ps, hpl]) hargs
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip tys := by
    simp only [params]
    rw [hpl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hb0' : bindArgs params args = some regs0 := by rw [hparams]; exact hb0
  have hxs : (xs.zip tys).mapM (fun a => regs0 a.1) = some args := by
    refine regs_mapM_eq _ _ (by simp [xs, tys, len, ps, hpl, hargs]) fun j hj => ?_
    have hj' : j < d.params.size := by simpa [xs, tys, len, ps, hpl] using hj
    simp only [xs, List.getElem_zip, List.getElem_map, List.getElem_range']
    have := hr0 j hj'
    simpa using this
  obtain ⟨b, hb, hbl, hrun⟩ := hloopOK (kf + 1) (Nat.le_refl _) "loop" rfl
  have hbeq : b = loopB := by rw [hblk] at hb; exact (Option.some.inj hb).symm
  subst hbeq
  obtain ⟨r'', hr''⟩ := bindInto_some regs0 loopB.args args (by
    rw [hbl, hargs]; simp [ctx, ps, hpl])
  have hrv : RvListT R m1 ps vs args := ⟨by rw [hlen, hargs], by rw [hpl, hlen],
    fun j h1 h2 h3 => Rv_mono_ext hext1 (hrel j h1 h2 h3)⟩
  have hfinal := hrun regs0 m1 vs args kf w (Nat.lt_succ_self _) hinv1 (Extends.refl _)
    hrv hsrc
    (fun dd body' j hdd hb hj => by
      rw [hd] at hdd; cases hdd; rw [hbody] at hb; cases hb
      exact SrcOK.anti _ _ _ _ hsok (by change kf = j + 1 at hj; omega)) r'' hr''
  simp only
  simp only [runFuncCFG]
  rw [hbs] at hblk hfinal ⊢
  simp only [entryB, hb0']
  cases f with
  | zero => exact OkOrFail.fail0
  | succ f =>
    rw [runFrom_br (ops := []) (by rfl) hxs ⟨hblk, hr''⟩]
    refine (hfinal f).bind fun s ⟨hext, hinv', hrel'⟩ => ?_
    exact OkOrFail.ok ⟨(hext1.trans hext).trans (extends_popFrame _ _), heapInv_popFrame hinv' _,
      s.1, rfl, Rv_mono_ext (extends_popFrame _ _) hrel'⟩

/-- With parameters and result of any representation: a declaration of the fragment
    with self tail calls, against `runFuncCFG`. -/
theorem compileDecl_loop_correctT {N : Bool} {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {rts : List RTy} {Δ : FVarId → Option (List RTy)} {rcOn : Bool} (hC : CodeOKB rcOn R Pg (some (d.name, rts)) Δ rt Γ body)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < rts.length), Γ d.params[j].fvarId = some rts[j])
    (hself : hasSelfTail d.name body = true)
    (hd : Pg.decl? d.name = some d)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok rts) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < rts.length),
      Rv R m rts[j] vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : callDecl Pg kf d.name vs = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpecM N R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat)
    (hrc : rcOn = true → RCNop R call := by exact fun h => Bool.noConfusion h) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv :=
  compileDecl_loop_correctT_of_sim sim_cfg_split hT (allocSpecN_of_eq hcall) hT8 hT64 hT16 hT32 hbody hC hΓp hself
    hd htys hr hc hlen hargs hrel hinv hsrc hsok hcs hcsT hap hRar hRclo har16 hpm f hrc

/-- `compileDecl_okL` with parameters of any representation `rts`. -/
theorem compileDecl_okLT {N : Bool} {Pg : IProg} {ms : ModState} {d : Decl .impure} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {R : RtCtx} {rt : RTy} {rts : List RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg (some (d.name, rts)) Δ rt Γ body)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < rts.length), Γ d.params[j].fvarId = some rts[j])
    (hself : hasSelfTail d.name body = true) (hd : Pg.decl? d.name = some d)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok rts) (hr : rtyOf d.type = .ok rt)
    (hsc : ∀ k : Nat, CodeScopedC
      { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "l")).zip
        rts)) ∅ } body) :
    ∃ fn ms', Compiler.compileDecl Pg ms d N = .ok (fn, ms') := by
  let ps := rts
  have hpl : ps.length = d.params.size := by simpa using mapM_rtyOf_length _ _ htys
  have hg : GOk { prog := Pg, self := d.name, selfParams := ps, selfRet := rt, loop := some "loop", applyN := N }
      ((ps.mapM (fun _ => fresh "x")) >>= fun names => (ps.mapM fun _ => fresh "l") >>= fun lnames =>
        terminate (.br "loop" (names.zip (ps.map RTy.mty))) >>= fun _ =>
        startBlock "loop" (lnames.zip (ps.map RTy.mty)) >>= fun _ =>
        genCode { vars := foldVars (d.params.toList.zip (lnames.zip ps)) ∅ } body) := by
    intro fs ms
    rw [run_bind_ok (mapM_fresh_run "x" _ fs ms)]
    rw [run_bind_ok (mapM_fresh_run "l" _ _ ms)]
    refine (GOk.bind (GOk.terminate _) fun _ => GOk.bind (fun fs ms => ⟨_, _, _, startBlock_run _ _ fs ms⟩)
      fun _ => ?_) _ ms
    have hspT : (∀ t ∈ ps, t = .obj) ∨ ∀ d', ¬ ObjSig Pg d.name d' := by
      by_cases hall : ∀ t ∈ rts, t = .obj
      · exact .inl hall
      · refine .inr fun d' hsig => hall ?_
        obtain ⟨hd', -, hps', -⟩ := hsig
        rw [hd] at hd'; cases hd'
        rw [mapM_rtyOf hps'] at htys; cases htys
        intro t ht; simp only [List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl
    refine genCode_okC (fun _ _ => hspT)
      rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, rfl⟩) (fun h => by cases h) rfl ?_ hC.toGen ?_ (fun _ _ _ h => by simp at h)
    · have := hsc (fs.next + d.params.size)
      have hpl' : rts.length = d.params.size := hpl
      rw [hpl']; simpa [ps] using this
    · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
      obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
      simp only [List.getElem_zip, List.length_zip] at hjj ⊢
      exact hΓp jj (by simp at hjj; omega) (by simp [ps] at hjj; omega)
  obtain ⟨u, fs', ms'', hok⟩ := hg { curArgs := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps) } ms
  unfold Compiler.compileDecl
  simp only [hbody, htys, hr, hself, ite_true, runFn]
  simp only [bind, Except.bind, pure, Except.pure]
  split
  · rename_i e heq
    split at heq
    · rename_i e' heq'
      exact absurd (hok.symm.trans heq') (by simp)
    · cases heq
  · exact ⟨_, _, rfl⟩

end PureVeir.Proof
