module

public import PureVeir.Proof.SimCfgCases.Sim
import all Veir.Interpreter.Memory
import all Lean.Compiler.LCNF.Basic

/-!
# Declarations with several blocks

`compileDecl_cfg_correct`: a declaration whose body is in the fragment `CodeOK` (lets of
the straight-line simulation fragment and `fvar` with one argument, `cases` with any alternatives, join points and
jumps), without self tail call, object parameters and result: the compiled function, run by
`runFuncCFG` on arguments related to `vs`, fails or returns a value related to the λpure result,
under `CallSpec` of the callees and `ApplySpec` of `pg_apply_1` below the fuel of the body.

`compileDecl_loop_correct`: the same with self tail calls (the function has a loop header); the
loop header's specification `LoopOK` is proved by induction on the fuel of `callDecl` (the knot of
the self tail calls).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {T : MTy → TypeAttr} {call : CallOracle}

/-- A string whose last character is not a digit is not a fresh name. -/
theorem not_name_of_last {s : String} (hs : ∀ c, s.toList.getLast? = some c → c.isDigit = false)
    {p : String} {k : Nat} : s ≠ p ++ toString k := by
  intro h
  have h1 := congrArg String.toList h
  rw [toList_name] at h1
  obtain ⟨c, t, hd, -⟩ := toDigits_head k
  have hne : Nat.toDigits 10 k ≠ [] := by rw [hd]; simp
  obtain ⟨c', hc'⟩ : ∃ c', (Nat.toDigits 10 k).getLast? = some c' := by
    cases hl : (Nat.toDigits 10 k).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hl) hne
    | some c' => exact ⟨c', rfl⟩
  have hdig := Nat.isDigit_of_mem_toDigits (b := 10) (by decide) (by decide) (List.mem_of_getLast? hc')
  have := hs c' (by rw [h1, List.getLast?_append, hc']; rfl)
  rw [hdig] at this; cases this

theorem entry_not_new {n n' : Nat} : ¬ NewName n n' "entry" := by
  rintro ⟨p, k, -, -, -, h⟩
  exact not_name_of_last (fun c hc => by simp at hc; subst hc; decide) h

theorem loop_not_new {n n' : Nat} : ¬ NewName n n' "loop" := by
  rintro ⟨p, k, -, -, -, h⟩
  exact not_name_of_last (fun c hc => by simp at hc; subst hc; decide) h

/-- The blocks of a function: a first block whose label is not a fresh name, then blocks with
    fresh labels; all labels are distinct, so every block resolves. -/
theorem resolves_entry {b : MBlock} {more : List MBlock} {n n' : Nat} (hb : ¬ NewName n n' b.label)
    (hl : LabelsIn n n' more) : Resolves (b :: more) more := by
  have hnd : ((b :: more).map (·.label)).Nodup := by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, hl.1⟩
    obtain ⟨c, hc, e⟩ := List.mem_map.mp h
    exact hb (e ▸ hl.2 c hc)
  exact fun c hc => resolves_of_nodup hnd c (List.mem_cons_of_mem _ hc)

/-- The parameters: names, registers, variable state, fresh names (the straight-line simulation `compileDecl_correct`). -/
theorem params_setup {R : RtCtx} {m : MemoryState} {d : Decl .impure} {vs : List IVal}
    {args : List RuntimeValue} (hlen : vs.length = d.params.size)
    (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j]) (k : Nat) :
    ∃ regs0, bindArgs (((List.range' k d.params.size).map (nm "x")).zip
        ((d.params.toList.map fun _ => RTy.obj).map RTy.mty)) args = some regs0 ∧
      VarState R m { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip
        (d.params.toList.map fun _ => RTy.obj))) ∅ } (bindParams [] (declParams d) vs) regs0 ∧
      NamesBelow { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip
        (d.params.toList.map fun _ => RTy.obj))) ∅ } (k + d.params.size) ∧
      ObjEnv { vars := foldVars (d.params.toList.zip (((List.range' k d.params.size).map (nm "x")).zip
        (d.params.toList.map fun _ => RTy.obj))) ∅ } ∧
      (∀ v ∈ vs, IVal.FirstClass v) := by
  obtain ⟨regs0, hb0, hr0⟩ := bindArgs_names d.params.size k
    ((d.params.toList.map fun _ => RTy.obj).map RTy.mty) args (by simp) hargs
  refine ⟨regs0, hb0, ?_, ?_, ?_, ?_⟩
  · have := varState_params (R := R) (m := m) (regs := regs0)
      d.params.toList ((List.range' k d.params.size).map (nm "x"))
      (d.params.toList.map fun _ => RTy.obj) vs args (by simp) (by simp) (by simp [hlen])
      (by simp [hargs]) (by simp) ?_ ∅ [] (by intro y v hy; simp [IEnv.find?] at hy)
    · simpa [bindParams, declParams] using this
    · intro j hj
      have hj' : j < d.params.size := by simpa using hj
      refine ⟨nm "x" (k + j), args[j]'(by omega), by simp [hj'], by simp, ?_, vs[j]'(by omega),
        by simp, hrel j (by omega) (by omega)⟩
      rw [hr0 j hj']; simp
  · refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
    simp only [List.mem_map, List.mem_range'] at h1
    obtain ⟨c, ⟨i, hi, hci⟩, hce⟩ := h1
    rw [← hce]; exact ⟨"x", c, digitFree_x, by omega, rfl⟩
  · refine objEnv_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
    simp only [List.mem_map] at h1
    obtain ⟨_, -, h⟩ := h1; exact h.symm
  · intro v hv
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    exact (hrel j hj (by omega)).firstClass

theorem fcEnv_bindParams_nil {xs : List FVarId} {vs : List IVal} (h : ∀ v ∈ vs, IVal.FirstClass v) :
    fcEnv (bindParams [] xs vs) = bindParams [] xs vs := by
  unfold bindParams
  rw [List.append_nil]
  exact fcEnv_of_fc _ (zip_fc h)

/-- A declaration of the fragment without self tail call, against `runFuncCFG`. -/
theorem compileDecl_cfg_correct {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg none Δ .obj Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = false)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok .obj)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 .obj w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, mapM_rtyOf hps, hr, hself, Bool.false_eq_true, ite_false, runFn] at hc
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
  let ps := d.params.toList.map fun _ => RTy.obj
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := .obj, loop := none }
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hext1 : Extends m m1 := extends_depth m _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  obtain ⟨regs0, hb0, hvs0, hnb0, hobj0, hfc0⟩ := params_setup (m := m1) hlen hargs
    (fun j h1 h2 => Rv_mono_ext hext1 (hrel j h1 h2)) 0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body R.bitTag)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1) (CodePost R m1 w) := by
    refine CTriple.bind (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps]
    · refine CTriple.conseq (sim_cfg (ctx := ctx) (R := R) (Pg := Pg) hT hcall
        (fun _ _ => .inl fun t ht => by simp only [ctx, ps, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl)
        rfl (fun _ _ h => by cases h) (fun _ => rfl) rfl kf hcs hcsT hap hRar hT8 hT64 hT16 hT32 hRclo har16 m1 (hpm.mono hext1) hC _ ?_ ?_ (bindParams [] (declParams d) vs) w) ?_ (fun _ _ h => h)
      · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
        have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
        simp only [ps, List.mem_map] at h1
        obtain ⟨_, -, h⟩ := h1; rw [← h]; exact hΓp _ (List.of_mem_zip he).1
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
      ((d.params.toList.map fun _ => RTy.obj).map RTy.mty) := by
    simp only [params, ps]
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

theorem regs_mapM_eq {regs : Regs} : ∀ (names : List MArg) (args : List RuntimeValue),
    names.length = args.length → (∀ j (hj : j < names.length), regs names[j].1 = args[j]?) →
    names.mapM (fun a => regs a.1) = some args
  | [], [], _, _ => rfl
  | a :: names, v :: args, hl, h => by
    have h0 := h 0 (by simp)
    simp only [List.getElem_cons_zero, List.getElem?_cons_zero] at h0
    have ht : ∀ j (hj : j < names.length), regs names[j].1 = args[j]? := by
      intro j hj
      have := h (j + 1) (by simpa using hj)
      simp only [List.getElem_cons_succ, List.getElem?_cons_succ] at this
      exact this
    rw [List.mapM_cons, h0, regs_mapM_eq names args (by simpa using hl) ht]
    rfl

theorem LoopOK.mono {R : RtCtx} {Pg : IProg} {K K' : Nat} {ctx : FnCtx} {bs : List MBlock}
    {m₀ : MemoryState} (h : LoopOK R Pg K ctx T call bs m₀) (hK : K' ≤ K) :
    LoopOK R Pg K' ctx T call bs m₀ := by
  intro l hl
  obtain ⟨b, hb, hbl, hrun⟩ := h l hl
  exact ⟨b, hb, hbl, fun regs m vs rvs kf w hkf => hrun regs m vs rvs kf w (by omega)⟩

theorem callDecl_inv' {Pg : IProg} {kf : Nat} {f : Name} {vs : List IVal} {w : IVal}
    {d : Decl .impure} {body : Code .impure} (hd : Pg.decl? f = some d) (hbody : d.value = .code body)
    (h : callDecl Pg kf f vs = .ok w) :
    ∃ kf', kf = kf' + 1 ∧ vs.length = d.params.size ∧
      evalCode Pg kf' (bindParams [] (declParams d) vs) body = .ok w := by
  match kf, h with
  | 0, h => simp [callDecl] at h
  | kf + 1, h =>
    simp only [callDecl, hd, hbody] at h
    split at h
    · rename_i hl; exact ⟨kf, rfl, by simp at hl; omega, h⟩
    · cases h

/-- A declaration of the fragment with self tail calls (a loop header), against
    `runFuncCFG`. The specification of the loop header is proved by induction on the fuel. -/
theorem compileDecl_loop_correct {R : RtCtx} {Pg : IProg} {pa : LLVM.PointerType}
    (hT : (T .ptr).val = .llvmPointerType pa)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩)
    {sg64 : IntegerType.Signedness} (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {sg16 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    {sg32 : IntegerType.Signedness} (hT32 : (T (.i 32)).val = .integerType ⟨32, sg32⟩)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)} (hC : CodeOK R Pg (some (d.name, d.params.toList.map fun _ => RTy.obj)) Δ rt Γ body) (hΓp : ∀ p ∈ d.params.toList, Γ p.fvarId = some .obj) (hself : hasSelfTail d.name body = true)
    (hd : Pg.decl? d.name = some d)
    (hps : ∀ p ∈ d.params.toList, rtyOf p.type = .ok .obj) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d false R.bitTag = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState} {w : IVal} {kf : Nat}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length), Rv R m .obj vs[j] args[j])
    (hinv : HeapInv m)
    (hsrc : callDecl Pg kf d.name vs = .ok w)
    (hsok : SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body)
    (hcs : ∀ g d, ObjSig Pg g d → ∀ k, k < kf → CallSpec R Pg call g k)
    (hcsT : ∀ g d ps rt', FSig Pg g d ps rt' → ∀ k, k < kf → CallSpecT R Pg call g ps rt' k)
    (hap : ∀ k, k < kf → ApplySpec R Pg call k)
    (hRar : ∀ g ar, Pg.arity? g = some ar → R.arity g = ar)
    (hRclo : ∀ f d, ObjSig Pg f d → R.cloSym f = sym (mangle (nameStr f) ++ "._clo"))
    (har16 : ∀ f d, ObjSig Pg f d → R.arity f < 2 ^ 16) (hpm : PapMem R Pg m) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn args.toArray m)
      fun r => Extends m r.1 ∧ HeapInv r.1 ∧ ∃ rv, r.2 = #[rv] ∧ Rv R r.1 rt w rv := by
  unfold Compiler.compileDecl at hc
  simp only [hbody, mapM_rtyOf hps, hr, hself, ite_true, runFn] at hc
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
  let ps := d.params.toList.map fun _ => RTy.obj
  let tys := ps.map RTy.mty
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := rt, loop := some "loop" }
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip tys
  have hpl : ps.length = d.params.size := by simp [ps]
  obtain ⟨names, fs1, ms1, hn, h⟩ := GenM.bind_ok hv0
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨lnames, fs2, ms2, hl, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hl; cases hl
  obtain ⟨_, fs3, ms3, ht, h⟩ := GenM.bind_ok h
  rw [terminate_run] at ht; cases ht
  obtain ⟨_, fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  have hsp : ∀ t ∈ ctx.selfParams, t = RTy.obj := fun t ht => by
    simp only [ctx, ps, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl
  have hobjL : ∀ L : List String, EnvTy Γ { vars := foldVars (d.params.toList.zip (L.zip ps)) ∅ } := by
    intro L
    refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
    have h1 := (List.of_mem_zip (List.of_mem_zip he).2).2
    simp only [ps, List.mem_map] at h1
    obtain ⟨_, -, h⟩ := h1; rw [← h]; exact hΓp _ (List.of_mem_zip he).1
  have hjL : ∀ L : List String, JpsTy Δ { vars := foldVars (d.params.toList.zip (L.zip ps)) ∅ } :=
    fun L j l ps' hj => by simp at hj
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hext1 : Extends m m1 := extends_depth m _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  -- the shape of the loop header and the blocks after it
  obtain ⟨hnL, newL, termL, moreL, hbL, hlL, -⟩ := sim_cfg (ctx := ctx) (R := R) (Pg := Pg) hT hcall (fun _ _ => .inl hsp)
    rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, by simp [ctx, ps]⟩) (fun h => by cases h) rfl 0 (fun _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) (fun _ _ _ _ _ k hk => absurd hk (Nat.not_lt_zero _)) (fun k hk => absurd hk (Nat.not_lt_zero _))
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
      obtain ⟨-, newL', termL', moreL', hbL', -, hsem⟩ := sim_cfg (ctx := ctx) (R := R) (Pg := Pg) hT hcall
        (fun _ _ => .inl hsp) rfl (fun _ _ h => by cases h; exact ⟨rfl, rfl, by simp [ctx, ps]⟩) (fun h => by cases h) rfl j (fun g d' hg k hk => hcs g d' hg k (by omega)) (fun g d' pps rt'' hg k hk => hcsT g d' pps rt'' hg k (by omega)) (fun k hk => hap k (by omega))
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
        have := varState_params (R := R) (m := m') (regs := regs'') d.params.toList ls ps vs' rvs
          (by simp [ls, len, ps]) (by simp [ps]) (by omega) (by rw [hlr]; simp [len, ps])
          (fun t ht => by simp only [ps, List.mem_map] at ht; obtain ⟨_, -, rfl⟩ := ht; rfl)
          (fun j hj => by
            have hj' : j < rvs.length := by rw [hlr]; simpa [len, ps] using hj
            have hjv : j < vs'.length := by rw [hrv.1]; exact hj'
            refine ⟨nm "l" (0 + len + j), rvs[j], ?_, by simp [hj'], ?_, vs'[j], by simp [hjv],
              (hrv.toObj hsp).2 j hjv hj'⟩
            · simp only [ls, List.getElem?_map]
              rw [List.getElem?_range' (by simpa [len, ps] using hj)]; simp
            · rw [hreg j (by simpa [len, ps] using hj)]; simp [hj'])
          ∅ [] (by intro y v hy; simp [IEnv.find?, fcEnv] at hy)
        simpa [bindParams, declParams, ls, len, ps, foldVars] using this
      · refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
        have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
        simp only [ls, List.mem_map, List.mem_range'] at h1
        obtain ⟨c, ⟨i, hi, hci⟩, hce⟩ := h1
        rw [← hce]; exact ⟨"l", c, by simp [DigitFree], by simp only [len] at hi ⊢; omega, rfl⟩
  -- the run: the entry block jumps to the loop header with the arguments
  obtain ⟨regs0, hb0, hr0⟩ := bindArgs_names d.params.size 0 tys args (by simp [tys, ps]) hargs
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip tys := by
    simp only [params]
    congr 1
    simp [List.range_eq_range', nm, ps]; intros; rfl
  have hb0' : bindArgs params args = some regs0 := by rw [hparams]; exact hb0
  have hxs : (xs.zip tys).mapM (fun a => regs0 a.1) = some args := by
    refine regs_mapM_eq _ _ (by simp [xs, tys, len, ps, hargs]) fun j hj => ?_
    have hj' : j < d.params.size := by simpa [xs, tys, len, ps] using hj
    simp only [xs, List.getElem_zip, List.getElem_map, List.getElem_range']
    have := hr0 j hj'
    simpa using this
  obtain ⟨b, hb, hbl, hrun⟩ := hloopOK (kf + 1) (Nat.le_refl _) "loop" rfl
  have hbeq : b = loopB := by rw [hblk] at hb; exact (Option.some.inj hb).symm
  subst hbeq
  obtain ⟨r'', hr''⟩ := bindInto_some regs0 loopB.args args (by
    rw [hbl, hargs]; simp [ctx, ps])
  have hrv : RvList R m1 vs args := ⟨by rw [hlen, hargs], fun j h1 h2 => Rv_mono_ext hext1 (hrel j h1 h2)⟩
  have hfinal := hrun regs0 m1 vs args kf w (Nat.lt_succ_self _) hinv1 (Extends.refl _)
    (RvListT.of_obj hrv hsp (by simp [ctx, ps, hlen])) hsrc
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

end PureVeir.Proof
