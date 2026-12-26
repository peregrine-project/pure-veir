module

public import PureVeir.Proof.DivCases.Sim
import all Veir.Interpreter.Memory

/-!
# Declarations whose λpure run does not end

The divergence counterpart of `compileDecl_cfg_correctT_of_sim` and
`compileDecl_loop_correctT_of_sim` (`SimDeclCfgT.lean`, CertiRocq's `main_correct_of_sim` form):
from a proof `SIMD` of the divergence simulation `SimCfgDivStatement`, a compiled declaration
whose λpure body does not end on arguments related to the registers of its entry block has an
entry block whose tail does not return (`DivTail`), against every oracle of `CfgHypD`.

* `compileDecl_div_of_sim`: a declaration without self tail calls;
* `compileDecl_loop_div_of_sim`: a declaration with self tail calls (loop mode): the entry block
  branches to the loop header; the loop header's tails on arguments on which the declaration's
  λpure call does not end (`LoopTails`) do not return up to themselves (the simulation of the
  body), hence do not return (accumulation, `DivTailG.accum`).
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

theorem TripleS.freshList {α : Type} (l : List α) (Q : List String → Nat → Regs → MemoryState → Prop) :
    TripleS ctx T call (l.mapM fun _ => PureVeir.Compiler.fresh "x")
      (fun n r m => Q ((List.range' n l.length).map (nm "x")) (n + l.length) r m) Q := by
  induction l generalizing Q with
  | nil =>
    simp only [List.mapM_nil, List.length_nil, List.range'_zero, List.map_nil, Nat.add_zero]
    exact TripleS.pure [] Q
  | cons a l ih =>
    simp only [List.mapM_cons]
    refine TripleS.conseq (TripleS.bind (TripleS.fresh _) fun s =>
      TripleS.bind (ih _) fun ss => TripleS.pure (s :: ss) Q) ?_ (fun _ _ _ _ h => h)
    intro n r m h
    simp only [List.length_cons, List.range'_succ, List.map_cons] at h
    rw [show n + 1 + l.length = n + (l.length + 1) by omega]
    exact h

/-- The emitter's function context of a declaration (`compileDecl`). -/
abbrev divDeclCtx (Pg : IProg) (d : Decl .impure) (tys : List RTy) (rt : RTy) (loop : Option String)
    (N : Bool) : FnCtx :=
  { prog := Pg, self := d.name, selfParams := tys, selfRet := rt, loop, applyN := N }

/-- **A declaration without self tail calls whose λpure body does not end**: the entry block's
tail does not return, from the registers of the arguments, one frame deeper. -/
theorem compileDecl_div_of_sim (SIMD : SimCfgDivStatement) {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {Δ : FVarId → Option (List RTy)}
    {rcOn : Bool} (hC : CodeOKB rcOn R Pg none Δ rt Γ body) {tys : List RTy}
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < tys.length), Γ d.params[j].fvarId = some tys[j])
    (hself : hasSelfTail d.name body = false)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m tys[j] vs[j] args[j])
    (hinv : HeapInv m)
    (H : CfgHypD rcOn (divDeclCtx Pg d tys rt none N) T call R Pg none rt
      { m with depth := m.depth + 1 })
    (hdiv : ∀ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .timeout)
    (hsok : ∀ kf, SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body) :
    ∃ b0 more regs0, fn.blocks = b0 :: more ∧ bindArgs b0.args args = some regs0 ∧
      DivTail T call fn.blocks b0.ops.toList b0.term regs0 { m with depth := m.depth + 1 } := by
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
  let ctx : FnCtx := divDeclCtx Pg d tys rt none N
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hext1 : Extends m m1 := extends_depth m _
  have hinv1 : HeapInv m1 := heapInv_depth hinv _
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m1) (tys := tys) hlen hargs htl
    (fun j h1 h2 h3 => Rv_mono_ext hext1 (hrel j h1 h2 h3)) 0
  have hCT : CTripleD ctx T call (LoopTails R Pg ctx m1)
      ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
        genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1) := by
    refine CTripleD.bind (Q' := fun _ names n r m' =>
        names = (List.range' 0 d.params.size).map (nm "x") ∧ n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun bs => TripleS.conseq (TripleS.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · refine CTripleD.conseq (SIMD rcOn ctx T call R Pg none rt m1 H Δ Γ body hC _ ?_ ?_
        (bindParams [] (declParams d) vs)) ?_
      · refine envTy_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
        obtain ⟨jj, hjj, rfl⟩ := List.getElem_of_mem he
        simp only [List.getElem_zip, List.length_zip] at hjj ⊢
        exact hΓp jj (by simp at hjj; omega) (by simp at hjj; omega)
      · intro j l ps' hj; simp at hj
      · rintro bs n r m' ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨?_, by simpa using hnb0, hinv1, Extends.refl _, hdiv, hsok,
          fun j l ps' _ _ _ hj => by simp at hj, fun l hl => by simp [ctx] at hl⟩
        rw [fcEnv_bindParams_nil hfc0]; exact hvs0
  obtain ⟨-, new, term, more, hb, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip
    (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hb]; simp only [Array.toList_append, Array.toList_push, List.nil_append, List.singleton_append]
    rfl
  have hres : Resolves fs'.blocks.toList more := by
    rw [hbs]; exact resolves_entry entry_not_new hl
  have hparams : params = ((List.range' 0 d.params.size).map (nm "x")).zip (tys.map RTy.mty) := by
    simp only [params, ps, htl]
    congr 1
    simp [List.range_eq_range', nm]; intros; rfl
  have hs0 := hs fs'.blocks.toList hres regs0 m1 ⟨rfl, rfl, rfl⟩
  have hb0' : bindArgs params args = some regs0 := by rw [hparams]; exact hb0
  refine ⟨closeBlock (FnState.mk 0 #[] "entry" params #[]) new term, more, regs0, hbs, hb0', ?_⟩
  have hops : (closeBlock (FnState.mk 0 #[] "entry" params #[]) new term).ops.toList = new := by
    simp [closeBlock]
  rw [hops]
  exact DivTailG.mono (fun o t r k h => by obtain ⟨l, -, hl, -⟩ := h; cases hl) hs0

/-- **A call of a declaration that does not end**: a declaration with code, as many arguments as
parameters, whose body does not end. -/
theorem callDecl_divP {P : IProg} {f : Name} {vs : List IVal}
    (h : ∀ n, callDecl P n f vs = .timeout) :
    ∃ d body, P.decl? f = some d ∧ d.value = .code body ∧ d.params.size = vs.length ∧
      ∀ n, evalCode P n (bindParams [] (declParams d) vs) body = .timeout := by
  have e1 := h 1
  simp only [callDecl] at e1
  split at e1
  · rename_i d hd
    split at e1
    · rename_i body hb
      split at e1
      · rename_i hs
        refine ⟨d, body, hd, hb, by simpa using hs, fun n => ?_⟩
        have e := h (n + 1)
        simp only [callDecl, hd, hb, hs, ite_true] at e
        exact e
      · cases e1
    · cases e1
  · split at e1
    · split at e1
      · rename_i g _ _
        cases hg : g vs <;> rw [hg] at e1 <;> cases e1
      · cases e1
    · cases e1

/-- **A declaration with self tail calls whose λpure call does not end**: the entry block's tail
does not return. The loop header's tails on arguments on which the call does not end do not
return up to themselves (the divergence simulation of the body), hence do not return
(`DivTailG.accum`); the entry block branches to one of them. -/
theorem compileDecl_loop_div_of_sim (SIMD : SimCfgDivStatement) {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {Γ : Ctx} {rt : RTy} {rts : List RTy}
    {Δ : FVarId → Option (List RTy)} {rcOn : Bool}
    (hC : CodeOKB rcOn R Pg (some (d.name, rts)) Δ rt Γ body)
    (hΓp : ∀ j (h1 : j < d.params.size) (h2 : j < rts.length), Γ d.params[j].fvarId = some rts[j])
    (hself : hasSelfTail d.name body = true)
    (hd : Pg.decl? d.name = some d)
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok rts) (hr : rtyOf d.type = .ok rt)
    (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {vs : List IVal} {args : List RuntimeValue} {m : MemoryState}
    (hlen : vs.length = d.params.size) (hargs : args.length = d.params.size)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < rts.length),
      Rv R m rts[j] vs[j] args[j])
    (hinv : HeapInv m)
    (H : CfgHypD rcOn (divDeclCtx Pg d rts rt (some "loop") N) T call R Pg (some (d.name, rts)) rt
      { m with depth := m.depth + 1 })
    (hdiv : ∀ kf, callDecl Pg kf d.name vs = .timeout)
    (hsok : ∀ kf, SrcOK R Pg d.name kf (bindParams [] (declParams d) vs) body) :
    ∃ b0 more regs0, fn.blocks = b0 :: more ∧ bindArgs b0.args args = some regs0 ∧
      DivTail T call fn.blocks b0.ops.toList b0.term regs0 { m with depth := m.depth + 1 } := by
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
  let ctx : FnCtx := divDeclCtx Pg d rts rt (some "loop") N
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
  obtain ⟨hnL, newL, termL, moreL, hbL, hlL, -⟩ := SIMD rcOn ctx T call R Pg (some (d.name, rts)) rt
    m1 H Δ Γ body hC _ (by exact hobjL _) (by exact hjL _) [] _ _ _ _ h
  let len := ps.length
  let xs := (List.range' 0 len).map (nm "x")
  let ls := (List.range' (0 + len) len).map (nm "l")
  let entryB : MBlock := MBlock.mk "entry" params #[] (.br "loop" (xs.zip tys))
  let loopB : MBlock := MBlock.mk "loop" (ls.zip tys) (#[] ++ newL.toArray) termL
  have hbs : fs'.blocks.toList = entryB :: loopB :: moreL := by
    rw [hbL]
    simp only [Array.toList_append, Array.toList_push, List.nil_append,
      List.cons_append]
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
  have hloopOK : LoopOKD ctx fs'.blocks.toList := fun l hl => by
    cases hl
    exact ⟨loopB, hblk, by show (ls.zip tys).length = rts.length; simp [ls, tys, len, ps]⟩
  -- the loop header's tails do not return up to themselves
  have hX : ∀ o t r k, LoopTails R Pg ctx m1 fs'.blocks.toList o t r k →
      DivTailG T call fs'.blocks.toList (LoopTails R Pg ctx m1 fs'.blocks.toList) o t r k := by
    rintro o t regs'' m' ⟨l, b, hl, hb, rfl, rfl, regs, vs', rvs, hinv', hext', hrv, hcd, hsc, hbind⟩
    cases hl
    rw [hblk] at hb; cases hb
    obtain ⟨dd, body', hdd, hbd, -, heval⟩ := callDecl_divP hcd
    rw [hd] at hdd; cases hdd; rw [hbody] at hbd; cases hbd
    obtain ⟨-, newL', termL', moreL', hbL', -, hsem⟩ := SIMD rcOn ctx T call R Pg (some (d.name, rts))
      rt m1 H Δ Γ body hC _ (by exact hobjL _) (by exact hjL _) (bindParams [] (declParams d) vs')
      _ _ _ _ h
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
    refine hsem _ hres regs'' m' ⟨?_, ?_, hinv', hext', heval, fun kf => hsc d body kf hd hbody,
      fun _ _ _ _ _ _ hj => by simp at hj, hloopOK⟩
    · rw [fcEnv_bindParams_nil hfcv]
      have := varState_paramsT (R := R) (m := m') (regs := regs'') d.params.toList ls ps vs' rvs
        (by simp [ls, len, hpl]) (by simp [hpl]) (by rw [hrv.1, hlr]; simp [len, hpl]) (by rw [hlr]; simp [len, hpl])
        (fun j hj => by
          have hj' : j < rvs.length := by rw [hlr]; simpa [len, hpl] using hj
          have hjv : j < vs'.length := by rw [hrv.1]; exact hj'
          have hjt : j < ps.length := by rw [hpl]; simpa using hj
          refine ⟨nm "l" (0 + len + j), rvs[j], ps[j], ?_, by simp [hj'], by simp [hjt], ?_, vs'[j],
            by simp [hjv], hrv.2.2 j hjv hj' hjt⟩
          · simp only [ls, List.getElem?_map]
            rw [List.getElem?_range' (by simpa [len, hpl] using hj)]; simp
          · rw [hreg j (by simpa [len, hpl] using hj)]; simp [hj'])
        ∅ [] (by intro y v hy; simp [IEnv.find?] at hy)
      simpa [bindParams, declParams, ls, len, ps, foldVars] using this
    · refine namesBelow_foldVars _ _ (fun e he => ?_) (fun y s t hy => by simp at hy)
      have h1 := (List.of_mem_zip (List.of_mem_zip he).2).1
      simp only [List.mem_map, List.mem_range'] at h1
      obtain ⟨c, ⟨i, hi, hci⟩, hce⟩ := h1
      rw [← hce]; exact ⟨"l", c, by simp [DigitFree], by simp only at hi ⊢; omega, rfl⟩
  -- the entry block branches to the loop header with the arguments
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
  obtain ⟨r'', hr''⟩ := bindInto_some regs0 loopB.args args (by
    simp [loopB, ls, len, tys, ps, hpl, hargs])
  have hrv : RvListT R m1 ps vs args := ⟨by rw [hlen, hargs], by rw [hpl, hlen],
    fun j h1 h2 h3 => Rv_mono_ext hext1 (hrel j h1 h2 h3)⟩
  refine ⟨entryB, loopB :: moreL, regs0, hbs, hb0', ?_⟩
  refine DivTailG.accum hX (DivTailG.branch (execOps_nil _ _ _) rfl hxs hblk hr'' (.inr ?_))
  exact ⟨"loop", loopB, rfl, hblk, rfl, rfl, regs0, vs, args, hinv1, Extends.refl _, hrv, hdiv,
    fun dd body' j hdd hb => by rw [hd] at hdd; cases hdd; rw [hbody] at hb; cases hb; exact hsok j,
    hr''⟩

end PureVeir.Proof
