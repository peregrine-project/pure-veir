module

public import PureVeir.Proof.RcFrontRT.Mem
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The invariant of code with tokens and number objects, for runs that return

The text of `RcFrontR/Inv.lean` with budgets of references and bytes. The relation `VS` of the variables is that of `RcFrontR`.
-/

@[expose] public section

namespace PureVeir.Proof.RcRet.Tok

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF
open PureVeir.Proof.RcMain.Free

attribute [local instance] rankAny

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [NumM] [LiveB] [LimB] [BorB]

/-- **The invariant of code under the counted heap** (`RcFrontR`'s `CntInv`), with a budget of references and bytes. -/
def CntInv (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Bud) (regs : Regs) (m : MemoryState) :
    Prop :=
  ∃ L Bw, ListRel (VarAddr env regs) O L ∧ ListRel (VarAddr env regs) V Bw ∧
    CMem U (VS R M O V W env ρ regs) (L ++ Tx) Bw B m

/-- The pre-condition of code: the names of the environment are old, and the invariant. -/
def CntPre (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (W : List (FVarId × Nat)) (Tx : List Nat) (B : Bud) :
    List MBlock → Nat → Regs → MemoryState → Prop :=
  fun _ n regs m => NamesBelow env n ∧ CntInv R M U env ρ O V W Tx B regs m

/-- The pre-condition with the universe of counted objects existential. -/
def CntPreE (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId)
    (W : List (FVarId × Nat)) (Tx : List Nat) (B : Bud) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ∃ U, CntPre R M U env ρ O V W Tx B bs n regs m

section
variable {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId}
  {W W' : List (FVarId × Nat)} {Tx : List Nat} {B : Bud} {regs regs' : Regs} {m : MemoryState} {n : Nat}

theorem CntInv.mono (h : CntInv R M U env ρ O V W Tx B regs m) (hn : NamesBelow env n)
    (ha : AgreeBelow n regs regs') : CntInv R M U env ρ O V W Tx B regs' m := by
  obtain ⟨L, Bw, h1, h2, h3⟩ := h
  exact ⟨L, Bw, forall₂_imp h1 fun _ _ h => h.mono hn ha, forall₂_imp h2 fun _ _ h => h.mono hn ha,
    h3.imp fun _ _ _ hv => hv.setRegs hn ha⟩

theorem CntInv.perm (h : CntInv R M U env ρ O V W Tx B regs m) (hp : O.Perm O') :
    CntInv R M U env ρ O' V W Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  obtain ⟨L', hO', hL⟩ := listRel_perm hO hp
  exact ⟨L', Bw, hO', hV, (hmem.perm (hL.append_right Tx)).imp fun _ _ _ hv =>
    hv.sub fun x hx => hx.imp hp.mem_iff.mpr id⟩

omit [NoKinds R] in
/-- The order of the token variables does not matter. -/
theorem CntInv.permW (h : CntInv R M U env ρ O V W Tx B regs m) (hp : W.Perm W') :
    CntInv R M U env ρ O V W' Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  refine ⟨L, Bw, hO, hV, hmem.imp fun K G m₀ ⟨h1, h2, h3, ks, h4, h5⟩ => ?_⟩
  obtain ⟨ks', h4', hks⟩ := listRel_perm h4 hp
  exact ⟨h1, h2, h3, ks', h4', h5.trans ((hks.filterMap id).append_right _)⟩

/-- **A borrowed variable can be read at any time.** -/
theorem CntInv.access (hTx : ∀ a ∈ BorB.T0, a ∈ Tx) (h : CntInv R M U env ρ O V W Tx B regs m)
    {y : FVarId} (hy : y ∈ BorB.Y) {q : String} {v : IVal}
    (hq : env.vars[y]? = some (q, .obj)) (hv : ρ.find? y = some v) (hfc : IVal.FirstClass v) :
    CntInv R M U env ρ O (y :: V) W Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, m₀, D, G, K, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := h
  obtain ⟨a, hya⟩ := hvs.1.addr (.inr (.inl hy)) hq hv hfc
  have hcur := hvs.heldY (T := L ++ Tx) (fun b hb => List.mem_append_right _ (hTx b hb)) hy hya
  refine ⟨L, a :: Bw, hO, .cons hya hV, m₀, D, G, K, hvw, hinv, ⟨⟨fun x v hacc => ?_, hvs.1.held⟩, hvs.2⟩,
    hch, hcl, hb, fun p hp => ?_⟩
  · refine hvs.1.old x v ?_
    rcases hacc with h | h | h
    · rcases List.mem_append.mp h with h | h
      · exact .inl (List.mem_append_left _ h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inr (.inl hy)
        · exact .inl (List.mem_append_right _ h)
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rcases List.mem_cons.mp hp with rfl | hp
    · exact hcur.ref
    · exact hBw p hp
end

/-- **The `return` rule under the counted heap**: no token variable is left. -/
theorem sim_ret_cnt {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {V : List FVarId}
    {Tx : List Nat} {B : Bud} {x : FVarId} {q : String} {w : IVal} (hret : ctx.selfRet = .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (CntPre R M U env ρ [x] V [] Tx B)
      (CntPost R BorB.K0 BorB.G0 BorB.T0 M U Tx B w) := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨v, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = v ∧ RTy.obj = t := by simpa using hst
  refine CTriple.bind_read ?_
  have hco : ∀ t' : RTy, coerce q t' t' = (pure q : GenM String) := by
    intro t'; cases t' <;> simp [coerce]
  rw [hret]
  simp only [hco, pure_bind]
  refine CTriple.conseq (CTriple.ret q _ (CntPost R BorB.K0 BorB.G0 BorB.T0 M U Tx B w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨-, L, Bw, hO, -, hmem⟩
  cases hO with
  | cons hr hnil =>
    cases hnil
    rename_i p
    obtain ⟨q', hq', hrq, hlt⟩ := hr
    rw [hq] at hq'; cases hq'
    refine ⟨_, hrq, p, rfl, hlt, ?_⟩
    obtain ⟨m₀, D, G, K, hv, hinv, hvs, hch, hcl, hb, -⟩ := hmem
    obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs.1 x w (.inl (by simp)) hx hfc
    rw [hq] at hs; cases hs
    rw [hrq] at hr; cases hr
    simp only [List.singleton_append] at hb
    exact ⟨m₀, D, G, BorB.K0, hv, hinv, ⟨hrel, hvs.2.1, rfl⟩, hch.permK hvs.2.2.2.nil, hcl, hb,
      fun _ h => by cases h⟩

/-- **A declaration with borrowed parameters from a simulation of its body.** -/
theorem compileDecl_cnt_of {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {K U : List CEnt} {Tx : List Nat} {B Bk : Bud} {vs : List IVal} {fl : List Bool}
    (hC : ∀ k (M : MemoryState), EntryOK BorB.G0 BorB.T0 → CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] [] Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, Held G Tx a) (hG0 : BorB.G0 = G) (hT0 : BorB.T0 = Tx) (hK0 : BorB.K0 = K)
    (hY : ∀ y ∈ BorB.Y, y ∈ declParams d → y ∈ selF fl (declParams d))
    (hch : CHeap K U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    (hb : Fits G (selT fl as ++ Tx) B m) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R K G Tx m₀ Tx Bk w rv r.1 := by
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
  let ctx : FnCtx := { prog := Pg, self := d.name, selfParams := ps, selfRet := RTy.obj, loop := none, applyN := N }
  let args : List RuntimeValue := as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)
  let m1 : MemoryState := { m with depth := m.depth + 1 }
  have hargs : args.length = d.params.size := by simp [args, hlenA]
  have hrelv : ∀ j (h1 : j < vs.length) (h2 : j < args.length) (h3 : j < tys.length),
      Rv R m₀ tys[j] vs[j] args[j] := by
    intro j h1 h2 h3
    rw [hobj _ (List.getElem_mem h3)]
    have h2' : j < as.length := by simpa [args] using h2
    have ha : args[j] = .addr (.val ⟨UInt64.ofNat as[j]⟩) := by simp [args]
    rw [ha]
    change RObj R m₀ vs[j] (UInt64.ofNat as[j]).toNat
    have e : (UInt64.ofNat as[j]).toNat = as[j] :=
      UInt64.toNat_ofNat_of_lt (show as[j] < 2 ^ 64 from has _ (List.getElem_mem h2'))
    rw [e]; exact hrel j h1 h2'
  obtain ⟨regs0, hb0, hvs0, hnb0, hfc0⟩ := params_setupT (m := m₀) (tys := tys) hlen hargs htl
    hrelv 0
  obtain ⟨regs0', hb0', hr0⟩ := bindArgs_names d.params.size 0 (tys.map RTy.mty) args (by simp [htl])
    hargs
  rw [hb0] at hb0'
  cases hb0'
  have hO := varAddr_params (regs := regs0) htl hobj hnd hlenA has hr0
  -- the generator as a `CTriple`
  have hCT : CTriple ctx T call ((ps.mapM fun _ => PureVeir.Compiler.fresh "x") >>= fun names =>
      genCode { vars := foldVars (d.params.toList.zip (names.zip ps)) ∅ } body)
      (fun _ n r m' => n = 0 ∧ r = regs0 ∧ m' = m1)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R BorB.K0 BorB.G0 BorB.T0 m₀ Tx Bk w rv m') := by
    refine CTriple.bindS (S := fun names => ∃ k, names = (List.range' k d.params.size).map (nm "x"))
      (Q' := fun _ names n r m' => names = (List.range' 0 d.params.size).map (nm "x") ∧
        n = d.params.size ∧ r = regs0 ∧ m' = m1)
      (fun fs ms a fs' ms' h => by
        rw [mapM_fresh_run (ctx := ctx) "x" ps fs ms] at h
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        exact ⟨fs.next, by rw [← h.1.1, show ps.length = d.params.size from htl]⟩)
      (fun bs => Triple.conseq (Triple.freshList ps _) ?_ (fun _ _ _ _ h => h)) fun names hS => ?_
    · rintro n r m' ⟨rfl, rfl, rfl⟩; simp [ps, htl]
    · obtain ⟨k, rfl⟩ := hS
      have hE : EntryOK BorB.G0 BorB.T0 := by
        rw [hG0, hT0]
        exact ⟨_, hcl, fun a ha => List.mem_append_right _ ha⟩
      refine CTriple.conseq (hC k m₀ hE) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, by simpa using hnb0, selT fl as, [], listRel_selT fl hO, .nil, m₀, D, G, K, hv.depth _,
        hinv, ?_, hch.frame (DFrame.depth [] m _).base (by simp) (by simp), hcl,
        hb.frame (DFrame.depth [] m _) (Nat.le_succ_of_le hb.arena.depth), fun _ h => by cases h⟩
      refine ⟨⟨fun x v _ => hvs0 x v, fun y hy a hya => ?_⟩, by rw [hG0, hT0]; exact Keep.refl _ _ _, hgl,
        [], .nil, by rw [hK0]; simp⟩
      have hyp : y ∈ declParams d := by
        obtain ⟨q, hq, -⟩ := hya
        by_cases hyp : y ∈ declParams d
        · exact hyp
        · rw [foldVars_get_not _ _ _ fun hm => hyp ?_] at hq
          · simp at hq
          · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
            exact List.mem_map.mpr ⟨e.1, (List.of_mem_zip he).1, rfl⟩
      obtain ⟨a', ha', hya'⟩ := forall₂_mem (listRel_selF fl hO) (hY y hy hyp)
      rw [hya.unique hya', hG0, hT0]
      exact hbor a' ha'
  obtain ⟨-, new, term, more, hbk, hl, hs⟩ := hCT _ _ _ _ hv0
  let params : List MArg := (List.map (fun k => toString "x" ++ toString k) (List.range ps.length)).zip (List.map RTy.mty ps)
  have hbs : fs'.blocks.toList = closeBlock (FnState.mk 0 #[] "entry" params #[]) new term :: more := by
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.nil_append,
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
  have hb0'' : bindArgs params (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) =
      some regs0 := by rw [hparams]; exact hb0
  simp only [runFuncCFG]
  rw [hbs] at hs0 ⊢
  simp only [closeBlock, hb0''] at hs0 ⊢
  simp only [Array.toList_append, List.toList_toArray, List.nil_append, Array.toList_empty] at hs0 ⊢
  refine hs0.bind fun s hs => ?_
  rw [hG0, hT0, hK0] at hs
  obtain ⟨w, hev, U', p, hp, hplt, m₀', D', G', K', hv', hinv', ⟨hrw, hext, rfl⟩, hch', hcl', hb', -⟩ := hs
  refine OkOrFail.ok ⟨w, hev, s.1, rfl, U', p, hp, hplt, m₀'.popFrame m.depth, D', G', K', hv'.popFrame _,
    heapInv_popFrame hinv' _, ⟨Rv_mono_ext (extends_popFrame _ _) hrw,
      hext.ext hv' (fun e he => ⟨_, hch'.obj e he⟩) (extends_popFrame _ _), rfl⟩,
    hch'.frame (DFrame.popFrame [] _ _).base (by simp) (by simp), hcl',
    hb'.frame (DFrame.popFrame [] _ _) hb.arena.depth, fun _ h => by cases h⟩

variable {Φ : List MBlock → Prop}

/-- A triple for every list of counted headers is one for some list. -/
theorem CTripleJ.liftU {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {W : List (FVarId × Nat)} {Tx : List Nat} {B : Bud}
    {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O V W Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V W Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V W Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

end PureVeir.Proof.RcRet.Tok
