module

public import PureVeir.Proof.RcBorrow.Held
public import PureVeir.Proof.RCBorrowCall
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The invariant of code with borrowed variables

The text of `RcLive/Mem.lean` with the relation of the variables of `Held.lean`; `CMem` and the
post-conditions are those of the leak-freedom development. New: `CntInv.access` (a borrowed variable can be read at any
time), the specification `CallSpecCB` of a callee whose borrowed arguments are held by the caller,
and the start of a function with borrowed parameters (`compileDecl_cnt_of`).
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live.Bor

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [LiveB] [BorB]

/-- Only the variables of the environment matter. -/
theorem VarState.congr {R : RtCtx} {m : MemoryState} {env env' : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (h : VarState R m env ρ regs) (he : env'.vars = env.vars) : VarState R m env' ρ regs :=
  ⟨fun x v hx hv => by rw [he]; exact h.old x v hx hv,
   fun y hy a ⟨q, h1, h2, h3⟩ => h.held y hy a ⟨q, by rw [← he]; exact h1, h2, h3⟩⟩

/-- **The invariant of code under the counted heap**: the owned variables `O` (one reference per
    occurrence) hold the addresses `L`, the accessible borrowed variables `V` the addresses `Bw`;
    the memory invariant with the references `L ++ Tx` (`Tx`: held by the callers) and budget
    `B`, the persistent relation of the variables on the view. -/
def CntInv (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Nat) (regs : Regs) (m : MemoryState) : Prop :=
  ∃ L Bw, ListRel (VarAddr env regs) O L ∧ ListRel (VarAddr env regs) V Bw ∧
    CMem U (VS R M env ρ regs) (L ++ Tx) Bw B m

/-- The pre-condition of code: the names of the environment are old, and the invariant. -/
def CntPre (R : RtCtx) (M : MemoryState) (U : List CEnt) (env : Compiler.Env) (ρ : IEnv)
    (O V : List FVarId) (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun _ n regs m => NamesBelow env n ∧ CntInv R M U env ρ O V Tx B regs m

theorem CntInv.mono {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {regs regs' : Regs} {m : MemoryState} {n : Nat}
    (h : CntInv R M U env ρ O V Tx B regs m) (hn : NamesBelow env n) (ha : AgreeBelow n regs regs') :
    CntInv R M U env ρ O V Tx B regs' m := by
  obtain ⟨L, Bw, h1, h2, h3⟩ := h
  exact ⟨L, Bw, forall₂_imp h1 fun _ _ h => h.mono hn ha, forall₂_imp h2 fun _ _ h => h.mono hn ha,
    h3.imp fun m₀ hv => hv.mono hn (Extends.refl _) ha⟩

/-- **The `return` rule under the counted heap**: the only owned variable `x` is returned with its
    reference. -/
theorem sim_ret_cnt {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {V : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {q : String} {w : IVal} (hret : ctx.selfRet = .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w) (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (CntPre R M U env ρ [x] V Tx B)
      (CntPost R M U Tx B w) := by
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
  refine CTriple.conseq (CTriple.ret q _ (CntPost R M U Tx B w)) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨-, L, Bw, hO, -, hmem⟩
  cases hO with
  | cons hr hnil =>
    cases hnil
    rename_i p
    obtain ⟨q', hq', hrq, hlt⟩ := hr
    rw [hq] at hq'; cases hq'
    refine ⟨_, hrq, p, rfl, hlt, ?_⟩
    obtain ⟨m₀, D, G, hv, hinv, hvs, hch, hcl, hb, -⟩ := hmem
    obtain ⟨s, t, rv, hs, hr, hrel⟩ := hvs.1 x w hx hfc
    rw [hq] at hs; cases hs
    rw [hrq] at hr; cases hr
    simp only [List.singleton_append] at hb
    exact ⟨m₀, D, G, hv, hinv, ⟨hrel, hvs.2.1⟩, hch, hcl, by omega, fun _ h => by cases h⟩

theorem CntInv.perm {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O O' V : List FVarId}
    {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState} (h : CntInv R M U env ρ O V Tx B regs m)
    (hp : O.Perm O') : CntInv R M U env ρ O' V Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  obtain ⟨L', hO', hL⟩ := listRel_perm hO hp
  exact ⟨L', Bw, hO', hV, hmem.perm (hL.append_right Tx)⟩

/-- The pre-condition with the universe of counted objects existential (an allocation adds to
    it). -/
def CntPreE (R : RtCtx) (M : MemoryState) (env : Compiler.Env) (ρ : IEnv) (O V : List FVarId)
    (Tx : List Nat) (B : Nat) : List MBlock → Nat → Regs → MemoryState → Prop :=
  fun bs n regs m => ∃ U, CntPre R M U env ρ O V Tx B bs n regs m

/-- **A borrowed variable can be read at any time**: its address is held by the caller, so it is a
    box or a reference of the current heap. -/
theorem CntInv.access {R : RtCtx} {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState}
    (hE : EntryOK M BorB.G0 BorB.T0) (hTx : ∀ a ∈ BorB.T0, a ∈ Tx)
    (h : CntInv R M U env ρ O V Tx B regs m) {y : FVarId} (hy : y ∈ BorB.Y) {q : String} {v : IVal}
    (hq : env.vars[y]? = some (q, .obj)) (hv : ρ.find? y = some v) (hfc : IVal.FirstClass v) :
    CntInv R M U env ρ O (y :: V) Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := h
  obtain ⟨a, hya⟩ := hvs.1.addr hq hv hfc
  have hcur := (hvs.1.held y hy a hya).current hE hvw hvs.2.1 hch hcl
    (fun b hb => List.mem_append_right _ (hTx b hb)) (fun _ h => h)
  refine ⟨L, a :: Bw, hO, .cons hya hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, fun p hp => ?_⟩
  rcases List.mem_cons.mp hp with rfl | hp
  · exact hcur.ref
  · exact hBw p hp

/-- **A declaration with borrowed parameters from a simulation of its body**: the text of
    `RcLive`'s `compileDecl_cnt_of`, where the parameters with flag `true` are owned, and the
    addresses of the others are held by the caller (`Held G Tx`). The variables `BorB.Y` that are
    parameters have flag `false`. -/
theorem compileDecl_cnt_of {N : Bool} {R : RtCtx} {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B Bk : Nat} {vs : List IVal} {fl : List Bool}
    (hC : ∀ k (M : MemoryState), EntryOK M BorB.G0 BorB.T0 → CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (selT fl (declParams d)) [] Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hbor : ∀ a ∈ selF fl as, Held G Tx a) (hG0 : BorB.G0 = G) (hT0 : BorB.T0 = Tx)
    (hY : ∀ y ∈ BorB.Y, y ∈ declParams d → y ∈ selF fl (declParams d))
    (hch : CHeap U m G (selT fl as ++ Tx)) (hcl : CClosed G (selT fl as ++ Tx))
    (hb : total G (selT fl as ++ Tx) + B < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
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
        CntPostE R m₀ Tx Bk w rv m') := by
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
      have hE : EntryOK m₀ BorB.G0 BorB.T0 := by
        rw [hG0, hT0]
        exact EntryOK.of_cHeap hv hch hcl fun a ha => List.mem_append_right _ ha
      refine CTriple.conseq (hC k m₀ hE) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, by simpa using hnb0, selT fl as, [], listRel_selT fl hO, .nil, m₀, D, G, hv.depth _,
        hinv, ?_, hch.frame (DFrame.depth [] m _) (by simp) (by simp), hcl, hb, fun _ h => by cases h⟩
      refine ⟨⟨hvs0, fun y hy a hya => ?_⟩, Extends.refl _, hgl⟩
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
    rw [hbk]; simp only [Array.toList_append, Array.toList_push, List.toList_toArray, List.nil_append,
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
  obtain ⟨w, hev, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl', hb', -⟩ := hs
  refine OkOrFail.ok ⟨w, hev, s.1, rfl, U', p, hp, hplt, m₀'.popFrame m.depth, D', G', hv'.popFrame _,
    heapInv_popFrame hinv' _, ⟨Rv_mono_ext (extends_popFrame _ _) hrw, hext.trans (extends_popFrame _ _)⟩,
    hch'.frame (DFrame.popFrame [] _ _) (by simp) (by simp), hcl', hb', fun _ h => by cases h⟩

/-- **The specification of the callee `f` with the parameter flags `fl`** (`true`: owned): as
    `PureVeir.Proof.CallSpecCB`, over the heap without leaks, and with a weaker premise on the
    borrowed arguments: each is held by the caller (`Held G Tx`: a box, a reference of the caller, or
    a field of an object that is held). This covers borrowed projections. -/
structure CallSpecCB (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (fl : List Bool)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = fl.length →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → (∀ a ∈ selF fl as, Held G Tx a) →
    CHeap U m G (selT fl as ++ Tx) → CClosed G (selT fl as ++ Tx) →
    total G (selT fl as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- With all parameters owned it is the specification of the leak-freedom development (used for closures). -/
theorem CallSpecCB.toC {R : RtCtx} {Pg : IProg} {f : Name} {n : Nat} {Bf : List IVal → Nat}
    {Pre : List IVal → Prop} (h : CallSpecCB R Pg call f (List.replicate n true) Bf Pre) :
    CallSpecC R Pg call f n Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  have hsel : selT (List.replicate n true) as = as := selT_replicate' hn
  refine h.spec U G as Tx vs k m m₀ D hv hinv hgl hvl (by simpa using hn) hrel has
    (by rw [selF_replicate]; intro a ha; cases ha) (by rw [hsel]; exact hch) (by rw [hsel]; exact hcl)
    (by rw [hsel]; exact hbud) hpre

variable {Φ : List MBlock → Prop}

/-- A triple for every list of counted headers is one for some list. -/
theorem CTripleJ.liftU {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O V Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

end PureVeir.Proof.RcMain.Live.Bor
