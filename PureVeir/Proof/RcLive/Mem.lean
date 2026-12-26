module

public import PureVeir.Proof.RcLive.Dec
public import PureVeir.Proof.RCProgKnot
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The invariant of code over the counted heap without leaks

The text of `RCCode` (`CMem`, `CntInv`, `CntPre`, `CntPost`), of `RCCntDecl` (a declaration from the
simulation of its body) and of the specifications of callees (`CallSpecC`, `ApplySpecC`, `CloSpec1C`,
`CloSpecNC`), with `CHeap` the heap of `RcLive/Heap.lean`.
-/

@[expose] public section

namespace PureVeir.Proof.RcMain.Live

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} [LiveB]

/-- **The memory part of the invariant**: a view `m₀` of `m` with the counted headers of `U` and
    freed objects `D`, on which `P` (the persistent relation of the variables) holds; the counted
    heap with the references `Tk` held outside the heap; closedness; a budget `B` of increments;
    and the addresses `Bw` (of borrowed variables) are referenced. -/
def CMem (U : List CEnt) (P : MemoryState → Prop) (Tk Bw : List Nat) (B : Nat) (m : MemoryState) :
    Prop :=
  ∃ m₀ D G, CountViewD (U.map CEnt.a) D m₀ m ∧ HeapInv m₀ ∧ P m₀ ∧ CHeap U m G Tk ∧ CClosed G Tk ∧
    total G Tk + B < 2 ^ 32 ∧ ∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws

theorem CMem.imp {U : List CEnt} {P P' : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hP : ∀ m₀, P m₀ → P' m₀) : CMem U P' Tk Bw B m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4⟩ := h
  exact ⟨m₀, D, G, h1, h2, hP m₀ h3, h4⟩

theorem CMem.setBw {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (Bw' : List Nat) (hBw : ∀ p ∈ Bw', p ∈ Tk ∨ p ∈ Bw) :
    CMem U P Tk Bw' B m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, fun p hp => ?_⟩
  rcases hBw p hp with hp | hp
  · exact .inr (List.mem_append_left _ hp)
  · exact h7 p hp

/-- **One `pg_inc` under the memory invariant** on a referenced address. -/
theorem CMem.inc {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
      .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CMem U P (p :: Tk) Bw B m' := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  obtain ⟨m', hrun, hch', hfr⟩ := incCall_spec hT fi hinc hch hcl hpr (by omega) hlt
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨m', hrun, m₀, D', G, hv', hinv, hP, hch', fun q hq => ?_, ?_, fun q hq => ?_⟩
  · rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_cons.mp hq with rfl | hq
      · rcases hpr with h1 | h1
        · exact .inl h1
        · exact hcl q h1
      · exact hcl q (List.mem_append_left _ hq)
    · exact hcl q (List.mem_append_right _ hq)
  · simp only [total, List.length_cons] at hb ⊢; omega
  · rcases hBw q hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h1))
      · exact .inr (List.mem_append_right _ h1)

/-- **One `pg_dec` under the memory invariant**: the head reference is released (freeing at
    zero); the borrowed addresses are dropped. -/
theorem CMem.dec {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P (p :: Tk) Bw B m) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P Tk [] (B + 1) r.1) := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, -⟩ := h
  refine (decCall_spec hT8 hT hT16 hTp fi hdec hfree hch hlt).mono ?_
  rintro r ⟨hr, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨hr, m₀, D', G', hv', hinv, hP, hch', CClosed.after hcl hsub hch' hch.sub, ?_, fun q hq => by cases hq⟩
  have := sum_length_sublist hsub
  simp only [total, List.length_cons] at hb ⊢; omega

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

/-- The post-condition of code with λpure result `w`: the returned address `p` is related to `w`
    on a view extending the start view `M` and holds one reference; the other references are the
    callers' `Tx`; the budget `Bk` is left. -/
def CntPost (R : RtCtx) (M : MemoryState) (U : List CEnt) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ p, rv = .addr (.val ⟨UInt64.ofNat p⟩) ∧ p < 2 ^ 64 ∧
    CMem U (fun m₀ => Rv R m₀ .obj w rv ∧ Extends M m₀) (p :: Tx) [] Bk m

theorem CMem.budget {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B B' : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hB : B' ≤ B) : CMem U P Tk Bw B' m := by
  obtain ⟨m₀, D, G, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨m₀, D, G, h1, h2, h3, h4, h5, by omega, h7⟩

theorem CntPost.budget {R : RtCtx} {M : MemoryState} {U : List CEnt} {Tx : List Nat} {B B' : Nat}
    {w : IVal} {rv : RuntimeValue} {m : MemoryState} (h : CntPost R M U Tx B w rv m) (hB : B' ≤ B) :
    CntPost R M U Tx B' w rv m := by
  obtain ⟨p, h1, h2, h3⟩ := h
  exact ⟨p, h1, h2, h3.budget hB⟩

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

theorem CMem.perm {U : List CEnt} {P : MemoryState → Prop} {Tk Tk' Bw : List Nat} {B : Nat}
    {m : MemoryState} (h : CMem U P Tk Bw B m) (hp : Tk.Perm Tk') : CMem U P Tk' Bw B m := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hmem : ∀ p, p ∈ Tk' ++ G.flatMap CEnt.ws → p ∈ Tk ++ G.flatMap CEnt.ws := fun p hq => by
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ (hp.mem_iff.mpr hq)
    · exact List.mem_append_right _ hq
  refine ⟨m₀, D, G, hv, hinv, hP, hch.perm hp, fun p hq => hcl p (hmem p hq), ?_, fun p hq => ?_⟩
  · simp only [total] at hb ⊢; rw [← hp.length_eq]; exact hb
  · rcases hBw p hq with h1 | h1
    · exact .inl h1
    · rcases List.mem_append.mp h1 with h1 | h1
      · exact .inr (List.mem_append_left _ (hp.mem_iff.mp h1))
      · exact .inr (List.mem_append_right _ h1)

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

/-- The post-condition with the universe of counted objects existential. -/
def CntPostE (R : RtCtx) (M : MemoryState) (Tx : List Nat) (Bk : Nat) (w : IVal) :
    RuntimeValue → MemoryState → Prop :=
  fun rv m => ∃ U, CntPost R M U Tx Bk w rv m

/-- **A declaration under the counted heap from a simulation of its body**, against
    `runFuncCFG` of the function `compileDecl` emits (no self tail call): object parameters
    (distinct), each argument address holding one reference that the callee owns; the arguments
    related on a view `m₀` of `m` to the λpure arguments; the counted heap `CHeap U m G (as ++ Tx)`
    (`Tx`: the caller's other references), closed, with budget `B`; the compiled body satisfying
    the counted-heap triple from the parameters owned (`hC`). The function returns an address
    related to the λpure result on a view, holding one reference, with the counting invariant for
    the references `Tx`. -/
theorem compileDecl_cnt_of {N : Bool} {R : RtCtx} {Pg : IProg}
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms'))
    {U : List CEnt} {Tx : List Nat} {B Bk : Nat} {vs : List IVal}
    (hC : ∀ k (M : MemoryState), CTriple (declFnCtx Pg d tys N) T call
      (genCode { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ } body)
      (CntPreE R M { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams d) vs) (declParams d) [] Tx B)
      (fun rv m' => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        CntPostE R M Tx Bk w rv m'))
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx)) (hb : total G (as ++ Tx) + B < 2 ^ 32)
    (f : Nat) :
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
      refine CTriple.conseq (hC k m₀) ?_ (fun _ _ h => h)
      rintro bs n r m' ⟨hk, rfl, rfl, rfl⟩
      rw [hk]
      refine ⟨U, by simpa using hnb0, as, [], hO, .nil, m₀, D, G, hv.depth _, hinv, ?_,
        hch.frame (DFrame.depth [] m _) (by simp) (by simp), hcl, hb, fun _ h => by cases h⟩
      exact ⟨hvs0, Extends.refl _, hgl⟩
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

/-- **The specification of the callee `f` under the counted heap** (the hypothesis of the call
    rule), with its arity `n` and the budget `Bf vs` the callee needs on the λpure arguments `vs`
    (a function of the arguments, so that the budget of a recursive callee may grow with its input):
    on the addresses `as` (each holding one
    reference that the callee owns), related on a view `m₀` to the λpure arguments `vs`, with the
    counting invariant for `as ++ Tx` (`Tx`: the caller's references), closed, with budget `Bf vs + k`,
    the arguments satisfying the callee's precondition `Pre vs` (e.g. their constructors),
    the call returns, if it returns, an address `p` related to the λpure result `w` of `f` on a
    view `m₀'` that extends `m₀`, holding one reference, with the counting invariant for
    `p :: Tx`, closed, with budget `k`. -/
structure CallSpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (as Tx : List Nat) (vs : List IVal) (k : Nat) (m m₀ : MemoryState)
      (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (sym (mangle (nameStr f)))
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **The specification of `pg_apply_1` under the counted heap** (a named hypothesis on the
    oracle): the call consumes the references `c` (to a closure related to `vc`) and `x` (related
    to `vx`), and returns one reference to the result of the application. -/
structure ApplySpecC (R : RtCtx) (Pg : IProg) (call : CallOracle) (Bf : IVal → IVal → Nat)
    (Pre : IVal → IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (c x : Nat) (Tx : List Nat) (vc vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    RObj R m₀ vc c → RObj R m₀ vx x → c < 2 ^ 64 → x < 2 ^ 64 →
    CHeap U m G (c :: x :: Tx) → CClosed G (c :: x :: Tx) →
    total G (c :: x :: Tx) + (Bf vc vx + k) < 2 ^ 32 → Pre vc vx →
    OkOrFail (call (sym "pg_apply_1")
        #[.addr (.val ⟨UInt64.ofNat c⟩), .addr (.val ⟨UInt64.ofNat x⟩)] m)
      fun r => ∃ w, (∃ n, applyVal Pg n vc [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **`ApplySpecC` is monotone in the budget**. -/
theorem ApplySpecC.mono_budget {R : RtCtx} {Pg : IProg} {Bf Bf' : IVal → IVal → Nat}
    {Pre : IVal → IVal → Prop} (h : ApplySpecC R Pg call Bf Pre)
    (hle : ∀ vc vx, Bf vc vx ≤ Bf' vc vx) : ApplySpecC R Pg call Bf' Pre := by
  refine ⟨fun U G c x Tx vc vx k m m₀ D hv hinv hgl hrc hrx hc hx hch hcl hbud hpre => ?_⟩
  have hl := hle vc vx
  refine (h.spec U G c x Tx vc vx (k + (Bf' vc vx - Bf vc vx)) m m₀ D hv hinv hgl hrc hrx hc hx hch
    hcl (by omega) hpre).mono ?_
  rintro r ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩
  exact ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', by omega⟩

/-- **The specification of the code of the closures of `f` at its companion symbol** (a named
    hypothesis: the code `pg_apply_1` calls through the closure's code pointer), on an argument
    array of one word. -/
structure CloSpec1C (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (Bf : IVal → Nat)
    (Pre : IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (Ap : Pointer) (x : Nat) (Tx : List Nat) (vx : IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ →
    LiveHolds m Ap.address.toNat 8 →
    (∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + j)) = ⟨UInt8.ofNat (x / 2 ^ (8 * j)), 0⟩) →
    RObj R m₀ vx x → x < 2 ^ 64 → CHeap U m G (x :: Tx) → CClosed G (x :: Tx) →
    total G (x :: Tx) + (Bf vx + k) < 2 ^ 32 → Pre vx →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f [vx] = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

/-- **The specification of the code of the closures of `f` at its companion symbol, on an
    argument array of `n` words** (a named hypothesis; `CloSpec1C` is the case `n = 1` with one
    argument): the words `as`, references held outside the counted heap, realise `vs`. -/
structure CloSpecNC (R : RtCtx) (Pg : IProg) (call : CallOracle) (f : Name) (n : Nat)
    (Bf : List IVal → Nat) (Pre : List IVal → Prop) : Prop where
  spec : ∀ (U G : List CEnt) (Ap : Pointer) (as Tx : List Nat) (vs : List IVal) (k : Nat)
      (m m₀ : MemoryState) (D : List Nat),
    CountViewD (U.map CEnt.a) D m₀ m → HeapInv m₀ → GlobalsOK m₀ → vs.length = as.length →
    as.length = n → LiveHolds m Ap.address.toNat (8 * n) →
    (∀ i (hi : i < as.length), ∀ j < 8, m.byte (UInt64.ofNat (Ap.address.toNat + 8 * i + j)) =
      ⟨UInt8.ofNat (as[i] / 2 ^ (8 * j)), 0⟩) →
    (∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j]) →
    (∀ a ∈ as, a < 2 ^ 64) → CHeap U m G (as ++ Tx) → CClosed G (as ++ Tx) →
    total G (as ++ Tx) + (Bf vs + k) < 2 ^ 32 → Pre vs →
    OkOrFail (call (R.cloSym f) #[.addr (.val Ap)] m)
      fun r => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ IVal.FirstClass w ∧ ∃ p,
        r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ p < 2 ^ 64 ∧
        ∃ (U' : List CEnt) (m₀' : MemoryState) (D' : List Nat) (G' : List CEnt),
          CountViewD (U'.map CEnt.a) D' m₀' r.1 ∧ HeapInv m₀' ∧ Extends m₀ m₀' ∧ RObj R m₀' w p ∧
          CHeap U' r.1 G' (p :: Tx) ∧ CClosed G' (p :: Tx) ∧ total G' (p :: Tx) + k < 2 ^ 32

variable {Φ : List MBlock → Prop}

/-- A triple for every list of counted headers is one for some list. -/
theorem CTripleJ.liftU {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O V Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

end PureVeir.Proof.RcMain.Live
