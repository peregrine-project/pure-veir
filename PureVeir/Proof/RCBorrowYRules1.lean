module

public import PureVeir.Proof.RCBorrowYDefs
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Rules with borrowed variables kept: `inc`, `dec`, `cases`, permutations, `return`

The owned-only rules of `PureVeir.Proof.RCCode` (`sim_inc_cnt`, `sim_dec_cnt`, `sim_cases_cnt`,
`CntInv.perm`, `sim_ret_cnt`) under the invariant `CntPreY` (`PureVeir.Proof.RCBorrowYDefs`): the
borrowed variables `Yv` are accessible, and `YOK` (each at an address that is a box or among the
callers' references `Tx`) is carried from the start registers to the continuation, whose
registers agree with them below the start counter. `sim_dec_cntY` keeps `Yv` accessible after the
decrements (`CntInv.ofY`): `Tx` is not touched by them.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-- **The `inc` rule with borrowed variables**: `sim_inc_cnt` under `CntPreY`; the variable may be
    owned, accessible or borrowed. -/
theorem sim_inc_cntY {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat}
    {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    {q : String} (hq : env.vars[x]? = some (q, .obj)) (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv) (hN : N ≤ B)
    (hm : (!cc && pp) = false) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k)
      (CntPreY R M U env ρ (List.replicate N x ++ O) V Yv Tx (B - N)) Q) :
    CTriple ctx T call (genCode env (.inc x N cc pp k h)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  simp only [hm, Bool.false_eq_true, ite_false]
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  -- the loop: `I j m`, the memory invariant after `j` calls, with the facts of the start state
  let I : Nat → MemoryState → Prop := fun j m => ∃ L Bw p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O L ∧
      ListRel (VarAddr env regs₀) (Yv ++ V) Bw ∧ VarAddr env regs₀ x p ∧ (p ∈ L ∨ p ∈ Bw) ∧
      YOK env regs₀ Yv Tx) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate j p ++ L ++ Tx) Bw (B - j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_inc") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L, Bw, p, ⟨hnb, h1, h2, ⟨q', hq', hr', hlt⟩, h4, hY⟩, hmem⟩
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show B - j = (B - (j + 1)) + 1 by omega] at hmem
    obtain ⟨m', hrun, hmem'⟩ := hmem.inc hT fi hinc (p := p) (by
      rcases h4 with h4 | h4
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ h4))
      · exact .inr h4) hlt
    rw [hrun]
    exact OkOrFail.ok ⟨⟨_, rfl⟩, L, Bw, p, ⟨hnb, h1, h2, ⟨q, hq, hrv, hlt⟩, h4, hY⟩, by
      rw [List.replicate_succ]; exact hmem'⟩
  refine CTriple.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_inc" q n₀ regs₀
      I (fun _ _ hI => by obtain ⟨_, _, _, ⟨hnb, -⟩, -⟩ := hI; exact hnb x q .obj hq)
      N hstep _ 0 (by rw [hlen]; omega)
    rw [hlen, Nat.zero_add] at hloop
    refine Triple.conseq hloop ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hO, hV, hmem⟩, hY⟩
    rcases hacc with hx | hx | hx
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hx
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inl hp, hY⟩,
        by simpa using hmem⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV (List.mem_append_right _ hx)
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inr hp, hY⟩,
        by simpa using hmem⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV (List.mem_append_left _ hx)
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inr hp, hY⟩,
        by simpa using hmem⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L, Bw, p, ⟨hnb, h1, h2, h3, -, hY⟩, hmem⟩
    refine ⟨⟨hnb.mono hle, List.replicate N p ++ L, Bw,
      forall₂_imp (forall₂_replicate_append h3 N h1) (fun _ _ h => h.mono hnb hag),
      forall₂_imp h2 (fun _ _ h => h.mono hnb hag), ?_⟩, hY.mono hnb hag⟩
    exact hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag

/-- **The `dec` rule with borrowed variables**: `sim_dec_cnt` under `CntPreY`; afterwards the
    accessible variables are the borrowed ones `Yv` (their addresses are boxes or among the
    callers' references, which the decrements do not release) and `V'` among the owned ones. -/
theorem sim_dec_cntY {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O' V V' Yv : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {o : Option Nat}
    {k : Code .impure} {h : Purity.impure = .impure} {q : String}
    (hq : env.vars[x]? = some (q, .obj)) (hV' : ∀ y ∈ V', y ∈ O')
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTriple ctx T call (genCode env k) (CntPreY R M U env ρ O' V' Yv Tx (B + N)) Q) :
    CTriple ctx T call (genCode env (.dec x N cc pp o k h))
      (CntPreY R M U env ρ (List.replicate N x ++ O') V Yv Tx B) Q := by
  rw [genCode]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTriple.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CntPreY R M U env ρ (List.replicate N x ++ O') V Yv Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let I : Nat → MemoryState → Prop := fun j m => ∃ L' p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O' L' ∧ (0 < N → VarAddr env regs₀ x p) ∧ YOK env regs₀ Yv Tx) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate (N - j) p ++ L' ++ Tx) [] (B + j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_dec") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L', p, ⟨hnb, h1, hpx, hY⟩, hmem⟩
    obtain ⟨q', hq', hr', hlt⟩ := hpx (by omega)
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show N - j = (N - (j + 1)) + 1 by omega, List.replicate_succ] at hmem
    exact (hmem.dec hT8 hT hT16 hTp fi hdec hfree hlt).mono fun r hr =>
      ⟨⟨_, hr.1⟩, L', p, ⟨hnb, h1, hpx, hY⟩, hr.2⟩
  refine CTriple.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
    (fun bs => ?_) fun _ => ?_
  · rw [Std.Legacy.Range.forIn_eq_forIn_range']
    have hlen : (List.range' [:N].start [:N].size [:N].step).length = N := by
      simp [Std.Legacy.Range.size]
    have hloop := Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_dec" q n₀ regs₀
      I (fun _ _ hI => by obtain ⟨_, _, ⟨hnb, -⟩, -⟩ := hI; exact hnb x q .obj hq)
      N hstep _ 0 (by rw [hlen]; omega)
    rw [hlen, Nat.zero_add] at hloop
    refine Triple.conseq hloop ?_ (fun _ _ _ _ h => h)
    rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hO, hV, hmem⟩, hY⟩
    obtain ⟨p, L', rfl, hO', hpx⟩ := listRel_replicate_split N hO
    exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L', p, ⟨hnb, hO', hpx, hY⟩, by
      simpa using hmem.setBw [] (fun _ h => by cases h)⟩
  · refine CTriple.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L', p, ⟨hnb, h1, -, hY⟩, hmem⟩
    obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub h1 V' hV'
    rw [Nat.sub_self, List.replicate_zero, List.nil_append] at hmem
    exact ⟨⟨hnb.mono hle, CntInv.ofY (forall₂_imp h1 (fun _ _ h => h.mono hnb hag))
      (forall₂_imp hV'r (fun _ _ h => h.mono hnb hag)) hBw' (hY.mono hnb hag)
      (hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag)⟩, hY.mono hnb hag⟩

/-- **The `cases` rule with borrowed variables**: `sim_cases_cnt` under `CntPreY`; the discriminant
    may be owned, accessible or borrowed. -/
theorem sim_cases_cntY {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat}
    {B : Nat} {cs : Cases .impure} {q : String} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀)
    (hacc : cs.discr ∈ O ∨ cs.discr ∈ V ∨ cs.discr ∈ Yv)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTriple ctx T call (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTriple ctx T call (genCode env (.cases cs)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  rw [genCode_cases]
  refine CTriple.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTriple.conseq (objCases_spec (fun c => genCode env c) cs q hw
    (fun code bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hpre, hY⟩
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV (List.mem_append_right _ hxa); exact ⟨p, .inr hp, hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV (List.mem_append_left _ hxa); exact ⟨p, .inr hp, hr⟩
  obtain ⟨q', hq', hrq, halt'⟩ := hpx
  rw [hq] at hq'; cases hq'
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  rw [hrq] at hr; cases hr
  have hP : (⟨UInt64.ofNat a⟩ : Pointer).address.toNat = a :=
    UInt64.toNat_ofNat_of_lt (show a < 2 ^ 64 from halt')
  have htag₀ := tagAt_of_rv hinv hrel
  rw [hP] at htag₀
  have htag : TagAt m a ci.cidx := by
    rcases htag₀ with h | ⟨h2, h0, hs⟩
    · exact .inl h
    · have haG : a ∈ G.map CEnt.a := by
        have h1 : a % 2 = 1 ∨ a ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw a h
        rcases h1 with h | h
        · omega
        · rcases hcl a h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp haG
      have hc := hch.obj g hg
      have hgs := hc.size
      obtain ⟨o, hoi, hl, hf, hob, hos, holt⟩ := hc.obj
      refine .inr ⟨h2, h0, hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) (by omega))
        ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩⟩
  refine ⟨⟨UInt64.ofNat a⟩, hrq, hnb _ _ _ hq, ci.cidx, by rw [hP]; exact htag, code₀, halt,
    fun n' regs' hn' hag => ⟨⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, hY.mono hnb hag⟩, rfl⟩⟩

/-- `CntPreY` up to a permutation of the owned variables. -/
theorem CntPreY.perm {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O O' V Yv : List FVarId} {Tx : List Nat} {B : Nat} {bs : List MBlock} {n : Nat} {regs : Regs}
    {m : MemoryState} (h : CntPreY R M U env ρ O V Yv Tx B bs n regs m) (hp : O.Perm O') :
    CntPreY R M U env ρ O' V Yv Tx B bs n regs m :=
  ⟨⟨h.1.1, h.1.2.perm hp⟩, h.2⟩

/-- **Permutations of the owned variables** under `CntPreY`. -/
theorem sim_perm_cntY {g : GenM Unit} {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O O' V Yv : List FVarId} {Tx : List Nat} {B : Nat}
    {Q : RuntimeValue → MemoryState → Prop} (hp : O.Perm O')
    (h : CTriple ctx T call g (CntPreY R M U env ρ O' V Yv Tx B) Q) :
    CTriple ctx T call g (CntPreY R M U env ρ O V Yv Tx B) Q :=
  CTriple.conseq h (fun _ _ _ _ h => h.perm hp) (fun _ _ h => h)

/-- **The `return` rule with borrowed variables**: `sim_ret_cnt` with the accessible variables
    `Yv ++ V`. -/
theorem sim_ret_cntY {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {V Yv : List FVarId} {Tx : List Nat} {B : Nat} {x : FVarId} {q : String} {w : IVal}
    (hret : ctx.selfRet = .obj) (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w)
    (hfc : IVal.FirstClass w) :
    CTriple ctx T call (genCode env (.return x)) (CntPreY R M U env ρ [x] V Yv Tx B)
      (CntPost R M U Tx B w) :=
  CTriple.conseq (sim_ret_cnt (V := Yv ++ V) hret hq hx hfc) (fun _ _ _ _ h => h.1) (fun _ _ h => h)

end PureVeir.Proof
