module

public import PureVeir.Proof.RCBorrowY
public import PureVeir.Proof.RCBorrowJoin
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Rules with borrowed variables under the frame of join points

The rules of `RCBorrowYRules1`–`3` (`sim_*_cntY`, borrowed variables `Yv` kept through `dec` and
calls) with the frame `Φ` on the block list of the owned-only join points (`CTripleJ`,
`PureVeir.Proof.RCJoin`): the proofs with the combinators of `CTriple` replaced by those of
`CTripleJ`, as the owned-only `sim_*_cntJ`.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle} {Φ : List MBlock → Prop}

theorem sim_inc_cntYJ {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {O V Yv : List FVarId} {Tx : List Nat}
    {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    {q : String} (hq : env.vars[x]? = some (q, .obj)) (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv) (hN : N ≤ B)
    (hm : (!cc && pp) = false) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTripleJ ctx T call Φ (genCode env k)
      (CntPreY R M U env ρ (List.replicate N x ++ O) V Yv Tx (B - N)) Q) :
    CTripleJ ctx T call Φ (genCode env (.inc x N cc pp k h)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  simp only [hm, Bool.false_eq_true, ite_false]
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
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
  refine CTripleJ.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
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
  · refine CTripleJ.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L, Bw, p, ⟨hnb, h1, h2, h3, -, hY⟩, hmem⟩
    refine ⟨⟨hnb.mono hle, List.replicate N p ++ L, Bw,
      forall₂_imp (forall₂_replicate_append h3 N h1) (fun _ _ h => h.mono hnb hag),
      forall₂_imp h2 (fun _ _ h => h.mono hnb hag), ?_⟩, hY.mono hnb hag⟩
    exact hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag

theorem sim_dec_cntYJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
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
    (ihk : CTripleJ ctx T call Φ (genCode env k) (CntPreY R M U env ρ O' V' Yv Tx (B + N)) Q) :
    CTripleJ ctx T call Φ (genCode env (.dec x N cc pp o k h))
      (CntPreY R M U env ρ (List.replicate N x ++ O') V Yv Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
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
  refine CTripleJ.bind (Q' := fun bs _ n regs m => n₀ ≤ n ∧ AgreeBelow n₀ regs₀ regs ∧ I N m)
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
  · refine CTripleJ.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L', p, ⟨hnb, h1, -, hY⟩, hmem⟩
    obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub h1 V' hV'
    rw [Nat.sub_self, List.replicate_zero, List.nil_append] at hmem
    exact ⟨⟨hnb.mono hle, CntInv.ofY (forall₂_imp h1 (fun _ _ h => h.mono hnb hag))
      (forall₂_imp hV'r (fun _ _ h => h.mono hnb hag)) hBw' (hY.mono hnb hag)
      (hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag)⟩, hY.mono hnb hag⟩

theorem sim_cases_cntYJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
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
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPreY R M U env ρ O V Yv Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTripleJ.conseq (objCases_specJ (fun c => genCode env c) cs q hw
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

theorem sim_perm_cntYJ {g : GenM Unit} {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt}
    {env : Compiler.Env} {ρ : IEnv} {O O' V Yv : List FVarId} {Tx : List Nat} {B : Nat}
    {Q : RuntimeValue → MemoryState → Prop} (hp : O.Perm O')
    (h : CTripleJ ctx T call Φ g (CntPreY R M U env ρ O' V Yv Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreY R M U env ρ O V Yv Tx B) Q :=
  CTripleJ.conseq h (fun _ _ _ _ h => h.perm hp) (fun _ _ h => h)

theorem sim_oproj_cntYJ {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (htag : ci.cidx < 245)
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w) (hacc : x ∈ O ∨ x ∈ V ∨ x ∈ Yv)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreY R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) O
        (d.fvarId :: V) Yv Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hacc' : x ∈ O ∨ x ∈ Yv ++ V := by
    rcases hacc with h | h | h
    · exact .inl h
    · exact .inr (List.mem_append_right _ h)
    · exact .inr (List.mem_append_left _ h)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state: `x` at a live counted object `g`, its field `i` is `g.ws[i]`
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ ∃ (g : CEnt) (hi : i < g.ws.length),
        regs r = some (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) ∧ g.ws[i] < 2 ^ 64 ∧
        ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) (Yv ++ V) Bw ∧
          CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
          CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
          (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i] ∧
          NamesBelow env n₀ ∧ YOK env regs₀ Yv Tx
    refine CTripleJ.bind (Q' := fun bs r n regs m => Qin r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩, hY⟩
      -- the address of `x`
      obtain ⟨p, hpref, hpx⟩ : ∃ p, (p ∈ L ++ Tx ∨ p ∈ Bw) ∧ VarAddr env regs x p := by
        rcases hacc' with hxa | hxa
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
        · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
      intro st hst
      rw [hq] at hst; cases hst
      obtain ⟨q', hq', hrq, hplt⟩ := hpx
      rw [hq] at hq'; cases hq'
      obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
      rw [hq] at hs'; cases hs'
      rw [hrq] at hr₀; cases hr₀
      have hP : (⟨UInt64.ofNat p⟩ : Pointer).address.toNat = p :=
        UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
      have hrel' : RObj R m₀ (.ctor ci objs sc) p := by
        have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat p⟩ : Pointer).address.toNat := hrel₀
        rwa [hP] at h0
      have hiobjs : i < objs.length := (List.getElem?_eq_some_iff.mp hw).1
      obtain ⟨hhdr, -, hlen, -, -⟩ : HeaderAt m₀ p ci.cidx ci.size ∧
          HeapHolds m₀ p (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
          RFields R m₀ objs (p + ctorObjOff 0) ∧ ScalarsAt R m₀ p ci sc := by
        rw [RObj_ctorN] at hrel'
        rcases hrel' with ⟨-, -, -, hos, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
        · rw [hos] at hiobjs; simp at hiobjs
        · exact ⟨h1, h2, h3, h4, h5⟩
      have heven : p % 2 = 0 := hhdr.2.2.2
      have hpG : p ∈ G.map CEnt.a := by
        have h1 : p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
          rcases hpref with h | h
          · exact .inr (List.mem_append_left _ h)
          · exact hBw p h
        rcases h1 with h | h
        · omega
        · rcases hcl p h with h' | h'
          · omega
          · exact h'
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
      have hgU := hch.sub g hg
      have hc := (hch.obj g hg).cObj_of_header hv hch.udisj hgU hhdr htag
      have hgl := hc.len_eq hv hch.udisj hgU hhdr
      have hi : i < g.ws.length := by rw [hgl, ← hlen]; exact hiobjs
      have hgs := hc.size
      have hglt := hc.lt
      have hlen256 := hc.len
      have hfld : PtrAt m (g.a + ctorObjOff i) g.ws[i] := by
        have h8 := hc.obj.scalarAt (b := g.a + 8 + 8 * i) (k := 8) (by omega) (by omega) (hc.fields i hi)
        unfold ctorObjOff
        rwa [show g.a + (8 + 8 * i) = g.a + 8 + 8 * i by omega]
      obtain ⟨P', hP', q'', hq'', hrw⟩ := field_of_rv hrel₀ hw
      cases hP'
      rw [hP] at hq''
      have hq''m := hv.ptrAt hq'' (hch.udisj.rcAvoid hgU (by unfold ctorObjOff; omega)
        (by unfold ctorObjOff; omega)) (by simpa using hfld.2.1)
      have heq := hq''m.unique hfld
      subst heq
      refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
      rw [gepPtr_eq (by rw [hP]; unfold ctorObjOff; omega), hP,
        llvmLoad_ptr_of_wordAt hfld (by unfold ctorObjOff; omega) hTp]
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, g, hi, ?_, ?_, m₀, D, G, L, Bw,
        hg, hO, hV, hv, hinv, hvs, hch, hcl, hb, hBw, hrw, hnb, hY⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
      · have := (hc.fields i hi).1; simpa using this
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, g, hi, hr, hwlt, m₀, D, G, L, Bw, hg, hO, hV, hv, hinv,
        hvs, hch, hcl, hb, hBw, hrw, hnb, hY⟩
      have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
      have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
        rcases List.mem_append.mp hz with hz | hz
        · exact hyY (h ▸ hz)
        · exact hyV (h ▸ hz)
      have hrel : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) := by
        change RObj R m₀ w (UInt64.ofNat g.ws[i]).toNat
        have e : (UInt64.ofNat g.ws[i]).toNat = g.ws[i] := UInt64.toNat_ofNat_of_lt (show g.ws[i] < 2 ^ 64 from hwlt)
        rw [e]; exact hrw
      have hinvC : CntInv R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
          O (d.fvarId :: (Yv ++ V)) Tx B regs m := by
        refine ⟨L, g.ws[i] :: Bw,
          listRel_imp_mem hO fun z hz p h => h.let (hyO' z hz) hnb hag,
          .cons ⟨r, by simp, hr, hwlt⟩
            (listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag),
          m₀, D, G, hv, hinv, ⟨varState_let hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hb,
          ?_⟩
        intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hi⟩))
        · exact hBw p hp
      exact ⟨⟨namesBelow_let hnb hle hold, hinvC.permV List.perm_middle.symm⟩, hY.let hyY hnb hag⟩

theorem sim_boxLet_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {kb : Nat} (hkb : kb < 2 ^ 63)
    (hne : ∀ i a h, d.value ≠ .ctor i a h) (hnf : ∀ f a h, d.value ≠ .fap f a h)
    (hgl : genLet env d.value .obj = boxConst kb)
    (hrel : ∀ m, Rv R m .obj v (.addr (.val (ptrAt (boxWord kb)))))
    (hty : rtyOf d.type = .ok .obj) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (d.fvarId :: O) V Yv Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hbl := boxWord_lt hkb
  have hodd : boxWord kb % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    exact absurd heq.1 (hnf _ _ _)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord kb)))) ∧ CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hgl]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩, hY⟩
      refine ⟨U, ⟨namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr (hrel m₀), hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩, hY.let hyY hnb hag⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord kb :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord kb :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

theorem sim_ctor0_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V Yv : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (hc : ci.cidx < 2 ^ 63)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ) (d.fvarId :: O) V
        Yv Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ O V Yv Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  have hbl := boxWord_lt hc
  have hodd : boxWord ci.cidx % 2 = 1 := by unfold boxWord; omega
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPreY R M U env ρ O V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord ci.cidx)))) ∧ CntPreY R M U env ρ O V Yv Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      have hc' : (args.size != ci.size) = false := by simp [hsz]
      simp only [hc', Bool.false_eq_true, ite_false, h0, ite_true]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · rw [hval]
      change CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k) _ Q
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, ⟨hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩, hY⟩
      have hrel : Rv R m₀ .obj (.ctor ci [] []) (.addr (.val (ptrAt (boxWord ci.cidx)))) := by
        show RObj R m₀ (.ctor ci [] []) (ptrAt (boxWord ci.cidx)).address.toNat
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
        rw [ptrAt_address hbl, RObj_ctorN]
        exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
      refine ⟨U, ⟨namesBelow_ctorEnv hnb hle hold, boxWord ci.cidx :: L, Bw,
        .cons ⟨r, by simp [ctorEnv], hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.ctorEnv (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.ctorEnv (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩, hY.ctorEnv hyY hnb hag⟩
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact .inl hodd
          · exact hcl q (List.mem_append_left _ hq)
        · exact hcl q (List.mem_append_right _ hq)
      · have : total G (boxWord ci.cidx :: (L ++ Tx)) = total G (L ++ Tx) + 1 := by
          simp only [total, List.length_cons]; omega
        change total G (boxWord ci.cidx :: (L ++ Tx)) + (B - 1) < 2 ^ 32
        rw [this]; omega
      · intro q hq
        rcases hBw q hq with h1 | h1
        · exact .inl h1
        · rcases List.mem_append.mp h1 with h2 | h2
          · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ h2))
          · exact .inr (List.mem_append_right _ h2)

theorem sim_ctor_cntYJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V Yv : List FVarId}
    {Tx : List Nat} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsz : xs.length = ci.size) (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size)
    (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hyY : d.fvarId ∉ Yv) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx
        (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k)))
      (CntPreY R M U env ρ (xs ++ O) V Yv Tx B) Q := by
  have hcb : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
  have hb : ctorBytes ci.size ci.usize ci.ssize < 2 ^ 64 := by omega
  have hne : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = false := by
    have : (ci.size == 0) = false := by simp; omega
    simp [this]
  have hasz : args.size = ci.size := by
    rw [← Array.length_toList, hargs, List.length_map, hsz]
  have hak : ∀ j (hj : j < args.size), ∃ hj' : j < xs.length, args[j] = .fvar xs[j] := by
    intro j hj
    have hj' : j < xs.length := by omega
    refine ⟨hj', ?_⟩
    rw [← Array.getElem_toList]
    simp [hargs]
  have hO : ∀ j (hj : j < args.size), ObjArg env args[j] := by
    intro j hj
    obtain ⟨hj', he⟩ := hak j hj
    rw [he]
    obtain ⟨q, hq⟩ := hxo _ (List.getElem_mem hj')
    intro s t hst; rw [hq] at hst; cases hst; rfl
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ Yv ++ V, z ≠ d.fvarId := fun z hz h => by
    rcases List.mem_append.mp hz with hz | hz
    · exact hyY (h ▸ hz)
    · exact hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPreY R M U env ρ (xs ++ O) V Yv Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) (Yv ++ V) Bw ∧ YOK env regs₀ Yv Tx ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
      VS R M env ρ regs₀ m₀ ∧ CHeap U m₁ G (Lxs ++ (L' ++ Tx)) ∧
      CClosed G (Lxs ++ (L' ++ Tx)) ∧ total G (Lxs ++ (L' ++ Tx)) + B < 2 ^ 32 ∧
      (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (Lxs ++ (L' ++ Tx)) ++ G.flatMap CEnt.ws)
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m => ∃ qs : List Pointer,
      (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
        ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      refine Triple.conseq (Triple.exists (ι := List Pointer)
        (P := fun qs n regs m => (n = n₀ ∧ regs = regs₀ ∧ m = m₁ ∧ ArgsRegs env n₀ regs₀ args qs) ∧ Fx qs)
        (Q := fun qs r n regs m => (n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧
          ∃ P, regs r = some (.addr (.val P)) ∧ PureVeir.Proof.allocCtor m₁ ci qs = .ok (m, P)) ∧ Fx qs)
        fun qs => Triple.frame _ (ctorOps_spec hcall hO hasz hb hne)) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, ⟨hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩, hY⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO, hV, hY, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
      · refine ⟨by simp [hasz, ← hlx, hsz], fun j hj hj' => ?_⟩
        obtain ⟨hjx, hja⟩ := hak j hj
        have hjl : j < Lxs.length := by omega
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx hjl
        exact ⟨xs[j], q, hja, hq, hnb _ _ _ hq, by simp [hrq]⟩
      · rwa [List.append_assoc] at hch
      · rwa [List.append_assoc] at hcl
      · rwa [List.append_assoc] at hbud
      · intro p hp; have := hBw p hp; rwa [List.append_assoc Lxs L' Tx] at this
    · rw [hval]
      change CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) (.inc d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) false true k rfl)) _ Q
      rw [genCode]
      refine CTripleJ.bind_var fun st hst => ?_
      have hst' : st = (r, .obj) := by simp [ctorEnv] at hst; exact hst.symm
      subst hst'
      simp only [Bool.not_false, Bool.and_self, ite_true]
      rw [if_pos (show (RTy.obj == RTy.obj) = true from rfl)]
      refine CTripleJ.bind (Q' := fun bs h n regs m => OkOrFail
          (execOp T call (.store h (.i 64) r) (regs, m))
          (fun s => CntPreYE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
            (d.fvarId :: O) V Yv Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreYE R M (ctorEnv env d.fvarId r ci)
          ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreYE R M (ctorEnv env d.fvarId r ci)
            ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Yv Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hY, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      have hne_rc : r ≠ nm "c" n := hold.ne digitFree_c (Nat.le_refl _)
      simp only [execOp, Regs.set_same, Regs.set_other _ _ hne_rc, hrP]
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hlen : (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length = ci.size := by
        rw [List.length_map, ← hlx, hsz]
      have hws : (ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P).ws = Lxs :=
        map_ptr_toNat Lxs hLlt
      obtain ⟨hobj, hlt, -, -, h64k, -, -, -, -, -⟩ := allocCtor_facts hal hlen (by omega) hsz256 hb hus hss
      have hlive : LiveHolds m P.address.toNat 8 :=
        ⟨_, by rw [hobj]; exact Array.mem_push_self, rfl, Nat.le_refl _, by simp; omega, by simp; omega⟩
      obtain ⟨m'', hst⟩ := llvmStore_i64_ok hlive (by omega)
        (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))
      have hP : P = ptrAt P.address.toNat := by show P = ⟨UInt64.ofNat P.address.toNat⟩; simp
      simp only [cInt, bitVec_ofInt_natCast]
      rw [hP, hst]
      simp only [Interp.bind_ok, Interp.pure_eq]
      refine OkOrFail.ok ?_
      dsimp only
      -- the counted heap with the new object
      obtain ⟨hN, hcobj, -, -⟩ := ctorInit_facts hal hlen htag hsz256 hus hss hst
      obtain ⟨hch', hcl', htot⟩ := CHeap.alloc hch hcl hN hws hcobj
      -- the view, with the heap limit of the memory
      let m₀s : MemoryState := { m₀ with heapLimit := m₁.heapLimit }
      have hvs' : CountViewD (U.map CEnt.a) D m₀s m₁ := ⟨hv.size, hv.objects, hv.globals, hv.bytes⟩
      have hexs : Extends m₀ m₀s := ⟨fun _ _ h _ => h, fun _ _ => rfl, fun _ _ h => h, rfl⟩
      have hinvs : HeapInv m₀s := hinv
      have hvss : VS R M env ρ regs₀ m₀s := hvs.mono hnb hexs (AgreeBelow.refl _ _)
      obtain ⟨m₀', hal₀, hv', -⟩ := allocCtor_view hvs' rfl hal hlen hb
      obtain ⟨-, -, -, -, -, hhdr₀, -, -, -, -⟩ := allocCtor_facts hal₀ hlen (by omega) hsz256 hb hus hss
      have hv'' := hv'.init (c := P.address.toNat) (by omega : ci.cidx < 256) hsz256 (by omega) hhdr₀ hst
      -- the new value on the view
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)).length),
          RObj R m₀s vs[j] (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer))[j].address.toNat := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        have hjl : j < Lxs.length := by simpa using h2
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, -⟩ := hgx j hjx hjl
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvss.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        simp only [List.getElem_map]
        exact hrel'
      obtain ⟨hext, hinv', hrv⟩ := alloc_ctor_spec (R := R) hinvs (by omega : ci.cidx < 256) hsz256 hb
        (by omega : vs.length = ci.size) hlen hrel hal₀ (ctorHasFields_of_pos hpos)
      have hag' : AgreeBelow n₀ regs₀ (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) :=
        hag.trans (AgreeBelow.set digitFree_c hle _)
      have hrP' : (regs.set (nm "c" n)
          (.int 64 (.val (BitVec.ofNat 64 (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)))))) r =
          some (.addr (.val P)) := by rw [Regs.set_other _ _ hne_rc]; exact hrP
      have hvsn : VS R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) _ m₀' :=
        ⟨varState_let (x := d.fvarId) hvss.1 hnb hext hag' hrP' hrv, hvss.2.1.trans hext, hvss.2.2⟩
      refine ⟨ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: U, ⟨namesBelow_ctorEnv hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp [ctorEnv], by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.ctorEnv (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.ctorEnv (hyV' z hz) hnb hag',
        m₀', _, ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: G, hv'', hinv', hvsn,
        hch', hcl', ?_, ?_⟩, YOK.ctorEnv3 hY hyY hnb hag'⟩
      · have htot' := htot
        change total _ (P.address.toNat :: (L' ++ Tx)) = _ at htot'
        change total _ (P.address.toNat :: (L' ++ Tx)) + (B - 1) < 2 ^ 32
        rw [htot']; omega
      · intro p hp
        rcases hBw p hp with h1 | h1
        · exact .inl h1
        · right
          have hgoal : p ∈ Lxs ∨ p ∈ L' ++ Tx ∨ p ∈ G.flatMap CEnt.ws := by
            rcases List.mem_append.mp h1 with h2 | h2
            · rcases List.mem_append.mp h2 with h3 | h3
              · exact .inl h3
              · exact .inr (.inl h3)
            · exact .inr (.inr h2)
          rcases hgoal with h2 | h2 | h2
          · exact List.mem_append_right _ (by rw [List.flatMap_cons, hws]; exact List.mem_append_left _ h2)
          · exact List.mem_append_left _ (List.mem_cons_of_mem _ h2)
          · exact List.mem_append_right _ (by rw [List.flatMap_cons]; exact List.mem_append_right _ h2)

/-- `sim_callB_cntYJ` with the continuation's triple only for the results of the call; for the other
    values the continuation's structure (`h0`). -/
theorem sim_callB_cntYJR {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' Yv : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hfl : fl.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hbor : ∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) (hyY : d.fvarId ∉ Yv)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Yv Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hyY' : ∀ z ∈ Yv, z ≠ d.fvarId := fun z hz h => hyY (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f' args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hloop] at heq; exact absurd heq.2.2 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
        CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B bs n r m)
      (Q := fun _ rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ NamesBelow env n₀ ∧
      ∃ (w : IVal) (p : Nat) (L' Bw : List Nat) (m₀ m₀' : MemoryState) (U' : List CEnt)
        (D' : List Nat) (G' : List CEnt),
        (∃ kn, callDecl Pg kn f vs = .ok w) ∧ IVal.FirstClass w ∧
        regs r = some (.addr (.val ⟨UInt64.ofNat p⟩)) ∧ p < 2 ^ 64 ∧
        ListRel (VarAddr env regs₀) O L' ∧ ListRel (VarAddr env regs₀) V' Bw ∧ (∀ q ∈ Bw, q ∈ L') ∧
        YOK env regs₀ Yv Tx ∧
        VS R M env ρ regs₀ m₀ ∧ Extends m₀ m₀' ∧
        CountViewD (U'.map CEnt.a) D' m₀' m ∧ HeapInv m₀' ∧ RObj R m₀' w p ∧
        CHeap U' m G' (p :: (L' ++ Tx)) ∧ CClosed G' (p :: (L' ++ Tx)) ∧
        total G' (p :: (L' ++ Tx)) + Bk < 2 ^ 32
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_det (sigOf_runT hprog hsig) ?_
      have hlen' : (ps.length != args.size) = false := by simp [hasz]
      simp only [hlen', Bool.false_eq_true, ite_false, coerce_self]
      rw [hargs]
      refine Triple.conseq (Triple.bind (Triple.frame
          (CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, ⟨hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch,
        hcl, hbud, hBw⟩, hY⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      -- the addresses of all arguments
      obtain ⟨As, hAs⟩ := listRel_of_exists xs fun x hx => by
        rcases mem_selT_or_selF fl xs (by omega) x hx with h | h
        · obtain ⟨p, -, hp⟩ := forall₂_mem hL (List.mem_append_left _ h); exact ⟨p, hp⟩
        · rcases hbor x h with h' | h'
          · obtain ⟨p, -, hp⟩ := forall₂_mem hL (List.mem_append_right _ h'); exact ⟨p, hp⟩
          · obtain ⟨p, hp, -⟩ := hY x h'; exact ⟨p, hp⟩
      obtain ⟨hlx, hgx⟩ := listRel_get hAs
      have hsT : selT fl As = Lxs := listRel_varAddr_unique (listRel_selT fl hAs) hLx
      have hsF : ∀ a ∈ selF fl As, a % 2 = 1 ∨ a ∈ L' ++ Tx := by
        intro a ha
        obtain ⟨x, hx, hxa⟩ := listRel_mem_right (listRel_selF fl hAs) ha
        rcases hbor x hx with h' | h'
        · obtain ⟨p, hp, hxp⟩ := forall₂_mem hLO h'
          rw [hxa.unique hxp]; exact .inr (List.mem_append_left _ hp)
        · obtain ⟨p, hxp, hin⟩ := hY x h'
          rw [hxa.unique hxp]
          rcases hin with hin | hin
          · exact .inl hin
          · exact .inr (List.mem_append_right _ hin)
      obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
      have hm := regs_mapM_addr hqs hAs
      simp only [execOp, hm]
      have hLlt : ∀ p ∈ As, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < As.length), RObj R m₀ vs[j] As[j] := by
        intro j h1 h2
        have hjx : j < xs.length := by omega
        obtain ⟨hf, hfc⟩ := hxvg j hjx h1
        obtain ⟨q, hq, hrq, hlt⟩ := hgx j hjx h2
        obtain ⟨s', t', rv, hs', hr', hrel'⟩ := hvs.1 _ _ hf hfc
        rw [hq] at hs'
        simp only [Option.some.injEq, Prod.mk.injEq] at hs'
        obtain ⟨rfl, rfl⟩ := hs'
        rw [hrq] at hr'
        simp only [Option.some.injEq] at hr'
        subst hr'
        have e : (UInt64.ofNat As[j]).toNat = As[j] := UInt64.toNat_ofNat_of_lt (show As[j] < 2 ^ 64 from hlt)
        have h0 : RObj R m₀ vs[j] (UInt64.ofNat As[j]).toNat := hrel'
        rwa [e] at h0
      refine (hspec.spec U G As (L' ++ Tx) vs Bk _ m₀ D hv hinv (hvs.2.2.ext hvs.2.1) (by omega) (by omega) hrel hLlt
        hsF
        (by rw [hsT]; rwa [List.append_assoc] at hch) (by rw [hsT]; rwa [List.append_assoc] at hcl)
        (by rw [hsT]; rw [List.append_assoc] at hbud; omega) hpre).bind
        fun res ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
        hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hY, hvs,
        hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, callDecl Pg kn f vs = .ok w})
        (Pi := fun X bs n regs m => CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Yv Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (h0 r) (fun X => CTripleJ.frameStatic _ (ihk r X.1 X.2.1 X.2.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hY, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      obtain ⟨Ya, hYa, hYin⟩ := hY.listRel
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc, hcd⟩, ⟨⟨U', ⟨namesBelow_let hnb hle hold, p :: L', Ya ++ Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_append (listRel_imp_mem hYa fun z hz q h => h.let (hyY' z hz) hnb hag)
          (listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag), m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩,
        hY.let hyY hnb hag⟩, hcd⟩, fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · rcases hYin q hq with h | h
        · exact .inl h
        · exact .inr (List.mem_append_left _ (List.mem_append_right _ h))
      · exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

theorem sim_callB_cntYJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' Yv : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy} {fl : List Bool}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    (hfl : fl.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecCB R Pg call f fl Bf Pre) (hpre : Pre vs)
    (hbor : ∀ x ∈ selF fl xs, x ∈ O ∨ x ∈ Yv) (hyY : d.fvarId ∉ Yv)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreYE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Yv Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPreY R M U env ρ (selT fl xs ++ O) V Yv Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) :=
  sim_callB_cntYJR hprog hloop hval hty hargs hxv hxo hsig hps hlen hfl hspec hpre hbor hyY hV' hyO hyV hB
    (fun r => CTripleJ.falsePre (ihk r (default : {w : IVal // IVal.FirstClass w}).1
      (default : {w : IVal // IVal.FirstClass w}).2) _) fun r w hw _ => ihk r w hw

theorem sim_ret_cntYJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv}
    {V Yv : List FVarId} {Tx : List Nat} {B : Nat} {x : FVarId} {q : String} {w : IVal}
    (hret : ctx.selfRet = .obj) (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some w)
    (hfc : IVal.FirstClass w) :
    CTripleJ ctx T call Φ (genCode env (.return x)) (CntPreY R M U env ρ [x] V Yv Tx B)
      (CntPost R M U Tx B w) :=
  CTripleJ.of_CTriple (sim_ret_cntY hret hq hx hfc)

end PureVeir.Proof
