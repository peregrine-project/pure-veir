module

public import PureVeir.Proof.RCPassFrag
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# Join points under the counted heap: the rules

A `jmp` branches to the block of its join point, which the generator emits after the code that
jumps. A triple for code that contains a `jmp` therefore holds only for the block lists `bs` in
which that block behaves as the join point's body: its precondition depends on `bs`.

* `CTripleJ ctx T call Φ g P Q`: `CTriple` with the frame `Φ bs` on the block list in the
  precondition, and its combinators (`bind`, `bind_var`, `bind_read`, `conseq`, `of_forall`,
  `frameStatic`, `objCases_specJ`) with the interfaces of those of `CTriple`;
* the rules of the counted simulation under the frame (`sim_inc_cntJ`, `sim_dec_cntJ`,
  `sim_oproj_cntJ`, `sim_cases_cntJ`, `sim_ctor_cntJ`, `sim_ctor0_cntJ`, `sim_boxLet_cntJ`,
  `sim_call_cntJ`): the earlier proofs with the combinators replaced.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## Triples with a frame on the block list -/

/-- A `CTriple` whose precondition holds only for block lists with `Φ`. -/
abbrev CTripleJ (ctx : FnCtx) (T : MTy → TypeAttr) (call : CallOracle) (Φ : List MBlock → Prop)
    (g : GenM Unit) (P : List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop) : Prop :=
  CTriple ctx T call g (fun bs n r m => Φ bs ∧ P bs n r m) Q

variable {Φ : List MBlock → Prop}

theorem CTripleJ.of_CTriple {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (h : CTriple ctx T call g P Q) :
    CTripleJ ctx T call Φ g P Q :=
  CTriple.conseq h (fun _ _ _ _ h => h.2) (fun _ _ h => h)

theorem CTripleJ.conseq {g : GenM Unit} {P P' : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q Q' : RuntimeValue → MemoryState → Prop} (h : CTripleJ ctx T call Φ g P Q)
    (hP : ∀ bs n r m, P' bs n r m → P bs n r m) (hQ : ∀ rv m, Q rv m → Q' rv m) :
    CTripleJ ctx T call Φ g P' Q' :=
  CTriple.conseq h (fun bs n r m h => ⟨h.1, hP bs n r m h.2⟩) hQ

theorem CTripleJ.of_forall {ι : Type} [Inhabited ι] {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Pi : ι → List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : ι → RuntimeValue → MemoryState → Prop} {Q' : RuntimeValue → MemoryState → Prop}
    (h : ∀ i, CTripleJ ctx T call Φ g (Pi i) (Q i))
    (hP : ∀ bs n r m, P bs n r m → ∃ i, Pi i bs n r m ∧ ∀ rv m', Q i rv m' → Q' rv m') :
    CTripleJ ctx T call Φ g P Q' :=
  CTriple.of_forall (Pi := fun i bs n r m => Φ bs ∧ Pi i bs n r m) h fun bs n r m h => by
    obtain ⟨i, hi, hq⟩ := hP bs n r m h.2
    exact ⟨i, ⟨h.1, hi⟩, hq⟩

theorem CTripleJ.bind {α : Type} {g : GenM α} {k : α → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q' : List MBlock → α → Nat → Regs → MemoryState → Prop}
    {R : RuntimeValue → MemoryState → Prop}
    (hg : ∀ bs, Triple ctx T call g (P bs) (Q' bs))
    (hk : ∀ a, CTripleJ ctx T call Φ (k a) (fun bs => Q' bs a) R) :
    CTripleJ ctx T call Φ (g >>= k) P R :=
  CTriple.bind (Q' := fun bs a n r m => Φ bs ∧ Q' bs a n r m)
    (fun bs => Triple.conseq (Triple.frame (Φ bs) (hg bs)) (fun _ _ _ h => ⟨h.2, h.1⟩)
      (fun _ _ _ _ h => ⟨h.2, h.1⟩)) hk

theorem CTripleJ.bind_var {env : Compiler.Env} {x : FVarId} {f : String × RTy → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ st, env.vars[x]? = some st → CTripleJ ctx T call Φ (f st) P Q) :
    CTripleJ ctx T call Φ (env.var x >>= f) P Q :=
  CTriple.bind_var h

theorem CTripleJ.bind_read {f : FnCtx → GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop} {Q : RuntimeValue → MemoryState → Prop}
    (h : CTripleJ ctx T call Φ (f ctx) P Q) :
    CTripleJ ctx T call Φ ((MonadReader.read : GenM FnCtx) >>= f) P Q :=
  CTriple.bind_read h

theorem CTripleJ.frameStatic {g : GenM Unit} {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : RuntimeValue → MemoryState → Prop} (φ : Prop) (h : CTripleJ ctx T call Φ g P Q) :
    CTripleJ ctx T call Φ g (fun bs n r m => P bs n r m ∧ φ) (fun rv m => Q rv m ∧ φ) :=
  CTriple.conseq (CTriple.frameStatic φ h) (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩) (fun _ _ h => h)

theorem objCases_specJ (gen : Code .impure → GenM Unit) (cs : Cases .impure) (p : String)
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (Pc : Code .impure → List MBlock → Nat → Regs → MemoryState → Prop)
    (Q : RuntimeValue → MemoryState → Prop)
    (hgen : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (gen cs.alts[j].getCode) (Pc cs.alts[j].getCode) Q)
    {sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg⟩) :
    CTripleJ ctx T call Φ (objTag p >>= fun tg => casesTail gen cs tg 64)
      (fun bs n regs m => ∃ P, regs p = some (.addr (.val P)) ∧ OldName n p ∧ ∃ k,
        TagAt m P.address.toNat k ∧ ∃ code, altForTag cs.alts.toList k = some code ∧
        ∀ n' regs', n ≤ n' → AgreeBelow n regs regs' → Pc code bs n' regs' m) Q :=
  CTriple.conseq (objCases_spec gen cs p hw (fun code bs n r m => Φ bs ∧ Pc code bs n r m) Q hgen hT8)
    (fun bs n r m h => by
      obtain ⟨hΦ, P, h1, h2, k, h3, code, h4, h5⟩ := h
      exact ⟨P, h1, h2, k, h3, code, h4, fun n' regs' hn ha => ⟨hΦ, h5 n' regs' hn ha⟩⟩)
    (fun _ _ h => h)

theorem CTripleJ.liftU {g : GenM Unit} {R : RtCtx} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {Q : RuntimeValue → MemoryState → Prop}
    (h : ∀ U, CTripleJ ctx T call Φ g (CntPre R M U env ρ O V Tx B) Q) :
    CTripleJ ctx T call Φ g (CntPreE R M env ρ O V Tx B) Q :=
  CTripleJ.of_forall (ι := List CEnt) (Pi := fun U => CntPre R M U env ρ O V Tx B) (Q := fun _ => Q) h
    (fun _ _ _ _ ⟨U, hU⟩ => ⟨U, hU, fun _ _ h => h⟩)

theorem CTripleJ.falsePre {Φ' : List MBlock → Prop} {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Q₀ : RuntimeValue → MemoryState → Prop} (h : CTripleJ ctx T call Φ' g P Q₀)
    (Q : RuntimeValue → MemoryState → Prop) : CTripleJ ctx T call Φ g (fun _ _ _ _ => False) Q :=
  CTriple.conseq (CTriple.falsePre h Q) (fun _ _ _ _ h => h.2) (fun _ _ h => h)

/-- `CTripleJ.of_forall` over a possibly empty index type: the structural part comes from a triple
    with a false precondition. -/
theorem CTripleJ.of_forall_struct {ι : Type} {g : GenM Unit}
    {P : List MBlock → Nat → Regs → MemoryState → Prop}
    {Pi : ι → List MBlock → Nat → Regs → MemoryState → Prop}
    {Q : ι → RuntimeValue → MemoryState → Prop} {Q' : RuntimeValue → MemoryState → Prop}
    (h0 : CTripleJ ctx T call Φ g (fun _ _ _ _ => False) Q')
    (h : ∀ i, CTripleJ ctx T call Φ g (Pi i) (Q i))
    (hP : ∀ bs n r m, P bs n r m → ∃ i, Pi i bs n r m ∧ ∀ rv m', Q i rv m' → Q' rv m') :
    CTripleJ ctx T call Φ g P Q' :=
  CTripleJ.of_forall (ι := Option ι)
    (Pi := fun o => match o with | none => fun _ _ _ _ => False | some i => Pi i)
    (Q := fun o => match o with | none => Q' | some i => Q i)
    (fun o => match o with | none => h0 | some i => h i)
    (fun bs n r m hp => by
      obtain ⟨i, hi, hq⟩ := hP bs n r m hp
      exact ⟨some i, hi, hq⟩)

/-! ## The rules under the frame -/

theorem sim_inc_cntJ {sg : IntegerType.Signedness} (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    (fi : Nat) (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {k : Code .impure} {h : Purity.impure = .impure}
    {q : String} (hq : env.vars[x]? = some (q, .obj)) (hacc : x ∈ O ∨ x ∈ V) (hN : N ≤ B)
    (hm : (!cc && pp) = false) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTripleJ ctx T call Φ (genCode env k)
      (CntPre R M U env ρ (List.replicate N x ++ O) V Tx (B - N)) Q) :
    CTripleJ ctx T call Φ (genCode env (.inc x N cc pp k h)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  simp only [hm, Bool.false_eq_true, ite_false]
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  -- the loop: `I j m`, the memory invariant after `j` calls, with the facts of the start state
  let I : Nat → MemoryState → Prop := fun j m => ∃ L Bw p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O L ∧
      ListRel (VarAddr env regs₀) V Bw ∧ VarAddr env regs₀ x p ∧ (p ∈ L ∨ p ∈ Bw)) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate j p ++ L ++ Tx) Bw (B - j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_inc") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L, Bw, p, ⟨hnb, h1, h2, ⟨q', hq', hr', hlt⟩, h4⟩, hmem⟩
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show B - j = (B - (j + 1)) + 1 by omega] at hmem
    obtain ⟨m', hrun, hmem'⟩ := hmem.inc hT fi hinc (p := p) (by
      rcases h4 with h4 | h4
      · exact .inl (List.mem_append_left _ (List.mem_append_right _ h4))
      · exact .inr h4) hlt
    rw [hrun]
    exact OkOrFail.ok ⟨⟨_, rfl⟩, L, Bw, p, ⟨hnb, h1, h2, ⟨q, hq, hrv, hlt⟩, h4⟩, by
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
    rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, hmem⟩
    rcases hacc with hx | hx
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hx
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inl hp⟩, by simpa using hmem⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hx
      exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L, Bw, p, ⟨hnb, hO, hV, hr, .inr hp⟩, by simpa using hmem⟩
  · refine CTripleJ.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L, Bw, p, ⟨hnb, h1, h2, h3, -⟩, hmem⟩
    refine ⟨hnb.mono hle, List.replicate N p ++ L, Bw,
      forall₂_imp (forall₂_replicate_append h3 N h1) (fun _ _ h => h.mono hnb hag),
      forall₂_imp h2 (fun _ _ h => h.mono hnb hag), ?_⟩
    exact hmem.imp fun m₀ hv => hv.mono hnb (Extends.refl _) hag

theorem sim_dec_cntJ {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O' V V' : List FVarId}
    {Tx : List Nat} {B : Nat} {x : FVarId} {N : Nat} {cc pp : Bool} {o : Option Nat}
    {k : Code .impure} {h : Purity.impure = .impure} {q : String}
    (hq : env.vars[x]? = some (q, .obj)) (hV' : ∀ y ∈ V', y ∈ O')
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : CTripleJ ctx T call Φ (genCode env k) (CntPre R M U env ρ O' V' Tx (B + N)) Q) :
    CTripleJ ctx T call Φ (genCode env (.dec x N cc pp o k h))
      (CntPre R M U env ρ (List.replicate N x ++ O') V Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨q', t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = q' ∧ RTy.obj = t := by simpa using hst
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧
      CntPre R M U env ρ (List.replicate N x ++ O') V Tx B bs n r m)
    (Q := fun _ => Q) (fun _ => ?_)
    (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  rename_i i
  obtain ⟨n₀, regs₀, m₁⟩ := i
  let I : Nat → MemoryState → Prop := fun j m => ∃ L' p, (NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) O' L' ∧ (0 < N → VarAddr env regs₀ x p)) ∧
    CMem U (VS R M env ρ regs₀) (List.replicate (N - j) p ++ L' ++ Tx) [] (B + j) m
  have hstep : ∀ j m rv, regs₀ q = some rv → j < N → I j m →
      OkOrFail (call (sym "pg_dec") #[rv] m) (fun r => (∃ v, r.2 = #[v]) ∧ I (j + 1) r.1) := by
    rintro j m rv hrv hj ⟨L', p, ⟨hnb, h1, hpx⟩, hmem⟩
    obtain ⟨q', hq', hr', hlt⟩ := hpx (by omega)
    rw [hq] at hq'; cases hq'
    rw [hrv] at hr'; cases hr'
    rw [show N - j = (N - (j + 1)) + 1 by omega, List.replicate_succ] at hmem
    exact (hmem.dec hT8 hT hT16 hTp fi hdec hfree hlt).mono fun r hr =>
      ⟨⟨_, hr.1⟩, L', p, ⟨hnb, h1, hpx⟩, hr.2⟩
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
    rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, hmem⟩
    obtain ⟨p, L', rfl, hO', hpx⟩ := listRel_replicate_split N hO
    exact ⟨Nat.le_refl _, AgreeBelow.refl _ _, L', p, ⟨hnb, hO', hpx⟩, by
      simpa using hmem.setBw [] (fun _ h => by cases h)⟩
  · refine CTripleJ.conseq ihk ?_ (fun _ _ h => h)
    rintro bs n regs m ⟨hle, hag, L', p, ⟨hnb, h1, -⟩, hmem⟩
    obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub h1 V' hV'
    rw [Nat.sub_self, List.replicate_zero, List.nil_append] at hmem
    refine ⟨hnb.mono hle, L', Bw', forall₂_imp h1 (fun _ _ h => h.mono hnb hag),
      forall₂_imp hV'r (fun _ _ h => h.mono hnb hag), ?_⟩
    exact (hmem.setBw Bw' fun q hq => .inl (List.mem_append_left _ (hBw' q hq))).imp
      fun m₀ hv => hv.mono hnb (Extends.refl _) hag

theorem sim_oproj_cntJ {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {d : LetDecl .impure} {k : Code .impure} {i : Nat} {x : FVarId} {q : String}
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {w : IVal}
    (hval : d.value = .oproj i x) (hty : rtyOf d.type = .ok .obj)
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc)) (htag : ci.cidx < 245)
    (hw : objs[i]? = some w) (hfc : IVal.FirstClass w) (hacc : x ∈ O ∨ x ∈ V)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ) O
        (d.fvarId :: V) Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state: `x` at a live counted object `g`, its field `i` is `g.ws[i]`
    let Fx : Prop := ∃ (g : CEnt) (hi : i < g.ws.length), VarAddr env regs₀ x g.a ∧
      PtrAt m₁ (g.a + ctorObjOff i) g.ws[i] ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁ ∧
      ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
        CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
        CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
        (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i]
    let Qin : String → Nat → Regs → MemoryState → Prop := fun r n regs m => n₀ ≤ n ∧ OldName n r ∧
      AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧ ∃ (g : CEnt) (hi : i < g.ws.length),
        regs r = some (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) ∧ g.ws[i] < 2 ^ 64 ∧
        ∃ m₀ D G L Bw, g ∈ G ∧ ListRel (VarAddr env regs₀) O L ∧ ListRel (VarAddr env regs₀) V Bw ∧
          CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧ VS R M env ρ regs₀ m₀ ∧
          CHeap U m₁ G (L ++ Tx) ∧ CClosed G (L ++ Tx) ∧ total G (L ++ Tx) + B < 2 ^ 32 ∧
          (∀ p ∈ Bw, p % 2 = 1 ∨ p ∈ (L ++ Tx) ++ G.flatMap CEnt.ws) ∧ RObj R m₀ w g.ws[i] ∧
          NamesBelow env n₀
    refine CTripleJ.bind (Q' := fun bs r n regs m => Qin r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce]
      refine Triple.conseq (Triple.bind (Triple.var env x _) fun st =>
        Triple.bind (loadAt_spec (by unfold ctorObjOff; omega) _) fun r => Triple.pure r Qin) ?_
        (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩
      -- the address of `x`
      obtain ⟨p, hpref, hpx⟩ : ∃ p, (p ∈ L ++ Tx ∨ p ∈ Bw) ∧ VarAddr env regs x p := by
        rcases hacc with hxa | hxa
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
        hg, hO, hV, hv, hinv, hvs, hch, hcl, hb, hBw, hrw, hnb⟩
      · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
      · rw [Regs.set_same]
      · have := (hc.fields i hi).1; simpa using this
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, g, hi, hr, hwlt, m₀, D, G, L, Bw, hg, hO, hV, hv, hinv,
        hvs, hch, hcl, hb, hBw, hrw, hnb⟩
      have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
      have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
      have hrel : Rv R m₀ .obj w (.addr (.val ⟨UInt64.ofNat g.ws[i]⟩)) := by
        change RObj R m₀ w (UInt64.ofNat g.ws[i]).toNat
        have e : (UInt64.ofNat g.ws[i]).toNat = g.ws[i] := UInt64.toNat_ofNat_of_lt (show g.ws[i] < 2 ^ 64 from hwlt)
        rw [e]; exact hrw
      refine ⟨namesBelow_let hnb hle hold, L, g.ws[i] :: Bw,
        listRel_imp_mem hO fun z hz p h => h.let (hyO' z hz) hnb hag,
        .cons ⟨r, by simp [Std.HashMap.getElem?_insert], hr, hwlt⟩
          (listRel_imp_mem hV fun z hz p h => h.let (hyV' z hz) hnb hag),
        m₀, D, G, hv, hinv, ⟨varState_let hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hb,
        ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inr (List.mem_append_right _ (List.mem_flatMap.mpr ⟨g, hg, List.getElem_mem hi⟩))
      · exact hBw p hp

theorem sim_cases_cntJ {sg8 : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {Tx : List Nat}
    {B : Nat} {cs : Cases .impure} {q : String} {ci : CtorInfo} {os : List IVal}
    {sc : List (Nat × Nat)} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .obj)) (hx : ρ.find? cs.discr = some (.ctor ci os sc))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ 64)
    (halt : altForTag cs.alts.toList ci.cidx = some code₀) (hacc : cs.discr ∈ O ∨ cs.discr ∈ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.obj = t := by simpa using hst
  refine CTripleJ.conseq (objCases_specJ (fun c => genCode env c) cs q hw
    (fun code bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀) Q
    halts hT8) ?_ (fun _ _ h => h)
  rintro bs n regs m hpre
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨a, hpref, hpx⟩ : ∃ a, (a ∈ L ++ Tx ∨ a ∈ Bw) ∧ VarAddr env regs cs.discr a := by
    rcases hacc with hxa | hxa
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨p, .inl (List.mem_append_left _ hp), hr⟩
    · obtain ⟨p, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨p, .inr hp, hr⟩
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
    fun n' regs' hn' hag => ⟨⟨hnb.mono hn', hinvC.mono hnb hag⟩, rfl⟩⟩

theorem sim_ctor_cntJ (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m)
    {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId}
    {Tx : List Nat} {B : Nat} {d : LetDecl .impure} {k : Code .impure} {ci : CtorInfo}
    {args : Array (Arg .impure)}
    {xs : List FVarId} {vs : List IVal}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsz : xs.length = ci.size) (htag : ci.cidx < 245) (hsz256 : ci.size < 256) (hpos : 0 < ci.size)
    (hus : ci.usize = 0) (hss : ci.ssize = 0)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx
        (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d (RC.mkInit d.fvarId
        (RC.initWord ci.cidx ci.size (ctorBytes ci.size ci.usize ci.ssize)) k)))
      (CntPre R M U env ρ (xs ++ O) V Tx B) Q := by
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
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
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
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    -- the facts of the start state
    let Fx : List Pointer → Prop := fun qs => ∃ (Lxs L' Bw : List Nat) (m₀ : MemoryState)
      (D : List Nat) (G : List CEnt),
      qs = Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)) ∧ NamesBelow env n₀ ∧
      ListRel (VarAddr env regs₀) xs Lxs ∧ ListRel (VarAddr env regs₀) O L' ∧
      ListRel (VarAddr env regs₀) V Bw ∧ CountViewD (U.map CEnt.a) D m₀ m₁ ∧ HeapInv m₀ ∧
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
      rintro n regs m ⟨rfl, rfl, rfl, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      refine ⟨Lxs.map (fun p => (⟨UInt64.ofNat p⟩ : Pointer)), ⟨rfl, rfl, rfl, ?_⟩,
        Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO, hV, hv, hinv, hvs, ?_, ?_, ?_, ?_⟩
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
          (fun s => CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci vs []) :: ρ)
            (d.fvarId :: O) V Tx (B - 1) bs n s.1 s.2))
        (fun bs => Triple.conseq (constI_spec 64 _ _) ?_ (fun _ _ _ _ h => h)) fun h => ?_
      rotate_left
      · refine CTripleJ.bind (Q' := fun bs _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
          ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)
          (fun bs => Triple.emit _ (fun _ n regs m => CntPreE R M (ctorEnv env d.fvarId r ci)
            ((d.fvarId, .ctor ci vs []) :: ρ) (d.fvarId :: O) V Tx (B - 1) bs n regs m)) fun _ => ?_
        exact CTripleJ.conseq (ihk r) (fun _ _ _ _ h => h) (fun _ _ h => h)
      rintro n regs m ⟨qs, ⟨hle, hold, hag, P, hrP, hal⟩, Lxs, L', Bw, m₀, D, G, rfl, hnb, hLx, hLO,
        hV, hv, hinv, hvs, hch, hcl, hbud, hBw⟩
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
      refine ⟨ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: U, namesBelow_ctorEnv hnb (by omega : n₀ ≤ n + 1) (hold.mono (by omega)),
        P.address.toNat :: L', Bw, .cons ⟨r, by simp [ctorEnv], by rw [hrP']; simp, UInt64.toNat_lt _⟩
          (listRel_imp_mem hLO fun z hz p h => h.ctorEnv (hyO' z hz) hnb hag'),
        listRel_imp_mem hV fun z hz p h => h.ctorEnv (hyV' z hz) hnb hag',
        m₀', _, ctorEnt m₁ ci (Lxs.map fun p => (⟨UInt64.ofNat p⟩ : Pointer)) P :: G, hv'', hinv', hvsn,
        hch', hcl', ?_, ?_⟩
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

theorem sim_ctor0_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {ci : CtorInfo} {args : Array (Arg .impure)}
    (hval : d.value = .ctor ci args) (hty : rtyOf d.type = .ok .obj) (hsz : args.size = ci.size)
    (h0 : (ci.size == 0 && ci.usize == 0 && ci.ssize == 0) = true) (hc : ci.cidx < 2 ^ 63)
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode (ctorEnv env d.fvarId r ci) k)
      (CntPreE R M (ctorEnv env d.fvarId r ci) ((d.fvarId, .ctor ci [] []) :: ρ) (d.fvarId :: O) V
        Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord ci.cidx)))) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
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
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      have hrel : Rv R m₀ .obj (.ctor ci [] []) (.addr (.val (ptrAt (boxWord ci.cidx)))) := by
        show RObj R m₀ (.ctor ci [] []) (ptrAt (boxWord ci.cidx)).address.toNat
        simp only [Bool.and_eq_true, beq_iff_eq] at h0
        obtain ⟨⟨hs0, hu0⟩, hss0⟩ := h0
        rw [ptrAt_address hbl, RObj_ctorN]
        exact .inl ⟨hs0, hu0, hss0, rfl, rfl, hc, rfl⟩
      refine ⟨U, namesBelow_ctorEnv hnb hle hold, boxWord ci.cidx :: L, Bw,
        .cons ⟨r, by simp [ctorEnv], hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.ctorEnv (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.ctorEnv (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩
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

theorem sim_boxLet_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {v : IVal} {kb : Nat} (hkb : kb < 2 ^ 63)
    (hne : ∀ i a h, d.value ≠ .ctor i a h) (hnf : ∀ f a h, d.value ≠ .fap f a h)
    (hgl : genLet env d.value .obj = boxConst kb)
    (hrel : ∀ m, Rv R m .obj v (.addr (.val (ptrAt (boxWord kb)))))
    (hty : rtyOf d.type = .ok .obj) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) (hB : 1 ≤ B)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, v) :: ρ)
        (d.fvarId :: O) V Tx (B - 1)) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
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
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n regs m =>
      n₀ ≤ n ∧ OldName n r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.addr (.val (ptrAt (boxWord kb)))) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n regs m => Mid r n regs m) (fun bs => ?_) fun r => ?_
    · rw [hgl]
      refine Triple.conseq (boxConst_spec hbl _) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨rfl, rfl, rfl, hpre⟩
      refine ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, hpre⟩
      exact (AgreeBelow.set digitFree_c (Nat.le_refl _) _).trans (AgreeBelow.set digitFree_v (by omega) _)
    · refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      refine ⟨U, namesBelow_let hnb hle hold, boxWord kb :: L, Bw,
        .cons ⟨r, by simp, hr, hbl⟩ (listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr (hrel m₀), hvs.2⟩,
        hch.cons_odd hodd, ?_, ?_, ?_⟩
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

/-- `sim_call_cntJ` with the continuation's triple only for the results of the call; for the
    other values the continuation's structure (`h0`). -/
theorem sim_call_cntJR {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (h0 : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (fun _ _ _ _ => False) (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m))
    (ihk : ∀ r w, IVal.FirstClass w → (∃ n, callDecl Pg n f vs = .ok w) → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) := by
  have hasz : args.size = ps.length := by
    rw [← Array.length_toList, hargs, List.length_map, hlen]
  obtain ⟨hxvl, hxvg⟩ := listRel_get hxv
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V', z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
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
        CntPre R M U env ρ (xs ++ O) V Tx B bs n r m)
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
      refine Triple.conseq (Triple.bind (Triple.frame (CntPre R M U env ρ (xs ++ O) V Tx B bs n₀ regs₀ m₁)
          (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) fun names => ?_)
        (fun n r m ⟨h1, h2, h3, h4⟩ => ⟨⟨h1, h2, h3⟩, by subst h1 h2 h3; exact h4⟩)
        (fun _ _ _ _ h => h)
      have hadd : ∀ Q : Unit → Nat → Regs → MemoryState → Prop,
          Triple ctx T call (addRef f) (Q ()) Q := fun Q => by
        unfold addRef; exact Triple.modifyMod _ Q
      refine Triple.conseq (Triple.bind (hadd _) fun _ => Triple.bind (Triple.fresh _) fun x =>
        Triple.bind (Triple.emit _ _) fun _ => Triple.pure x Mid) ?_ (fun _ _ _ _ h => h)
      rintro n regs m ⟨⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hnb, L, Bw, hL, hV, m₀, D, G, hv, hinv, hvs, hch,
        hcl, hbud, hBw⟩
      obtain ⟨Lxs, L', rfl, hLx, hLO⟩ := listRel_append_split hL
      obtain ⟨hlx, hgx⟩ := listRel_get hLx
      obtain ⟨Bw', hV'r, hBw'⟩ := forall₂_sub hLO V' hV'
      have hm := regs_mapM_addr hqs hLx
      simp only [execOp, hm]
      have hLlt : ∀ p ∈ Lxs, p < 2 ^ 64 := by
        intro p hp
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
        obtain ⟨q, -, -, hlt⟩ := hgx j (by omega) hj
        exact hlt
      have hrel : ∀ j (h1 : j < vs.length) (h2 : j < Lxs.length), RObj R m₀ vs[j] Lxs[j] := by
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
        have e : (UInt64.ofNat Lxs[j]).toNat = Lxs[j] := UInt64.toNat_ofNat_of_lt (show Lxs[j] < 2 ^ 64 from hlt)
        have h0 : RObj R m₀ vs[j] (UInt64.ofNat Lxs[j]).toNat := hrel'
        rwa [e] at h0
      refine (hspec.spec U G Lxs (L' ++ Tx) vs Bk _ m₀ D hv hinv (hvs.2.2.ext hvs.2.1) (by omega) (by omega) hrel hLlt
        (by rwa [List.append_assoc] at hch) (by rwa [List.append_assoc] at hcl)
        (by rw [List.append_assoc] at hbud; omega) hpre).bind
        fun res ⟨w, hcd, hfc, p, hr2, hplt, U', m₀', D', G', hv', hinv', hext, hrw, hch', hcl', hbud'⟩ => ?_
      obtain ⟨m', rs⟩ := res
      simp only at hr2
      subst hr2
      refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, AgreeBelow.set digitFree_v (Nat.le_refl _) _,
        hnb, w, p, L', Bw', m₀, m₀', U', D', G', hcd, hfc, Regs.set_same _ _ _, hplt, hLO, hV'r, hBw', hvs,
        hext, hv', hinv', hrw, hch', hcl', hbud'⟩
    · rw [hval]
      dsimp only
      refine CTripleJ.of_forall_struct
        (ι := {w : IVal // IVal.FirstClass w ∧ ∃ kn, callDecl Pg kn f vs = .ok w})
        (Pi := fun X bs n regs m => CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) }
          ((d.fvarId, X.1) :: ρ) (d.fvarId :: O) V' Tx Bk bs n regs m ∧
          (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (Q := fun X rv m => Qw X.1 rv m ∧ (∃ kn, callDecl Pg kn f vs = .ok X.1))
        (h0 r) (fun X => CTripleJ.frameStatic _ (ihk r X.1 X.2.1 X.2.2)) ?_
      rintro bs n regs m ⟨hle, hold, hag, hnb, w, p, L', Bw, m₀, m₀', U', D', G', hcd, hfc, hr, hplt,
        hLO, hV'r, hBw, hvs, hext, hv', hinv', hrw, hch', hcl', hbud'⟩
      have hrv : Rv R m₀' .obj w (.addr (.val ⟨UInt64.ofNat p⟩)) := by
        change RObj R m₀' w (UInt64.ofNat p).toNat
        have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
        rw [e]; exact hrw
      refine ⟨⟨w, hfc, hcd⟩, ⟨⟨U', namesBelow_let hnb hle hold, p :: L', Bw,
        .cons ⟨r, by simp, hr, hplt⟩ (listRel_imp_mem hLO fun z hz q h => h.let (hyO' z hz) hnb hag),
        listRel_imp_mem hV'r fun z hz q h => h.let (hyV' z hz) hnb hag, m₀', D', G', hv', hinv',
        ⟨varState_let hvs.1 hnb hext hag hr hrv, hvs.2.1.trans hext, hvs.2.2⟩, hch', hcl', hbud', ?_⟩, hcd⟩,
        fun rv m' h => ⟨w, h.2, h.1⟩⟩
      intro q hq
      exact .inr (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (hBw q hq))))

/-- The call rule with the continuation's triple for every first-class value. -/
theorem sim_call_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv}
    {O V V' : List FVarId} {Tx : List Nat} {B Bk : Nat} {Bf : List IVal → Nat} {d : LetDecl .impure}
    {k : Code .impure}
    {f : Name} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {fd : Decl .impure}
    {ps : List RTy}
    (hprog : ctx.prog = Pg) (hloop : ctx.loop = none)
    (hval : d.value = .fap f args) (hty : rtyOf d.type = .ok .obj)
    (hargs : args.toList = xs.map Arg.fvar)
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hsig : SigT Pg f fd ps .obj) (hps : ∀ t ∈ ps, t = .obj) (hlen : xs.length = ps.length)
    {Pre : List IVal → Prop} (hspec : CallSpecC R Pg call f ps.length Bf Pre) (hpre : Pre vs)
    (hV' : ∀ y ∈ V', y ∈ O) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V') (hB : Bf vs + Bk ≤ B)
    {Qw : IVal → RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r w, IVal.FirstClass w → CTripleJ ctx T call Φ
      (genCode { env with vars := env.vars.insert d.fvarId (r, .obj) } k)
      (CntPreE R M { env with vars := env.vars.insert d.fvarId (r, .obj) } ((d.fvarId, w) :: ρ)
        (d.fvarId :: O) V' Tx Bk) (Qw w)) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ (xs ++ O) V Tx B)
      (fun rv m => ∃ w, (∃ n, callDecl Pg n f vs = .ok w) ∧ Qw w rv m) :=
  sim_call_cntJR hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV hB
    (fun r => CTripleJ.falsePre (ihk r (default : {w : IVal // IVal.FirstClass w}).1
      (default : {w : IVal // IVal.FirstClass w}).2) _) fun r w hw _ => ihk r w hw

/-! ## Join points -/

/-- **A join point under the counted heap**: its name and label, the environment and λpure
    environment of its definition (the body's are these with the parameters), its parameters
    and body, the owned free variables of its body, the budget and the precondition of the body
    on the arguments. -/
structure JpC where
  j : FVarId
  l : String
  envD : Compiler.Env
  ρ' : IEnv
  xs : List FVarId
  body : Code .impure
  own : List FVarId
  Bj : List IVal → Nat
  Pre : List IVal → Prop

/-- The state at a jump to `s`, with the registers of the jump (before the block's arguments are
    bound): the arguments `vs` at the addresses `La`, each holding one reference, the owned free
    variables of the body at the addresses `L`, the counting invariant for `La ++ L ++ Tx`, the
    relation of the definition's variables on the view (whose start view `M` has its global
    objects in place), and the budget `Bj vs + Bk`. -/
def JpEntry (R : RtCtx) (M : MemoryState) (Tx : List Nat) (s : JpC) (regs : Regs)
    (m : MemoryState) (vs : List IVal) (rvs : List RuntimeValue) (Bk : Nat) : Prop :=
  s.Pre vs ∧ s.xs.length = vs.length ∧ ∃ U La L,
    rvs = La.map (fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) ∧ (∀ a ∈ La, a < 2 ^ 64) ∧
    ListRel (VarAddr s.envD regs) s.own L ∧
    CMem U (fun m₀ => VarState R m₀ s.envD s.ρ' regs ∧
        (∀ i (h1 : i < vs.length) (h2 : i < rvs.length), Rv R m₀ .obj vs[i] rvs[i]) ∧ Extends M m₀ ∧
        GlobalsOK M)
      (La ++ L ++ Tx) [] (s.Bj vs + Bk) m

/-- **The block of a join point behaves as its body**: entered from a state with `JpEntry`, it
    returns (if it returns) an address related to the λpure result of the body, holding one
    reference, with the counting invariant for the callers' references and the budget `Bk`. -/
def JpBlockOK (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (T : MTy → TypeAttr)
    (call : CallOracle) (bs : List MBlock) (s : JpC) : Prop :=
  ∃ b, blockOf bs s.l = some b ∧ b.args.length = s.xs.length ∧
    ∀ regs m vs rvs Bk, JpEntry R M Tx s regs m vs rvs Bk → ∀ regs'',
      bindInto regs b.args rvs = some regs'' → ∀ f,
        OkOrFail (runFrom T call bs f b.ops.toList b.term regs'' m) fun st =>
          ∃ w, (∃ kf, evalCode Pg kf (bindParams s.ρ' s.xs vs) s.body = .ok w) ∧
            CntPostE R M Tx Bk w st.1 st.2

/-- Every join point of `Js` behaves as its body in `bs`. -/
def JpsOK (R : RtCtx) (Pg : IProg) (M : MemoryState) (Tx : List Nat) (T : MTy → TypeAttr)
    (call : CallOracle) (Js : List JpC) (bs : List MBlock) : Prop :=
  ∀ s ∈ Js, JpBlockOK R Pg M Tx T call bs s

theorem listRel_append {α β : Type} {r : α → β → Prop} :
    ∀ {A B : List α} {L₁ L₂ : List β}, ListRel r A L₁ → ListRel r B L₂ → ListRel r (A ++ B) (L₁ ++ L₂)
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons hr h1, h2 => .cons hr (listRel_append h1 h2)

theorem listRel_length {α β : Type} {r : α → β → Prop} :
    ∀ {A : List α} {L : List β}, ListRel r A L → A.length = L.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [listRel_length h]

theorem listRel_varAddr_lt {env : Compiler.Env} {regs : Regs} :
    ∀ {xs : List FVarId} {La : List Nat}, ListRel (VarAddr env regs) xs La → ∀ a ∈ La, a < 2 ^ 64
  | [], [], .nil, _, h => by cases h
  | _ :: _, _ :: _, .cons ⟨_, _, _, hlt⟩ h, a, ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact hlt
    · exact listRel_varAddr_lt h a ha

/-- The arguments of a jump are related on the view to their values. -/
theorem listRel_rv {R : RtCtx} {m₀ : MemoryState} {env : Compiler.Env} {ρ : IEnv} {regs : Regs}
    (hvs : VarState R m₀ env ρ regs) :
    ∀ {xs : List FVarId} {vs : List IVal} {La : List Nat},
      ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs →
      ListRel (VarAddr env regs) xs La →
      ∀ i (h1 : i < vs.length) (h2 : i < (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).length),
        Rv R m₀ .obj vs[i] (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[i]
  | [], [], [], .nil, .nil, i, h1, _ => absurd h1 (by simp)
  | x :: xs, v :: vs, a :: La, .cons ⟨hx, hfc⟩ hr, .cons ⟨q, hq, hrq, _⟩ ha, i, h1, h2 => by
    cases i with
    | zero =>
      obtain ⟨s, t, rv, hs, hr', hrel⟩ := hvs x v hx hfc
      rw [hq] at hs; cases hs
      rw [hrq] at hr'; cases hr'
      simpa using hrel
    | succ i =>
      simp only [List.map_cons, List.getElem_cons_succ]
      exact listRel_rv hvs hr ha i (by simpa using h1) (by simpa using h2)

/-- **The `jmp` rule under the counted heap**: `jmp j xs` to a join point `s` of the frame, with
    the owned references exactly those of the arguments `xs` and of the owned free variables of
    the body: the arguments' references move to the block's parameters; the definition's variables
    stay related (the definition's environment and λpure environment are contained in those of the
    jump); the budget of the body is `Bj vs`. -/
theorem sim_jmp_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {V : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {s : JpC}
    {j : FVarId} {args : Array (Arg .impure)} {xs : List FVarId} {vs : List IVal} {ps : List RTy}
    (hs : s ∈ Js) (hjp : env.jps[j]? = some (s.l, ps)) (hps : ∀ t ∈ ps, t = .obj)
    (hlen : xs.length = ps.length) (hargs : args.toList = xs.map Arg.fvar)
    (hxo : ∀ x ∈ xs, ∃ q, env.vars[x]? = some (q, .obj))
    (hxv : ListRel (fun x v => ρ.find? x = some v ∧ IVal.FirstClass v) xs vs)
    (hρj : ρ.find? j = some (.jp s.ρ' s.xs s.body)) (hxl : s.xs.length = vs.length)
    (hpre : s.Pre vs) (hB : s.Bj vs ≤ B)
    (henv : ∀ (z : FVarId) (q : String) (t : RTy), s.envD.vars[z]? = some (q, t) →
      env.vars[z]? = some (q, t))
    (hown : ∀ z ∈ s.own, ∃ q, s.envD.vars[z]? = some (q, .obj))
    (hρ' : ∀ x v, s.ρ'.find? x = some v → IVal.FirstClass v →
      ρ.find? x = some v ∧ ∃ e, s.envD.vars[x]? = some e) :
    CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env (.jmp j args))
      (CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  have hsz : ps.length = args.size := by
    rw [← hlen, ← Array.length_toList, hargs, List.length_map]
  rw [genCode]
  simp only [hjp, hsz, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
  rw [hargs]
  refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
    (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n r m)
    (Q := fun _ rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jmp j args) = .ok w) ∧ CntPostE R M Tx Bk w rv m)
    (fun i => ?_) (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
  obtain ⟨n₀, regs₀, m₁⟩ := i
  refine CTripleJ.bind (Q' := fun bs names n r m => (n = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ ∃ qs : List String,
      names = qs.map (·, MTy.ptr) ∧ ListRel (fun x q => env.vars[x]? = some (q, .obj)) xs qs) ∧
      CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n₀ regs₀ m₁) (fun bs => ?_) (fun names => ?_)
  · refine Triple.conseq (Triple.frame (CntPre R M U env ρ (xs ++ s.own) V Tx (B + Bk) bs n₀ regs₀ m₁)
      (argsObj_spec (n₀ := n₀) (regs₀ := regs₀) (m₁ := m₁) xs ps hlen hps hxo)) ?_ (fun _ _ _ _ h => h)
    rintro n r m ⟨rfl, rfl, rfl, h⟩
    exact ⟨⟨rfl, rfl, rfl⟩, h⟩
  · refine CTriple.br _ _ fun bs n r m hp f => ?_
    obtain ⟨hΦ, ⟨rfl, rfl, rfl, qs, rfl, hqs⟩, hnb, L, Bw, hO, hV, hmem⟩ := hp
    obtain ⟨La, Lo, rfl, hLa, hLo⟩ := listRel_append_split hO
    have hregs := regs_mapM_addr hqs hLa
    obtain ⟨b, hb, hbl, hrun⟩ := hΦ s hs
    have hlenLa : La.length = vs.length := by
      rw [← listRel_length hLa, listRel_length hxv]
    obtain ⟨regs'', hr''⟩ := bindInto_some r b.args
      (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)) (by simp [hbl, hxl, hlenLa])
    rw [runFrom_br (ops := []) (by rfl) hregs ⟨hb, hr''⟩]
    have hLaB : ∀ a ∈ La, a < 2 ^ 64 := listRel_varAddr_lt hLa
    refine (hrun r m vs _ Bk ⟨hpre, hxl, U, La, Lo, rfl, hLaB, ?_, ?_⟩ regs'' hr'' f).mono ?_
    · refine listRel_imp_mem hLo fun z hz p hp => ?_
      obtain ⟨q, hq, hr, hlt⟩ := hp
      obtain ⟨q', hq'⟩ := hown z hz
      have := henv z q' .obj hq'
      rw [hq] at this; cases this
      exact ⟨q, hq', hr, hlt⟩
    · have h1 := (hmem.setBw [] (by simp)).budget (B' := s.Bj vs + Bk) (by omega)
      apply CMem.imp h1
      intro m₀ hv
      refine ⟨?_, listRel_rv hv.1 hxv hLa, hv.2⟩
      intro x v hx hfc
      obtain ⟨hx', ⟨q1, t1⟩, he⟩ := hρ' x v hx hfc
      obtain ⟨s', t, rv, hs', hr, hrel⟩ := hv.1 x v hx' hfc
      have := henv x q1 t1 he
      rw [hs'] at this; cases this
      exact ⟨_, _, rv, he, hr, hrel⟩
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      refine ⟨w, ⟨kf + 1, ?_⟩, hpost⟩
      rw [evalCode_jmp]
      simp only [argVals, hargs, argVals_fvars hxv, Res.bind_ok, hρj, hxl, beq_self_eq_true, ite_true]
      exact hkf

/-- The counted invariant is unchanged by binding a join point (not a first-class value) and by
    the generator's join-point table. -/
theorem CntInv.jp {R : RtCtx} {M : MemoryState} {U : List CEnt} {env env' : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B : Nat} {regs : Regs} {m : MemoryState} {j : FVarId}
    {ρ' : IEnv} {xs : List FVarId} {b : Code .impure} (hv : env'.vars = env.vars)
    (h : CntInv R M U env ρ O V Tx B regs m) :
    CntInv R M U env' ((j, .jp ρ' xs b) :: ρ) O V Tx B regs m := by
  obtain ⟨L, Bw, hO, hV, hmem⟩ := h
  have e : ∀ y p, VarAddr env' regs y p ↔ VarAddr env regs y p := by
    intro y p; unfold VarAddr; rw [hv]
  refine ⟨L, Bw, forall₂_imp hO fun y p h => (e y p).2 h, forall₂_imp hV fun y p h => (e y p).2 h, ?_⟩
  refine hmem.imp fun m₀ hvs => ⟨?_, hvs.2⟩
  intro x v hx hfc
  rw [IEnv.find?_cons] at hx
  split at hx
  · cases hx; exact hfc.elim
  · obtain ⟨s, t, rv, h1, h2, h3⟩ := hvs.1 x v hx hfc
    exact ⟨s, t, rv, by rw [hv]; exact h1, h2, h3⟩

theorem jpParams_fst {d : FunDecl .impure} {names : List String} {ps : List RTy}
    (hn : names.length = d.params.size) (hp : ps.length = d.params.size) :
    (d.params.toList.zip (names.zip ps)).map (·.1.fvarId) = jpParams d := by
  rw [show (fun x : Param .impure × (String × RTy) => x.1.fvarId) =
      (fun p : Param .impure => p.fvarId) ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by simp [hn, hp])]
  rfl

/-- **The join-point rule under the counted heap**: `jp j xs := b; k`. The continuation `k` is
    derived with the join point added to the frame (its block behaves as `b`), the body `b` for
    every argument list with the precondition, with the owned free variables `own` and the
    parameters owned, the budget `Bj vs`. -/
theorem sim_jp_cntJ {R : RtCtx} {Pg : IProg} {M : MemoryState} {env : Compiler.Env} {ρ : IEnv}
    {O V : List FVarId} {Tx : List Nat} {B Bk : Nat} {Js : List JpC} {d : FunDecl .impure}
    {k : Code .impure} {ps : List RTy} {own : List FVarId} {Bj : List IVal → Nat}
    {Pre : List IVal → Prop}
    (hps : d.params.toList.mapM (fun p => rtyOf p.type) = .ok ps) (hpo : ∀ t ∈ ps, t = .obj)
    (hnd : (jpParams d).Nodup) (hown : ∀ z ∈ own, z ∉ jpParams d) (hinh : ∃ vs, Pre vs)
    (ihk : ∀ l : String, CTripleJ ctx T call
      (JpsOK R Pg M Tx T call ((⟨d.fvarId, l, env, ρ, jpParams d, d.value, own, Bj, Pre⟩ : JpC) :: Js))
      (genCode { env with jps := env.jps.insert d.fvarId (l, ps) } k)
      (CntPreE R M { env with jps := env.jps.insert d.fvarId (l, ps) }
        ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) O V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ((d.fvarId, .jp ρ (jpParams d) d.value) :: ρ) k = .ok w) ∧
        CntPostE R M Tx Bk w rv m))
    (ihb : ∀ (names : List String) (vs : List IVal) (Bk' : Nat), names.length = d.params.size → Pre vs →
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js)
        (genCode { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars } d.value)
        (CntPreE R M { env with vars := foldVars (d.params.toList.zip (names.zip ps)) env.vars }
          (bindParams ρ (jpParams d) vs) (jpParams d ++ own) [] Tx (Bj vs + Bk'))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf (bindParams ρ (jpParams d) vs) d.value = .ok w) ∧
          CntPostE R M Tx Bk' w rv m)) :
    CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env (.jp d k))
      (CntPreE R M env ρ O V Tx (B + Bk))
      (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ (.jp d k) = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro fs ms fs' ms' h
  rw [genCode] at h
  obtain ⟨l, fs1, ms1, hl, h⟩ := GenM.bind_ok h
  rw [fresh_run] at hl; cases hl
  obtain ⟨ps0, fs1', ms1', hpsr, h⟩ := GenM.bind_ok h
  rw [mapM_rty_runT _ _ hps] at hpsr; cases hpsr
  obtain ⟨u, fs2, ms2, hk, h⟩ := GenM.bind_ok h
  obtain ⟨names, fs3, ms3, hn, h⟩ := GenM.bind_ok h
  rw [mapM_fresh_run] at hn; cases hn
  obtain ⟨u', fs4, ms4, hsb, h⟩ := GenM.bind_ok h
  rw [startBlock_run] at hsb; cases hsb
  let len := d.params.toList.length
  have hpl : ps.length = len := mapM_rtyOf_length _ _ hps
  let l := "jp" ++ toString fs.next
  let pnames := (List.range' fs2.next len).map (nm "p")
  let envB : Compiler.Env := { env with vars := foldVars (d.params.toList.zip (pnames.zip ps)) env.vars }
  obtain ⟨vs₀, hvs₀⟩ := hinh
  obtain ⟨hnK, newK, termK, moreK, hbK, hlK, hsemK⟩ := ihk l _ _ _ _ hk
  have hpn : pnames.length = d.params.size := by simp [pnames, len]
  obtain ⟨hnB, newB, termB, moreB, hbB, hlB, -⟩ := ihb pnames vs₀ 0 hpn hvs₀ _ _ _ _ h
  let jpB : MBlock := MBlock.mk l (pnames.zip (ps.map RTy.mty)) (#[] ++ newB.toArray) termB
  have hlenp : pnames.length = len := by simp [pnames]
  refine ⟨?_, newK, termK, moreK ++ jpB :: moreB, ?_, ?_, ?_⟩
  · simp only at hnK hnB ⊢; omega
  · rw [hbB]; simp only at hbK ⊢; rw [hbK]; simp [closeBlock, jpB, l, pnames, len]
  · simp only at hnK hlK hnB hlB ⊢
    have h1 : LabelsIn fs.next (fs.next + 1) [jpB] :=
      ⟨by simp, fun b hb => by simp only [List.mem_singleton] at hb; subst hb; exact newName_fresh digitFree_jp _⟩
    have := (h1.append hlK (Nat.le_refl _) (Nat.le_succ _) hnK).append hlB (by omega) (by omega) hnB
    refine this.perm ?_
    have := (List.perm_middle (a := jpB) (l₁ := moreK) (l₂ := moreB)).symm
    simpa using this
  · intro bs hres regs m hp f
    obtain ⟨hΦ, U, hnb, hinv⟩ := hp
    have hresK : Resolves bs moreK := hres.append_left
    have hjpB : blockOf bs l = some jpB := hres jpB (by simp)
    have hresB : Resolves bs moreB := fun b hb => hres b (by simp [hb])
    have hnK' : fs.next + 1 ≤ fs2.next := hnK
    refine (hsemK bs hresK regs m ⟨?_, U, hnb.mono (Nat.le_succ _), hinv.jp rfl⟩ f).mono ?_
    · intro s hs
      rcases List.mem_cons.1 hs with rfl | hs
      · have hpl' : ps.length = d.params.size := by simpa [len] using hpl
        refine ⟨jpB, hjpB, by simp [jpB, pnames, jpParams, len, hpl'], ?_⟩
        intro regs' m' vs rvs Bk' hentry regs'' hbind f'
        obtain ⟨hpre, hxl, U', La, L, rfl, hLa, hL, hmem⟩ := hentry
        obtain ⟨-, newB', termB', moreB', hbB', -, hsemB'⟩ := ihb pnames vs Bk' hpn hpre _ _ _ _ h
        obtain ⟨rfl, rfl, rfl⟩ := closeBlock_inj (hbB.symm.trans hbB')
        have hops : jpB.ops.toList = newB := by simp [jpB]
        rw [hops]
        have hargl : jpB.args.length = (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).length :=
          bindInto_length hbind
        have hlr : La.length = len := by
          simp only [jpB, pnames, List.length_zip, List.length_map, List.length_range', hpl] at hargl
          omega
        have hlv : vs.length = len := by
          rw [← hxl]; simp [jpParams, len]
        obtain ⟨hreg, hagB⟩ := bindInto_names regs' len fs2.next (ps.map RTy.mty) _ regs''
          (by simp [hpl]) hbind
        have hnbB : NamesBelow envB (fs2.next + len) :=
          namesBelow_foldVars (n := fs2.next + len) (d.params.toList.zip (pnames.zip ps))
            env.vars (fun e he => by
              have he2 := (List.of_mem_zip (List.of_mem_zip he).2).1
              simp only [pnames, List.mem_map, List.mem_range'_1] at he2
              obtain ⟨c, hc, hce⟩ := he2
              rw [← hce]; exact ⟨"p", c, digitFree_p, by omega, rfl⟩)
            (hnb.mono (by omega))
        have hfst := jpParams_fst (d := d) (names := pnames) (ps := ps) (by simp [hlenp, len])
          (by simp [hpl, len])
        have hnd' : ((d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId)).Nodup := by
          rw [hfst]; exact hnd
        -- the parameters' registers hold the arguments' addresses
        have hparams : ListRel (VarAddr envB regs'') (jpParams d) La := by
          refine listRel_of_get _ _ (by simp [jpParams, hlr, len]) fun i h1 h2 => ?_
          have hi : i < len := by simpa [jpParams, len] using h1
          have hmem2 : (d.params.toList[i]'(by simpa [len] using hi),
              (nm "p" (fs2.next + i), ps[i]'(by omega))) ∈ d.params.toList.zip (pnames.zip ps) := by
            apply List.mem_iff_getElem.mpr
            exact ⟨i, by simp [hpl, pnames, len]; omega, by simp [pnames, len]⟩
          have hget := foldVars_get _ env.vars hnd' _ hmem2
          refine ⟨nm "p" (fs2.next + i), ?_, ?_, hLa _ (List.getElem_mem h2)⟩
          · simp only [jpParams, List.getElem_map] at hget ⊢
            change (foldVars _ env.vars)[_]? = _
            rw [hget, hpo _ (List.getElem_mem _)]
          · rw [hreg i hi]; simp [List.getElem?_map, List.getElem?_eq_getElem h2]
        have hag0 : AgreeBelow fs2.next regs' regs'' := hagB
        -- the owned free variables: the same registers
        have hown' : ListRel (VarAddr envB regs'') own L := by
          refine listRel_imp_mem hL fun z hz p hp => ?_
          obtain ⟨q, hq, hr, hlt⟩ := hp
          have hzn : z ∉ (d.params.toList.zip (pnames.zip ps)).map (·.1.fvarId) := by
            rw [hfst]; exact hown z hz
          refine ⟨q, ?_, ?_, hlt⟩
          · change (foldVars _ env.vars)[z]? = _
            rw [foldVars_get_not _ _ _ hzn]; exact hq
          · rw [hag0 q ((hnb z q .obj hq).mono (by omega))]; exact hr
        refine hsemB' bs hresB regs'' m' ⟨hΦ, U', ?_, La ++ L, [], ?_, .nil, ?_⟩ f'
        · show NamesBelow envB (fs2.next + len)
          exact hnbB
        · exact listRel_append hparams hown'
        · apply CMem.imp hmem
          intro m₀ hv
          obtain ⟨hvs0, hrv, hext⟩ := hv
          refine ⟨?_, hext⟩
          have hvs1 : VarState R m₀ { vars := env.vars } ρ regs'' :=
            hvs0.mono (n := fs2.next) (hnb.mono (by omega)) (Extends.refl _) hag0
          have := varState_paramsT (R := R) (m := m₀) (regs := regs'') d.params.toList pnames ps vs
            (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))
            (by simp [pnames, len]) (by rw [hpl]) (by rw [hlv]) (by simp [hlr, len])
            (fun i hi => by
              have hi' : i < La.length := by omega
              have hiv : i < vs.length := by omega
              have hit : i < ps.length := by omega
              refine ⟨nm "p" (fs2.next + i), (La.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩))[i]'(by simpa using hi'),
                ps[i], by
                  simp only [pnames, List.getElem?_map]
                  rw [List.getElem?_range' (by simpa [len] using hi)]; simp, by simp [hi'], by simp [hit], ?_,
                vs[i], by simp [hiv], ?_⟩
              · rw [hreg i hi]; simp [hi']
              · rw [hpo _ (List.getElem_mem _)]; exact hrv i hiv (by simpa using hi'))
            env.vars ρ hvs1
          unfold bindParams jpParams
          exact this
      · exact hΦ s hs
    · rintro st ⟨w, ⟨kf, hkf⟩, hpost⟩
      exact ⟨w, ⟨kf + 1, by rw [evalCode_jp]; exact hkf⟩, hpost⟩

/-! ## Scalars -/

/-- **A scalar literal under the counted heap**: `let y : uw := (k : UIntw)`; `y` is not a
    reference (neither owned nor borrowed), the memory and the counts are unchanged. -/
theorem sim_slit_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {l : LitValue} {n w : Nat}
    (hval : d.value = .lit l) (hl : litUInt l = some (n, w)) (hty : rtyOf d.type = .ok (.u w))
    (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V) {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num n) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  obtain ⟨hk, -⟩ := litUInt_spec hl
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hgen : genLet env (.lit l) (.u w) = constI w n := by
    cases l <;> simp only [litUInt, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hl <;>
      obtain ⟨rfl, rfl⟩ := hl <;> simp [genLet, litOf, coerce]
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (cInt w n) ∧ CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval, hgen]
      refine Triple.conseq (constI_spec w n _) ?_ (fun _ _ _ _ h => h)
      rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
      exact ⟨by omega, oldName_new digitFree_c, AgreeBelow.set digitFree_c (Nat.le_refl _) _, rfl,
        Regs.set_same _ _ _, hpre⟩
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hnb, L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl,
        hbud, hBw⟩
      have hrel : Rv R m₀ (.u w) (.num n) (cInt w n) := by
        show w = w ∧ (BitVec.ofInt w (n : Int)).toNat = n
        refine ⟨rfl, ?_⟩
        rw [bitVec_ofInt_natCast, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hv, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

/-- **`cases` on a scalar under the counted heap**: the switch reads the discriminant's register;
    the selected alternative continues under the invariant. -/
theorem sim_scases_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {cs : Cases .impure} {q : String}
    {w kv : Nat} {code₀ : Code .impure}
    (hq : env.vars[cs.discr]? = some (q, .u w)) (hx : ρ.find? cs.discr = some (.num kv))
    (hw : ∀ (j k : Nat), (cs.alts[j]?.bind ctorTag?) = some k → k < 2 ^ w)
    (halt : altForTag cs.alts.toList kv = some code₀) {Q : RuntimeValue → MemoryState → Prop}
    (halts : ∀ (j : Nat) (h : j < cs.alts.size),
      CTripleJ ctx T call Φ (genCode env cs.alts[j].getCode)
        (fun bs n regs m => CntPre R M U env ρ O V Tx B bs n regs m ∧ cs.alts[j].getCode = code₀) Q) :
    CTripleJ ctx T call Φ (genCode env (.cases cs)) (CntPre R M U env ρ O V Tx B) Q := by
  rw [genCode_cases]
  refine CTripleJ.bind_var fun st hst => ?_
  obtain ⟨p, t⟩ := st
  rw [hq] at hst
  obtain ⟨rfl, rfl⟩ : q = p ∧ RTy.u w = t := by simpa using hst
  refine CTriple.conseq (casesTail_spec (fun c => genCode env c) cs q w hw
    (fun code bs n regs m => Φ bs ∧ (CntPre R M U env ρ O V Tx B bs n regs m ∧ code = code₀)) Q halts)
    ?_ (fun _ _ h => h)
  rintro bs n regs m ⟨hΦ, hpre⟩
  obtain ⟨hnb, hinvC⟩ := id hpre
  obtain ⟨L, Bw, hO, hV, m₀, D, G, hv, hinv, hvs, hch, hcl, hb, hBw⟩ := id hinvC
  obtain ⟨s, t', rv, hs, hr, hrel⟩ := hvs.1 cs.discr _ hx trivial
  rw [hq] at hs; cases hs
  obtain ⟨bv, rfl, hbv⟩ := rv_u_num' hrel
  exact ⟨bv, Regs.int_of hr, code₀, by rw [hbv]; exact halt, fun n' hn' => ⟨hΦ, ⟨hnb.mono hn', hinvC⟩, rfl⟩⟩

/-- A range of the view that starts inside the counted object `e` lies inside it (no other object
    overlaps `e`, `CObj.excl`). -/
theorem CAny.inObj {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m) {e : CEnt}
    {n : Nat} (hc : CAny m e n) {b k : Nat} (hh : HeapHolds m₀ b k) (h1 : e.a ≤ b)
    (h2 : b < e.a + e.s) (hk : 0 < k) : b + k ≤ e.a + e.s := by
  obtain ⟨o, hom, -, -, hb, he, -⟩ := hh
  obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hom
  have hm := hv.objects j hj
  have hkb : (killIf D j m₀.objects[j]).base = m₀.objects[j].base := by
    unfold killIf; split <;> rfl
  have hks : (killIf D j m₀.objects[j]).size = m₀.objects[j].size := by
    unfold killIf; split <;> rfl
  by_cases hji : j = e.i
  · subst hji
    obtain ⟨o', ho', -, -, hob, hos, -⟩ := hc.obj
    rw [hm] at ho'; cases ho'
    rw [hkb] at hob; rw [hks] at hos
    omega
  · have := hc.excl j _ hm hji (by rw [hks]; omega)
    rw [hkb, hks] at this
    omega

theorem CObj.inObj {C D : List Nat} {m₀ m : MemoryState} (hv : CountViewD C D m₀ m) {e : CEnt}
    {n : Nat} (hc : CObj m e n) {b k : Nat} (hh : HeapHolds m₀ b k) (h1 : e.a ≤ b)
    (h2 : b < e.a + e.s) (hk : 0 < k) : b + k ≤ e.a + e.s :=
  CAny.inObj hv (Or.inl hc) hh h1 h2 hk

/-- **A scalar of a counted object**: a scalar of the view past the header of the object `g` of
    the counted heap and inside it is a scalar of the memory. -/
theorem CHeap.scalarAt {U G : List CEnt} {Tk D : List Nat} {m₀ m : MemoryState}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hch : CHeap U m G Tk) {g : CEnt} (hg : g ∈ G)
    {b k v : Nat} (hs : ScalarAt m₀ b k v) (h1 : g.a + 8 ≤ b) (h2 : b + k ≤ g.a + g.s) :
    ScalarAt m b k v := by
  have hc := hch.obj g hg
  refine hv.scalarAt hs (hch.udisj.rcAvoid (hch.sub g hg) (by omega) h2) ?_
  obtain ⟨o, hoi, hl, hf, hob, hos, hlt⟩ := hc.obj
  exact ⟨o, Array.mem_of_getElem? hoi, hl, hf, by omega, by omega, by omega⟩

/-- **A scalar projection under the counted heap**: `let y : uw := sproj n off x` reads the
    scalar field of the counted object of `x`; `y` is not a reference, the memory and the counts
    are unchanged. The layout premises are those of the persistent route (`SprojLayout`: `n` is
    `size + usize` of the constructor of `x`, the field has `w / 8` bytes) and that the field lies
    in the scalar area (`off + w / 8 ≤ ssize`). -/
theorem sim_sproj_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n off : Nat} {x : FVarId} {q : String} {w : Nat}
    {sg : IntegerType.Signedness} (hT : (T (.i w)).val = .integerType ⟨w, sg⟩)
    (hw : w = 8 ∨ w = 16 ∨ w = 32 ∨ w = 64)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .sproj n off x) (hty : rtyOf d.type = .ok (.u w))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n + off)).map (·.2) = some v)
    (hn : n = ctorWords ci) (hwid : scalarWidth R ci (n + off) = w / 8)
    (hss : off + w / 8 ≤ ci.ssize)
    (hacc : x ∈ O ∨ x ∈ V) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u w) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u w) } ((d.fvarId, .num v) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  have hw8 : 8 * (w / 8) = w := by rcases hw with rfl | rfl | rfl | rfl <;> rfl
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int w (.val (BitVec.ofNat w v))) ∧ v < 2 ^ w ∧
      CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      have hload : Triple ctx T call (loadAt (.i w) p (ctorScalarOff n off))
          (fun n' r m => n' = n₀ ∧ r = regs₀ ∧ m = m₁ ∧ CntPre R M U env ρ O V Tx B bs n' r m)
          (fun r n' regs m => Mid r n' regs m) := by
        refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs (n + off) v hv
        have hoff : scalarOff ci (n + off) = ctorScalarOff n off := by
          simp only [scalarOff, ← hn, show ¬ (n + off < n) by omega, ite_false]
          congr 1; omega
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n off) (w / 8) v :=
          CHeap.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by rcases hw with rfl | rfl | rfl | rfl <;> decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_of_scalarAt hsa' (by unfold ctorScalarOff; omega) hT hw]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · have := hsa'.1; rwa [hw8] at this
      simp only
      split
      · exact Triple.bind (Triple.conseq (Triple.modifyMod _ (fun _ => _)) (fun _ _ _ h => h)
          (fun _ _ _ _ h => h)) fun _ => hload
      · exact hload
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩
      have hrel : Rv R m₀ (.u w) (.num v) (.int w (.val (BitVec.ofNat w v))) := by
        show w = w ∧ (BitVec.ofNat w v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

/-- **A `usize` projection under the counted heap**: `let y : u64 := uproj i x` reads the word
    `i` of the counted object of `x` (`i < size + usize`, the persistent route's `UprojLayout`);
    `y` is not a reference, the memory and the counts are unchanged. -/
theorem sim_uproj_cntJ {R : RtCtx} [NoKinds R] {M : MemoryState} {U : List CEnt} {env : Compiler.Env}
    {ρ : IEnv} {O V : List FVarId} {Tx : List Nat} {B : Nat} {d : LetDecl .impure}
    {k : Code .impure} {n : Nat} {x : FVarId} {q : String}
    {sg : IntegerType.Signedness} (hT : (T (.i 64)).val = .integerType ⟨64, sg⟩)
    {ci : CtorInfo} {objs : List IVal} {sc : List (Nat × Nat)} {v : Nat}
    (hval : d.value = .uproj n x) (hty : rtyOf d.type = .ok (.u 64))
    (hq : env.vars[x]? = some (q, .obj)) (hx : ρ.find? x = some (.ctor ci objs sc))
    (hv : (sc.find? (·.1 == n)).map (·.2) = some v) (hn : n < ctorWords ci)
    (hacc : x ∈ O ∨ x ∈ V) (hyO : d.fvarId ∉ O) (hyV : d.fvarId ∉ V)
    {Q : RuntimeValue → MemoryState → Prop}
    (ihk : ∀ r, CTripleJ ctx T call Φ (genCode { env with vars := env.vars.insert d.fvarId (r, .u 64) } k)
      (CntPre R M U { env with vars := env.vars.insert d.fvarId (r, .u 64) } ((d.fvarId, .num v) :: ρ)
        O V Tx B) Q) :
    CTripleJ ctx T call Φ (genCode env (.let d k)) (CntPre R M U env ρ O V Tx B) Q := by
  have hyO' : ∀ z ∈ O, z ≠ d.fvarId := fun z hz h => hyO (h ▸ hz)
  have hyV' : ∀ z ∈ V, z ≠ d.fvarId := fun z hz h => hyV (h ▸ hz)
  rw [genCode]
  refine CTripleJ.bind_read ?_
  dsimp only
  split
  · rename_i f args' hfa x' loop heq
    simp only [Prod.mk.injEq] at heq
    rw [hval] at heq; exact absurd heq.1 (by simp)
  · simp only [rty, hty, pure_bind]
    refine CTripleJ.of_forall (ι := Nat × Regs × MemoryState)
      (Pi := fun i bs n r m => n = i.1 ∧ r = i.2.1 ∧ m = i.2.2 ∧ CntPre R M U env ρ O V Tx B bs n r m)
      (Q := fun _ => Q) (fun i => ?_)
      (fun bs n r m h => ⟨(n, r, m), ⟨rfl, rfl, rfl, h⟩, fun _ _ h => h⟩)
    obtain ⟨n₀, regs₀, m₁⟩ := i
    let Mid : String → Nat → Regs → MemoryState → Prop := fun r n' regs m =>
      n₀ ≤ n' ∧ OldName n' r ∧ AgreeBelow n₀ regs₀ regs ∧ m = m₁ ∧
      regs r = some (.int 64 (.val (BitVec.ofNat 64 v))) ∧ v < 2 ^ 64 ∧
      CntPre R M U env ρ O V Tx B [] n₀ regs₀ m₁
    refine CTripleJ.bind (Q' := fun bs r n' regs m => Mid r n' regs m) (fun bs => ?_) fun r => ?_
    · rw [hval]
      simp only [genLet, coerce, beq_self_eq_true, ite_true]
      refine Triple.bind_var fun st hst => ?_
      obtain ⟨p, t⟩ := st
      show Triple ctx T call (loadAt (.i 64) p (ctorScalarOff n 0) >>= fun r => pure r) _ _
      rw [bind_pure]
      · refine Triple.conseq (loadAt_spec (by unfold ctorScalarOff; omega) _) ?_ (fun _ _ _ _ h => h)
        rintro n' regs m ⟨rfl, rfl, rfl, hpre⟩
        obtain ⟨hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs, hch, hcl, hb, hBw⟩ := id hpre
        obtain ⟨pa, hpref, hpx⟩ : ∃ pa, (pa ∈ L ++ Tx ∨ pa ∈ Bw) ∧ VarAddr env regs x pa := by
          rcases hacc with hxa | hxa
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hO hxa; exact ⟨pa, .inl (List.mem_append_left _ hp), hr⟩
          · obtain ⟨pa, hp, hr⟩ := forall₂_mem hV hxa; exact ⟨pa, .inr hp, hr⟩
        rw [hq] at hst; cases hst
        obtain ⟨q', hq', hrq, hplt⟩ := hpx
        rw [hq] at hq'; cases hq'
        obtain ⟨s', t', rv₀, hs', hr₀, hrel₀⟩ := hvs.1 x _ hx trivial
        rw [hq] at hs'; cases hs'
        rw [hrq] at hr₀; cases hr₀
        have hP : (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat = pa :=
          UInt64.toNat_ofNat_of_lt (show pa < 2 ^ 64 from hplt)
        have hrel' : RObj R m₀ (.ctor ci objs sc) pa := by
          have h0 : RObj R m₀ (.ctor ci objs sc) (⟨UInt64.ofNat pa⟩ : Pointer).address.toNat := hrel₀
          rwa [hP] at h0
        obtain ⟨hhdr, hhold, -, -, hscs⟩ : HeaderAt m₀ pa ci.cidx ci.size ∧
            HeapHolds m₀ pa (ctorBytes ci.size ci.usize ci.ssize) ∧ objs.length = ci.size ∧
            RFields R m₀ objs (pa + ctorObjOff 0) ∧ ScalarsAt R m₀ pa ci sc := by
          rw [RObj_ctorN] at hrel'
          rcases hrel' with ⟨-, -, -, -, hsc0, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩
          · rw [hsc0] at hv; simp at hv
          · exact ⟨h1, h2, h3, h4, h5⟩
        have hsa := hscs n v hv
        have hoff : scalarOff ci n = ctorScalarOff n 0 := by simp only [scalarOff, hn, ite_true]
        have hwid : scalarWidth R ci n = 8 := by simp only [scalarWidth, hn, ite_true]
        rw [hoff, hwid] at hsa
        have heven : pa % 2 = 0 := hhdr.2.2.2
        have hpG : pa ∈ G.map CEnt.a := by
          have h1 : pa % 2 = 1 ∨ pa ∈ (L ++ Tx) ++ G.flatMap CEnt.ws := by
            rcases hpref with h | h
            · exact .inr (List.mem_append_left _ h)
            · exact hBw pa h
          rcases h1 with h | h
          · omega
          · rcases hcl pa h with h' | h'
            · omega
            · exact h'
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hpG
        have hc := hch.obj g hg
        have hg8 := hch.udisj.size g (hch.sub g hg)
        have hcbE : ctorBytes ci.size ci.usize ci.ssize = 8 + 8 * ci.size + 8 * ci.usize + ci.ssize := rfl
        have hcw : ctorWords ci = ci.size + ci.usize := rfl
        have hcb : g.a + ctorBytes ci.size ci.usize ci.ssize ≤ g.a + g.s :=
          CAny.inObj hvw hc hhold (Nat.le_refl _) (by omega) (by omega)
        have hsa' : ScalarAt m (g.a + ctorScalarOff n 0) 8 v :=
          CHeap.scalarAt hvw hch hg hsa (by unfold ctorScalarOff; omega)
            (by unfold ctorScalarOff; omega)
        refine ⟨⟨UInt64.ofNat g.a⟩, hrq, ?_⟩
        have hlt := hsa'.lt (by decide)
        rw [gepPtr_eq (by rw [hP]; omega), hP,
          llvmLoad_i64_of_wordAt hsa' (by unfold ctorScalarOff; omega) hT]
        refine OkOrFail.ok ⟨by omega, oldName_new digitFree_v, ?_, rfl, Regs.set_same _ _ _, ?_, hpre⟩
        · exact (AgreeBelow.set digitFree_a (Nat.le_refl _) _).trans
            (AgreeBelow.set digitFree_v (by omega) _)
        · exact hsa'.1
    · rw [hval]
      refine CTripleJ.conseq (ihk r) ?_ (fun _ _ h => h)
      rintro bs n' regs m ⟨hle, hold, hag, rfl, hr, hvlt, hnb, L, Bw, hO, hV, m₀, D, G, hvw, hinv, hvs,
        hch, hcl, hbud, hBw⟩
      have hrel : Rv R m₀ (.u 64) (.num v) (.int 64 (.val (BitVec.ofNat 64 v))) := by
        show 64 = 64 ∧ (BitVec.ofNat 64 v).toNat = v
        exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hvlt]⟩
      exact ⟨namesBelow_let hnb hle hold, L, Bw,
        listRel_imp_mem hO fun z hz q h => h.let (hyO' z hz) hnb hag,
        listRel_imp_mem hV fun z hz q h => h.let (hyV' z hz) hnb hag, m₀, D, G, hvw, hinv,
        ⟨varState_let (x := d.fvarId) hvs.1 hnb (Extends.refl _) hag hr hrel, hvs.2⟩, hch, hcl, hbud, hBw⟩

/-! ## Dead alternatives -/

/-- Code that ends in `unreach` after decrements (the pass's output for an `unreach`
    alternative). -/
def deadTail : Code .impure → Bool
  | .unreach _ => true
  | .dec _ _ _ _ _ k _ => deadTail k
  | _ => false

theorem Triple.falsePreG {α : Type} {g : GenM α} {P : Nat → Regs → MemoryState → Prop}
    {Q : α → Nat → Regs → MemoryState → Prop} (h : Triple ctx T call g P Q)
    (Q' : α → Nat → Regs → MemoryState → Prop) : Triple ctx T call g (fun _ _ _ => False) Q' := by
  intro fs ms a fs' ms' hr
  obtain ⟨h1, h2, h3, h4, new, h5, -⟩ := h fs ms a fs' ms' hr
  exact ⟨h1, h2, h3, h4, new, h5, fun _ _ hp => hp.elim⟩

/-- **Dead code has the shape of a block**: decrements then `unreach` satisfy every triple with a
    false precondition (a `cases` needs a triple for each alternative; one that is never taken
    only needs the shape of its blocks). -/
theorem ctripleJ_deadTail {Q : RuntimeValue → MemoryState → Prop} :
    ∀ (env : Compiler.Env) (c : Code .impure), deadTail c = true →
      CTripleJ ctx T call Φ (genCode env c) (fun _ _ _ _ => False) Q
  | env, .unreach e, _ => by
    rw [genCode]
    intro fs ms fs' ms' hr
    rw [terminate_run] at hr
    cases hr
    refine ⟨Nat.le_refl _, [], .unreachable, [], ?_, ⟨by simp, fun b hb => by cases hb⟩,
      fun _ _ _ _ hp => hp.2.elim⟩
    simp [closeBlock]
  | env, .dec x n cc pp o k h, hd => by
    have ih := ctripleJ_deadTail (Q := Q) env k (by simpa [deadTail] using hd)
    rw [genCode]
    refine CTripleJ.bind_var fun st _ => ?_
    obtain ⟨p, t⟩ := st
    by_cases ht : (t == RTy.obj) = true
    · simp only [ht, ite_true]
      refine CTripleJ.bind (Q' := fun _ _ _ _ _ => False) (fun bs => ?_) fun _ => ih
      rw [Std.Legacy.Range.forIn_eq_forIn_range']
      exact Triple.conseq (Triple.callLoopI (ctx := ctx) (T := T) (call := call) "pg_dec" p 0
        (fun _ => none) (fun _ _ => False) (fun _ _ h => h.elim) _ (fun _ _ _ _ _ h => h.elim) _ 0
        (Nat.le_refl _)) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h.2.2)
    · simp only [ht, Bool.false_eq_true, ite_false]
      exact ih
  | _, .let .., hd | _, .fun .., hd | _, .jp .., hd | _, .jmp .., hd | _, .cases .., hd
  | _, .return .., hd | _, .oset .., hd | _, .uset .., hd | _, .sset .., hd | _, .setTag .., hd
  | _, .inc .., hd | _, .del .., hd => by simp [deadTail] at hd

end PureVeir.Proof
