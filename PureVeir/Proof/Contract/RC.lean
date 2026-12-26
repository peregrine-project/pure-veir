module

public import PureVeir.Proof.RCKnotJ
import all Veir.Interpreter.Memory.Allocation
import all Veir.Interpreter.Memory
import all Veir.Data.LLVM.Int.Basic
import all Lean.Compiler.LCNF.Basic

/-!
# The runtime as a contract, for reference counting

Peregrine's LLVM back end states its theorem under the runtime contract `runtime_correct`
(`theories/CodegenLLVM/LambdaANF_to_LLVM_statement.v:348`): a heap invariant of the runtime's
choice, an initialisation that returns a well-formed runtime state, the generated code keeping
the invariant, and the collector specified by a pre- and postcondition over the invariant.
lean-to-lambdabox's `proof/Middle/Contract/Bump.lean` gives the form for the bump heap. This file
gives it for the owned-only reference counting:

* the heap invariant is the owned-only counting invariant `CHeap U m G Tk` (`RCCount.lean`): the count
  word of every live counted object of `G` is its number of references, those held outside the
  heap (`Tk`) and by the fields of `G`; a well-formed runtime state is `RcRtOk` (`CHeap`,
  closedness `CClosed`, VeIR's `HeapInv`); the initialisation's state is the empty counted heap
  (`cHeap_init`, `cClosed_init`);
* `RCContract call`: the clauses of the runtime functions as the emitted code calls them through
  the oracle `call`:
  - `alloc`: `pg_alloc` is VeIR's heap allocation;
  - `inc` (`IncClause`, the statement of `incCall_spec`): `pg_inc` on a referenced address adds a
    reference;
  - `dec` (`DecClause`, the statement of `decCall_spec`): `pg_dec` releases one reference, frees
    exactly the objects whose count reaches zero, and changes only count words and liveness;
* `rcContract_emitted`: the owned-only proofs discharge the clauses for the emitted `pg_inc`/`pg_dec`
  (`incFnLit`, `decFnLit`) with `pg_rt.c`'s `pg_free` (`pgFreeModel`) and VeIR's `pg_alloc`;
  `rcContract_knot`: the oracle of the owned-only knot (`knotRC`) meets the contract at every level;
* the owned-only theorems for its fragment restated under the contract: the counted simulation
  `sim_frag_cntJC`, a declaration `compileDecl_cntJ_correctC`, the callee specification
  `callSpecC_of_declJC`, the knot `callSpecC_knotJC`, `compileDecl_knot_correctJC`. The proofs are
  the owned-only with the two uses of `incCall_spec` and `decCall_spec` (in `CMem.inc`, `CMem.dec`)
  replaced by the clauses; the other rules are the owned-only.
-/

@[expose] public section

namespace PureVeir.Proof

open Veir Veir.Data PureVeir.Compiler PureVeir.Impure Lean Lean.Compiler.LCNF

variable {ctx : FnCtx} {T : MTy → TypeAttr} {call : CallOracle}

/-! ## The contract -/

/-- **The clause of `pg_inc`** (the statement of `incCall_spec`): on a counted heap with the
    references `Tk` outside the heap, closed, with room in the 32-bit counts, a call on a box or a
    referenced address `p` returns `p`, adds a reference to `p`, and changes only count words. -/
def IncClause (call : CallOracle) : Prop :=
  ∀ {U G : List CEnt} {m : MemoryState} {Tk : List Nat} {p : Nat}, CHeap U m G Tk → CClosed G Tk →
    (p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws) → total G Tk + 1 < 2 ^ 32 → p < 2 ^ 64 →
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
        .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CHeap U m' G (p :: Tk) ∧ DFrame G m m'

/-- **The clause of `pg_dec`** (the statement of `decCall_spec`): on a counted heap whose
    references outside the heap are `a` and `Tk`, a call on `a` fails or returns `a`, the heap
    counted again for `Tk` on a sub-list of the live objects (the objects whose count reached zero
    freed), the memory changed only in count words and liveness. -/
def DecClause (call : CallOracle) : Prop :=
  ∀ {U G : List CEnt} {Tk : List Nat} {m : MemoryState} {a : Nat}, CHeap U m G (a :: Tk) →
    a < 2 ^ 64 →
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat a⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat a⟩)] ∧
        ∃ G', G'.Sublist G ∧ CHeap U r.1 G' Tk ∧ DFrame G m r.1)

/-- **The runtime contract for reference counting**, over the oracle `call` through which the
    emitted code calls the runtime: allocation, and the clauses of `pg_inc` and `pg_dec` over the
    counting invariant `CHeap` (the runtime's heap invariant). -/
structure RCContract (call : CallOracle) : Prop where
  /-- Allocation is VeIR's heap allocation. -/
  alloc : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m
  /-- `pg_inc` adds a reference. -/
  inc : IncClause call
  /-- `pg_dec` releases a reference and frees at zero. -/
  dec : DecClause call

/-- The runtime's heap invariant under RC: the counting invariant. -/
abbrev RcHeapInv (U G : List CEnt) (Tk : List Nat) (m : MemoryState) : Prop := CHeap U m G Tk

/-- **A well-formed runtime state under RC** (`rt_ok`): the counting invariant for the
    references `Tk`, closedness, and VeIR's memory invariant. -/
def RcRtOk (U G : List CEnt) (Tk : List Nat) (m : MemoryState) : Prop :=
  RcHeapInv U G Tk m ∧ CClosed G Tk ∧ HeapInv m

/-- **The initialisation**: every memory carries the empty counted heap. -/
theorem cHeap_init (m : MemoryState) : CHeap [] m [] [] :=
  { udisj := ⟨List.nodup_nil, (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    sub := fun _ h => nomatch h
    nodup := List.nodup_nil
    obj := fun _ h => nomatch h
    valid := fun _ h => by simp at h
    uobj := fun _ h => nomatch h }

theorem cClosed_init : CClosed [] [] := fun _ h => by simp at h

/-- A well-formed VeIR memory is a well-formed runtime state with no counted object. -/
theorem rcRtOk_init {m : MemoryState} (h : HeapInv m) : RcRtOk [] [] [] m :=
  ⟨cHeap_init m, cClosed_init, h⟩

/-! ## The clauses discharged for the emitted `pg_inc` and `pg_dec` -/

/-- The owned-only `incCall_spec` discharges `IncClause` for the emitted `pg_inc`. -/
theorem incClause_emitted {sg : IntegerType.Signedness}
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m) :
    IncClause call :=
  fun h hcl hp hb hlt => incCall_spec hT fi hinc h hcl hp hb hlt

/-- The owned-only `decCall_spec` discharges `DecClause` for the emitted `pg_dec` with `pg_rt.c`'s
    `pg_free`. -/
theorem decClause_emitted {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m) : DecClause call :=
  fun h ha => decCall_spec hT8 hT hT16 hTp fi hdec hfree h ha

/-- **The emitted runtime functions meet the contract**: an oracle that runs the emitted `pg_inc`
    and `pg_dec`, `pg_rt.c`'s `pg_free` and VeIR's `pg_alloc`. -/
theorem rcContract_emitted {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (hinc : ∀ args m, call (sym "pg_inc") args m = runFuncCFG T call (fi + 4) incFnLit args m)
    (hdec : ∀ args m, call (sym "pg_dec") args m = runFuncCFG T call (fi + 6) decFnLit args m)
    (hfree : ∀ args m, call (sym "pg_free") args m = pgFreeModel args m)
    (hcall : ∀ a m, call (sym "pg_alloc") a m = pgAlloc a m) : RCContract call :=
  ⟨hcall, incClause_emitted hT fi hinc, decClause_emitted hT8 hT hT16 hTp fi hdec hfree⟩

/-- **The knot's oracle meets the contract at every level** (non-vacuity: the owned-only `knotRC` runs
    the emitted functions). -/
theorem rcContract_knot [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩) {sg16 : IntegerType.Signedness}
    (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩) {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    (fns : List (ByteArray × Nat × MFunc)) (n : Nat) : RCContract (knotRC T fi fns n) := by
  obtain ⟨hi, hde, hfr, hal⟩ := knotRC_rt T fi fns n
  exact rcContract_emitted hT8 hT hT16 hTp fi hi hde hfr hal

/-! ## The memory invariant under the contract -/

/-- **One `pg_inc` under the memory invariant, from the contract clause** (`CMem.inc`). -/
theorem CMem.incC (hinc : IncClause call)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P Tk Bw (B + 1) m) (hp : p ∈ Tk ∨ p ∈ Bw) (hlt : p < 2 ^ 64) :
    ∃ m', call (sym "pg_inc") #[.addr (.val ⟨UInt64.ofNat p⟩)] m =
      .ok (m', #[.addr (.val ⟨UInt64.ofNat p⟩)]) ∧ CMem U P (p :: Tk) Bw B m' := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, hBw⟩ := h
  have hpr : p % 2 = 1 ∨ p ∈ Tk ++ G.flatMap CEnt.ws := by
    rcases hp with hp | hp
    · exact .inr (List.mem_append_left _ hp)
    · exact hBw p hp
  obtain ⟨m', hrun, hch', hfr⟩ := hinc hch hcl hpr (by omega) hlt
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

/-- **One `pg_dec` under the memory invariant, from the contract clause** (`CMem.dec`). -/
theorem CMem.decC (hdec : DecClause call)
    {U : List CEnt} {P : MemoryState → Prop} {Tk Bw : List Nat} {B : Nat} {m : MemoryState} {p : Nat}
    (h : CMem U P (p :: Tk) Bw B m) (hlt : p < 2 ^ 64) :
    OkOrFail (call (sym "pg_dec") #[.addr (.val ⟨UInt64.ofNat p⟩)] m)
      (fun r => r.2 = #[.addr (.val ⟨UInt64.ofNat p⟩)] ∧ CMem U P Tk [] (B + 1) r.1) := by
  obtain ⟨m₀, D, G, hv, hinv, hP, hch, hcl, hb, -⟩ := h
  refine (hdec hch hlt).mono ?_
  rintro r ⟨hr, G', hsub, hch', hfr⟩
  obtain ⟨D', hv'⟩ := hv.ofDFrame hfr fun e he => List.mem_map.mpr ⟨e, hch.sub e he, rfl⟩
  refine ⟨hr, m₀, D', G', hv', hinv, hP, hch', hcl.after hsub hch' hch.sub, ?_, fun q hq => by cases hq⟩
  have := sum_length_sublist hsub
  simp only [total, List.length_cons] at hb ⊢; omega


/-! ## The counted simulation under the contract -/

variable {Φ : List MBlock → Prop}

/-- The rule of `inc` under the contract (`sim_inc_cntJ` with `IncClause`). -/
theorem sim_inc_cntJC (hinc : IncClause call)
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
    obtain ⟨m', hrun, hmem'⟩ := hmem.incC hinc (p := p) (by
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

/-- The rule of `dec` under the contract (`sim_dec_cntJ` with `DecClause`). -/
theorem sim_dec_cntJC (hdec : DecClause call)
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
    exact (hmem.decC hdec hlt).mono fun r hr =>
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

/-- **The counted simulation for the fragment with join points, under the RC contract**
    (`sim_frag_cntJ` with the clauses of `RCContract` for the emitted runtime functions). -/
theorem sim_frag_cntJC {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hC : RCContract call)
    (hret : ctx.selfRet = .obj) {R : RtCtx} [NoKinds R] {Pg : IProg} (hprog : ctx.prog = Pg)
    (hloop : ctx.loop = none) (hN : ctx.applyN = false) {Tx : List Nat} {M : MemoryState} :
    ∀ {Js : List JpC} {env : Compiler.Env} {ρ : IEnv} {O V : List FVarId} {B : Nat} {c : Code .impure},
      RCFragJ R Pg call Tx Js env ρ O V B c → ∀ Bk,
      CTripleJ ctx T call (JpsOK R Pg M Tx T call Js) (genCode env c) (CntPreE R M env ρ O V Tx (B + Bk))
        (fun rv m => ∃ w, (∃ kf, evalCode Pg kf ρ c = .ok w) ∧ CntPostE R M Tx Bk w rv m) := by
  intro Js env ρ O V B c hc
  induction hc with
  | ret Js env ρ V B x q w hq hx hfc =>
    intro Bk
    exact CTripleJ.liftU fun U => CTripleJ.conseq (CTripleJ.of_CTriple (sim_ret_cnt (U := U) (V := V) (B := B + Bk) hret hq hx hfc))
      (fun _ _ _ _ h => h) (fun rv m h => ⟨w, ⟨1, by simp [evalCode, hx, Res.ofOption]⟩, U,
        h.budget (by omega)⟩)
  | inc Js env ρ O V B x N cc pp k h q hq hacc hN hm _ ih =>
    intro Bk
    have e : B + Bk - N = B - N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_inc_cntJC hC.inc hq hacc (by omega : N ≤ B + Bk) hm ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | dec Js env ρ O' V V' B x N cc pp o k h q hq hV' _ ih =>
    intro Bk
    have e : B + Bk + N = B + N + Bk := by omega
    refine CTripleJ.liftU fun U => sim_dec_cntJC hC.dec (V := V) hq hV' ?_
    rw [e]
    refine CTripleJ.conseq (ih Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    exact ⟨w, ⟨kf + 1, by simp only [evalCode]; exact hkf⟩, hpost⟩
  | oproj Js env ρ O V B d k i x q ci objs sc w' hval hty hq hx htag hw hfc hacc hyO hyV _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_oproj_cntJ hTp hval hty hq hx htag hw hfc hacc hyO hyV fun r =>
      CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok w' := by
      rw [hval]; simp [evalLet, hx, hw, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl]
    exact hk'
  | cases Js env ρ O V B cs q ci os sc code₀ ρs Os Vs Bs Jss hq hx hw halt hacc _ _ ih0 ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_cases_cntJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · by_cases hdt : deadTail cs.alts[j].getCode = true
      · exact CTripleJ.conseq (ctripleJ_deadTail env _ hdt) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
      · exact CTripleJ.conseq (CTripleJ.falsePre (ih j hj (by simpa using hdt) 0) _)
          (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | casesT Js env ρ O V B cs q ci os sc code₀ hq hx hw halt hacc _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_cases_cntJ hT8 hq hx hw halt hacc fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w, ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w, ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | perm Js env ρ O O' V B c hp _ ih =>
    intro Bk
    exact CTripleJ.conseq (ih Bk) (fun _ _ _ _ ⟨U, hnb, hinv⟩ => ⟨U, hnb, hinv.perm hp⟩) (fun _ _ h => h)
  | ctor Js env ρ xs O V B d k ci args vs hval hty hargs hxv hxo hsz htag hsz256 hpos hus hss hyO hyV
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor_cntJ hC.alloc hval hty hargs hxv hxo hsz htag hsz256 hpos hus
      hss hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = ci.size := by rw [← (listRel_get hxv).1, hsz]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci vs []) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, hvl, beq_self_eq_true, ite_true]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | pap Js env ρ xs O V B d k f fd ps rt args vs hval hty hsig hclo hRf har hargs hxv hxo hlt hyO hyV
      hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_pap_cntJ hC.alloc hprog hval hty hsig hclo hRf har hargs hxv hxo hlt
      hyO hyV (by omega : 1 ≤ B + Bk) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hvl : vs.length = xs.length := (listRel_get hxv).1.symm
    have hps : ps.length = fd.params.size := by
      have := mapM_rtyOf_length fd.params.toList ps hsig.2.2.1
      simpa using this
    have har' : Pg.arity? f = some ps.length := by
      simp [IProg.arity?, hsig.1, hps]
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.pap f vs) := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok, har']
      rw [if_pos (by omega)]
    simp only [evalCode, hl, RC.mkInit]
    exact hkf
  | app Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_app_cntJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appR Js env ρ O V V' B Bf Pre Bk d k h x vh vx hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_app_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hty hqh hqx hρh hfh hρx hfx hspec hpre hV' hyO hyV
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, List.mapM_cons, List.mapM_nil, argVal, hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appN Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_appN_cntJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hV' hyO hyV
      (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | appNR Js env ρ O V V' B Bf Pre A Bk d k h args xs vh vs hval hargs hty hqh hqx hρh hfh hρx hspec hchain
      hV' hyO hyV hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_appN_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hN hval hargs hty hqh hqx hρh hfh hρx hspec hchain hV' hyO hyV
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hρx, hρh, Res.bind_ok]
      exact applyVal_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | call Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen hspec hpre hV'
      hyO hyV hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_call_cntJ (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV
      (by omega) fun r w hfc => ih r w hfc Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | callR Js env ρ xs O V V' B Bf Pre Bk d k f args vs fd ps hval hty hargs hxv hxo hsig hps hlen hspec hpre hV'
      hyO hyV hB _ ih =>
    intro Bk'
    refine CTripleJ.liftU fun U => CTripleJ.conseq (sim_call_cntJR (U := U) (V := V) (Bk := Bk + Bk')
      (Qw := fun w rv m => ∃ w', (∃ kf, evalCode Pg kf ((d.fvarId, w) :: ρ) k = .ok w') ∧
        CntPostE R M Tx Bk' w' rv m) hprog hloop hval hty hargs hxv hxo hsig hps hlen hspec hpre hV' hyO hyV
      (by omega) (fun r => CTripleJ.of_CTriple (genCode_struct _ _ k))
      fun r w hfc hcd => ih r w hfc hcd Bk') (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kn, hkn⟩, w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kn + kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kn + kf + 1) ρ d.value = .ok w := by
      rw [hval]
      simp only [evalLet, argVals, hargs, argVals_fvars hxv, Res.bind_ok]
      exact callDecl_mono Pg hkn (by simp) (by omega)
    have hk' := evalCode_mono Pg hkf (by simp) (show kf ≤ kn + kf + 1 by omega)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | lit Js env ρ O V B d k n hval hn hty hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .num n) hn
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_lit_box hn) (fun m => rv_box hn) hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by rw [hval]; simp [evalLet, litVal]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | erased Js env ρ O V B d k hval hty hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_boxLet_cntJ (v := .erased) (kb := 0) (by decide)
      (fun i a h h' => by rw [hval] at h'; cases h') (fun f a h h' => by rw [hval] at h'; cases h')
      (by rw [hval]; exact genLet_erased_box) rv_erased_box hty hyO hyV (by omega) fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok .erased := by rw [hval]; simp [evalLet]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | ctor0 Js env ρ O V B d k ci args hval hty hsz h0 hc hyO hyV hB _ ih =>
    intro Bk
    have e : B + Bk - 1 = B - 1 + Bk := by omega
    refine CTripleJ.liftU fun U => sim_ctor0_cntJ hval hty hsz h0 hc hyO hyV (by omega : 1 ≤ B + Bk)
      fun r => ?_
    rw [e]
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => h) ?_
    rintro rv m ⟨w, ⟨kf, hkf⟩, hpost⟩
    refine ⟨w, ⟨kf + 2, ?_⟩, hpost⟩
    have hs0 : ci.size = 0 := by simp only [Bool.and_eq_true, beq_iff_eq] at h0; exact h0.1.1
    have hnil : args.toList = [] := List.eq_nil_of_length_eq_zero (by simp [hsz, hs0])
    have hl : evalLet Pg (kf + 1) ρ d.value = .ok (.ctor ci [] []) := by
      rw [hval]
      simp [evalLet, argVals, hnil, hs0]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl, Res.bind_ok]
    exact hk'
  | slit Js env ρ O V B d k l n w hval hl hty hyO hyV _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_slit_cntJ hval hl hty hyO hyV fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num n) := by
      rw [hval]; simp [evalLet, (litUInt_spec hl).2]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | sproj Js env ρ O V B d k n off x q w ci objs sc v hval hty hw hq hx hv hn hwid hss hacc hyO hyV
      _ ih =>
    intro Bk
    obtain ⟨sgw, hTw⟩ : ∃ sgw, (T (.i w)).val = .integerType ⟨w, sgw⟩ := by
      rcases hw with rfl | rfl | rfl | rfl
      · exact ⟨_, hT8⟩
      · exact ⟨_, hT16⟩
      · exact ⟨_, hT⟩
      · exact ⟨_, hT64⟩
    refine CTripleJ.liftU fun U => sim_sproj_cntJ hTw hw hval hty
      hq hx hv hn hwid hss hacc hyO hyV fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num v) := by
      rw [hval]
      cases hf : sc.find? (·.1 == n + off) with
      | none => rw [hf] at hv; cases hv
      | some e =>
        rw [hf] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [evalLet, scalarAt, hx, hf, hv, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | uproj Js env ρ O V B d k n x q ci objs sc v hval hty hq hx hv hn hacc hyO hyV _ ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_uproj_cntJ hT64 hval hty hq hx hv hn hacc hyO hyV fun r => ?_
    refine CTripleJ.conseq (ih r Bk) (fun _ _ _ _ h => ⟨U, h⟩) ?_
    rintro rv m ⟨w', ⟨kf, hkf⟩, hpost⟩
    refine ⟨w', ⟨kf + 2, ?_⟩, hpost⟩
    have hl' : evalLet Pg (kf + 1) ρ d.value = .ok (.num v) := by
      rw [hval]
      cases hf : sc.find? (·.1 == n) with
      | none => rw [hf] at hv; cases hv
      | some e =>
        rw [hf] at hv
        simp only [Option.map_some, Option.some.injEq] at hv
        simp [evalLet, scalarAt, hx, hf, hv, Res.ofOption]
    have hk' := evalCode_mono Pg hkf (by simp) (Nat.le_succ kf)
    simp only [evalCode, hl', Res.bind_ok]
    exact hk'
  | scases Js env ρ O V B cs q w kv code₀ ρs Os Vs Bs Jss hq hx hw halt _ _ ih0 ih =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_scases_cntJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · by_cases hdt : deadTail cs.alts[j].getCode = true
      · exact CTripleJ.conseq (ctripleJ_deadTail env _ hdt) (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
      · exact CTripleJ.conseq (CTripleJ.falsePre (ih j hj (by simpa using hdt) 0) _)
          (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | scasesT Js env ρ O V B cs q w kv code₀ hq hx hw halt _ ih0 =>
    intro Bk
    refine CTripleJ.liftU fun U => sim_scases_cntJ hq hx hw halt fun j hj => ?_
    by_cases hj0 : cs.alts[j].getCode = code₀
    · rw [hj0]
      refine CTripleJ.conseq (CTripleJ.frameStatic (code₀ = code₀) (ih0 Bk))
        (fun _ _ _ _ h => ⟨⟨U, h.1⟩, h.2⟩) ?_
      rintro rv m ⟨⟨w', ⟨kf, hkf⟩, hpost⟩, -⟩
      exact ⟨w', ⟨kf + 1, by simp [evalCode, hx, tagOf, halt, hkf]⟩, hpost⟩
    · exact CTripleJ.conseq (CTripleJ.of_CTriple (genCode_struct _ env _))
        (fun _ _ _ _ h => hj0 h.2) (fun _ _ h => h)
  | jmp Js env ρ V B s j args xs vs ps hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ' =>
    intro Bk
    exact CTripleJ.liftU fun U => sim_jmp_cntJ hs hjp hps hlen hargs hxo hxv hρj hxl hpre hB henv hown hρ'
  | jp Js env ρ O V B d k ps own Bj Pre hps hpo hnd hown hinh _ _ ihk ihb =>
    intro Bk
    exact sim_jp_cntJ hps hpo hnd hown hinh (fun l => ihk l Bk)
      (fun names vs Bk' hn hpre => ihb names vs hn hpre Bk')

/-- **A declaration with join points under the counted heap, under the RC contract**
    (`compileDecl_cntJ_correct` with `RCContract`). -/
theorem compileDecl_cntJ_correctC {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg}
    {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hC : RCContract call)
    {ms ms' : ModState} {d : Decl .impure} {fn : MFunc} {body : Code .impure}
    (hbody : d.value = .code body) {tys : List RTy}
    (htys : d.params.toList.mapM (fun p => rtyOf p.type) = .ok tys) (hobj : ∀ t ∈ tys, t = .obj)
    (hr : rtyOf d.type = .ok .obj) (hself : hasSelfTail d.name body = false)
    (hnd : (declParams d).Nodup) (hc : Compiler.compileDecl Pg ms d N = .ok (fn, ms')) (hN : N = false)
    {U : List CEnt} {Tx : List Nat} {B : Nat} {vs : List IVal}
    (hF : ∀ k, RCFragJ R Pg call Tx [] { vars := foldVars (d.params.toList.zip
        (((List.range' k d.params.size).map (nm "x")).zip tys)) ∅ }
      (bindParams [] (declParams d) vs) (declParams d) [] B body)
    {as : List Nat} (hlen : vs.length = d.params.size) (hlenA : as.length = d.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (B + Bk) < 2 ^ 32) (f : Nat) :
    OkOrFail (runFuncCFG T call f fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams d) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 :=
  compileDecl_cnt_of (B := B + Bk) hbody htys hobj hr hself hnd hc
    (fun k M => CTriple.conseq (sim_frag_cntJC (ctx := declFnCtx Pg d tys N) (M := M) hT8 hT hT16 hT64 hTp hC
      rfl rfl rfl hN (hF k) Bk) (fun bs _ _ _ h => ⟨jpsOK_nil bs, h⟩) (fun _ _ h => h))
    hlen hlenA has hv hinv hgl hrel hch hcl hb f


/-! ## Declarations and the knot under the contract -/

/-- **`CallSpecC` from the declaration theorem, under the RC contract**
    (`callSpecC_of_declJ` with `RCContract`). -/
theorem callSpecC_of_declJC {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (hC : RCContract call)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat} {call' : CallOracle}
    (hfn : ∀ args m, call' (sym (mangle (nameStr f))) args m = runFuncCFG T call fuel fn args m)
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ (Tx : List Nat) (vs : List IVal), vs.length = fd.params.size →
      (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg call Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    CallSpecC R Pg call' f fd.params.size Bf Pre := by
  refine ⟨fun U G as Tx vs k m m₀ D hv hinv hgl hvl hn hrel has hch hcl hbud hpre => ?_⟩
  rw [hfn]
  refine (compileDecl_cntJ_correctC hT8 hT hT16 hT64 hTp hC hbody htys hobj hr hself hnd hc
    hN (hF Tx vs (by omega) (firstClass_of_rel hvl hrel) hpre) (by omega) hn has hv hinv hgl hrel hch hcl hbud
    fuel).mono ?_
  rintro r ⟨w, ⟨kf, hev⟩, rv, hr2, U', p, hp, hplt, m₀', D', G', hv', hinv', ⟨hrw, hext⟩, hch', hcl',
    hb', -⟩
  have hrw' : RObj R m₀' w p := by
    subst hp
    have e : (UInt64.ofNat p).toNat = p := UInt64.toNat_ofNat_of_lt (show p < 2 ^ 64 from hplt)
    have h0 : RObj R m₀' w (UInt64.ofNat p).toNat := hrw
    rwa [e] at h0
  refine ⟨w, ⟨kf + 1, ?_⟩, hrw'.firstClass, p, by rw [hr2, hp], hplt, U', m₀', D', G', hv', hinv',
    hext, hrw', hch', hcl', hb'⟩
  have hsz : (fd.params.size == vs.length) = true := by simp; omega
  simp only [callDecl, hd, hbody, hsz, ite_true]
  exact hev

/-- **The knot for a recursive declaration, under the RC contract met by the knot's oracle**
    (`callSpecC_knotJ`, with `rcContract_knot`). -/
theorem callSpecC_knotJC [OvfRt] {sg8 sg : IntegerType.Signedness} (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩)
    (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩) {pa : LLVM.PointerType}
    (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body) :
    ∀ n, CallSpecC R Pg (knotRC T fi fns n) f fd.params.size Bf Pre := by
  intro n
  induction n with
  | zero =>
    exact ⟨fun U G as Tx vs k m m₀ D _ _ _ _ _ _ _ _ _ _ _ => by
      rw [knotRC_zero_fn hn1 hn2 hn3 hn4]; exact .inl ⟨none, rfl⟩⟩
  | succ n ih =>
    exact callSpecC_of_declJC (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp
      (rcContract_knot hT8 hT hT16 hTp fi fns n) hd hbody htys hobj
      hr hself hnd hc hN (fun a m => knotRC_succ_fn hn1 hn2 hn3 hn4 hf a m) (hF _ ih)

/-- **A recursive declaration at every level of the knot, under the RC contract met by the
    knot's oracle** (`compileDecl_knot_correctJ`, with `rcContract_knot`). -/
theorem compileDecl_knot_correctJC [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body)
    (n : Nat) {U : List CEnt} {Tx : List Nat} {vs : List IVal}
    {as : List Nat} (hlen : vs.length = fd.params.size) (hlenA : as.length = fd.params.size)
    (has : ∀ a ∈ as, a < 2 ^ 64)
    {m m₀ : MemoryState} {D : List Nat} {G : List CEnt}
    (hv : CountViewD (U.map CEnt.a) D m₀ m) (hinv : HeapInv m₀)
    (hgl : GlobalsOK m₀)
    (hrel : ∀ j (h1 : j < vs.length) (h2 : j < as.length), RObj R m₀ vs[j] as[j])
    (hch : CHeap U m G (as ++ Tx)) (hcl : CClosed G (as ++ Tx))
    {Bk : Nat} (hb : total G (as ++ Tx) + (Bf vs + Bk) < 2 ^ 32) (hpre : Pre vs) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn
        (as.map fun a => RuntimeValue.addr (.val ⟨UInt64.ofNat a⟩)).toArray m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) vs) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m₀ Tx Bk w rv r.1 := by
  exact compileDecl_cntJ_correctC (call := knotRC T fi fns n) hT8 hT hT16 hT64 hTp
    (rcContract_knot hT8 hT hT16 hTp fi fns n) hbody htys
    hobj hr hself hnd hc hN
    (hF _ (callSpecC_knotJC hT8 hT hT16 hT64 hTp fi hd hbody htys hobj hr hself hnd hc hN fns hf hn1 hn2 hn3 hn4 hF n)
      Tx vs hlen (firstClass_of_rel (by omega) hrel) hpre) hlen hlenA has hv hinv hgl hrel hch hcl hb f'


/-- **A declaration without parameters from the initial state, under the RC contract met by the
    knot's oracle**: from every well-formed VeIR memory, with the empty counted heap of the
    initialisation (`cHeap_init`), the compiled function at every level of the knot fails or
    returns an address related to the λpure result, holding the only reference outside the heap,
    with the counting invariant (`CntPostE` with no references of callers). -/
theorem compileDecl_knot_initJC [OvfRt] {sg8 sg : IntegerType.Signedness}
    (hT8 : (T (.i 8)).val = .integerType ⟨8, sg8⟩) (hT : (T (.i 32)).val = .integerType ⟨32, sg⟩)
    {sg16 sg64 : IntegerType.Signedness} (hT16 : (T (.i 16)).val = .integerType ⟨16, sg16⟩)
    (hT64 : (T (.i 64)).val = .integerType ⟨64, sg64⟩)
    {pa : LLVM.PointerType} (hTp : (T .ptr).val = .llvmPointerType pa) (fi : Nat)
    {N : Bool} {R : RtCtx} [NoKinds R] {Pg : IProg} {ms ms' : ModState} {f : Name} {fd : Decl .impure}
    {fn : MFunc} {body : Code .impure} (hd : Pg.decl? f = some fd) (hbody : fd.value = .code body)
    {tys : List RTy} (htys : fd.params.toList.mapM (fun p => rtyOf p.type) = .ok tys)
    (hobj : ∀ t ∈ tys, t = .obj) (hr : rtyOf fd.type = .ok .obj)
    (hself : hasSelfTail fd.name body = false) (hnd : (declParams fd).Nodup)
    (hc : Compiler.compileDecl Pg ms fd N = .ok (fn, ms')) (hN : N = false) {fuel : Nat}
    (fns : List (ByteArray × Nat × MFunc))
    (hf : fns.find? (fun q => q.1 == sym (mangle (nameStr f))) = some (sym (mangle (nameStr f)), fuel, fn))
    (hn1 : sym (mangle (nameStr f)) ≠ sym "pg_inc") (hn2 : sym (mangle (nameStr f)) ≠ sym "pg_dec")
    (hn3 : sym (mangle (nameStr f)) ≠ sym "pg_free") (hn4 : sym (mangle (nameStr f)) ≠ sym "pg_alloc")
    {Bf : List IVal → Nat} {Pre : List IVal → Prop}
    (hF : ∀ c : CallOracle, CallSpecC R Pg c f fd.params.size Bf Pre →
      ∀ (Tx : List Nat) (vs : List IVal),
      vs.length = fd.params.size → (∀ v ∈ vs, IVal.FirstClass v) → Pre vs → ∀ k,
      RCFragJ R Pg c Tx [] { vars := foldVars (fd.params.toList.zip
        (((List.range' k fd.params.size).map (nm "x")).zip tys)) ∅ }
        (bindParams [] (declParams fd) vs) (declParams fd) [] (Bf vs) body)
    (n : Nat) (h0 : fd.params.size = 0) {m : MemoryState} (hinv : HeapInv m) (hgl : GlobalsOK m)
    {Bk : Nat}
    (hb : Bf [] + Bk < 2 ^ 32) (hpre : Pre []) (f' : Nat) :
    OkOrFail (runFuncCFG T (knotRC T fi fns n) f' fn #[] m)
      fun r => ∃ w, (∃ kf, evalCode Pg kf (bindParams [] (declParams fd) []) body = .ok w) ∧
        ∃ rv, r.2 = #[rv] ∧ CntPostE R m [] Bk w rv r.1 := by
  have hv : CountViewD (([] : List CEnt).map CEnt.a) [] m m :=
    ⟨rfl, fun i h => by simp [killIf], rfl, fun _ _ _ => rfl⟩
  have hb' : total [] ([] ++ []) + (Bf [] + Bk) < 2 ^ 32 := by simpa [total] using hb
  have H := compileDecl_knot_correctJC hT8 hT hT16 hT64 hTp fi hd hbody htys hobj hr hself hnd hc hN fns hf
    hn1 hn2 hn3 hn4 hF n (U := []) (Tx := []) (vs := []) (as := []) (by simp [h0]) (by simp [h0])
    (fun _ h => nomatch h) hv hinv hgl (fun j h1 => absurd h1 (Nat.not_lt_zero _))
    (by simpa using cHeap_init m) (by simpa using cClosed_init) hb' hpre f'
  simpa using H

end PureVeir.Proof
